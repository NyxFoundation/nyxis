import Nyxis.Internal.Json
import Std.Data.String.ToNat
import Nyxis.Internal.CurlStdin
import Nyxis.Internal.Log
import Nyxis.Internal.IOTrace
import Nyxis.Authz
import Cedar.Thm.Data.Set
import Cedar.Thm.Data.Map

/-! External API calls through the approved curl (HTTPS; Assumptions 1 and 2; core only; proved only as far as
the theorems of this file state).

The connection layer (`PostgresRun.runStaged`) sends `sync` calls here only for external-effect records that the
authorization layer (`Nyxis.Authz.externalStep`) permitted (`Authz.Payload.call`: destination name, method, resolved
URL, body, and timing; nyxis determines the URL from the `@external` declaration in the sources and the target row, and
the body from the declared columns of the target row and the proposed values that passed the decision). The request's
URL, headers and body are not read here; of the values the handler passes, only the action's key (naming the target
row) and, when the declaration proposes them, its proposed values enter the call's payload (by the definition of
`Authz.callOf`; the record `Authz.External` also holds the action and the values as passed). The authentication
header for each destination is assembled at
startup (`Config.load`) from the core configuration (the `NYXIS_EXT_<name>` environment variable; the sources contain
only the name), and is never put into records, responses, or exceptions.

Transport follows the same policy as the JWKS fetch and Storage signing: HTTPS only, no redirect following, connection
and total-transfer limits and the response-body limit taken from the core configuration (`NYXIS_CALL_CONNECT_TIMEOUT` /
`NYXIS_CALL_MAX_TIME` / `NYXIS_CALL_MAX_RESPONSE_BYTES`; a `sync` `<seconds>s` can only override the total-transfer
limit with a shorter one), `--disable` first, `--noproxy *`, `--globoff` (the options of `arguments`, read off its
definition; what they make curl do is curl's). A transport failure (connection, TLS, timeout,
body limit exceeded) is an exception: the whole request becomes 503, and no checked `COMMIT` completes
(`PostgresRun.handleStaged_error`: one ROLLBACK attempt after the idle check, its outcome not stated). A 2xx
response's
body is read as JSON and leniently decoded into the record type declared in the sources (`decode`: only missing declared
keys and type mismatches are rejected, and extra keys are dropped; if it is not JSON or cannot be decoded, the fixed
exception `invalidResponse` is raised — no checked `COMMIT` completes (`PostgresRun.handleStaged_gateway`), and the
connection layer's entry point
`PostgresRun.handleStaged` maps only this exception to a fixed 502 (`PostgresRun.gatewayResponse`)). A non-2xx response
passes the status code and the raw body to the handler as `ExternalResult.calledError` (the transaction continues).
`async` calls are not sent here (the connection layer writes them to the outbox in the request's transaction, and the
internal loop `Nyxis.Internal.Outbox` sends them later with the same `configTextWith` and `arguments (discardBody := true)`;
`async` has no response type, so the response body is discarded unread, and the body limit
(`NYXIS_CALL_MAX_RESPONSE_BYTES`) applies to `sync` only).

The body's format and the idempotency header come from the destination's declaration in the sources
(`Db.Destination.body` / `idempotency`), never from the handler: a `form` destination receives the same fields as
`application/x-www-form-urlencoded` (`formOfJson`; nested values in bracket notation), and a destination that declares
`idempotency: <header-name>` receives that header with a value nyxis determines from the request's unique ID
(`<ID>-s<n>` for a `sync` call, where `n` is the value `call` reads from the configuration's counter and advances by
one (`call_success`; what the counter holds is not stated); the outbox row's primary key
`<ID>-<k>` for an `async` call, so every retry of a row carries the same value). Two `sync` calls of one request
whose counts differ carry different values (`key_inj`: the key determines the ID and the count); that the count
differs between two calls is not proved (it is read from an `IO.Ref`, the runtime's, trusted). In a 2xx response, a
`null` under a key declared optional is treated as the key being absent; a `null` under a required key is still a
mismatch.
-/
namespace Nyxis.Internal.CallSend

open Cedar.Spec
open Nyxis.Db

/-- Map a column value to JSON: entity references become the ID, datetimes epoch milliseconds, decimals strings, sets
    arrays, records objects. The recursion is on the value (it terminates because every element of a set and every
    field of a record is strictly smaller than the set or record; `attach` only carries that membership), so the
    definition has equations: `jsonOf_set`, `jsonOf_record` and the eight for the values that are not containers. -/
def jsonOf : Value → Json
  | .prim (.string s) => .str s
  | .prim (.bool b) => .bool b
  | .prim (.int i) => .num i.toInt
  | .prim (.entityUID uid) => .str uid.eid
  | .ext (.datetime d) => .num d.val.toInt
  | .ext (.duration d) => .num d.val.toInt
  | .ext (.decimal d) => .str (toString d)
  | .ext (.ipaddr _) => .null
  | .set s => .arr (s.toList.attach.map fun v => jsonOf v.1).toArray
  | .record r => Json.mkObj (r.toList.attach.map fun kv => (kv.1.1, jsonOf kv.1.2))
termination_by v => sizeOf v
decreasing_by
  · have := Cedar.Data.Set.sizeOf_lt_of_mem (s := s) v.2
    simp only [Value.set.sizeOf_spec]
    omega
  · have := Cedar.Data.Map.sizeOf_lt_of_value (m := r) (k := kv.1.1) (v := kv.1.2) kv.2
    simp only [Value.record.sizeOf_spec]
    omega

/-- The body as a JSON value: the object `Json.mkObj` builds of the column names and the values' JSON (the names in
    ascending order, a repeated name with its last value). -/
def bodyJson (fields : List (Column × Cell)) : Json :=
  Json.mkObj (fields.map fun kv => (kv.1, jsonOf kv.2))

/-- The body JSON (column names and values): the text `Json.compress` prints of `bodyJson`. -/
def body (fields : List (Column × Cell)) : String :=
  (bodyJson fields).compress

/-! ## Form-encoded bodies -/

/-- Percent-encodes a string for `application/x-www-form-urlencoded`: the UTF-8 bytes of everything except ASCII
    letters, digits and `-` `.` `_` `~` become `%XX` (a space becomes `%20`). -/
def percentEncode (s : String) : String :=
  let digits := "0123456789ABCDEF".toList
  String.join (s.toUTF8.toList.map fun b =>
    let c := Char.ofNat b.toNat
    if b < 128 && (c.isAlphanum || c == '-' || c == '.' || c == '_' || c == '~') then c.toString
    else String.ofList ['%', digits.getD (b / 16).toNat '0', digits.getD (b % 16).toNat '0'])

/-- The (name, value) pairs of a JSON value under the name `name`: scalars are one pair (`null` is an empty value,
    booleans `true` / `false`, numbers the text `Json.numText` writes: the decimal digits for an integer written
    without an exponent, which is every number of a body nyxis writes), arrays `name[0]`, `name[1]`, …, and objects `name[key]`
    in ascending order of the keys (`Json.fieldsOf`: not the order of the members in the object, so the pairs do not
    depend on the order in which a text lists them — `formPairs_sortKeys`), recursively. The recursion is on the JSON
    value (it terminates because every element of an array and every value of an object is strictly smaller than the
    array or object; `attach` only carries that membership), so the definition has equations: `formPairs_arr`,
    `formPairs_obj` and the four for scalars. -/
def formPairs (name : String) : Json → List (String × String)
  | .null => [(name, "")]
  | .bool b => [(name, toString b)]
  | .num n => [(name, toString n)]
  | .str s => [(name, s)]
  | .arr xs => (xs.toList.attach.zipIdx.map fun (x, i) => formPairs s!"{name}[{i}]" x.1).flatten
  | .obj kvs => ((Json.fieldsOf kvs).attach.map fun kv => formPairs s!"{name}[{kv.1.1}]" kv.1.2).flatten
termination_by j => sizeOf j
decreasing_by
  · have := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp x.2)
    simp only [Json.arr.sizeOf_spec]
    omega
  · have := List.sizeOf_lt_of_mem (Json.fieldsOf_mem kvs kv.1 kv.2)
    have h2 : sizeOf kv.1 = 1 + sizeOf kv.1.1 + sizeOf kv.1.2 := by
      obtain ⟨⟨k, v⟩, _⟩ := kv
      rfl
    simp only [Json.obj.sizeOf_spec]
    omega

/-- The form-encoded text of a JSON object (`none` if it is not an object): `name=value` pairs joined by `&`, in
    ascending order of the object's keys (`Json.fieldsOf`), names and values percent-encoded. -/
def formOfJson : Json → Option String
  | .obj kvs =>
    let pairs := ((Json.fieldsOf kvs).map fun (k, v) => formPairs k v).flatten
    some ("&".intercalate (pairs.map fun (k, v) => percentEncode k ++ "=" ++ percentEncode v))
  | _ => none

/-- The `Content-Type` and the text of a body in the destination's declared format, from the text of the body JSON
    (the outbox's stored JSON; a `sync` call uses `encodeFields`, which does not go through the text for `form`).
    `none` if the JSON cannot be read as an object (only for `form`). -/
def encodeBody (format : CallBody) (json : String) : Option (String × String) :=
  match format with
  | .json => some ("application/json", json)
  | .form =>
    match Json.parse json with
    | .ok j => (formOfJson j).map fun text => ("application/x-www-form-urlencoded", text)
    | .error _ => none

/-- The `Content-Type` and the text of a `sync` call's body in the destination's declared format, from the record's
    fields. For `json` it is the text of `body`, as `encodeBody` gives it. For `form` the pairs are made from the JSON
    value `bodyJson` itself: the text of `body` is not printed and parsed again on this path (the outbox, which stores
    the text, uses `encodeBody`). It never returns `none` (`encodeFields_ne_none`). -/
def encodeFields (format : CallBody) (fields : List (Column × Cell)) : Option (String × String) :=
  match format with
  | .json => some ("application/json", body fields)
  | .form => (formOfJson (bodyJson fields)).map fun text => ("application/x-www-form-urlencoded", text)

/-! ## Lenient decoding of responses -/

/-- Read a JSON number as an integer (only numbers that denote integers): `JsonNumber.toInt?`. -/
def intOf (n : JsonNumber) : Option Int := n.toInt?

/-- An integer in the Int64 range. -/
def int64? (i : Int) : Option Int64 :=
  if i < -(2 : Int) ^ 63 || i ≥ (2 : Int) ^ 63 then none else some (Int64.ofInt i)

section Decoding

open Cedar.Validation (CedarType QualifiedType BoolType Qualified)

mutual

/-- The fields of a record type's declared attributes, read from the object `j` in the declared order: a declared key
    whose value is absent or `null` is skipped when the attribute is optional and is a mismatch when it is required;
    any other value must decode at the attribute's type. Keys of `j` that are not declared are never looked at. -/
def decodeFields (j : Json) : List (Attr × QualifiedType) → Option (List (Attr × Value))
  | [] => some []
  | (attr, q) :: rest =>
    match j.get? attr with
    | some .null => if q.isRequired then none else decodeFields j rest
    | some v => do
      let value ← decode q.getType v
      let fields ← decodeFields j rest
      some ((attr, value) :: fields)
    | none => if q.isRequired then none else decodeFields j rest
termination_by rty => sizeOf rty
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases q <;> simp only [Qualified.getType, Qualified.optional.sizeOf_spec, Qualified.required.sizeOf_spec] <;>
        omega)

/-- Leniently decode the response JSON into the type declared in the sources (`docs/external-calls.md` D9): for records,
    only missing declared keys (non-optional ones) and type mismatches are rejected, and extra keys are dropped. A
    `null` under a key declared optional is treated as the key being absent (D15); a `null` under a required key is a
    mismatch. Entity references are ID strings, datetimes and durations are epoch-millisecond numbers, decimals are
    strings, sets are arrays. `ipaddr` is not supported. The recursion is on the declared type (it terminates because
    every recursive call is at a strictly smaller type). -/
def decode : CedarType → Json → Option Value
  | .bool _, .bool b => some (.prim (.bool b))
  | .int, .num n => do
    let i ← intOf n
    let i64 ← int64? i
    some (.prim (.int i64))
  | .string, .str s => some (.prim (.string s))
  | .entity ety, .str id => some (.prim (.entityUID ⟨ety, id⟩))
  | .set elem, .arr xs => do
    let vs ← xs.toList.mapM (decode elem)
    some (.set (Cedar.Data.Set.make vs))
  | .record rty, j@(.obj _) => do
    let fields ← decodeFields j rty.toList
    some (.record (Cedar.Data.Map.make fields))
  | .ext .datetime, .num n => do
    let i ← intOf n
    let d ← Ext.Datetime.datetime? i
    some (.ext (.datetime d))
  | .ext .duration, .num n => do
    let i ← intOf n
    let d ← Ext.Datetime.duration? i
    some (.ext (.duration d))
  | .ext .decimal, .str s => (Ext.Decimal.parse s).map fun d => .ext (.decimal d)
  | _, _ => none
termination_by ty => sizeOf ty
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := Cedar.Data.Map.sizeOf_lt_of_toList rty; omega)

end

mutual

/-- A value has the form of a declared type: a boolean for `bool` (any boolean, also for the singleton boolean types),
    an Int64 for `int`, a string for `string`, a reference of the declared entity type for an entity type, a set whose
    members all have the element type's form for a set type, and for a record type a record in which every attribute
    is a declared attribute with a value of that attribute's form (`ShapedField`) and every required declared
    attribute is present. `ipaddr` has no values of this form. This is a statement about the constructors only: it
    does not say that an entity reference names an existing entity. -/
inductive Shaped : CedarType → Value → Prop
  | bool (bty : BoolType) (b : Bool) : Shaped (.bool bty) (.prim (.bool b))
  | int (i : Int64) : Shaped .int (.prim (.int i))
  | string (s : String) : Shaped .string (.prim (.string s))
  | entity (ety : EntityType) (id : String) : Shaped (.entity ety) (.prim (.entityUID ⟨ety, id⟩))
  | set {elem : CedarType} {s : Cedar.Data.Set Value} :
      (∀ v, v ∈ s → Shaped elem v) → Shaped (.set elem) (.set s)
  | record {rty : Cedar.Data.Map Attr QualifiedType} {m : Cedar.Data.Map Attr Value} :
      (∀ k v, (k, v) ∈ m.toList → ShapedField rty.toList k v) →
      (∀ k q, (k, q) ∈ rty.toList → q.isRequired = true → ∃ v, (k, v) ∈ m.toList) →
      Shaped (.record rty) (.record m)
  | datetime (d : Ext.Datetime) : Shaped (.ext .datetime) (.ext (.datetime d))
  | duration (d : Ext.Datetime.Duration) : Shaped (.ext .duration) (.ext (.duration d))
  | decimal (d : Ext.Decimal) : Shaped (.ext .decimal) (.ext (.decimal d))

/-- The attribute `k` with the value `v` is one of the declared attributes, with a value of its type's form. -/
inductive ShapedField : List (Attr × QualifiedType) → Attr → Value → Prop
  | intro {rty : List (Attr × QualifiedType)} {k : Attr} {q : QualifiedType} {v : Value} :
      (k, q) ∈ rty → Shaped q.getType v → ShapedField rty k v

end

/-- Which integer `intOf` reads from a JSON number (a JSON number denotes `mantissa × 10 ^ exponent`): `i` exactly
    when the number denotes the integer `i` and `i` has at most `Json.maxIntDigits` (256) decimal digits. It depends
    on the number denoted, not on how it is written. -/
theorem intOf_spec (n : JsonNumber) (i : Int) :
    intOf n = some i ↔
      i.natAbs < 10 ^ Json.maxIntDigits ∧
      ((0 ≤ n.exponent ∧ i = n.mantissa * (10 : Int) ^ n.exponent.toNat) ∨
       (n.exponent < 0 ∧ i * (10 : Int) ^ (-n.exponent).toNat = n.mantissa)) :=
  n.toInt?_eq_some i

/-- `int64?` returns the Int64 whose value is the given integer. -/
theorem int64?_toInt (i : Int) (n : Int64) (h : int64? i = some n) : n.toInt = i := by
  unfold int64? at h
  split at h
  · cases h
  case isFalse hb =>
    cases h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Int.not_lt, ge_iff_le, Int.not_le] at hb
    exact Int64.toInt_ofInt_of_le hb.1 hb.2

private theorem mapM_some {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (vs : List β), l.mapM f = some vs → List.Forall₂ (fun x v => f x = some v) l vs
  | [], vs, h => by
    simp at h
    subst h
    exact .nil
  | x :: l, vs, h => by
    rw [List.mapM_cons] at h
    rcases hx : f x with _ | v
    · rw [hx] at h; cases h
    rcases hl : l.mapM f with _ | rest
    · rw [hx, hl] at h; cases h
    rw [hx, hl] at h
    cases h
    exact .cons hx (mapM_some f l rest hl)

private theorem forall₂_mem_right' {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {vs : List β}, List.Forall₂ R l vs → ∀ v, v ∈ vs → ∃ x, x ∈ l ∧ R x v
  | _, _, .nil, v, hv => by cases hv
  | _, _, .cons (a := a) h t, v, hv => by
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨a, List.mem_cons_self, h⟩
    · rcases forall₂_mem_right' t v hv with ⟨x, hx, hr⟩
      exact ⟨x, List.mem_cons_of_mem _ hx, hr⟩

/-- What `decodeFields` does with each declared attribute, in the declared order: `kept` — the object has a non-`null`
    value under the declared key and it decodes at the attribute's type, giving one field; `absent` — the object has
    no value or `null` under the declared key and the attribute is optional, giving no field. -/
inductive FieldsOf (j : Json) : List (Attr × QualifiedType) → List (Attr × Value) → Prop
  | nil : FieldsOf j [] []
  | kept {attr : Attr} {q : QualifiedType} {rest : List (Attr × QualifiedType)} {jv : Json} {v : Value}
      {fields : List (Attr × Value)} :
      j.get? attr = some jv → jv ≠ .null → decode q.getType jv = some v → FieldsOf j rest fields →
      FieldsOf j ((attr, q) :: rest) ((attr, v) :: fields)
  | absent {attr : Attr} {q : QualifiedType} {rest : List (Attr × QualifiedType)} {fields : List (Attr × Value)} :
      (j.get? attr = some .null ∨ j.get? attr = none) → q.isRequired = false →
      FieldsOf j rest fields → FieldsOf j ((attr, q) :: rest) fields

/-- The actual `decodeFields` succeeds with `fields` exactly when `FieldsOf` relates the object, the declared attributes
    and `fields`. -/
theorem decodeFields_eq_some (j : Json) :
    ∀ (rty : List (Attr × QualifiedType)) (fields : List (Attr × Value)),
      decodeFields j rty = some fields ↔ FieldsOf j rty fields
  | [], fields => by
    unfold decodeFields
    constructor
    · intro h; cases h; exact .nil
    · intro h; cases h; rfl
  | (attr, q) :: rest, fields => by
    have ih := decodeFields_eq_some j rest
    unfold decodeFields
    constructor
    · intro h
      split at h
      case h_1 hj =>
        split at h
        · cases h
        case isFalse hq => exact .absent (.inl hj) (by simpa using hq) ((ih fields).mp h)
      case h_2 jv hnull hj =>
        rcases hd : decode q.getType jv with _ | v
        · rw [hd] at h; cases h
        rcases hr : decodeFields j rest with _ | fs
        · rw [hd, hr] at h; cases h
        rw [hd, hr] at h
        cases h
        exact .kept hj hnull hd ((ih fs).mp hr)
      case h_3 hj =>
        split at h
        · cases h
        case isFalse hq => exact .absent (.inr hj) (by simpa using hq) ((ih fields).mp h)
    · intro h
      cases h with
      | kept hj hnull hd hrest =>
        rename_i jv v fs
        rw [hj]
        have : decodeFields j rest = some fs := (ih fs).mpr hrest
        cases jv <;> first | exact (hnull rfl).elim | simp [hd, this]
      | absent hj hq hrest =>
        have : decodeFields j rest = some fields := (ih fields).mpr hrest
        rcases hj with hj | hj <;> rw [hj] <;> simp [hq, this]

/-- Every field `decodeFields` returns is the decoding, at a declared attribute's type, of the non-`null` value the
    object has under that declared key. -/
theorem decodeFields_mem (j : Json) (rty : List (Attr × QualifiedType))
    (fields : List (Attr × Value))
    (h : decodeFields j rty = some fields) (k : Attr) (v : Value) (hk : (k, v) ∈ fields) :
    ∃ q jv, (k, q) ∈ rty ∧ j.get? k = some jv ∧ jv ≠ .null ∧ decode q.getType jv = some v := by
  have hf := (decodeFields_eq_some j rty fields).mp h
  clear h
  induction hf with
  | nil => cases hk
  | @kept attr q rest jv v' fs hj hnull hd _ ih =>
    rcases List.mem_cons.mp hk with he | hk
    · cases he
      exact ⟨q, jv, List.mem_cons_self, hj, hnull, hd⟩
    · rcases ih hk with ⟨q', jv', hm, r⟩
      exact ⟨q', jv', List.mem_cons_of_mem _ hm, r⟩
  | absent _ _ _ ih =>
    rcases ih hk with ⟨q', jv', hm, r⟩
    exact ⟨q', jv', List.mem_cons_of_mem _ hm, r⟩

/-- When `decodeFields` succeeds, every required declared attribute has a field. -/
theorem decodeFields_required (j : Json) (rty : List (Attr × QualifiedType))
    (fields : List (Attr × Value))
    (h : decodeFields j rty = some fields) (k : Attr) (q : QualifiedType) (hk : (k, q) ∈ rty)
    (hq : q.isRequired = true) : ∃ v, (k, v) ∈ fields := by
  have hf := (decodeFields_eq_some j rty fields).mp h
  clear h
  induction hf with
  | nil => cases hk
  | @kept attr q' rest jv v' fs _ _ _ _ ih =>
    rcases List.mem_cons.mp hk with he | hk
    · cases he
      exact ⟨v', List.mem_cons_self⟩
    · rcases ih hk with ⟨v, hv⟩
      exact ⟨v, List.mem_cons_of_mem _ hv⟩
  | absent _ hq' _ ih =>
    rcases List.mem_cons.mp hk with he | hk
    · cases he
      rw [hq] at hq'; cases hq'
    · exact ih hk

private theorem make_has_key (fields : List (Attr × Value)) (k : Attr) (v : Value) (h : (k, v) ∈ fields) :
    ∃ v', (k, v') ∈ (Cedar.Data.Map.make fields).toList := by
  rcases hf : fields.find? (fun x => x.fst == k) with _ | ⟨k', v'⟩
  · have := List.find?_eq_none.mp hf (k, v) h
    simp at this
  · have hk' : k' = k := by simpa using List.find?_some hf
    subst hk'
    have : (Cedar.Data.Map.make fields).find? k' = some v' := by
      rw [Cedar.Data.Map.make_find?_eq_list_find?, hf]; rfl
    exact ⟨v', Cedar.Data.Map.find?_mem_toList this⟩

/-- If the actual `decode` succeeds at a set type, the JSON is an array, every element decoded at the element type (in
    order), and the value is `Set.make` of those values. -/
theorem decode_set (elem : CedarType) (j : Json) (v : Value) (h : decode (.set elem) j = some v) :
    ∃ xs vs, j = .arr xs ∧ List.Forall₂ (fun x v => decode elem x = some v) xs.toList vs ∧
      v = .set (Cedar.Data.Set.make vs) := by
  cases j <;> simp only [decode] at h <;> try cases h
  rename_i xs
  rcases hm : xs.toList.mapM (decode elem) with _ | vs
  · rw [hm] at h; cases h
  rw [hm] at h
  cases h
  exact ⟨xs, vs, rfl, mapM_some _ _ _ hm, rfl⟩

/-- If the actual `decode` succeeds at a record type, the JSON is an object and the value is `Map.make` of the fields
    `FieldsOf` describes: one per declared attribute whose key has a non-`null` value. No other key of the object
    contributes. -/
theorem decode_record (rty : Cedar.Data.Map Attr QualifiedType) (j : Json) (v : Value)
    (h : decode (.record rty) j = some v) :
    ∃ kvs fields, j = .obj kvs ∧ FieldsOf j rty.toList fields ∧ v = .record (Cedar.Data.Map.make fields) := by
  cases j <;> simp only [decode] at h <;> try cases h
  rename_i kvs
  rcases hm : decodeFields (.obj kvs) rty.toList with _ | fields
  · rw [hm] at h; cases h
  rw [hm] at h
  cases h
  exact ⟨kvs, fields, rfl, (decodeFields_eq_some _ _ _).mp hm, rfl⟩

/-- If the actual `decode` succeeds at `int`, the JSON is a number and the value is the Int64 whose value is the
    integer that number denotes (`intOf_spec`). -/
theorem decode_int (j : Json) (v : Value) (h : decode .int j = some v) :
    ∃ n i, j = .num n ∧ v = .prim (.int i) ∧ intOf n = some i.toInt := by
  cases j <;> simp only [decode] at h <;> try cases h
  rename_i n
  rcases hi : intOf n with _ | i
  · simp [hi] at h
  rcases h64 : int64? i with _ | i64
  · simp [hi, h64] at h
  simp [hi, h64] at h
  subst h
  exact ⟨n, i64, rfl, rfl, by rw [int64?_toInt i i64 h64]; exact hi⟩

/-- `null` decodes at no type. -/
theorem decode_null (ty : CedarType) : decode ty .null = none := by
  cases ty <;> simp [decode]

private theorem decode_shaped_aux : ∀ (n : Nat) (ty : CedarType), sizeOf ty < n → ∀ (j : Json) (v : Value),
    decode ty j = some v → Shaped ty v
  | 0, _, hn, _, _, _ => by omega
  | n + 1, ty, hn, j, v, h => by
    cases ty with
    | bool bty => cases j <;> simp only [decode] at h <;> cases h; exact .bool _ _
    | int =>
      rcases decode_int j v h with ⟨_, i, _, rfl, _⟩
      exact .int i
    | string => cases j <;> simp only [decode] at h <;> cases h; exact .string _
    | entity ety => cases j <;> simp only [decode] at h <;> cases h; exact .entity _ _
    | set elem =>
      rcases decode_set elem j v h with ⟨xs, vs, _, hf, rfl⟩
      refine .set fun x hx => ?_
      rcases forall₂_mem_right' hf x ((Cedar.Data.Set.mem_make x vs).mp hx) with ⟨jx, _, hd⟩
      have : sizeOf elem < n := by simp only [CedarType.set.sizeOf_spec] at hn; omega
      exact decode_shaped_aux n elem this jx x hd
    | record rty =>
      rcases decode_record rty j v h with ⟨kvs, fields, rfl, hf, rfl⟩
      have hfields := (decodeFields_eq_some _ _ _).mpr hf
      refine .record (fun k x hx => ?_) (fun k q hk hq => ?_)
      · rcases decodeFields_mem _ _ _ hfields k x (Cedar.Data.Map.mem_make_mem_list hx) with ⟨q, jv, hm, _, _, hd⟩
        have : sizeOf q.getType < n := by
          have h1 := List.sizeOf_lt_of_mem hm
          have h2 := Cedar.Data.Map.sizeOf_lt_of_toList rty
          simp only [CedarType.record.sizeOf_spec] at hn
          cases q <;> simp only [Qualified.getType, Qualified.optional.sizeOf_spec, Qualified.required.sizeOf_spec,
            Prod.mk.sizeOf_spec] at h1 ⊢ <;> omega
        exact .intro hm (decode_shaped_aux n q.getType this jv x hd)
      · rcases decodeFields_required _ _ _ hfields k q hk hq with ⟨x, hx⟩
        exact make_has_key fields k x hx
    | ext xty =>
      cases xty <;> cases j <;> simp only [decode] at h <;> try cases h
      case decimal.str s =>
        rcases hp : Ext.Decimal.parse s with _ | d
        · simp [hp] at h
        · simp [hp] at h; subst h; exact .decimal d
      case datetime.num n =>
        rcases hi : intOf n with _ | i
        · simp [hi] at h
        rcases hd : Ext.Datetime.datetime? i with _ | d
        · simp [hi, hd] at h
        simp [hi, hd] at h; subst h; exact .datetime d
      case duration.num n =>
        rcases hi : intOf n with _ | i
        · simp [hi] at h
        rcases hd : Ext.Datetime.duration? i with _ | d
        · simp [hi, hd] at h
        simp [hi, hd] at h; subst h; exact .duration d

/-- Whatever the actual `decode` returns at a declared type has that type's form (`Shaped`): in particular, at a
    record type, the record's attributes are all declared ones (undeclared keys of the response are dropped) and all
    required ones are present, at every depth. -/
theorem decode_shaped (ty : CedarType) (j : Json) (v : Value) (h : decode ty j = some v) : Shaped ty v :=
  decode_shaped_aux (sizeOf ty + 1) ty (Nat.lt_succ_self _) j v h

end Decoding

/-! ## Core configuration and sending -/

/-- Core configuration for external API calls: the authentication header line for each destination (`none` for a
    destination with `auth: none`), the connection and total-transfer limits (seconds), and the response-body limit
    (bytes). -/
structure Config where
  auth : List (String × Option String)
  connectTimeout : Nat := 3
  maxTime : Nat := 10
  maxResponseBytes : Nat := 65536
  /-- The sources' destination declarations (the body format and the idempotency header of each destination). -/
  destinations : List (String × Destination) := []
  /-- The counter whose value is the suffix of an idempotency key: `call` reads and advances it once for a
      destination that declares an idempotency header, after the authentication entry, the URL and the body
      passed and before the key is checked (by the definition of `call`; what the reference holds is not stated). -/
  sequence : IO.Ref Nat

/-- The body format declared for a destination (`json` if the destination is unknown). -/
def Config.bodyOf (config : Config) (destination : String) : CallBody :=
  ((config.destinations.lookup destination).map (·.body)).getD .json

/-- The idempotency header name declared for a destination, if any. -/
def Config.idempotencyOf (config : Config) (destination : String) : Option String :=
  (config.destinations.lookup destination).bind (·.idempotency)

/-- Whether a string can be used as an idempotency key: non-empty, at most 255 characters, ASCII letters, digits and
    `-` only (nyxis checks each key it builds with it before use, and a key that does not pass stops the call;
    that the keys it builds always pass is not stated). -/
def validKey (key : String) : Bool :=
  !key.isEmpty && key.length ≤ 255 && key.toList.all fun c => c.toNat < 128 && (c.isAlphanum || c == '-')

/-- The idempotency header line `<name>: <key>`. -/
def idempotencyLine (name key : String) : String := s!"{name}: {key}"

/-- Whether a value can be used as a secret: non-empty, at most 4096 characters, printable ASCII without spaces. With
    `spaces`, interior spaces (SP) alone are also allowed (the value of a `header`, e.g. `Authorization: Basic …`). A
    `bearer` token contains no spaces. -/
def validSecret (spaces : Bool) (v : String) : Bool :=
  !v.isEmpty && v.length ≤ 4096 && v.front != ' ' && v.back != ' ' &&
    v.toList.all fun c => (33 ≤ c.toNat && c.toNat ≤ 126) || (spaces && c == ' ')

/-- A secret from an environment variable (`validSecret` after trimming the surrounding whitespace). Throws if absent
    (startup is refused). The value is only returned, never displayed. -/
def secret (env : String) (spaces : Bool := false) : IO String := do
  let some raw ← IO.getEnv env | Log.refuse (.required env)
  let v := raw.trimAscii.toString
  unless validSecret spaces v do
    Log.refuse (.invalid env)
  pure v

/-- A positive-integer environment variable (default if absent). -/
def natEnv (env : String) (default : Nat) : IO Nat := do
  match ← IO.getEnv env with
  | none => pure default
  | some s =>
    match s.trimAscii.toString.toNat? with
    | some n => if n > 0 then pure n else Log.refuse (.invalid env)
    | none => Log.refuse (.invalid env)

/-- Assemble the authentication header and limits for each destination from the sources' destination declarations
    (`Authz.Schema.destinations`) and the core configuration. Throws if a declared environment variable is absent
    (startup is refused). -/
def Config.load (destinations : List (String × Destination)) : IO Config := do
  let mut auth : List (String × Option String) := []
  for (name, decl) in destinations do
    let header ← match decl.auth with
      | .none => pure none
      | .bearer env => do
        let v ← secret env
        pure (some s!"Authorization: Bearer {v}")
      | .header h env => do
        let v ← secret env (spaces := true)
        pure (some s!"{h}: {v}")
    auth := auth ++ [(name, header)]
  let connectTimeout ← natEnv "NYXIS_CALL_CONNECT_TIMEOUT" 3
  let maxTime ← natEnv "NYXIS_CALL_MAX_TIME" 10
  let maxResponseBytes ← natEnv "NYXIS_CALL_MAX_RESPONSE_BYTES" 65536
  let sequence ← IO.mkRef 0
  return { auth, connectTimeout, maxTime, maxResponseBytes, destinations, sequence }

/-! ### What a successful `Config.load` read -/

/-- A value that passed `validSecret` is non-empty, has at most 4096 characters, and every character is printable
    ASCII other than the space (code 33 to 126) or, only with `spaces`, the space. In particular it contains no line
    feed, carriage return or other control character. -/
theorem validSecret_chars (spaces : Bool) (v : String) (h : validSecret spaces v = true) :
    v.isEmpty = false ∧ v.length ≤ 4096 ∧
      ∀ c ∈ v.toList, (33 ≤ c.toNat ∧ c.toNat ≤ 126) ∨ (spaces = true ∧ c = ' ') := by
  simp only [validSecret, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨he, hl⟩, _⟩, _⟩, hc⟩ := h
  exact ⟨he, hl, hc⟩

/-- If the actual `secret` terminates normally, the environment variable was read once and was present, the returned
    value is its text with the surrounding ASCII whitespace trimmed, and that value passed `validSecret`. Normal
    termination is the only premise; what the operating system returns for the variable is not stated. -/
theorem secret_success (env : String) (spaces : Bool) (w w' : Void IO.RealWorld) (v : String)
    (h : secret env spaces w = .ok v w') :
    ∃ raw, (IO.getEnv env : IO (Option String)) w = .ok (some raw) w' ∧ v = raw.trimAscii.toString ∧
      validSecret spaces v = true := by
  unfold secret at h
  obtain ⟨o, wm, hg, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  cases o with
  | none =>
    obtain ⟨we, he⟩ := Log.refuse_result (α := String) (.required env) wm
    simp only [he] at h
    cases h
  | some raw =>
    dsimp only at h
    split at h
    · rename_i hv
      cases h
      exact ⟨raw, hg, rfl, hv⟩
    · obtain ⟨we, he⟩ := Log.refuse_result (α := PUnit) (.invalid env) wm
      obtain ⟨a, wn, h1, _⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
      rw [he] at h1; cases h1

/-- If the actual `natEnv` terminates normally, the environment variable was read once, and the result is the default
    when the variable is absent and otherwise the positive number its trimmed text reads as (`String.toNat?`). -/
theorem natEnv_success (env : String) (default : Nat) (w w' : Void IO.RealWorld) (n : Nat)
    (h : natEnv env default w = .ok n w') :
    ((IO.getEnv env : IO (Option String)) w = .ok none w' ∧ n = default) ∨
      ∃ s, (IO.getEnv env : IO (Option String)) w = .ok (some s) w' ∧
        s.trimAscii.toString.toNat? = some n ∧ 0 < n := by
  unfold natEnv at h
  obtain ⟨o, wm, hg, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  cases o with
  | none => cases h; exact .inl ⟨hg, rfl⟩
  | some s =>
    dsimp only at h
    cases hm : s.trimAscii.toString.toNat? with
    | none =>
      simp only [hm] at h
      obtain ⟨we, he⟩ := Log.refuse_result (α := Nat) (.invalid env) wm
      rw [he] at h; cases h
    | some m =>
      simp only [hm] at h
      split at h
      · rename_i hp
        cases h
        exact .inr ⟨s, hg, hm, hp⟩
      · obtain ⟨we, he⟩ := Log.refuse_result (α := Nat) (.invalid env) wm
        rw [he] at h; cases h

/-- The authentication header line `Config.load` assembles for one declared destination: none for `auth: none`,
    `Authorization: Bearer <v>` for `bearer`, and `<declared header>: <v>` for `header`, where `v` is the value a
    successful run of the actual `secret` returned for the declared environment variable (so `secret_success` and
    `validSecret_chars` apply to it). -/
def AuthLine (auth : DestinationAuth) (header : Option String) : Prop :=
  match auth with
  | .none => header = none
  | .bearer env => ∃ v w1 w2, secret env false w1 = .ok v w2 ∧ header = some ("Authorization: Bearer " ++ v)
  | .header name env => ∃ v w1 w2, secret env true w1 = .ok v w2 ∧ header = some (name ++ ": " ++ v)

/-- A loop over the declared destinations whose every successful step appends one pair of the destination's name and
    its `AuthLine` appends, in order, exactly one such pair per destination. -/
theorem authFold_success
    (f : String × Destination → List (String × Option String) → IO (ForInStep (List (String × Option String))))
    (hf : ∀ x s w out w', f x s w = .ok out w' →
      ∃ header, out = .yield (s ++ [(x.1, header)]) ∧ AuthLine x.2.auth header) :
    ∀ (l : List (String × Destination)) (s : List (String × Option String)) (w w' : Void IO.RealWorld)
      (out : List (String × Option String)), forIn l s f w = .ok out w' →
      ∃ added, out = s ++ added ∧ List.Forall₂ (fun d a => a.1 = d.1 ∧ AuthLine d.2.auth a.2) l added := by
  intro l
  induction l with
  | nil =>
    intro s w w' out h
    simp only [List.forIn_nil] at h
    cases h
    exact ⟨[], by simp, .nil⟩
  | cons x rest ih =>
    intro s w w' out h
    simp only [List.forIn_cons] at h
    obtain ⟨step, wm, hx, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
    obtain ⟨header, hs, ha⟩ := hf x s w step wm hx
    subst hs
    obtain ⟨added, ho, hr⟩ := ih _ wm w' out h
    exact ⟨(x.1, header) :: added, by simp [ho], .cons ⟨rfl, ha⟩ hr⟩

/-- If the actual `Config.load` terminates normally, the configuration holds the declared destinations unchanged, its
    authentication lines are, in the order of the declarations, one pair per destination of that destination's name
    and its `AuthLine`, and the three limits are the results of successful runs of the actual `natEnv` on the three
    fixed variable names with the defaults 3, 10 and 65536, in consecutive IO states (so `natEnv_success` applies to
    each). Normal termination is the only premise. Not stated: what the environment holds, and that a refused startup
    writes the refusal's line. -/
theorem Config.load_success (destinations : List (String × Destination)) (w w' : Void IO.RealWorld) (config : Config)
    (h : Config.load destinations w = .ok config w') :
    config.destinations = destinations ∧
    List.Forall₂ (fun d a => a.1 = d.1 ∧ AuthLine d.2.auth a.2) destinations config.auth ∧
    ∃ w1 w2 w3 w4,
      natEnv "NYXIS_CALL_CONNECT_TIMEOUT" 3 w1 = .ok config.connectTimeout w2 ∧
      natEnv "NYXIS_CALL_MAX_TIME" 10 w2 = .ok config.maxTime w3 ∧
      natEnv "NYXIS_CALL_MAX_RESPONSE_BYTES" 65536 w3 = .ok config.maxResponseBytes w4 := by
  unfold Config.load at h
  obtain ⟨auth, w1, hl, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  obtain ⟨c, w2, hc, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  obtain ⟨m, w3, hm, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  obtain ⟨r, w4, hr, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  obtain ⟨q, w5, hq, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  cases h
  obtain ⟨added, ho, hall⟩ := authFold_success _ (by
    intro x s w out w' hx
    obtain ⟨name, decl⟩ := x
    dsimp only at hx
    cases ha : decl.auth with
    | none =>
      simp only [ha] at hx
      cases hx
      exact ⟨none, rfl, by simp [AuthLine]⟩
    | bearer env =>
      simp only [ha] at hx
      obtain ⟨v, wm, hv, hx⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hx
      cases hx
      exact ⟨_, rfl, by simp only [AuthLine]; exact ⟨v, _, _, hv, rfl⟩⟩
    | header hn env =>
      simp only [ha] at hx
      obtain ⟨v, wm, hv, hx⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hx
      cases hx
      exact ⟨_, rfl, by simp only [AuthLine]; exact ⟨v, _, _, hv, rfl⟩⟩) destinations [] w w1 auth hl
  simp only [List.nil_append] at ho
  subst ho
  exact ⟨rfl, hall, w1, w2, w3, w4, hc, hm, hr⟩

/-! ### What a refused `Config.load` did

`secret` and `natEnv` read their environment variable once and have no other way to fail than the ones listed. The read
and the creation of the counter are actions of `BaseIO`, so they do not end with an error
(`IOTrace.baseIO_ne_error`), and the only failures are the fixed refusals. -/

/-- If the actual `secret` ends with an error, one of these two happened. The environment variable was read once and
    was absent, and the error is the fixed refusal `required` naming the variable. Or it was read once and was present
    with a text whose trimmed form does not pass `validSecret`, and the error is the fixed refusal `invalid` naming
    the variable. In both the only IO after the read is the one write of the refusal's line (`Log.emit`), which names
    the variable and never its value. The read itself does not end with an error (`IOTrace.baseIO_ne_error`). -/
theorem secret_error (env : String) (spaces : Bool) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : secret env spaces w = .error e w') :
    (∃ wm, (IO.getEnv env : IO (Option String)) w = .ok none wm ∧
      e = IO.userError (Log.Event.refused (.required env)).line ∧
      Log.emit (.refused (.required env)) wm = .ok () w') ∨
    ∃ raw wm, (IO.getEnv env : IO (Option String)) w = .ok (some raw) wm ∧
      validSecret spaces raw.trimAscii.toString = false ∧
      e = IO.userError (Log.Event.refused (.invalid env)).line ∧
      Log.emit (.refused (.invalid env)) wm = .ok () w' := by
  unfold secret at h
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with hg | ⟨o, wm, hg, h⟩
  · exact absurd hg (IOTrace.baseIO_ne_error _ w w' e)
  · cases o with
    | none =>
      dsimp only at h
      obtain ⟨rfl, hemit⟩ := Log.refuse_error h
      exact .inl ⟨wm, hg, rfl, hemit⟩
    | some raw =>
      dsimp only at h
      split at h
      · cases h
      · rename_i hv
        rcases (IOTrace.bind_error _ _ _ _ _).mp h with h1 | ⟨a, wn, h1, _⟩
        · obtain ⟨rfl, hemit⟩ := Log.refuse_error h1
          exact .inr ⟨raw, wm, hg, by simpa using hv, rfl, hemit⟩
        · obtain ⟨we, he⟩ := Log.refuse_result (α := PUnit) (.invalid env) wm
          rw [he] at h1
          cases h1

/-- If the actual `natEnv` ends with an error, the environment variable was read once and was present with a text that
    does not read as a positive number (`String.toNat?` after trimming), the error is the fixed refusal `invalid`
    naming the variable, and the only IO after the read is the one write of that line (`Log.emit`). An absent variable
    never fails, and the read itself does not end with an error (`IOTrace.baseIO_ne_error`). -/
theorem natEnv_error (env : String) (default : Nat) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : natEnv env default w = .error e w') :
    ∃ s wm, (IO.getEnv env : IO (Option String)) w = .ok (some s) wm ∧
      (∀ n, s.trimAscii.toString.toNat? = some n → n = 0) ∧
      e = IO.userError (Log.Event.refused (.invalid env)).line ∧
      Log.emit (.refused (.invalid env)) wm = .ok () w' := by
  unfold natEnv at h
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with hg | ⟨o, wm, hg, h⟩
  · exact absurd hg (IOTrace.baseIO_ne_error _ w w' e)
  · cases o with
    | none => cases h
    | some s =>
      dsimp only at h
      cases hm : s.trimAscii.toString.toNat? with
      | none =>
        simp only [hm] at h
        obtain ⟨rfl, hemit⟩ := Log.refuse_error h
        exact ⟨s, wm, hg, fun n hn => by first | cases hn | (rw [hm] at hn; cases hn), rfl, hemit⟩
      | some m =>
        simp only [hm] at h
        split at h
        · cases h
        · rename_i hp
          obtain ⟨rfl, hemit⟩ := Log.refuse_error h
          refine ⟨s, wm, hg, fun n hn => ?_, rfl, hemit⟩
          have hmn : m = n := by
            first | exact Option.some.inj hn | (rw [hm] at hn; exact Option.some.inj hn)
          subst hmn
          omega

/-- Why the step of `Config.load` for a destination with the declared authentication `auth` ended with the error `e`
    at the IO state `w'`: a run of the actual `secret` on the declared environment variable ended with that error
    there (so `secret_error` applies to it). A destination with `auth: none` never fails. -/
def AuthFailed (auth : DestinationAuth) (e : IO.Error) (w' : Void IO.RealWorld) : Prop :=
  match auth with
  | .none => False
  | .bearer env => ∃ w1, secret env false w1 = .error e w'
  | .header _ env => ∃ w1, secret env true w1 = .error e w'

/-- A loop over the declared destinations that ends with an error stopped at one destination (for the actual loop, that
    it is one only is `AuthTrace.stop_unique`): the steps before it completed and appended one `AuthLine` pair each, in order, and the step for that destination failed
    (`AuthFailed`). -/
theorem authFold_error
    (f : String × Destination → List (String × Option String) → IO (ForInStep (List (String × Option String))))
    (hok : ∀ x s w out w', f x s w = .ok out w' →
      ∃ header, out = .yield (s ++ [(x.1, header)]) ∧ AuthLine x.2.auth header)
    (herr : ∀ x s w e w', f x s w = .error e w' → AuthFailed x.2.auth e w') :
    ∀ (l : List (String × Destination)) (s : List (String × Option String)) (w w' : Void IO.RealWorld)
      (e : IO.Error), forIn l s f w = .error e w' →
      ∃ before x after, ∃ added : List (String × Option String), l = before ++ x :: after ∧
        List.Forall₂ (fun d a => a.1 = d.1 ∧ AuthLine d.2.auth a.2) before added ∧ AuthFailed x.2.auth e w' := by
  intro l
  induction l with
  | nil =>
    intro s w w' e h
    simp only [List.forIn_nil] at h
    cases h
  | cons x rest ih =>
    intro s w w' e h
    simp only [List.forIn_cons] at h
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with hx | ⟨step, wm, hx, h⟩
    · exact ⟨[], x, rest, [], rfl, .nil, herr x s w e w' hx⟩
    · obtain ⟨header, hs, ha⟩ := hok x s w step wm hx
      subst hs
      obtain ⟨before, y, after, added, hl, hall, hf⟩ := ih _ wm w' e h
      exact ⟨x :: before, y, after, (x.1, header) :: added, by rw [hl]; rfl, .cons ⟨rfl, ha⟩ hall, hf⟩

/-- If the actual `Config.load` ends with an error, it stopped at one of these places (that it is exactly one is
    `Config.loadFailedAt_unique`, over the cases of `Config.load_error_iff`). (1) The loop stopped at
    one declared destination: the destinations before it each got their `AuthLine`, and the actual `secret` failed on
    that destination's declared variable (`AuthFailed`; that this failing `secret` started at the state the earlier
    destinations left is `Config.load_error_iff`). (2)–(4) The
    actual `natEnv` failed on `NYXIS_CALL_CONNECT_TIMEOUT`, on `NYXIS_CALL_MAX_TIME` after the
    first succeeded, or on `NYXIS_CALL_MAX_RESPONSE_BYTES` after the first two succeeded, in consecutive IO states
    (so `natEnv_error` applies; that the loop over all destinations completed before it, from the call's starting
    state, is `Config.load_error_iff`). The error and the final state are those of that one failure.
    Creating the counter
    of `sync` calls (`IO.mkRef 0`) does not end with an error (`IOTrace.baseIO_ne_error`), so there is no fifth
    place. Not stated: what the environment holds, and that a refusal's line was delivered. -/
theorem Config.load_error (destinations : List (String × Destination)) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : Config.load destinations w = .error e w') :
    (∃ before x after, ∃ added : List (String × Option String), destinations = before ++ x :: after ∧
      List.Forall₂ (fun d a => a.1 = d.1 ∧ AuthLine d.2.auth a.2) before added ∧ AuthFailed x.2.auth e w') ∨
    (∃ w1, natEnv "NYXIS_CALL_CONNECT_TIMEOUT" 3 w1 = .error e w') ∨
    (∃ c w1 w2, natEnv "NYXIS_CALL_CONNECT_TIMEOUT" 3 w1 = .ok c w2 ∧
      natEnv "NYXIS_CALL_MAX_TIME" 10 w2 = .error e w') ∨
    ∃ c m w1 w2 w3, natEnv "NYXIS_CALL_CONNECT_TIMEOUT" 3 w1 = .ok c w2 ∧
      natEnv "NYXIS_CALL_MAX_TIME" 10 w2 = .ok m w3 ∧
      natEnv "NYXIS_CALL_MAX_RESPONSE_BYTES" 65536 w3 = .error e w' := by
  unfold Config.load at h
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with hl | ⟨auth, w1, hl, h⟩
  · refine .inl (authFold_error _ ?_ ?_ destinations [] w w' e hl)
    · intro x s w out w' hx
      obtain ⟨name, decl⟩ := x
      dsimp only at hx
      cases ha : decl.auth with
      | none =>
        simp only [ha] at hx
        cases hx
        exact ⟨none, rfl, by simp [AuthLine]⟩
      | bearer env =>
        simp only [ha] at hx
        obtain ⟨v, wm, hv, hx⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hx
        cases hx
        exact ⟨_, rfl, by simp only [AuthLine]; exact ⟨v, _, _, hv, rfl⟩⟩
      | header hn env =>
        simp only [ha] at hx
        obtain ⟨v, wm, hv, hx⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hx
        cases hx
        exact ⟨_, rfl, by simp only [AuthLine]; exact ⟨v, _, _, hv, rfl⟩⟩
    · intro x s w e w' hx
      obtain ⟨name, decl⟩ := x
      dsimp only at hx
      cases ha : decl.auth with
      | none =>
        simp only [ha] at hx
        cases hx
      | bearer env =>
        simp only [ha] at hx
        rcases (IOTrace.bind_error _ _ _ _ _).mp hx with hv | ⟨v, wm, hv, hx⟩
        · simp only [AuthFailed]
          exact ⟨_, hv⟩
        · cases hx
      | header hn env =>
        simp only [ha] at hx
        rcases (IOTrace.bind_error _ _ _ _ _).mp hx with hv | ⟨v, wm, hv, hx⟩
        · simp only [AuthFailed]
          exact ⟨_, hv⟩
        · cases hx
  · rcases (IOTrace.bind_error _ _ _ _ _).mp h with hc | ⟨c, w2, hc, h⟩
    · exact .inr (.inl ⟨w1, hc⟩)
    · rcases (IOTrace.bind_error _ _ _ _ _).mp h with hm | ⟨m, w3, hm, h⟩
      · exact .inr (.inr (.inl ⟨c, w1, w2, hc, hm⟩))
      · rcases (IOTrace.bind_error _ _ _ _ _).mp h with hr | ⟨r, w4, hr, h⟩
        · exact .inr (.inr (.inr ⟨c, m, w1, w2, w3, hc, hm, hr⟩))
        · rcases (IOTrace.bind_error _ _ _ _ _).mp h with hq | ⟨q, w5, hq, h⟩
          · exact absurd hq (IOTrace.baseIO_ne_error _ w4 w' e)
          · cases h

/-- The lines of the configuration passed to curl on standard input (`--config -`): the URL, the method, the body with
    its `Content-Type` (`content?`; absent for calls without a body) and the header lines (the authentication header,
    the idempotency header). All of these are placed only here (never in arguments: by the definition of `arguments`,
    literals and decimal numbers of the configuration or of a
    declared `sync` timeout (`limit`); not a theorem). -/
def configLines (url : String) (method : CallMethod) (content? : Option (String × String)) (headers : List String) :
    List String :=
  ["url = " ++ CurlStdin.quote url, "request = " ++ CurlStdin.quote method.name] ++
    (match content? with
      | some (contentType, text) =>
        ["header = " ++ CurlStdin.quote ("Content-Type: " ++ contentType), "data = " ++ CurlStdin.quote text]
      | none => []) ++
    headers.map fun line => "header = " ++ CurlStdin.quote line

/-- The configuration text: the lines of `configLines`, each ended by a line feed. -/
def configTextWith (url : String) (method : CallMethod) (content? : Option (String × String)) (headers : List String) :
    String :=
  String.intercalate "\n" (configLines url method content? headers) ++ "\n"

/-- The configuration for a JSON body (a JSON string) and an optional authentication header. -/
def configTextJson (url : String) (method : CallMethod) (json? : Option String) (auth : Option String) : String :=
  configTextWith url method (json?.map fun json => ("application/json", json)) auth.toList

/-- The same configuration, built from the record's body (column names and values). -/
def configText (url : String) (method : CallMethod) (body? : Option (List (Column × Cell))) (auth : Option String) :
    String :=
  configTextJson url method (body?.map body) auth

/-- The fixed transport policy (same shape as `StorageSign.arguments`). The status code is read at the end of the body.
    With `discardBody`, the body is discarded unread (`--output /dev/null`; no body limit applies) and the output is the
    status code alone. -/
def arguments (connectTimeout maxTime maxResponseBytes : Nat) (discardBody : Bool := false) : Array String :=
  #["--disable", "--silent", "--globoff", "--noproxy", "*",
    "--proto", "=https", "--proto-redir", "=https", "--max-redirs", "0",
    "--connect-timeout", toString connectTimeout, "--max-time", toString maxTime] ++
  (if discardBody then #["--output", "/dev/null"] else #["--max-filesize", toString maxResponseBytes]) ++
  #["--write-out", "\n%{http_code}", "--config", "-"]

/-- Split curl's output (body + newline + status code) into the body and the status code (`CurlStdin.splitStatus`). -/
def splitOutput (output : String) : Option (Nat × String) := CurlStdin.splitStatus output

/-- What the actual `splitOutput` returns: the status is `String.toNat?` of a string `code`, and the output is exactly
    the text, a line feed and `code` (or `code` alone with an empty text, when the output has no line feed). -/
theorem splitOutput_some (output : String) (status : Nat) (text : String)
    (h : splitOutput output = some (status, text)) :
    ∃ code, code.toNat? = some status ∧ ((output = code ∧ text = "") ∨ output = text ++ "\n" ++ code) :=
  CurlStdin.splitStatus_some output status text h

/-- `splitOutput_some` with the fact that the `code` holds no line feed (`CurlStdin.splitStatus_code`): the text is
    everything before the output's last line feed. -/
theorem splitOutput_code (output : String) (status : Nat) (text : String)
    (h : splitOutput output = some (status, text)) :
    ∃ code, code.toNat? = some status ∧ (∀ c ∈ code.toList, c ≠ '\n') ∧
      ((output = code ∧ text = "") ∨ output = text ++ "\n" ++ code) :=
  CurlStdin.splitStatus_code output status text h

/-- The fixed exception for when a 2xx response does not match the declared type (not JSON, a missing declared key, a
    type mismatch). It contains no diagnostics. The connection layer's entry point (`PostgresRun.handleStaged`) maps
    only this exception to a fixed 502; other exceptions stay 503. -/
def invalidResponseMessage : String := "external api response does not match the declared type"

def invalidResponse : IO.Error := IO.userError invalidResponseMessage

/-- Whether it is `invalidResponse` (determined only by the exception value). -/
def isInvalidResponse : IO.Error → Bool
  | .userError msg => msg == invalidResponseMessage
  | _ => false

/-- The total-transfer limit of a `sync` call: the configured limit, shortened by the call's own `<seconds>s` if that
    is shorter. -/
def limit (timeout : Option Nat) (maxTime : Nat) : Nat :=
  match timeout with
  | some t => min t maxTime
  | none => maxTime

/-- What `call` makes of curl's exit code and output: a transport failure is an exception, a decoding failure is
    `invalidResponse`; for 2xx, the value decoded into the declared type; otherwise the status code and body. -/
def finish (config : Config) (response : Cedar.Validation.CedarType) (code : UInt32) (output : String) :
    IO Authz.ExternalResult := do
  unless code == 0 do throw (IO.userError "call request failed")
  unless output.utf8ByteSize ≤ config.maxResponseBytes + 16 do throw (IO.userError "call response too large")
  let some (status, text) := splitOutput output | throw (IO.userError "call response unreadable")
  if 200 ≤ status && status < 300 then
    match Json.parse text with
    | .error _ => throw invalidResponse
    | .ok json =>
      match decode response json with
      | some value => pure (.called value)
      | none => throw invalidResponse
  else pure (.calledError status text)

/-- Send a `sync` call. A transport failure is an exception, a decoding failure is `invalidResponse`. For 2xx, the value
    decoded into the declared type; otherwise the status code and body. The body is sent in the destination's declared
    format, and a destination that declares an idempotency header receives it with the value `<requestId>-s<n>`
    (`requestId` is the request's unique ID; `n` is the value read from `config.sequence`, which `call` advances by
    one; what it holds is not stated). -/
def call (config : Config) (requestId : String) (destination : String) (method : CallMethod) (url : String)
    (body? : Option (List (Column × Cell))) (timeout : Option Nat) (response : Cedar.Validation.CedarType) :
    IO Authz.ExternalResult := do
  let some auth := config.auth.lookup destination | throw (IO.userError "external destination is not configured")
  unless isHttpsUrl url do throw (IO.userError "call url invalid")
  let maxTime := limit timeout config.maxTime
  let content? ← match body? with
    | none => pure none
    | some fields =>
      match encodeFields (config.bodyOf destination) fields with
      | some content => pure (some content)
      | none => throw (IO.userError "call body cannot be encoded")
  let idempotency ← match config.idempotencyOf destination with
    | none => pure []
    | some name => do
      let n ← config.sequence.modifyGet fun n => (n, n + 1)
      let key := s!"{requestId}-s{n}"
      unless validKey key do throw (IO.userError "call idempotency key invalid")
      pure [idempotencyLine name key]
  let (code, output) ← CurlStdin.run (arguments config.connectTimeout maxTime config.maxResponseBytes)
    (configTextWith url method content? (auth.toList ++ idempotency))
  finish config response code output

/-! ## What the builders write, and the steps of a successful call

Theorems about the actual `percentEncode`, `formOfJson`, `encodeBody`, `encodeFields`, `validKey`, `configLines`,
`limit` and `call`.
Nothing is assumed about curl or the destination. -/

private theorem hex_alphanum (n : Nat) : ("0123456789ABCDEF".toList.getD n '0').isAlphanum = true := by
  rw [List.getD_eq_getElem?_getD]
  cases hn : "0123456789ABCDEF".toList[n]? with
  | none => rfl
  | some c =>
    have all : ∀ c ∈ "0123456789ABCDEF".toList, c.isAlphanum = true := by decide
    exact all c (List.mem_of_getElem? hn)

/-- Every character `percentEncode` writes is an ASCII letter or digit, one of `-` `.` `_` `~`, or `%` — whatever the
    input is. So an encoded name or value contains no `&`, no `=`, no space and no line break. -/
theorem percentEncode_chars (s : String) (x : Char) (h : x ∈ (percentEncode s).toList) :
    x.isAlphanum = true ∨ x = '-' ∨ x = '.' ∨ x = '_' ∨ x = '~' ∨ x = '%' := by
  simp only [percentEncode, String.toList_join, List.flatMap_map, List.mem_flatMap] at h
  obtain ⟨b, _, h⟩ := h
  try dsimp only [Function.comp] at h
  split at h
  · rename_i hb
    simp only [Char.toString, String.toList_singleton, List.mem_cons, List.not_mem_nil, or_false] at h
    subst h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hb
    rcases hb.2 with (((hb | hb) | hb) | hb) | hb
    · exact .inl hb
    · exact .inr (.inl hb)
    · exact .inr (.inr (.inl hb))
    · exact .inr (.inr (.inr (.inl hb)))
    · exact .inr (.inr (.inr (.inr (.inl hb))))
  · simp only [String.toList_ofList, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h
    · exact .inr (.inr (.inr (.inr (.inr h))))
    · subst h; exact .inl (hex_alphanum _)
    · subst h; exact .inl (hex_alphanum _)

private theorem intercalate_chars (sep : String) (l : List String) (x : Char)
    (h : x ∈ (sep.intercalate l).toList) : x ∈ sep.toList ∨ ∃ t ∈ l, x ∈ t.toList := by
  induction l with
  | nil => simp at h
  | cons t ts ih =>
    cases ts with
    | nil =>
      rw [String.intercalate_singleton] at h
      exact .inr ⟨t, by simp, h⟩
    | cons u us =>
      rw [String.intercalate_cons_cons] at h
      simp only [String.toList_append, List.mem_append] at h
      rcases h with (h | h) | h
      · exact .inr ⟨t, by simp, h⟩
      · exact .inl h
      · rcases ih h with h | ⟨v, hv, h⟩
        · exact .inl h
        · exact .inr ⟨v, List.mem_cons_of_mem _ hv, h⟩

/-- Every character of a form-encoded body is one `percentEncode` writes, or one of the two separators `&` and `=`
    that `formOfJson` itself places between pairs and between a name and its value. So the separators in the text are
    exactly the ones nyxis wrote: no name or value of the body can add a pair or end one early. Which pairs the text
    holds: `formOfJson_obj` with the equations of `formPairs`. -/
theorem formOfJson_chars (j : Json) (text : String) (h : formOfJson j = some text) (x : Char)
    (hx : x ∈ text.toList) :
    x.isAlphanum = true ∨ x = '-' ∨ x = '.' ∨ x = '_' ∨ x = '~' ∨ x = '%' ∨ x = '&' ∨ x = '=' := by
  have widen : (x.isAlphanum = true ∨ x = '-' ∨ x = '.' ∨ x = '_' ∨ x = '~' ∨ x = '%') →
      (x.isAlphanum = true ∨ x = '-' ∨ x = '.' ∨ x = '_' ∨ x = '~' ∨ x = '%' ∨ x = '&' ∨ x = '=') := by
    rintro (h | h | h | h | h | h) <;> simp [h]
  cases j <;> simp only [formOfJson] at h <;> try cases h
  rcases intercalate_chars _ _ x hx with hs | ⟨t, ht, hs⟩
  · have : x = '&' := by simpa using hs
    simp [this]
  · simp only [List.mem_map] at ht
    obtain ⟨⟨k, v⟩, _, rfl⟩ := ht
    simp only [String.toList_append, List.mem_append] at hs
    rcases hs with (hs | hs) | hs
    · exact widen (percentEncode_chars _ _ hs)
    · have : x = '=' := by simpa using hs
      simp [this]
    · exact widen (percentEncode_chars _ _ hs)

/-! ### The JSON value of a column value, and the pairs of a JSON value

`jsonOf` and `formPairs` are recursions with a termination proof, so each has one equation per constructor. Together
the equations say which JSON value `jsonOf` builds of any value and which pairs `formPairs` makes of any JSON value;
nothing about them is left to the compiled code alone. What `Json.mkObj` holds under each name is stated for
any list of fields: the value of the last field with that name (`Json.mkObj_get`, `jsonOf_record_get`; for names that
are pairwise different, each field's own value: `Json.mkObj_field`, `jsonOf_record_field`). The text `Json.compress`
writes of a body is read back by `Json.parse` as the same value when the body is nested at most `Json.maxDepth` deep
(`body_parse`; `Json.parse_compress`), and `encodeBody` of that text is then `encodeFields` of the fields
(`encodeBody_body`). The outbox path does not read that text but the one PostgreSQL returns for it:
`encodeBody_form_of_parse`, with its premise about that text. -/

/-- A string is the JSON string. -/
theorem jsonOf_string (s : String) : jsonOf (.prim (.string s)) = .str s := by rw [jsonOf]

/-- A boolean is the JSON boolean. -/
theorem jsonOf_bool (b : Bool) : jsonOf (.prim (.bool b)) = .bool b := by rw [jsonOf]

/-- An integer is the JSON number of the same integer. -/
theorem jsonOf_int (i : Int64) : jsonOf (.prim (.int i)) = .num i.toInt := by rw [jsonOf]

/-- An entity reference is the JSON string of its ID (the entity type is not written). -/
theorem jsonOf_entity (uid : EntityUID) : jsonOf (.prim (.entityUID uid)) = .str uid.eid := by rw [jsonOf]

/-- A datetime is the JSON number of its epoch milliseconds. -/
theorem jsonOf_datetime (d : Ext.Datetime) : jsonOf (.ext (.datetime d)) = .num d.val.toInt := by rw [jsonOf]

/-- A duration is the JSON number of its milliseconds. -/
theorem jsonOf_duration (d : Ext.Datetime.Duration) : jsonOf (.ext (.duration d)) = .num d.val.toInt := by
  rw [jsonOf]

/-- A decimal is the JSON string of its decimal text. -/
theorem jsonOf_decimal (d : Ext.Decimal) : jsonOf (.ext (.decimal d)) = .str (toString d) := by rw [jsonOf]

/-- An IP address is JSON `null` (the type is not supported in bodies). -/
theorem jsonOf_ipaddr (a : Ext.IPAddr.IPNet) : jsonOf (.ext (.ipaddr a)) = .null := by rw [jsonOf]

/-- A set is the JSON array of its elements' JSON values, in the set's order. -/
theorem jsonOf_set (s : Cedar.Data.Set Value) : jsonOf (.set s) = .arr (s.toList.map jsonOf).toArray := by
  rw [jsonOf]
  congr 2
  rw [List.map_attach_eq_pmap, List.pmap_eq_map]

/-- A record is the JSON object `Json.mkObj` builds of its fields' names and JSON values, in the record's
    order. -/
theorem jsonOf_record (r : Cedar.Data.Map Attr Value) :
    jsonOf (.record r) = Json.mkObj (r.toList.map fun kv => (kv.1, jsonOf kv.2)) := by
  rw [jsonOf]
  congr 1
  exact List.attach_map_val (l := r.toList) (f := fun kv => (kv.1, jsonOf kv.2))

/-- The object of a record holds, under a name, the JSON value of the record's last field with that name, and nothing
    if the record has no such field. (That the names of a record in canonical form are pairwise different is not
    stated here; the statement does not need it.) -/
theorem jsonOf_record_get (r : Cedar.Data.Map Attr Value) (k : Attr) :
    (jsonOf (.record r)).get? k = (r.toList.reverse.find? fun kv => kv.1 == k).map fun kv => jsonOf kv.2 := by
  rw [jsonOf_record, Json.mkObj_get, ← List.map_reverse, List.find?_map]
  have hp : ((fun p : String × Json => p.1 == k) ∘ fun kv : Attr × Value => (kv.1, jsonOf kv.2)) =
      fun kv : Attr × Value => kv.1 == k := rfl
  rw [hp]
  cases List.find? (fun kv : Attr × Value => kv.1 == k) r.toList.reverse <;> rfl

/-- The object of a record holds, under each field's name, that field's JSON value — for a record whose field names
    are pairwise different. -/
theorem jsonOf_record_field (r : Cedar.Data.Map Attr Value) (k : Attr) (v : Value)
    (distinct : r.toList.Pairwise fun a b => a.1 ≠ b.1) (mem : (k, v) ∈ r.toList) :
    (jsonOf (.record r)).get? k = some (jsonOf v) := by
  rw [jsonOf_record]
  exact Json.mkObj_field _ k (jsonOf v) (List.pairwise_map.mpr distinct) (List.mem_map.mpr ⟨(k, v), mem, rfl⟩)

/-- `null` is one pair with an empty value. -/
theorem formPairs_null (name : String) : formPairs name .null = [(name, "")] := by rw [formPairs]

/-- A boolean is one pair with `true` or `false`. -/
theorem formPairs_bool (name : String) (b : Bool) : formPairs name (.bool b) = [(name, toString b)] := by
  rw [formPairs]

/-- A number is one pair with its decimal text. -/
theorem formPairs_num (name : String) (n : JsonNumber) : formPairs name (.num n) = [(name, toString n)] := by
  rw [formPairs]

/-- A string is one pair with the string itself. -/
theorem formPairs_str (name s : String) : formPairs name (.str s) = [(name, s)] := by rw [formPairs]

/-- An array is the pairs of its elements under `name[0]`, `name[1]`, …, in the array's order. -/
theorem formPairs_arr (name : String) (xs : Array Json) :
    formPairs name (.arr xs) =
      (xs.toList.zipIdx.map fun (x, i) => formPairs s!"{name}[{i}]" x).flatten := by
  rw [formPairs]
  congr 1
  conv => rhs; rw [← List.attach_map_subtype_val xs.toList, List.zipIdx_map, List.map_map]
  rfl

/-- An object is the pairs of its values under `name[key]`, in ascending order of the keys (`Json.fieldsOf` of the
    object's members: a key that occurs twice with its last value). -/
theorem formPairs_obj (name : String) (kvs : List (String × Json)) :
    formPairs name (.obj kvs) = ((Json.fieldsOf kvs).map fun (k, v) => formPairs s!"{name}[{k}]" v).flatten := by
  rw [formPairs]
  congr 1
  exact List.attach_map_val (l := Json.fieldsOf kvs) (f := fun kv => formPairs s!"{name}[{kv.1}]" kv.2)

/-- The form-encoded text of a JSON object: the pairs of each value under its key, in ascending order of the keys,
    each written `name=value` with both sides percent-encoded, joined by `&`. -/
theorem formOfJson_obj (kvs : List (String × Json)) :
    formOfJson (.obj kvs) =
      some ("&".intercalate ((((Json.fieldsOf kvs).map fun (k, v) => formPairs k v).flatten).map fun (k, v) =>
        percentEncode k ++ "=" ++ percentEncode v)) := rfl

private theorem formPairs_sortKeys_aux : ∀ (n : Nat) (j : Json), sizeOf j < n → ∀ name : String,
    formPairs name (Json.sortKeys j) = formPairs name j
  | 0, _, hn, _ => by omega
  | n + 1, j, hn, name => by
    cases j with
    | null => rw [Json.sortKeys]
    | bool b => rw [Json.sortKeys]
    | num x => rw [Json.sortKeys]
    | str x => rw [Json.sortKeys]
    | arr xs =>
      rw [Json.sortKeys_arr, formPairs_arr, formPairs_arr, List.zipIdx_map, List.map_map]
      congr 1
      apply List.map_congr_left
      rintro ⟨x, i⟩ hx
      have hmem : x ∈ xs.toList := (List.mem_zipIdx hx).2.2 ▸ List.getElem_mem _
      have := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp hmem)
      simp only [Json.arr.sizeOf_spec] at hn
      exact formPairs_sortKeys_aux n x (by omega) _
    | obj kvs =>
      rw [Json.sortKeys_obj, formPairs_obj, formPairs_obj, Json.fieldsOf_idem, Json.fieldsOf_map, List.map_map]
      congr 1
      apply List.map_congr_left
      rintro ⟨k, v⟩ hkv
      have := List.sizeOf_lt_of_mem (Json.fieldsOf_mem kvs _ hkv)
      simp only [Json.obj.sizeOf_spec] at hn
      simp only [Prod.mk.sizeOf_spec] at this
      exact formPairs_sortKeys_aux n v (by omega) _

/-- The pairs of a JSON value do not depend on the order of the members of its objects, at any depth: they are the
    pairs of the value with every object's members in ascending order of keys. -/
theorem formPairs_sortKeys (name : String) (j : Json) : formPairs name (Json.sortKeys j) = formPairs name j :=
  formPairs_sortKeys_aux (sizeOf j + 1) j (Nat.lt_succ_self _) name

/-- Neither does the form-encoded text. So two values that differ only in the order of their objects' members (the
    same `Json.sortKeys`) have the same form-encoded text. -/
theorem formOfJson_sortKeys (j : Json) : formOfJson (Json.sortKeys j) = formOfJson j := by
  cases j with
  | obj kvs =>
    rw [Json.sortKeys_obj, formOfJson_obj, formOfJson_obj, Json.fieldsOf_idem, Json.fieldsOf_map, List.map_map]
    congr 4
    apply List.map_congr_left
    rintro ⟨k, v⟩ _
    exact formPairs_sortKeys k v
  | arr xs => rw [Json.sortKeys_arr]; rfl
  | null => rw [Json.sortKeys]
  | bool b => rw [Json.sortKeys]
  | num x => rw [Json.sortKeys]
  | str x => rw [Json.sortKeys]

/-- What `encodeBody` returns: for a `json` destination the body JSON itself with `application/json`; for a `form`
    destination `formOfJson` of what `Json.parse` reads from the body JSON, with
    `application/x-www-form-urlencoded`. The content type is one of these two fixed strings. -/
theorem encodeBody_some (format : CallBody) (json contentType text : String)
    (h : encodeBody format json = some (contentType, text)) :
    (format = .json ∧ contentType = "application/json" ∧ text = json) ∨
    (format = .form ∧ contentType = "application/x-www-form-urlencoded" ∧
      ∃ parsed, Json.parse json = .ok parsed ∧ formOfJson parsed = some text) := by
  cases format with
  | json =>
    simp only [encodeBody, Option.some.injEq, Prod.mk.injEq] at h
    exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
  | form =>
    simp only [encodeBody] at h
    split at h
    · rename_i parsed hp
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨t, ht, hc, rfl⟩ := h
      exact .inr ⟨rfl, hc.symm, parsed, hp, ht⟩
    · cases h

/-- The entries of the body's JSON object, in the order `formOfJson` writes them: the members `Json.mkObj` builds of
    the fields (`Json.fieldsOf`). A definition used only to state the theorems below. -/
def bodyEntries (fields : List (Column × Cell)) : List (String × Json) :=
  Json.fieldsOf (fields.map fun kv => (kv.1, jsonOf kv.2))

/-- `bodyJson` is the JSON object whose members `bodyEntries` lists. -/
theorem bodyJson_obj (fields : List (Column × Cell)) : bodyJson fields = .obj (bodyEntries fields) := rfl

/-- The entries of the body's JSON object are in strictly ascending order of their names, so no name occurs twice
    (`Json.fieldsOf_sorted`). -/
theorem bodyEntries_sorted (fields : List (Column × Cell)) :
    (bodyEntries fields).Pairwise fun a b => compare a.1 b.1 = .lt :=
  Json.fieldsOf_sorted _

/-- Which entries the body's JSON object has: `(k, v)` is an entry exactly when the last field named `k` has the JSON
    value `v` (`jsonOf` of its cell). So every entry is a field's name with that field's value, a repeated name keeps
    its last value, and every field's name is an entry's. -/
theorem bodyEntries_mem (fields : List (Column × Cell)) (k : String) (v : Json) :
    (k, v) ∈ bodyEntries fields ↔
      ((fields.reverse.find? fun kv => kv.1 == k).map fun kv => jsonOf kv.2) = some v := by
  rw [bodyEntries, Json.mem_iff_find k v _ (Json.fieldsOf_nodup _), Json.fieldsOf_find, ← List.map_reverse,
    List.find?_map]
  have hp : ((fun p : String × Json => p.1 == k) ∘ fun kv : Column × Cell => (kv.1, jsonOf kv.2)) =
      fun kv : Column × Cell => kv.1 == k := rfl
  rw [hp]
  cases hf : List.find? (fun kv : Column × Cell => kv.1 == k) fields.reverse with
  | none => simp
  | some kv =>
    have hk : kv.1 = k := by simpa using List.find?_some hf
    simp [hk]

/-- `Json.parse` reads the text of a body back as the body's JSON value, when that value is nested at most
    `Json.maxDepth` deep and its objects hold no name twice (`Json.Valid`). The premise is the reader's nesting limit:
    a deeper body is written and not read back. -/
theorem body_parse (fields : List (Column × Cell)) (h : Json.Valid Json.maxDepth (bodyJson fields)) :
    Json.parse (body fields) = .ok (bodyJson fields) :=
  Json.parse_compress _ h

/-- For such a body, `encodeBody` on the text of `body` and `encodeFields` on the fields give the same content type
    and the same text, for both formats. -/
theorem encodeBody_body (format : CallBody) (fields : List (Column × Cell))
    (h : Json.Valid Json.maxDepth (bodyJson fields)) :
    encodeBody format (body fields) = encodeFields format fields := by
  cases format with
  | json => rfl
  | form => simp only [encodeBody, encodeFields, body_parse fields h]

/-- The outbox path for a `form` destination: `encodeBody` is applied to the text PostgreSQL returns for the stored
    body, which need not be the text of `body` (a `jsonb` column returns its own text, with the members of an object
    in its own order). Whenever `Json.parse` reads that text as a value that differs from the body's JSON value only
    in the order of its objects' members (the same `Json.sortKeys`), the form-encoded text is the one `encodeFields`
    makes of the fields. That PostgreSQL returns such a text is outside this theorem. -/
theorem encodeBody_form_of_parse (fields : List (Column × Cell)) (text : String) (j : Json)
    (parsed : Json.parse text = .ok j) (same : Json.sortKeys j = Json.sortKeys (bodyJson fields)) :
    encodeBody .form text = encodeFields .form fields := by
  simp only [encodeBody, encodeFields, parsed]
  rw [← formOfJson_sortKeys j, same, formOfJson_sortKeys]

/-- A `sync` call's body for a `json` destination: `application/json` with the text of `body`, the same as
    `encodeBody` makes of that text. -/
theorem encodeFields_json (fields : List (Column × Cell)) :
    encodeFields .json fields = some ("application/json", body fields) ∧
      encodeFields .json fields = encodeBody .json (body fields) := ⟨rfl, rfl⟩

/-- A `sync` call's body for a `form` destination, as a function of the record's fields with no text of `body` in
    between: `application/x-www-form-urlencoded` with the pairs `formPairs` makes of each entry of the body's JSON
    object (`bodyEntries`: the fields by ascending name, a repeated name with its last value), each written
    `name=value` with both sides percent-encoded, joined by `&`. Neither `Json.compress` nor `Json.parse`
    occurs. That `encodeBody .form` of the text of `body` is the same text is `encodeBody_body` (for a body nested at
    most `Json.maxDepth` deep); for the text the outbox path reads, `encodeBody_form_of_parse`. -/
theorem encodeFields_form (fields : List (Column × Cell)) :
    encodeFields .form fields = some ("application/x-www-form-urlencoded",
      "&".intercalate ((((bodyEntries fields).map fun (k, v) => formPairs k v).flatten).map fun (k, v) =>
        percentEncode k ++ "=" ++ percentEncode v)) := by
  rw [encodeFields, bodyJson_obj, formOfJson_obj, bodyEntries, Json.fieldsOf_idem]
  rfl

/-- `encodeFields` always returns a content: the case in which the actual `call` stops because the body cannot be
    encoded does not arise. -/
theorem encodeFields_ne_none (format : CallBody) (fields : List (Column × Cell)) :
    encodeFields format fields ≠ none := by
  cases format with
  | json => simp [encodeFields]
  | form => simp [encodeFields_form]

/-- A checked idempotency key consists of ASCII letters, digits and `-`. So it contains no line break, no `"` and no
    `\`. -/
theorem validKey_chars (key : String) (h : validKey key = true) (x : Char) (hx : x ∈ key.toList) :
    x.isAlphanum = true ∨ x = '-' := by
  simp only [validKey, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  exact (h.2 x hx).2

/-- Two lists that are each cut at an element the part after the cut does not hold are equal only when the parts
    before the cut are equal and the parts after it are equal. -/
private theorem cut_at_last {α : Type} (x : α) :
    ∀ (a b d₁ d₂ : List α), x ∉ d₁ → x ∉ d₂ → a ++ x :: d₁ = b ++ x :: d₂ → a = b ∧ d₁ = d₂
  | [], [], _, _, _, _, h => ⟨rfl, List.tail_eq_of_cons_eq h⟩
  | [], _ :: b, d₁, d₂, h₁, _, h => by
    have ht : d₁ = b ++ x :: d₂ := List.tail_eq_of_cons_eq h
    exact (h₁ (ht ▸ List.mem_append_right b List.mem_cons_self)).elim
  | _ :: a, [], d₁, d₂, _, h₂, h => by
    have ht : a ++ x :: d₁ = d₂ := List.tail_eq_of_cons_eq h
    exact (h₂ (ht ▸ List.mem_append_right a List.mem_cons_self)).elim
  | y :: a, z :: b, d₁, d₂, h₁, h₂, h => by
    have hh : y = z := List.head_eq_of_cons_eq h
    have ht : a ++ x :: d₁ = b ++ x :: d₂ := List.tail_eq_of_cons_eq h
    obtain ⟨hab, hd⟩ := cut_at_last x a b d₁ d₂ h₁ h₂ ht
    exact ⟨by rw [hh, hab], hd⟩

/-- The decimal text of a natural number does not hold the letter `s` (its characters are digits). -/
private theorem repr_no_s (n : Nat) : 's' ∉ (Nat.repr n).toList := by
  intro h
  rw [Nat.toList_repr] at h
  exact absurd (Nat.isDigit_of_mem_toDigits (by decide) (by decide) h) (by decide)

/-- The idempotency key of a `sync` call determines the request ID and the counter value it was made of: two keys
    of the form `<ID>-s<n>` (the text `call` builds) are equal exactly when the IDs are equal and the numbers are
    equal. No premise; the IDs are any strings. So two calls of one request whose counter values differ carry
    different keys, and so do two calls with different request IDs. Not stated here: that the counter returns
    different values to two calls (the reference is the runtime's), that two requests have different IDs, and
    anything about the key of an `async` call (the outbox row's primary key). -/
theorem key_inj (r₁ r₂ : String) (n m : Nat) : s!"{r₁}-s{n}" = s!"{r₂}-s{m}" ↔ r₁ = r₂ ∧ n = m := by
  constructor
  · intro h
    have h' : r₁ ++ "-s" ++ Nat.repr n = r₂ ++ "-s" ++ Nat.repr m := h
    have hl := congrArg String.toList h'
    simp only [String.toList_append] at hl
    have hs : ("-s" : String).toList = ['-', 's'] := by decide
    rw [hs] at hl
    have hl' : (r₁.toList ++ ['-']) ++ 's' :: (Nat.repr n).toList =
        (r₂.toList ++ ['-']) ++ 's' :: (Nat.repr m).toList := by simpa using hl
    obtain ⟨hr, hd⟩ := cut_at_last 's' _ _ _ _ (repr_no_s n) (repr_no_s m) hl'
    exact ⟨String.toList_inj.mp (List.append_cancel_right hr),
      Nat.repr_inj.mp (String.toList_inj.mp hd)⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- The same for the header line `call` writes: for one declared header name, two lines `idempotencyLine` makes of
    keys of the form `<ID>-s<n>` are equal exactly when the IDs are equal and the numbers are equal (`key_inj`
    after the common `<name>: ` is cancelled). No premise. -/
theorem idempotencyLine_key_inj (name r₁ r₂ : String) (n m : Nat) :
    idempotencyLine name s!"{r₁}-s{n}" = idempotencyLine name s!"{r₂}-s{m}" ↔ r₁ = r₂ ∧ n = m := by
  constructor
  · intro h
    have h' : name ++ ": " ++ (r₁ ++ "-s" ++ Nat.repr n) =
        name ++ ": " ++ (r₂ ++ "-s" ++ Nat.repr m) := h
    exact (key_inj r₁ r₂ n m).mp ((String.append_right_inj _).mp h')
  · rintro ⟨rfl, rfl⟩; rfl

/-- No line of the configuration contains a line feed or a carriage return, whatever the URL, the body and the header
    lines are. By the definition of `configLines` (and `configLines_length`, `configTextWith_line_feeds` for the
    counts), with `configTextWith` (the lines joined by line feeds) every value stays on the line nyxis wrote it on:
    the text has one `url`, one `request`, with a content one `Content-Type` header line and one `data` line, and one
    `header` line per header. Each line is a fixed key followed by `CurlStdin.quote` of the value
    (`CurlStdin.quote_read` reads the value back). -/
theorem configLines_no_line_break (url : String) (method : CallMethod) (content? : Option (String × String))
    (headers : List String) (line : String) (hl : line ∈ configLines url method content? headers) (x : Char)
    (hx : x ∈ line.toList) : x ≠ '\n' ∧ x ≠ '\r' := by
  have entry : ∀ (key value : String), (∀ c ∈ key.toList, c ≠ '\n' ∧ c ≠ '\r') →
      x ∈ (key ++ CurlStdin.quote value).toList → x ≠ '\n' ∧ x ≠ '\r' := by
    intro key value hk h
    simp only [String.toList_append, List.mem_append] at h
    rcases h with h | h
    · exact hk x h
    · exact CurlStdin.quote_no_line_break value x h
  simp only [configLines, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hl
  rcases hl with ((hl | hl) | hl) | ⟨h, _, hl⟩
  · subst hl; exact entry _ _ (by decide) hx
  · subst hl; exact entry _ _ (by decide) hx
  · cases content? with
    | none => simp at hl
    | some content =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with hl | hl
      · subst hl; exact entry _ _ (by decide) hx
      · subst hl; exact entry _ _ (by decide) hx
  · subst hl; exact entry _ _ (by decide) hx

/-- The number of lines of the configuration: `url` and `request`, two more (the `Content-Type` header and `data`)
    exactly when there is a content, and one per header line. -/
theorem configLines_length (url : String) (method : CallMethod) (content? : Option (String × String))
    (headers : List String) :
    (configLines url method content? headers).length = 2 + (if content?.isSome then 2 else 0) + headers.length := by
  cases content? with
  | none => simp [configLines]; omega
  | some content => simp [configLines]; omega

private theorem intercalate_line_feeds (l : List String) (h : ∀ line ∈ l, line.toList.count '\n' = 0)
    (hne : l ≠ []) : (String.intercalate "\n" l).toList.count '\n' + 1 = l.length := by
  induction l with
  | nil => exact absurd rfl hne
  | cons t ts ih =>
    cases ts with
    | nil =>
      rw [String.intercalate_singleton, h t (by simp)]
      rfl
    | cons u us =>
      have ih' := ih (fun line hl => h line (List.mem_cons_of_mem _ hl)) (by simp)
      have hs : ("\n" : String).toList.count '\n' = 1 := by decide
      rw [String.intercalate_cons_cons]
      simp only [String.toList_append, List.count_append, h t (by simp), hs, List.length_cons] at ih' ⊢
      omega

/-- The configuration text holds exactly as many line feeds as `configLines` has lines (`configLines_length`),
    whatever the URL, the content and the header lines are: the ones that join the lines and the final one. So, read
    with the definition of `configTextWith`, the text has the lines of `configLines` and no other. (`configTextWith` is
    defined as those lines joined by line feeds and followed by one more, so there is no separate theorem for that.)
    Not stated: that curl reads one option per line. -/
theorem configTextWith_line_feeds (url : String) (method : CallMethod) (content? : Option (String × String))
    (headers : List String) :
    (configTextWith url method content? headers).toList.count '\n' =
      (configLines url method content? headers).length := by
  have z : ∀ line ∈ configLines url method content? headers, line.toList.count '\n' = 0 := fun line hl =>
    List.count_eq_zero.mpr (fun hx => (configLines_no_line_break url method content? headers line hl _ hx).1 rfl)
  have hne : configLines url method content? headers ≠ [] := by simp [configLines]
  have hs : ("\n" : String).toList.count '\n' = 1 := by decide
  have h := intercalate_line_feeds _ z hne
  simp only [configTextWith, String.toList_append, List.count_append, hs]
  exact h

/-- The total-transfer limit never exceeds the configured one. -/
theorem limit_le (timeout : Option Nat) (maxTime : Nat) : limit timeout maxTime ≤ maxTime := by
  cases timeout with
  | none => exact Nat.le_refl _
  | some t => exact Nat.min_le_right _ _

/-- If the actual `finish` completes successfully, it left the IO state unchanged, curl's exit code was 0, the output
    was within the size limit, `splitOutput` read a status and a text from it, and the result is `called value` for a
    2xx status whose text `Json.parse` read as a JSON that `decode` turned into `value`, and `calledError` of the
    status and the text for any other status. -/
theorem finish_success (config : Config) (response : Cedar.Validation.CedarType) (code : UInt32) (output : String)
    (w w' : Void IO.RealWorld) (r : Authz.ExternalResult) (h : finish config response code output w = .ok r w') :
    w' = w ∧ code = 0 ∧ output.utf8ByteSize ≤ config.maxResponseBytes + 16 ∧
      ∃ status text, splitOutput output = some (status, text) ∧
        ((200 ≤ status ∧ status < 300 ∧ ∃ json value, Json.parse text = .ok json ∧
            decode response json = some value ∧ r = .called value) ∨
          (¬(200 ≤ status ∧ status < 300) ∧ r = .calledError status text)) := by
  unfold finish at h
  dsimp only at h
  split at h
  case isFalse => exact (IOTrace.throw_bind h).elim
  case isTrue hc =>
  split at h
  case isFalse => exact (IOTrace.throw_bind h).elim
  case isTrue hsize =>
  rcases hsplit : splitOutput output with _ | ⟨status, text⟩
  · rw [hsplit] at h; cases h
  rw [hsplit] at h
  dsimp only at h
  have hc' : code = 0 := by simpa using hc
  by_cases hs : (decide (200 ≤ status) && decide (status < 300)) = true
  · simp only [hs, ↓reduceIte] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases hp : Json.parse text with e | json
    · rw [hp] at h; cases h
    rw [hp] at h
    dsimp only at h
    rcases hd : decode response json with _ | value
    · rw [hd] at h; cases h
    rw [hd] at h
    cases h
    exact ⟨rfl, hc', hsize, status, text, rfl, .inl ⟨hs.1, hs.2, json, value, hp, hd, rfl⟩⟩
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    cases h
    exact ⟨rfl, hc', hsize, status, text, rfl, .inr ⟨hs, rfl⟩⟩

/-- If the actual `call` completes successfully, then: the destination has a configured authentication entry; the URL
    passed `Db.isHttpsUrl`; the content is absent exactly when the call has no body and otherwise is `encodeFields` of
    the call's fields in the destination's declared format; the idempotency line is absent (and nothing ran
    before curl) when the destination declares no header, and otherwise the one call of `ST.Ref.modifyGet` on the
    process counter with `fun n => (n, n + 1)` returned `n` (what the reference then holds is not stated), the key `<requestId>-s<n>` passed `validKey`, and the line is `idempotencyLine` of the declared
    name and that key; `CurlStdin.run` then completed once, up to the final IO state of `call`, with the fixed
    `arguments` (numbers of the core configuration and `limit` only) and `configTextWith` of the call's URL and
    method, that content and those header lines, and exited with code 0; its output was within the size limit and
    `splitOutput` read a status and a text from it; and the result is `called value` for a 2xx status whose text
    `Json.parse` read as a JSON that `decode` turned into `value` at the declared response type, and
    `calledError` of the status and the text for any other status. The premise is only the successful completion of
    `call`. Not stated: what curl sends for the configuration text, that its output is the destination's response,
    and (here) what `decode` makes of the JSON — that is `decode_shaped`, `decode_record`, `decode_set` and
    `decode_int`. -/
theorem call_success (config : Config) (requestId destination : String) (method : CallMethod) (url : String)
    (body? : Option (List (Column × Cell))) (timeout : Option Nat) (response : Cedar.Validation.CedarType)
    (w w' : Void IO.RealWorld) (r : Authz.ExternalResult)
    (h : call config requestId destination method url body? timeout response w = .ok r w') :
    ∃ auth content? idempotency wm output status text,
      config.auth.lookup destination = some auth ∧ isHttpsUrl url = true ∧
      ((body? = none ∧ content? = none) ∨ ∃ fields content, body? = some fields ∧
        encodeFields (config.bodyOf destination) fields = some content ∧ content? = some content) ∧
      ((config.idempotencyOf destination = none ∧ idempotency = [] ∧ wm = w) ∨
        ∃ name n, config.idempotencyOf destination = some name ∧
          (config.sequence.modifyGet (fun n => (n, n + 1)) : IO Nat) w = .ok n wm ∧
          validKey s!"{requestId}-s{n}" = true ∧ idempotency = [idempotencyLine name s!"{requestId}-s{n}"]) ∧
      CurlStdin.run (arguments config.connectTimeout (limit timeout config.maxTime) config.maxResponseBytes)
        (configTextWith url method content? (auth.toList ++ idempotency)) wm = .ok (0, output) w' ∧
      output.utf8ByteSize ≤ config.maxResponseBytes + 16 ∧ splitOutput output = some (status, text) ∧
      ((200 ≤ status ∧ status < 300 ∧ ∃ json value, Json.parse text = .ok json ∧
          decode response json = some value ∧ r = .called value) ∨
        (¬(200 ≤ status ∧ status < 300) ∧ r = .calledError status text)) := by
  unfold call at h
  rcases ha : List.lookup destination config.auth with _ | auth
  · rw [ha] at h; cases h
  rw [ha] at h
  dsimp only at h
  split at h
  case isFalse => exact (IOTrace.throw_bind h).elim
  case isTrue hurl =>
  have tail : ∀ (content? : Option (String × String)) (idempotency : List String) (wm : Void IO.RealWorld),
      ((CurlStdin.run (arguments config.connectTimeout (limit timeout config.maxTime) config.maxResponseBytes)
          (configTextWith url method content? (auth.toList ++ idempotency)) >>= fun __x =>
        finish config response __x.fst __x.snd) : IO Authz.ExternalResult) wm = .ok r w' →
      ∃ output status text,
        CurlStdin.run (arguments config.connectTimeout (limit timeout config.maxTime) config.maxResponseBytes)
          (configTextWith url method content? (auth.toList ++ idempotency)) wm = .ok (0, output) w' ∧
        output.utf8ByteSize ≤ config.maxResponseBytes + 16 ∧ splitOutput output = some (status, text) ∧
        ((200 ≤ status ∧ status < 300 ∧ ∃ json value, Json.parse text = .ok json ∧
            decode response json = some value ∧ r = .called value) ∨
          (¬(200 ≤ status ∧ status < 300) ∧ r = .calledError status text)) := by
    intro content? idempotency wm h
    obtain ⟨⟨code, output⟩, wn, hrun, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
    dsimp only at h
    obtain ⟨hw, hc, hsize, status, text, hsplit, hr⟩ := finish_success config response code output wn w' r h
    subst hw; subst hc
    exact ⟨output, status, text, hrun, hsize, hsplit, hr⟩
  have keyed : ∀ (content? : Option (String × String)),
      ((match config.idempotencyOf destination with
        | none => do
          let idempotency ← (pure [] : IO (List String))
          let __x ← CurlStdin.run
            (arguments config.connectTimeout (limit timeout config.maxTime) config.maxResponseBytes)
            (configTextWith url method content? (auth.toList ++ idempotency))
          finish config response __x.fst __x.snd
        | some name => do
          let n ← (ST.Ref.modifyGet config.sequence fun n => (n, n + 1) : IO Nat)
          if validKey (toString requestId ++ toString "-s" ++ toString n) = true then do
            let idempotency ← (pure [idempotencyLine name (toString requestId ++ toString "-s" ++ toString n)] :
              IO (List String))
            let __x ← CurlStdin.run
              (arguments config.connectTimeout (limit timeout config.maxTime) config.maxResponseBytes)
              (configTextWith url method content? (auth.toList ++ idempotency))
            finish config response __x.fst __x.snd
          else do
            (throw (IO.userError "call idempotency key invalid") : IO Unit)
            let idempotency ← (pure [idempotencyLine name (toString requestId ++ toString "-s" ++ toString n)] :
              IO (List String))
            let __x ← CurlStdin.run
              (arguments config.connectTimeout (limit timeout config.maxTime) config.maxResponseBytes)
              (configTextWith url method content? (auth.toList ++ idempotency))
            finish config response __x.fst __x.snd) : IO Authz.ExternalResult) w = .ok r w' →
      ∃ idempotency wm output status text,
        ((config.idempotencyOf destination = none ∧ idempotency = [] ∧ wm = w) ∨
          ∃ name n, config.idempotencyOf destination = some name ∧
            (config.sequence.modifyGet (fun n => (n, n + 1)) : IO Nat) w = .ok n wm ∧
            validKey s!"{requestId}-s{n}" = true ∧ idempotency = [idempotencyLine name s!"{requestId}-s{n}"]) ∧
        CurlStdin.run (arguments config.connectTimeout (limit timeout config.maxTime) config.maxResponseBytes)
          (configTextWith url method content? (auth.toList ++ idempotency)) wm = .ok (0, output) w' ∧
        output.utf8ByteSize ≤ config.maxResponseBytes + 16 ∧ splitOutput output = some (status, text) ∧
        ((200 ≤ status ∧ status < 300 ∧ ∃ json value, Json.parse text = .ok json ∧
            decode response json = some value ∧ r = .called value) ∨
          (¬(200 ≤ status ∧ status < 300) ∧ r = .calledError status text)) := by
    intro content? h
    rcases hi : config.idempotencyOf destination with _ | name
    · rw [hi] at h
      obtain ⟨output, status, text, hrun, hrest⟩ := tail content? [] w h
      exact ⟨[], w, output, status, text, .inl ⟨rfl, rfl, rfl⟩, hrun, hrest⟩
    · rw [hi] at h
      obtain ⟨n, wm, hn, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
      split at h
      case isFalse => exact (IOTrace.throw_bind h).elim
      case isTrue hk =>
      obtain ⟨output, status, text, hrun, hrest⟩ := tail content? _ wm h
      exact ⟨_, wm, output, status, text, .inr ⟨name, n, rfl, hn, hk, rfl⟩, hrun, hrest⟩
  rcases hb : body? with _ | fields
  · rw [hb] at h
    obtain ⟨idempotency, wm, output, status, text, hidem, hrest⟩ := keyed none h
    exact ⟨auth, none, idempotency, wm, output, status, text, rfl, hurl, .inl ⟨rfl, rfl⟩, hidem, hrest⟩
  · rw [hb] at h
    dsimp only at h
    rcases he : encodeFields (config.bodyOf destination) fields with _ | content
    · rw [he] at h; exact (IOTrace.throw_bind h).elim
    rw [he] at h
    obtain ⟨idempotency, wm, output, status, text, hidem, hrest⟩ := keyed (some content) h
    exact ⟨auth, some content, idempotency, wm, output, status, text, rfl, hurl,
      .inr ⟨fields, content, rfl, he, rfl⟩, hidem, hrest⟩

/-! ## What a failed call did

The other direction of `finish_success` and `call_success`, for the actual `finish` and `call`. Nothing is assumed
about curl or the destination. -/

/-- If the actual `finish` ends with an error, it left the IO state unchanged and rejected at one of these places, with a
    fixed error: curl's exit code was not 0; or it was 0 and the output was over the size limit; or `splitOutput`
    could not read a status from the output; or the status was 2xx and the error is `invalidResponse` — the text was
    not JSON, or it was a JSON that `decode` does not turn into a value of the declared response type. A status
    outside 2xx never makes `finish` fail. The error carries nothing of the response. -/
theorem finish_error (config : Config) (response : Cedar.Validation.CedarType) (code : UInt32) (output : String)
    (w w' : Void IO.RealWorld) (e : IO.Error) (h : finish config response code output w = .error e w') :
    w' = w ∧
      ((code ≠ 0 ∧ e = IO.userError "call request failed") ∨
       (code = 0 ∧ ¬ output.utf8ByteSize ≤ config.maxResponseBytes + 16 ∧
          e = IO.userError "call response too large") ∨
       (code = 0 ∧ splitOutput output = none ∧ e = IO.userError "call response unreadable") ∨
       (code = 0 ∧ ∃ status text, splitOutput output = some (status, text) ∧ 200 ≤ status ∧ status < 300 ∧
          e = invalidResponse ∧ ∀ json, Json.parse text = .ok json → decode response json = none)) := by
  unfold finish at h
  dsimp only at h
  split at h
  case isFalse hc =>
    obtain ⟨rfl, rfl⟩ := IOTrace.throw_bind_error h
    exact ⟨rfl, .inl ⟨by simpa using hc, rfl⟩⟩
  case isTrue hc =>
  have hc' : code = 0 := by simpa using hc
  split at h
  case isFalse hsize =>
    obtain ⟨rfl, rfl⟩ := IOTrace.throw_bind_error h
    exact ⟨rfl, .inr (.inl ⟨hc', hsize, rfl⟩)⟩
  case isTrue hsize =>
  rcases hsplit : splitOutput output with _ | ⟨status, text⟩
  · rw [hsplit] at h
    obtain ⟨rfl, rfl⟩ := IOTrace.throw_error h
    exact ⟨rfl, .inr (.inr (.inl ⟨hc', rfl, rfl⟩))⟩
  rw [hsplit] at h
  dsimp only at h
  by_cases hs : (decide (200 ≤ status) && decide (status < 300)) = true
  · simp only [hs, ↓reduceIte] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases hp : Json.parse text with m | json
    · rw [hp] at h
      obtain ⟨rfl, rfl⟩ := IOTrace.throw_error h
      exact ⟨rfl, .inr (.inr (.inr ⟨hc', status, text, rfl, hs.1, hs.2, rfl, fun _ hj => by rw [hp] at hj; cases hj⟩))⟩
    rw [hp] at h
    dsimp only at h
    rcases hd : decode response json with _ | value
    · rw [hd] at h
      obtain ⟨rfl, rfl⟩ := IOTrace.throw_error h
      exact ⟨rfl, .inr (.inr (.inr ⟨hc', status, text, rfl, hs.1, hs.2, rfl,
        fun _ hj => by rw [hp] at hj; cases hj; exact hd⟩))⟩
    rw [hd] at h
    change EST.Out.ok _ _ = EST.Out.error _ _ at h
    cases h
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
    change EST.Out.ok _ _ = EST.Out.error _ _ at h
    cases h

/-- What the transfer of a failed `call` did, from the IO state `wm` in which curl was started: the one run of curl,
    with the fixed `arguments` (numbers of the core configuration and `limit` only) and `configTextWith` of the call's
    URL and method, the content and the header lines, itself ended with the error; or that run returned and the actual
    `finish` rejected its exit code or output (`finish_error`: a fixed error, the IO state unchanged). -/
def TransferFailed (config : Config) (timeout : Option Nat) (response : Cedar.Validation.CedarType) (url : String)
    (method : CallMethod) (content? : Option (String × String)) (headers : List String)
    (wm w' : Void IO.RealWorld) (e : IO.Error) : Prop :=
  CurlStdin.run (arguments config.connectTimeout (limit timeout config.maxTime) config.maxResponseBytes)
      (configTextWith url method content? headers) wm = .error e w' ∨
  ∃ code output,
    CurlStdin.run (arguments config.connectTimeout (limit timeout config.maxTime) config.maxResponseBytes)
      (configTextWith url method content? headers) wm = .ok (code, output) w' ∧
    finish config response code output w' = .error e w'

/-- Where a failed `call` stopped once its destination, URL and body had passed their checks. A destination that
    declares no idempotency header: the transfer failed (`TransferFailed`, with the authentication line only), and
    nothing ran before curl. A destination that declares one: advancing the process counter failed; or it gave `n` and
    the key `<requestId>-s<n>` did not pass `validKey` (the fixed error; curl was not started); or the key passed and
    the transfer failed, with the authentication line and `idempotencyLine` of the declared name and that key. -/
def CallStopped (config : Config) (requestId destination : String) (method : CallMethod) (url : String)
    (timeout : Option Nat) (response : Cedar.Validation.CedarType) (auth : Option String)
    (content? : Option (String × String)) (w w' : Void IO.RealWorld) (e : IO.Error) : Prop :=
  (config.idempotencyOf destination = none ∧
    TransferFailed config timeout response url method content? (auth.toList ++ []) w w' e) ∨
  ∃ name, config.idempotencyOf destination = some name ∧
    ((config.sequence.modifyGet (fun n => (n, n + 1)) : IO Nat) w = .error e w' ∨
     ∃ n wm, (config.sequence.modifyGet (fun n => (n, n + 1)) : IO Nat) w = .ok n wm ∧
       ((validKey s!"{requestId}-s{n}" = false ∧ e = IO.userError "call idempotency key invalid" ∧ w' = wm) ∨
        (validKey s!"{requestId}-s{n}" = true ∧
          TransferFailed config timeout response url method content?
            (auth.toList ++ [idempotencyLine name s!"{requestId}-s{n}"]) wm w' e)))

/-- If the actual `call` ends with an error, it stopped at one of these places. (1) The destination has no
    configured authentication entry, (2) the URL did not pass `Db.isHttpsUrl`, or (3) the call's body could not be
    encoded in the destination's declared format (`encodeFields` returned `none`; a case that does not arise, by
    `encodeFields_ne_none`, and is listed because the branch is in `call`): a fixed error, the IO state unchanged —
    the process counter was not advanced and curl was not started. (4) All three passed, the content is determined
    as in `call_success`, and the
    call stopped as `CallStopped` says. So a failed `call` started curl at most once, with arguments and a
    configuration text built exactly as in a successful one; its error is the one of `CurlStdin.run`, the counter's, or a fixed text,
    and `finish` raises the fixed `invalidResponse` (which the connection layer's entry point turns into 502) only
    after curl exited with code 0 with a readable 2xx response that does not decode into the declared type
    (`finish_error`; that `CurlStdin.run`'s error is not that text is not stated). The
    premise is only that `call` ended with an error. Not stated: what curl sent before it failed or was rejected — the
    destination may have received and acted on the request even though `call` failed (the idempotency header exists
    for that case; Assumption 3) — and that curl's output is the destination's response. -/
theorem call_error (config : Config) (requestId destination : String) (method : CallMethod) (url : String)
    (body? : Option (List (Column × Cell))) (timeout : Option Nat) (response : Cedar.Validation.CedarType)
    (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : call config requestId destination method url body? timeout response w = .error e w') :
    (w' = w ∧ config.auth.lookup destination = none ∧
      e = IO.userError "external destination is not configured") ∨
    (w' = w ∧ isHttpsUrl url = false ∧ e = IO.userError "call url invalid") ∨
    (w' = w ∧ ∃ fields, body? = some fields ∧ encodeFields (config.bodyOf destination) fields = none ∧
      e = IO.userError "call body cannot be encoded") ∨
    (∃ auth content?, config.auth.lookup destination = some auth ∧ isHttpsUrl url = true ∧
      ((body? = none ∧ content? = none) ∨ ∃ fields content, body? = some fields ∧
        encodeFields (config.bodyOf destination) fields = some content ∧ content? = some content) ∧
      CallStopped config requestId destination method url timeout response auth content? w w' e) := by
  unfold call at h
  rcases ha : List.lookup destination config.auth with _ | auth
  · rw [ha] at h
    obtain ⟨rfl, rfl⟩ := IOTrace.throw_error h
    exact .inl ⟨rfl, rfl, rfl⟩
  rw [ha] at h
  dsimp only at h
  split at h
  case isFalse hurl =>
    obtain ⟨rfl, rfl⟩ := IOTrace.throw_bind_error h
    exact .inr (.inl ⟨rfl, Bool.eq_false_iff.mpr hurl, rfl⟩)
  case isTrue hurl =>
  have tail : ∀ (content? : Option (String × String)) (idempotency : List String) (wm : Void IO.RealWorld),
      ((CurlStdin.run (arguments config.connectTimeout (limit timeout config.maxTime) config.maxResponseBytes)
          (configTextWith url method content? (auth.toList ++ idempotency)) >>= fun __x =>
        finish config response __x.fst __x.snd) : IO Authz.ExternalResult) wm = .error e w' →
      TransferFailed config timeout response url method content? (auth.toList ++ idempotency) wm w' e := by
    intro content? idempotency wm h
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with hrun | ⟨⟨code, output⟩, wn, hrun, h⟩
    · exact .inl hrun
    dsimp only at h
    have hw := (finish_error config response code output wn w' e h).1
    subst hw
    exact .inr ⟨code, output, hrun, h⟩
  have keyed : ∀ (content? : Option (String × String)),
      ((match config.idempotencyOf destination with
        | none => do
          let idempotency ← (pure [] : IO (List String))
          let __x ← CurlStdin.run
            (arguments config.connectTimeout (limit timeout config.maxTime) config.maxResponseBytes)
            (configTextWith url method content? (auth.toList ++ idempotency))
          finish config response __x.fst __x.snd
        | some name => do
          let n ← (ST.Ref.modifyGet config.sequence fun n => (n, n + 1) : IO Nat)
          if validKey (toString requestId ++ toString "-s" ++ toString n) = true then do
            let idempotency ← (pure [idempotencyLine name (toString requestId ++ toString "-s" ++ toString n)] :
              IO (List String))
            let __x ← CurlStdin.run
              (arguments config.connectTimeout (limit timeout config.maxTime) config.maxResponseBytes)
              (configTextWith url method content? (auth.toList ++ idempotency))
            finish config response __x.fst __x.snd
          else do
            (throw (IO.userError "call idempotency key invalid") : IO Unit)
            let idempotency ← (pure [idempotencyLine name (toString requestId ++ toString "-s" ++ toString n)] :
              IO (List String))
            let __x ← CurlStdin.run
              (arguments config.connectTimeout (limit timeout config.maxTime) config.maxResponseBytes)
              (configTextWith url method content? (auth.toList ++ idempotency))
            finish config response __x.fst __x.snd) : IO Authz.ExternalResult) w = .error e w' →
      CallStopped config requestId destination method url timeout response auth content? w w' e := by
    intro content? h
    unfold CallStopped
    rcases hi : config.idempotencyOf destination with _ | name
    · rw [hi] at h
      exact .inl ⟨rfl, tail content? [] w h⟩
    · rw [hi] at h
      refine .inr ⟨name, rfl, ?_⟩
      rcases (IOTrace.bind_error _ _ _ _ _).mp h with hn | ⟨n, wm, hn, h⟩
      · exact .inl hn
      refine .inr ⟨n, wm, hn, ?_⟩
      split at h
      case isFalse hk =>
        obtain ⟨he, hw⟩ := IOTrace.throw_bind_error h
        exact .inl ⟨Bool.eq_false_iff.mpr hk, he, hw⟩
      case isTrue hk =>
        exact .inr ⟨hk, tail content? _ wm h⟩
  rcases hb : body? with _ | fields
  · rw [hb] at h
    exact .inr (.inr (.inr ⟨auth, none, rfl, hurl, .inl ⟨rfl, rfl⟩, keyed none h⟩))
  · rw [hb] at h
    dsimp only at h
    rcases he : encodeFields (config.bodyOf destination) fields with _ | content
    · rw [he] at h
      obtain ⟨rfl, rfl⟩ := IOTrace.throw_bind_error h
      exact .inr (.inr (.inl ⟨rfl, fields, rfl, he, rfl⟩))
    rw [he] at h
    exact .inr (.inr (.inr ⟨auth, some content, rfl, hurl, .inr ⟨fields, content, rfl, he, rfl⟩,
      keyed (some content) h⟩))

/-! ### The converses: when the actual functions return and when they fail -/

/-- `secret_success` with its converse: the actual `secret` returns `v` at the state `w'` exactly when the one read
    of the environment variable returned a text at `w'`, `v` is that text with the surrounding ASCII whitespace
    trimmed, and `v` passes `validSecret`. What the operating system returns for the variable is not stated. -/
theorem secret_ok_iff (env : String) (spaces : Bool) (w w' : Void IO.RealWorld) (v : String) :
    secret env spaces w = .ok v w' ↔
      ∃ raw, (IO.getEnv env : IO (Option String)) w = .ok (some raw) w' ∧ v = raw.trimAscii.toString ∧
        validSecret spaces v = true := by
  refine ⟨secret_success env spaces w w' v, ?_⟩
  rintro ⟨raw, hg, rfl, hv⟩
  unfold secret
  rw [IOTrace.bind_of_ok hg]
  simp only [hv, ↓reduceIte]
  rfl

/-- `secret_error` with its converse: the actual `secret` ends with the error `e` at the state `w'` exactly in the
    two cases of `secret_error` (the variable absent, or present with a text whose trimmed form does not pass
    `validSecret`; in each the fixed refusal naming the variable, and the one call of `Log.emit` from the state the
    read left, returning at `w'`). -/
theorem secret_error_iff (env : String) (spaces : Bool) (w w' : Void IO.RealWorld) (e : IO.Error) :
    secret env spaces w = .error e w' ↔
      (∃ wm, (IO.getEnv env : IO (Option String)) w = .ok none wm ∧
        e = IO.userError (Log.Event.refused (.required env)).line ∧
        Log.emit (.refused (.required env)) wm = .ok () w') ∨
      ∃ raw wm, (IO.getEnv env : IO (Option String)) w = .ok (some raw) wm ∧
        validSecret spaces raw.trimAscii.toString = false ∧
        e = IO.userError (Log.Event.refused (.invalid env)).line ∧
        Log.emit (.refused (.invalid env)) wm = .ok () w' := by
  refine ⟨secret_error env spaces w w' e, ?_⟩
  rintro (⟨wm, hg, rfl, hemit⟩ | ⟨raw, wm, hg, hv, rfl, hemit⟩)
  · unfold secret
    rw [IOTrace.bind_of_ok hg]
    exact (Log.refuse_error_iff _ _ _ _).mpr ⟨rfl, hemit⟩
  · unfold secret
    rw [IOTrace.bind_of_ok hg]
    simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl ((Log.refuse_error_iff _ _ _ _).mpr ⟨rfl, hemit⟩))

/-- `natEnv_success` with its converse: the actual `natEnv` returns `n` at the state `w'` exactly when the one read
    of the environment variable returned at `w'` and either the variable is absent and `n` is the default, or its
    trimmed text reads as the positive number `n`. -/
theorem natEnv_ok_iff (env : String) (default : Nat) (w w' : Void IO.RealWorld) (n : Nat) :
    natEnv env default w = .ok n w' ↔
      ((IO.getEnv env : IO (Option String)) w = .ok none w' ∧ n = default) ∨
        ∃ s, (IO.getEnv env : IO (Option String)) w = .ok (some s) w' ∧
          s.trimAscii.toString.toNat? = some n ∧ 0 < n := by
  refine ⟨natEnv_success env default w w' n, ?_⟩
  rintro (⟨hg, rfl⟩ | ⟨s, hg, hm, hp⟩)
  · unfold natEnv
    rw [IOTrace.bind_of_ok hg]
    rfl
  · unfold natEnv
    rw [IOTrace.bind_of_ok hg]
    simp only [hm, gt_iff_lt, hp, ↓reduceIte]
    rfl

/-- `natEnv_error` with its converse: the actual `natEnv` ends with the error `e` at the state `w'` exactly when the
    variable was present with a text that does not read as a positive number, `e` is the fixed refusal `invalid`
    naming the variable, and the one call of `Log.emit` from the state the read left returned at `w'`. -/
theorem natEnv_error_iff (env : String) (default : Nat) (w w' : Void IO.RealWorld) (e : IO.Error) :
    natEnv env default w = .error e w' ↔
      ∃ s wm, (IO.getEnv env : IO (Option String)) w = .ok (some s) wm ∧
        (∀ n, s.trimAscii.toString.toNat? = some n → n = 0) ∧
        e = IO.userError (Log.Event.refused (.invalid env)).line ∧
        Log.emit (.refused (.invalid env)) wm = .ok () w' := by
  refine ⟨natEnv_error env default w w' e, ?_⟩
  rintro ⟨s, wm, hg, hz, rfl, hemit⟩
  have hr : (Log.refuse (.invalid env) : IO Nat) wm = .error _ w' :=
    (Log.refuse_error_iff _ _ _ _).mpr ⟨rfl, hemit⟩
  unfold natEnv
  rw [IOTrace.bind_of_ok hg]
  dsimp only
  cases hm : s.trimAscii.toString.toNat? with
  | none => exact hr
  | some m =>
    have h0 : m = 0 := hz m hm
    subst h0
    exact hr

/-! ### What the two standard-library functions of `secret` and `natEnv` make of a text

`secret` and `natEnv` pass the text of the environment variable through `String.trimAscii`, and `natEnv` reads the
result with `String.toNat?`. The theorems above are stated with these two functions; the theorems below say what the
functions compute, on the characters of the text. -/

/-- What `String.trimAscii` leaves of a text: the text is some characters, then the trimmed text, then some
    characters; the characters before and after are all whitespace (`Char.isWhitespace`: space, tab, carriage return,
    line feed), and the trimmed text neither starts nor ends with a whitespace character. Whitespace inside the
    trimmed text stays. No premise. -/
theorem trimAscii_spec (s : String) :
    ∃ pre post, s.toList = pre ++ s.trimAscii.toString.toList ++ post ∧
      (∀ c ∈ pre, c.isWhitespace = true) ∧ (∀ c ∈ post, c.isWhitespace = true) ∧
      (∀ c, s.trimAscii.toString.toList.head? = some c → c.isWhitespace = false) ∧
      (∀ c, s.trimAscii.toString.toList.getLast? = some c → c.isWhitespace = false) := by
  let a := s.toSlice.dropWhile Char.isWhitespace
  have h1 : (s.toSlice.takeWhile Char.isWhitespace).copy ++ a.copy = s := by
    have := String.Slice.takeWhile_append_dropWhile (pat := Char.isWhitespace) (s := s.toSlice)
    rwa [String.copy_toSlice] at this
  have h2 : (a.dropEndWhile Char.isWhitespace).copy ++ (a.takeEndWhile Char.isWhitespace).copy = a.copy :=
    String.Slice.dropEndWhile_append_takeEndWhile
  have ht : s.trimAscii.toString = (a.dropEndWhile Char.isWhitespace).copy := rfl
  have hs : a.startsWith Char.isWhitespace = false := String.Slice.startsWith_dropWhile
  have he : (a.dropEndWhile Char.isWhitespace).endsWith Char.isWhitespace = false :=
    String.Slice.endsWith_dropEndWhile
  have hp : (s.toSlice.takeWhile Char.isWhitespace).all Char.isWhitespace = true := String.Slice.all_takeWhile
  have hq : (a.takeEndWhile Char.isWhitespace).revAll Char.isWhitespace = true :=
    String.Slice.revAll_takeEndWhile
  rw [String.Slice.all_bool_eq, List.all_eq_true] at hp
  rw [String.Slice.revAll_bool_eq, List.all_eq_true] at hq
  rw [String.Slice.startsWith_bool_eq_head?, ← h2, String.toList_append] at hs
  rw [String.Slice.endsWith_bool_eq_getLast?] at he
  refine ⟨(s.toSlice.takeWhile Char.isWhitespace).copy.toList, (a.takeEndWhile Char.isWhitespace).copy.toList,
    ?_, hp, hq, ?_, ?_⟩
  · rw [ht, List.append_assoc, ← String.toList_append, ← String.toList_append, h2, h1]
  · rw [ht]; intro c hc
    cases hl : (a.dropEndWhile Char.isWhitespace).copy.toList with
    | nil => rw [hl] at hc; cases hc
    | cons x xs =>
      rw [hl] at hc hs
      cases hc
      simpa using hs
  · rw [ht]; intro c hc
    rw [hc] at he; simpa using he

/-- What `String.toNat?` reads: it returns `n` exactly when the text is non-empty, every character is a decimal
    digit or `_`, no two `_` are adjacent, the text neither starts nor ends with `_`, and `n` is the decimal value of
    the digits with every `_` removed (`Nat.ofDigitChars 10`). So `_` between digits is accepted as a separator
    (`1_000` reads as 1000); a sign, a space or any other character is not. No premise. -/
theorem toNat?_eq_some_iff (s : String) (n : Nat) :
    s.toNat? = some n ↔
      (s ≠ "" ∧ (∀ c ∈ s.toList, c.isDigit = true ∨ c = '_') ∧ ¬ ['_', '_'] <:+: s.toList ∧
        s.toList.head? ≠ some '_' ∧ s.toList.getLast? ≠ some '_') ∧
      n = Nat.ofDigitChars 10 (s.toList.filter (· != '_')) 0 := by
  rw [← String.isNat_iff]
  constructor
  · intro h
    have hn := String.isNat_of_toNat?_eq_some h
    rw [String.toNat?_eq_some_ofDigitChars hn] at h
    exact ⟨hn, (Option.some.inj h).symm⟩
  · rintro ⟨hn, rfl⟩
    exact String.toNat?_eq_some_ofDigitChars hn

/-- The value a successful run of the actual `secret` returned, on the characters of the variable's text: the text is
    whitespace characters, then the returned value, then whitespace characters. (`validSecret_chars` says the value
    itself holds no whitespace character other than, with `spaces`, interior spaces.) -/
theorem secret_text (env : String) (spaces : Bool) (w w' : Void IO.RealWorld) (v : String)
    (h : secret env spaces w = .ok v w') :
    ∃ raw pre post, (IO.getEnv env : IO (Option String)) w = .ok (some raw) w' ∧
      raw.toList = pre ++ v.toList ++ post ∧
      (∀ c ∈ pre, c.isWhitespace = true) ∧ (∀ c ∈ post, c.isWhitespace = true) := by
  obtain ⟨raw, hg, rfl, _⟩ := secret_success env spaces w w' v h
  obtain ⟨pre, post, heq, hpre, hpost, _, _⟩ := trimAscii_spec raw
  exact ⟨raw, pre, post, hg, heq, hpre, hpost⟩

/-- The number a successful run of the actual `natEnv` returned for a variable that was present with the text `s`,
    on the characters of `s`: `s` is whitespace characters, then a non-empty run `t` of decimal digits and `_`, then
    whitespace characters, and the number is the positive decimal value of the digits of `t`. (The exact shape of
    `t`, which excludes a leading, trailing or doubled `_`, is `toNat?_eq_some_iff`.) -/
theorem natEnv_text (env : String) (default : Nat) (w w' : Void IO.RealWorld) (n : Nat) (s : String)
    (hg : (IO.getEnv env : IO (Option String)) w = .ok (some s) w') (h : natEnv env default w = .ok n w') :
    ∃ pre t post, s.toList = pre ++ t ++ post ∧
      (∀ c ∈ pre, c.isWhitespace = true) ∧ (∀ c ∈ post, c.isWhitespace = true) ∧
      t ≠ [] ∧ (∀ c ∈ t, c.isDigit = true ∨ c = '_') ∧
      n = Nat.ofDigitChars 10 (t.filter (· != '_')) 0 ∧ 0 < n := by
  rcases natEnv_success env default w w' n h with ⟨hn, _⟩ | ⟨s', hs', hm, hp⟩
  · rw [hg] at hn; cases hn
  · rw [hg] at hs'; cases hs'
    obtain ⟨pre, post, heq, hpre, hpost, _, _⟩ := trimAscii_spec s
    obtain ⟨⟨hne, hchars, _, _, _⟩, hval⟩ := (toNat?_eq_some_iff _ n).mp hm
    exact ⟨pre, s.trimAscii.toString.toList, post, heq, hpre, hpost,
      fun hnil => hne (String.toList_eq_nil_iff.mp hnil), hchars, hval, hp⟩

/-- The step of `Config.load` for a destination with the declared authentication `auth`, from the IO state `w` to the
    IO state `w'`, with the header line it assembled: for `auth: none` no line and no IO (the state is unchanged); for
    `bearer` and `header` the one run of the actual `secret` on the declared environment variable from `w`, which
    returned at `w'`, and the line built from its value. Unlike `AuthLine`, the states are those of the step. -/
def AuthRead (auth : DestinationAuth) (w : Void IO.RealWorld) (header : Option String) (w' : Void IO.RealWorld) :
    Prop :=
  match auth with
  | .none => header = none ∧ w' = w
  | .bearer env => ∃ v, secret env false w = .ok v w' ∧ header = some ("Authorization: Bearer " ++ v)
  | .header name env => ∃ v, secret env true w = .ok v w' ∧ header = some (name ++ ": " ++ v)

/-- The failed step of `Config.load` for a destination with the declared authentication `auth`: the one run of the
    actual `secret` on the declared environment variable from the IO state `w` ended with the error `e` at `w'`. A
    destination with `auth: none` never fails. Unlike `AuthFailed`, the starting state is that of the step. -/
def AuthStopped (auth : DestinationAuth) (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop :=
  match auth with
  | .none => False
  | .bearer env => secret env false w = .error e w'
  | .header _ env => secret env true w = .error e w'

/-- The completed steps of the loop of `Config.load` over the declared destinations, from the IO state `w` to the IO
    state `w'`: one `AuthRead` per destination, in the order of the declarations, each starting at the state the
    previous one left, and one pair of the destination's name and its header line per destination. -/
inductive AuthTrace :
    List (String × Destination) → Void IO.RealWorld → List (String × Option String) → Void IO.RealWorld → Prop
  | nil (w : Void IO.RealWorld) : AuthTrace [] w [] w
  | cons {d : String × Destination} {rest : List (String × Destination)} {w wm w' : Void IO.RealWorld}
      {header : Option String} {added : List (String × Option String)}
      (step : AuthRead d.2.auth w header wm) (tail : AuthTrace rest wm added w') :
      AuthTrace (d :: rest) w ((d.1, header) :: added) w'

/-- A loop over the declared destinations whose step returns exactly when an `AuthRead` holds between its states, and
    then appends the pair of the destination's name and the header line, returns exactly the `AuthTrace`s: the pairs
    appended are those of a trace from the loop's starting state to its final state. A lemma about a loop with any
    such step function; `Config.load_ok_iff` applies it to the actual loop. -/
theorem authFold_ok_iff
    (f : String × Destination → List (String × Option String) → IO (ForInStep (List (String × Option String))))
    (hf : ∀ x s w out w', f x s w = .ok out w' ↔
      ∃ header, out = .yield (s ++ [(x.1, header)]) ∧ AuthRead x.2.auth w header w') :
    ∀ (l : List (String × Destination)) (s : List (String × Option String)) (w w' : Void IO.RealWorld)
      (out : List (String × Option String)), forIn l s f w = .ok out w' ↔
      ∃ added, out = s ++ added ∧ AuthTrace l w added w' := by
  intro l
  induction l with
  | nil =>
    intro s w w' out
    simp only [List.forIn_nil]
    constructor
    · intro h
      cases h
      exact ⟨[], (List.append_nil _).symm, .nil w⟩
    · rintro ⟨added, rfl, ht⟩
      cases ht
      rw [List.append_nil]
      rfl
  | cons x rest ih =>
    intro s w w' out
    simp only [List.forIn_cons]
    constructor
    · intro h
      obtain ⟨step, wm, hx, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
      obtain ⟨header, hs, ha⟩ := (hf x s w step wm).mp hx
      subst hs
      obtain ⟨added, ho, hr⟩ := (ih _ wm w' out).mp h
      exact ⟨(x.1, header) :: added, by simp [ho], .cons ha hr⟩
    · rintro ⟨added, rfl, ht⟩
      cases ht with
      | cons ha hr =>
        refine (IOTrace.bind_ok _ _ _ _ _).mpr ⟨_, _, (hf x s w _ _).mpr ⟨_, rfl, ha⟩, ?_⟩
        exact (ih _ _ _ _).mpr ⟨_, by simp, hr⟩

/-- A loop as in `authFold_ok_iff` whose step fails exactly when `AuthStopped` holds between its states ends with an
    error exactly when it stopped at one destination: the steps for the destinations before it form an `AuthTrace`
    from the loop's starting state, and the step for that destination failed from the state the trace left. No step
    ran for a destination after it. -/
theorem authFold_error_iff
    (f : String × Destination → List (String × Option String) → IO (ForInStep (List (String × Option String))))
    (hok : ∀ x s w out w', f x s w = .ok out w' ↔
      ∃ header, out = .yield (s ++ [(x.1, header)]) ∧ AuthRead x.2.auth w header w')
    (herr : ∀ x s w e w', f x s w = .error e w' ↔ AuthStopped x.2.auth w e w') :
    ∀ (l : List (String × Destination)) (s : List (String × Option String)) (w w' : Void IO.RealWorld)
      (e : IO.Error), forIn l s f w = .error e w' ↔
      ∃ before x after, ∃ (added : List (String × Option String)) (wm : Void IO.RealWorld),
        l = before ++ x :: after ∧ AuthTrace before w added wm ∧ AuthStopped x.2.auth wm e w' := by
  intro l
  induction l with
  | nil =>
    intro s w w' e
    simp only [List.forIn_nil]
    constructor
    · intro h
      cases h
    · rintro ⟨before, x, after, added, wm, hl, _, _⟩
      cases before <;> cases hl
  | cons x rest ih =>
    intro s w w' e
    simp only [List.forIn_cons]
    constructor
    · intro h
      rcases (IOTrace.bind_error _ _ _ _ _).mp h with hx | ⟨step, wm, hx, h⟩
      · exact ⟨[], x, rest, [], w, rfl, .nil w, (herr x s w e w').mp hx⟩
      · obtain ⟨header, hs, ha⟩ := (hok x s w step wm).mp hx
        subst hs
        obtain ⟨before, y, after, added, wn, hl, ht, hf⟩ := (ih _ wm w' e).mp h
        exact ⟨x :: before, y, after, (x.1, header) :: added, wn, by rw [hl]; rfl, .cons ha ht, hf⟩
    · rintro ⟨before, y, after, added, wn, hl, ht, hf⟩
      cases before with
      | nil =>
        cases ht
        simp only [List.nil_append, List.cons.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl ((herr _ s _ e w').mpr hf))
      | cons b before =>
        simp only [List.cons_append, List.cons.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        cases ht with
        | cons ha hr =>
          refine (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨_, _, (hok _ s _ _ _).mpr ⟨_, rfl, ha⟩, ?_⟩)
          exact (ih _ _ _ _).mpr ⟨before, y, after, _, _, rfl, hr, hf⟩

/-- `Config.load_success` strengthened to an equivalence: the actual `Config.load` returns `config` at the state `w'`
    exactly when the configuration holds the declared destinations unchanged and there are IO states such that, from
    the call's starting state `w`, the loop's steps form an `AuthTrace` over the declared destinations with the
    configuration's authentication lines; from the state the trace left, the actual `natEnv` returned the three
    limits on the three fixed variable names with the defaults 3, 10 and 65536, each run starting at the state the
    previous one left; and from the state the last one left, the creation of the counter of `sync` calls
    (`IO.mkRef 0`) returned the configuration's counter at `w'`. Not stated: what the environment holds. -/
theorem Config.load_ok_iff (destinations : List (String × Destination)) (w w' : Void IO.RealWorld) (config : Config) :
    Config.load destinations w = .ok config w' ↔
      config.destinations = destinations ∧
      ∃ w1 w2 w3 w4, AuthTrace destinations w config.auth w1 ∧
        natEnv "NYXIS_CALL_CONNECT_TIMEOUT" 3 w1 = .ok config.connectTimeout w2 ∧
        natEnv "NYXIS_CALL_MAX_TIME" 10 w2 = .ok config.maxTime w3 ∧
        natEnv "NYXIS_CALL_MAX_RESPONSE_BYTES" 65536 w3 = .ok config.maxResponseBytes w4 ∧
        (IO.mkRef 0 : IO (IO.Ref Nat)) w4 = .ok config.sequence w' := by
  unfold Config.load
  constructor
  · intro h
    obtain ⟨auth, w1, hl, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
    obtain ⟨c, w2, hc, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
    obtain ⟨m, w3, hm, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
    obtain ⟨r, w4, hr, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
    obtain ⟨q, w5, hq, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
    cases h
    obtain ⟨added, ho, ht⟩ := (authFold_ok_iff _ (by
      intro x s w out w'
      obtain ⟨name, decl⟩ := x
      dsimp only
      cases ha : decl.auth with
      | none =>
        constructor
        · intro hx
          cases hx
          exact ⟨none, rfl, rfl, rfl⟩
        · rintro ⟨header, rfl, rfl, rfl⟩
          rfl
      | bearer env =>
        constructor
        · intro hx
          obtain ⟨v, wm, hv, hx⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hx
          cases hx
          exact ⟨_, rfl, v, hv, rfl⟩
        · rintro ⟨header, rfl, v, hv, rfl⟩
          exact (IOTrace.bind_ok _ _ _ _ _).mpr ⟨v, _, hv, rfl⟩
      | header hn env =>
        constructor
        · intro hx
          obtain ⟨v, wm, hv, hx⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hx
          cases hx
          exact ⟨_, rfl, v, hv, rfl⟩
        · rintro ⟨header, rfl, v, hv, rfl⟩
          exact (IOTrace.bind_ok _ _ _ _ _).mpr ⟨v, _, hv, rfl⟩) destinations [] w w1 auth).mp hl
    simp only [List.nil_append] at ho
    subst ho
    exact ⟨rfl, w1, w2, w3, w4, ht, hc, hm, hr, hq⟩
  · rintro ⟨hd, w1, w2, w3, w4, ht, hc, hm, hr, hq⟩
    obtain ⟨auth, connectTimeout, maxTime, maxResponseBytes, declared, sequence⟩ := config
    dsimp only at hd ht hc hm hr hq
    subst hd
    refine (IOTrace.bind_ok _ _ _ _ _).mpr ⟨auth, w1, ?_, ?_⟩
    · refine (authFold_ok_iff _ (by
        intro x s w out w'
        obtain ⟨name, decl⟩ := x
        dsimp only
        cases ha : decl.auth with
        | none =>
          constructor
          · intro hx
            cases hx
            exact ⟨none, rfl, rfl, rfl⟩
          · rintro ⟨header, rfl, rfl, rfl⟩
            rfl
        | bearer env =>
          constructor
          · intro hx
            obtain ⟨v, wm, hv, hx⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hx
            cases hx
            exact ⟨_, rfl, v, hv, rfl⟩
          · rintro ⟨header, rfl, v, hv, rfl⟩
            exact (IOTrace.bind_ok _ _ _ _ _).mpr ⟨v, _, hv, rfl⟩
        | header hn env =>
          constructor
          · intro hx
            obtain ⟨v, wm, hv, hx⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hx
            cases hx
            exact ⟨_, rfl, v, hv, rfl⟩
          · rintro ⟨header, rfl, v, hv, rfl⟩
            exact (IOTrace.bind_ok _ _ _ _ _).mpr ⟨v, _, hv, rfl⟩) declared [] w w1 auth).mpr
        ⟨auth, (List.nil_append _).symm, ht⟩
    · refine (IOTrace.bind_ok _ _ _ _ _).mpr ⟨_, _, hc, ?_⟩
      refine (IOTrace.bind_ok _ _ _ _ _).mpr ⟨_, _, hm, ?_⟩
      refine (IOTrace.bind_ok _ _ _ _ _).mpr ⟨_, _, hr, ?_⟩
      exact (IOTrace.bind_ok _ _ _ _ _).mpr ⟨_, _, hq, rfl⟩

/-- `Config.load_error` strengthened to an equivalence: the actual `Config.load` ends with the error `e` at the state
    `w'` exactly in these cases. (1) The loop stopped at one declared destination: from the call's starting state `w`
    the steps for the destinations before it form an `AuthTrace`, and from the state the trace left the actual
    `secret` failed on that destination's declared variable with `e` at `w'` (`AuthStopped`). (2)–(4) The loop's
    steps form an `AuthTrace` over all declared destinations from `w`, and from the state the trace left the actual
    `natEnv` failed with `e` at `w'` on `NYXIS_CALL_CONNECT_TIMEOUT`, on `NYXIS_CALL_MAX_TIME` after the first
    returned, or on `NYXIS_CALL_MAX_RESPONSE_BYTES` after the first two returned, each run starting at the state the
    previous one left. Creating the counter does not end with an error, so there is no fifth case. Not stated: what
    the environment holds, and that a refusal's line was delivered (`secret_error_iff` and `natEnv_error_iff` state
    the one call of `Log.emit`). -/
theorem Config.load_error_iff (destinations : List (String × Destination)) (w w' : Void IO.RealWorld)
    (e : IO.Error) :
    Config.load destinations w = .error e w' ↔
      (∃ before x after, ∃ (added : List (String × Option String)) (wm : Void IO.RealWorld),
        destinations = before ++ x :: after ∧ AuthTrace before w added wm ∧ AuthStopped x.2.auth wm e w') ∨
      ∃ auth w1, AuthTrace destinations w auth w1 ∧
        (natEnv "NYXIS_CALL_CONNECT_TIMEOUT" 3 w1 = .error e w' ∨
          ∃ c w2, natEnv "NYXIS_CALL_CONNECT_TIMEOUT" 3 w1 = .ok c w2 ∧
            (natEnv "NYXIS_CALL_MAX_TIME" 10 w2 = .error e w' ∨
              ∃ m w3, natEnv "NYXIS_CALL_MAX_TIME" 10 w2 = .ok m w3 ∧
                natEnv "NYXIS_CALL_MAX_RESPONSE_BYTES" 65536 w3 = .error e w')) := by
  unfold Config.load
  rw [IOTrace.bind_error, authFold_error_iff _ (by
      intro x s w out w'
      obtain ⟨name, decl⟩ := x
      dsimp only
      cases ha : decl.auth with
      | none =>
        constructor
        · intro hx
          cases hx
          exact ⟨none, rfl, rfl, rfl⟩
        · rintro ⟨header, rfl, rfl, rfl⟩
          rfl
      | bearer env =>
        constructor
        · intro hx
          obtain ⟨v, wm, hv, hx⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hx
          cases hx
          exact ⟨_, rfl, v, hv, rfl⟩
        · rintro ⟨header, rfl, v, hv, rfl⟩
          exact (IOTrace.bind_ok _ _ _ _ _).mpr ⟨v, _, hv, rfl⟩
      | header hn env =>
        constructor
        · intro hx
          obtain ⟨v, wm, hv, hx⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hx
          cases hx
          exact ⟨_, rfl, v, hv, rfl⟩
        · rintro ⟨header, rfl, v, hv, rfl⟩
          exact (IOTrace.bind_ok _ _ _ _ _).mpr ⟨v, _, hv, rfl⟩) (by
      intro x s w e w'
      obtain ⟨name, decl⟩ := x
      dsimp only
      cases ha : decl.auth with
      | none =>
        constructor
        · intro hx
          cases hx
        · intro hx
          exact hx.elim
      | bearer env =>
        constructor
        · intro hx
          rcases (IOTrace.bind_error _ _ _ _ _).mp hx with hv | ⟨v, wm, hv, hx⟩
          · exact hv
          · cases hx
        · intro hv
          exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hv)
      | header hn env =>
        constructor
        · intro hx
          rcases (IOTrace.bind_error _ _ _ _ _).mp hx with hv | ⟨v, wm, hv, hx⟩
          · exact hv
          · cases hx
        · intro hv
          exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hv))]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨auth, w1, hl, h⟩
    obtain ⟨added, ho, ht⟩ := (authFold_ok_iff _ (by
      intro x s w out w'
      obtain ⟨name, decl⟩ := x
      dsimp only
      cases ha : decl.auth with
      | none =>
        constructor
        · intro hx
          cases hx
          exact ⟨none, rfl, rfl, rfl⟩
        · rintro ⟨header, rfl, rfl, rfl⟩
          rfl
      | bearer env =>
        constructor
        · intro hx
          obtain ⟨v, wm, hv, hx⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hx
          cases hx
          exact ⟨_, rfl, v, hv, rfl⟩
        · rintro ⟨header, rfl, v, hv, rfl⟩
          exact (IOTrace.bind_ok _ _ _ _ _).mpr ⟨v, _, hv, rfl⟩
      | header hn env =>
        constructor
        · intro hx
          obtain ⟨v, wm, hv, hx⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hx
          cases hx
          exact ⟨_, rfl, v, hv, rfl⟩
        · rintro ⟨header, rfl, v, hv, rfl⟩
          exact (IOTrace.bind_ok _ _ _ _ _).mpr ⟨v, _, hv, rfl⟩) destinations [] w w1 auth).mp hl
    simp only [List.nil_append] at ho
    subst ho
    refine ⟨auth, w1, ht, ?_⟩
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with hc | ⟨c, w2, hc, h⟩
    · exact .inl hc
    · refine .inr ⟨c, w2, hc, ?_⟩
      rcases (IOTrace.bind_error _ _ _ _ _).mp h with hm | ⟨m, w3, hm, h⟩
      · exact .inl hm
      · refine .inr ⟨m, w3, hm, ?_⟩
        rcases (IOTrace.bind_error _ _ _ _ _).mp h with hr | ⟨r, w4, hr, h⟩
        · exact hr
        · rcases (IOTrace.bind_error _ _ _ _ _).mp h with hq | ⟨q, w5, hq, h⟩
          · exact absurd hq (IOTrace.baseIO_ne_error _ w4 w' e)
          · cases h
  · rintro ⟨auth, w1, ht, h⟩
    refine ⟨auth, w1, (authFold_ok_iff _ (by
      intro x s w out w'
      obtain ⟨name, decl⟩ := x
      dsimp only
      cases ha : decl.auth with
      | none =>
        constructor
        · intro hx
          cases hx
          exact ⟨none, rfl, rfl, rfl⟩
        · rintro ⟨header, rfl, rfl, rfl⟩
          rfl
      | bearer env =>
        constructor
        · intro hx
          obtain ⟨v, wm, hv, hx⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hx
          cases hx
          exact ⟨_, rfl, v, hv, rfl⟩
        · rintro ⟨header, rfl, v, hv, rfl⟩
          exact (IOTrace.bind_ok _ _ _ _ _).mpr ⟨v, _, hv, rfl⟩
      | header hn env =>
        constructor
        · intro hx
          obtain ⟨v, wm, hv, hx⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hx
          cases hx
          exact ⟨_, rfl, v, hv, rfl⟩
        · rintro ⟨header, rfl, v, hv, rfl⟩
          exact (IOTrace.bind_ok _ _ _ _ _).mpr ⟨v, _, hv, rfl⟩) destinations [] w w1 auth).mpr
      ⟨auth, (List.nil_append _).symm, ht⟩, ?_⟩
    rcases h with hc | ⟨c, w2, hc, hm | ⟨m, w3, hm, hr⟩⟩
    · exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hc)
    · exact (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨c, w2, hc, (IOTrace.bind_error _ _ _ _ _).mpr (.inl hm)⟩)
    · exact (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨c, w2, hc, (IOTrace.bind_error _ _ _ _ _).mpr
        (.inr ⟨m, w3, hm, (IOTrace.bind_error _ _ _ _ _).mpr (.inl hr)⟩)⟩)

/-- A step of the loop of `Config.load` is determined by the destination's declared authentication and the state it
    starts at: two `AuthRead`s from the same state have the same header line and the same final state (the step is
    no IO, or the one run of the actual `secret`, which is a function of its starting state). -/
theorem AuthRead.unique {auth : DestinationAuth} {w w₁ w₂ : Void IO.RealWorld} {h₁ h₂ : Option String}
    (a : AuthRead auth w h₁ w₁) (b : AuthRead auth w h₂ w₂) : h₁ = h₂ ∧ w₁ = w₂ := by
  cases auth with
  | none =>
    obtain ⟨rfl, rfl⟩ := a
    obtain ⟨rfl, rfl⟩ := b
    exact ⟨rfl, rfl⟩
  | bearer env =>
    obtain ⟨v, hv, rfl⟩ := a
    obtain ⟨v', hv', rfl⟩ := b
    rw [hv] at hv'
    cases hv'
    exact ⟨rfl, rfl⟩
  | header name env =>
    obtain ⟨v, hv, rfl⟩ := a
    obtain ⟨v', hv', rfl⟩ := b
    rw [hv] at hv'
    cases hv'
    exact ⟨rfl, rfl⟩

/-- A step that returned did not fail: from one state, an `AuthRead` and an `AuthStopped` for the same declared
    authentication do not both hold (the one run of the actual `secret` has one result). -/
theorem AuthRead.not_stopped {auth : DestinationAuth} {w w₁ w' : Void IO.RealWorld} {h : Option String}
    {e : IO.Error} (a : AuthRead auth w h w₁) : ¬ AuthStopped auth w e w' := by
  intro s
  cases auth with
  | none => exact s
  | bearer env =>
    obtain ⟨v, hv, _⟩ := a
    have s' : secret env false w = .error e w' := s
    rw [hv] at s'
    cases s'
  | header name env =>
    obtain ⟨v, hv, _⟩ := a
    have s' : secret env true w = .error e w' := s
    rw [hv] at s'
    cases s'

/-- A failed step is determined by the declared authentication and the state it starts at: two `AuthStopped`s from
    the same state have the same error and the same final state. -/
theorem AuthStopped.unique {auth : DestinationAuth} {w w₁ w₂ : Void IO.RealWorld} {e₁ e₂ : IO.Error}
    (a : AuthStopped auth w e₁ w₁) (b : AuthStopped auth w e₂ w₂) : e₁ = e₂ ∧ w₁ = w₂ := by
  cases auth with
  | none => exact a.elim
  | bearer env =>
    have a' : secret env false w = .error e₁ w₁ := a
    have b' : secret env false w = .error e₂ w₂ := b
    rw [a'] at b'
    cases b'
    exact ⟨rfl, rfl⟩
  | header name env =>
    have a' : secret env true w = .error e₁ w₁ := a
    have b' : secret env true w = .error e₂ w₂ := b
    rw [a'] at b'
    cases b'
    exact ⟨rfl, rfl⟩

/-- The trace of the loop of `Config.load` is determined by the declared destinations and the starting state: two
    `AuthTrace`s over the same destinations from the same state have the same pairs and the same final state. -/
theorem AuthTrace.unique {l : List (String × Destination)} {w w₁ : Void IO.RealWorld}
    {a₁ : List (String × Option String)} (t₁ : AuthTrace l w a₁ w₁) :
    ∀ {a₂ : List (String × Option String)} {w₂ : Void IO.RealWorld}, AuthTrace l w a₂ w₂ → a₁ = a₂ ∧ w₁ = w₂ := by
  induction t₁ with
  | nil w =>
    intro a₂ w₂ t₂
    cases t₂
    exact ⟨rfl, rfl⟩
  | cons step tail ih =>
    intro a₂ w₂ t₂
    cases t₂ with
    | cons step' tail' =>
      obtain ⟨rfl, rfl⟩ := AuthRead.unique step step'
      obtain ⟨rfl, rfl⟩ := ih tail'
      exact ⟨rfl, rfl⟩

/-- A loop that stopped at one destination did not complete: if the steps for the destinations before `x` form an
    `AuthTrace` from `w` and the step for `x` failed from the state the trace left, there is no `AuthTrace` from `w`
    over a list that continues with `x`, whatever follows `x`. -/
theorem AuthTrace.not_stopped {before : List (String × Destination)} {w wm : Void IO.RealWorld}
    {added : List (String × Option String)} (t : AuthTrace before w added wm) :
    ∀ {x : String × Destination} {after : List (String × Destination)} {e : IO.Error} {w' : Void IO.RealWorld}
      {auth : List (String × Option String)} {w₁ : Void IO.RealWorld},
      AuthStopped x.2.auth wm e w' → ¬ AuthTrace (before ++ x :: after) w auth w₁ := by
  induction t with
  | nil w =>
    intro x after e w' auth w₁ s full
    cases full with
    | cons step tail => exact step.not_stopped s
  | cons step tail ih =>
    intro x after e w' auth w₁ s full
    rw [List.cons_append] at full
    cases full with
    | cons step' tail' =>
      obtain ⟨rfl, rfl⟩ := AuthRead.unique step step'
      exact ih s tail'

/-- The place at which the loop of `Config.load` stopped is determined by the declared destinations and the starting
    state: if one list of destinations splits in two ways into the destinations before one, that one and those after
    it, and in both the steps before form an `AuthTrace` from `w` and the step for that destination failed from the
    state the trace left, then the two splits, the pairs, the states, the error and the final state are the same. -/
theorem AuthTrace.stop_unique {before : List (String × Destination)} {w wm : Void IO.RealWorld}
    {added : List (String × Option String)} (t : AuthTrace before w added wm) :
    ∀ {x x' : String × Destination} {after before' after' : List (String × Destination)} {e e' : IO.Error}
      {w' w'' wm' : Void IO.RealWorld} {added' : List (String × Option String)},
      before ++ x :: after = before' ++ x' :: after' → AuthStopped x.2.auth wm e w' →
      AuthTrace before' w added' wm' → AuthStopped x'.2.auth wm' e' w'' →
      before = before' ∧ x = x' ∧ after = after' ∧ added = added' ∧ wm = wm' ∧ e = e' ∧ w' = w'' := by
  induction t with
  | nil w =>
    intro x x' after before' after' e e' w' w'' wm' added' hl s t' s'
    cases t' with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      obtain ⟨rfl, rfl⟩ := AuthStopped.unique s s'
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | cons step' tail' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hl
      obtain ⟨rfl, _⟩ := hl
      exact absurd s step'.not_stopped
  | cons step tail ih =>
    intro x x' after before' after' e e' w' w'' wm' added' hl s t' s'
    cases t' with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hl
      obtain ⟨rfl, _⟩ := hl
      exact absurd s' step.not_stopped
    | cons step' tail' =>
      simp only [List.cons_append, List.cons.injEq] at hl
      obtain ⟨rfl, hl⟩ := hl
      obtain ⟨rfl, rfl⟩ := AuthRead.unique step step'
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := ih hl s tail' s'
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The four places at which `Config.load` can end with an error: the loop over the declared destinations, or one of
    the three reads of the limits. -/
inductive Config.LoadStage where
  | destination
  | connectTimeout
  | maxTime
  | maxResponseBytes
  deriving DecidableEq

/-- The four cases of `Config.load_error_iff`, one per `Config.LoadStage`: from the starting state `w`, the load
    ended with the error `e` at the state `w'` at that stage. `destination`: the loop stopped at one declared
    destination (`AuthTrace` over those before it, then `AuthStopped`). The other three: the loop's steps form an
    `AuthTrace` over all declared destinations, and the actual `natEnv` failed on the first limit, on the second
    after the first returned, or on the third after the first two returned. -/
def Config.LoadFailedAt (destinations : List (String × Destination)) (w : Void IO.RealWorld) (e : IO.Error)
    (w' : Void IO.RealWorld) : Config.LoadStage → Prop
  | .destination => ∃ before x after, ∃ (added : List (String × Option String)) (wm : Void IO.RealWorld),
      destinations = before ++ x :: after ∧ AuthTrace before w added wm ∧ AuthStopped x.2.auth wm e w'
  | .connectTimeout => ∃ auth w1, AuthTrace destinations w auth w1 ∧
      natEnv "NYXIS_CALL_CONNECT_TIMEOUT" 3 w1 = .error e w'
  | .maxTime => ∃ auth w1, AuthTrace destinations w auth w1 ∧
      ∃ c w2, natEnv "NYXIS_CALL_CONNECT_TIMEOUT" 3 w1 = .ok c w2 ∧ natEnv "NYXIS_CALL_MAX_TIME" 10 w2 = .error e w'
  | .maxResponseBytes => ∃ auth w1, AuthTrace destinations w auth w1 ∧
      ∃ c w2, natEnv "NYXIS_CALL_CONNECT_TIMEOUT" 3 w1 = .ok c w2 ∧
        ∃ m w3, natEnv "NYXIS_CALL_MAX_TIME" 10 w2 = .ok m w3 ∧
          natEnv "NYXIS_CALL_MAX_RESPONSE_BYTES" 65536 w3 = .error e w'

/-- `Config.load_error_iff` by stage: the actual `Config.load` ends with the error `e` at the state `w'` exactly when
    it failed at one of the four stages (`Config.LoadFailedAt`). The right-hand side is that of
    `Config.load_error_iff`, with its disjunction written as the choice of a stage. -/
theorem Config.load_error_iff_stage (destinations : List (String × Destination)) (w w' : Void IO.RealWorld)
    (e : IO.Error) :
    Config.load destinations w = .error e w' ↔ ∃ stage, Config.LoadFailedAt destinations w e w' stage := by
  rw [Config.load_error_iff]
  constructor
  · rintro (h | ⟨auth, w1, ht, hc | ⟨c, w2, hc, hm | ⟨m, w3, hm, hr⟩⟩⟩)
    · exact ⟨.destination, h⟩
    · exact ⟨.connectTimeout, auth, w1, ht, hc⟩
    · exact ⟨.maxTime, auth, w1, ht, c, w2, hc, hm⟩
    · exact ⟨.maxResponseBytes, auth, w1, ht, c, w2, hc, m, w3, hm, hr⟩
  · rintro ⟨stage, h⟩
    cases stage with
    | destination => exact .inl h
    | connectTimeout =>
      obtain ⟨auth, w1, ht, hc⟩ := h
      exact .inr ⟨auth, w1, ht, .inl hc⟩
    | maxTime =>
      obtain ⟨auth, w1, ht, c, w2, hc, hm⟩ := h
      exact .inr ⟨auth, w1, ht, .inr ⟨c, w2, hc, .inl hm⟩⟩
    | maxResponseBytes =>
      obtain ⟨auth, w1, ht, c, w2, hc, m, w3, hm, hr⟩ := h
      exact .inr ⟨auth, w1, ht, .inr ⟨c, w2, hc, .inr ⟨m, w3, hm, hr⟩⟩⟩

/-- The cases of `Config.load_error_iff` exclude one another: the stage at which a load failed is determined by the
    declared destinations and the starting state. Two failures from the same state `w` (with any errors and final
    states) are at the same stage. With `AuthTrace.stop_unique`, a failure at the stage `destination` is also at one
    destination only. -/
theorem Config.loadFailedAt_unique {destinations : List (String × Destination)} {w w' w'' : Void IO.RealWorld}
    {e e' : IO.Error} {i j : Config.LoadStage} (hi : Config.LoadFailedAt destinations w e w' i)
    (hj : Config.LoadFailedAt destinations w e' w'' j) : i = j := by
  have stop : ∀ {e₁ : IO.Error} {v : Void IO.RealWorld}, Config.LoadFailedAt destinations w e₁ v .destination →
      ∀ {auth : List (String × Option String)} {w1 : Void IO.RealWorld}, ¬ AuthTrace destinations w auth w1 := by
    rintro e₁ v ⟨before, x, after, added, wm, rfl, t, s⟩ auth w1 full
    exact t.not_stopped s full
  cases i <;> cases j <;> first
    | rfl
    | (exfalso
       first
         | (obtain ⟨_, _, t, _⟩ := hj
            exact stop hi t)
         | (obtain ⟨_, _, t, _⟩ := hi
            exact stop hj t))
    | (exfalso
       obtain ⟨_, _, t, h⟩ := hi
       obtain ⟨_, _, t', h'⟩ := hj
       obtain ⟨_, rfl⟩ := t.unique t'
       first
         | (obtain ⟨_, _, hc, h'⟩ := h'
            rw [h] at hc
            cases hc)
         | (obtain ⟨_, _, hc, h⟩ := h
            rw [h'] at hc
            cases hc)
         | (obtain ⟨_, _, hc, h⟩ := h
            obtain ⟨_, _, hc', h'⟩ := h'
            rw [hc] at hc'
            cases hc'
            first
              | (obtain ⟨_, _, hm, _⟩ := h'
                 rw [h] at hm
                 cases hm)
              | (obtain ⟨_, _, hm, _⟩ := h
                 rw [h'] at hm
                 cases hm)))

/-- `finish_success` with its converse: the actual `finish` returns `r` at the state `w'` exactly when the state is
    unchanged, curl's exit code is 0, the output is within the size limit, `splitOutput` reads a status and a text
    from it, and `r` is `called value` for a 2xx status whose text `Json.parse` reads as a JSON that `decode`
    turns into `value`, or `calledError` of the status and the text for any other status. `finish` calls nothing
    outside Lean, so the right-hand side holds no equation of a call. -/
theorem finish_ok_iff (config : Config) (response : Cedar.Validation.CedarType) (code : UInt32) (output : String)
    (w w' : Void IO.RealWorld) (r : Authz.ExternalResult) :
    finish config response code output w = .ok r w' ↔
      w' = w ∧ code = 0 ∧ output.utf8ByteSize ≤ config.maxResponseBytes + 16 ∧
        ∃ status text, splitOutput output = some (status, text) ∧
          ((200 ≤ status ∧ status < 300 ∧ ∃ json value, Json.parse text = .ok json ∧
              decode response json = some value ∧ r = .called value) ∨
            (¬(200 ≤ status ∧ status < 300) ∧ r = .calledError status text)) := by
  refine ⟨finish_success config response code output w w' r, ?_⟩
  rintro ⟨rfl, rfl, hsize, status, text, hsplit, hr⟩
  unfold finish
  rcases hr with ⟨h1, h2, json, value, hp, hd, rfl⟩ | ⟨hs, rfl⟩
  · have hs : (decide (200 ≤ status) && decide (status < 300)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h1, h2⟩
    simp only [beq_self_eq_true, hsize, hsplit, hs, hp, hd, ↓reduceIte]
    rfl
  · have hs' : (decide (200 ≤ status) && decide (status < 300)) = false := by
      apply Bool.eq_false_iff.mpr
      intro hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      exact hs hb
    simp only [beq_self_eq_true, hsize, hsplit, hs', Bool.false_eq_true, ↓reduceIte]
    rfl

/-- `finish_error` with the checks that had passed, and its converse: the actual `finish` ends with the error `e` at
    the state `w'` exactly when the state is unchanged and one of four holds — curl's exit code was not 0; it was 0
    and the output was over the size limit; it was 0, the output was within the limit and `splitOutput` could not
    read a status from it; or it was 0, the output was within the limit, the status read was 2xx and the text is not
    a JSON that `decode` turns into a value of the declared type — each with its fixed error. The third and fourth
    cases say that the output passed the size check, which `finish_error` leaves out. -/
theorem finish_error_iff (config : Config) (response : Cedar.Validation.CedarType) (code : UInt32) (output : String)
    (w w' : Void IO.RealWorld) (e : IO.Error) :
    finish config response code output w = .error e w' ↔
      w' = w ∧
        ((code ≠ 0 ∧ e = IO.userError "call request failed") ∨
         (code = 0 ∧ ¬ output.utf8ByteSize ≤ config.maxResponseBytes + 16 ∧
            e = IO.userError "call response too large") ∨
         (code = 0 ∧ output.utf8ByteSize ≤ config.maxResponseBytes + 16 ∧ splitOutput output = none ∧
            e = IO.userError "call response unreadable") ∨
         (code = 0 ∧ output.utf8ByteSize ≤ config.maxResponseBytes + 16 ∧
            ∃ status text, splitOutput output = some (status, text) ∧ 200 ≤ status ∧ status < 300 ∧
              e = invalidResponse ∧ ∀ json, Json.parse text = .ok json → decode response json = none)) := by
  constructor
  · intro h
    unfold finish at h
    dsimp only at h
    split at h
    case isFalse hc =>
      obtain ⟨rfl, rfl⟩ := IOTrace.throw_bind_error h
      exact ⟨rfl, .inl ⟨by simpa using hc, rfl⟩⟩
    case isTrue hc =>
    have hc' : code = 0 := by simpa using hc
    split at h
    case isFalse hsize =>
      obtain ⟨rfl, rfl⟩ := IOTrace.throw_bind_error h
      exact ⟨rfl, .inr (.inl ⟨hc', hsize, rfl⟩)⟩
    case isTrue hsize =>
    rcases hsplit : splitOutput output with _ | ⟨status, text⟩
    · rw [hsplit] at h
      obtain ⟨rfl, rfl⟩ := IOTrace.throw_error h
      exact ⟨rfl, .inr (.inr (.inl ⟨hc', hsize, rfl, rfl⟩))⟩
    rw [hsplit] at h
    dsimp only at h
    by_cases hs : (decide (200 ≤ status) && decide (status < 300)) = true
    · simp only [hs, ↓reduceIte] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      rcases hp : Json.parse text with m | json
      · rw [hp] at h
        obtain ⟨rfl, rfl⟩ := IOTrace.throw_error h
        exact ⟨rfl, .inr (.inr (.inr ⟨hc', hsize, status, text, rfl, hs.1, hs.2, rfl,
          fun _ hj => by rw [hp] at hj; cases hj⟩))⟩
      rw [hp] at h
      dsimp only at h
      rcases hd : decode response json with _ | value
      · rw [hd] at h
        obtain ⟨rfl, rfl⟩ := IOTrace.throw_error h
        exact ⟨rfl, .inr (.inr (.inr ⟨hc', hsize, status, text, rfl, hs.1, hs.2, rfl,
          fun _ hj => by rw [hp] at hj; cases hj; exact hd⟩))⟩
      rw [hd] at h
      change EST.Out.ok _ _ = EST.Out.error _ _ at h
      cases h
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
      change EST.Out.ok _ _ = EST.Out.error _ _ at h
      cases h
  · rintro ⟨rfl, hcase⟩
    unfold finish
    rcases hcase with ⟨hne, rfl⟩ | ⟨rfl, hsize, rfl⟩ | ⟨rfl, hsize, hsplit, rfl⟩ |
      ⟨rfl, hsize, status, text, hsplit, h1, h2, rfl, hdec⟩
    · have hb : (code == 0) = false := by simpa using hne
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rfl
    · simp only [beq_self_eq_true, hsize, ↓reduceIte]
      rfl
    · simp only [beq_self_eq_true, hsize, hsplit, ↓reduceIte]
      rfl
    · have hs : (decide (200 ≤ status) && decide (status < 300)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h1, h2⟩
      rcases hp : Json.parse text with m | json
      · simp only [beq_self_eq_true, hsize, hsplit, hs, hp, ↓reduceIte]
        rfl
      · have hd := hdec json hp
        simp only [beq_self_eq_true, hsize, hsplit, hs, hp, hd, ↓reduceIte]
        rfl

/-- A transfer that failed as `TransferFailed` says is a failure of the one run of curl followed by the actual
    `finish`. -/
private theorem transfer_error_of {config : Config} {timeout : Option Nat} {response : Cedar.Validation.CedarType}
    {url : String} {method : CallMethod} {content? : Option (String × String)} {headers : List String}
    {wm w' : Void IO.RealWorld} {e : IO.Error}
    (h : TransferFailed config timeout response url method content? headers wm w' e) :
    ((CurlStdin.run (arguments config.connectTimeout (limit timeout config.maxTime) config.maxResponseBytes)
        (configTextWith url method content? headers) >>= fun x =>
      finish config response x.fst x.snd) : IO Authz.ExternalResult) wm = .error e w' := by
  unfold TransferFailed at h
  rcases h with hrun | ⟨code, output, hrun, hfin⟩
  · exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hrun)
  · exact (IOTrace.bind_of_ok hrun).trans hfin

/-- Once the destination, the URL and the body have passed their checks, the actual `call` is the reading of the
    process counter and the check of the key, which stops with the fixed error if the key does not pass (for a
    destination that declares an idempotency header), followed by the one run of curl and the actual `finish`. -/
private theorem call_keyed (config : Config) (requestId destination : String) (method : CallMethod) (url : String)
    (body? : Option (List (Column × Cell))) (timeout : Option Nat) (response : Cedar.Validation.CedarType)
    (w : Void IO.RealWorld) (auth : Option String) (content? : Option (String × String))
    (ha : config.auth.lookup destination = some auth) (hurl : isHttpsUrl url = true)
    (hc : (body? = none ∧ content? = none) ∨ ∃ fields content, body? = some fields ∧
      encodeFields (config.bodyOf destination) fields = some content ∧ content? = some content) :
    call config requestId destination method url body? timeout response w =
      (match config.idempotencyOf destination with
        | none =>
          (CurlStdin.run (arguments config.connectTimeout (limit timeout config.maxTime) config.maxResponseBytes)
            (configTextWith url method content? (auth.toList ++ [])) >>= fun x =>
              finish config response x.fst x.snd : IO Authz.ExternalResult)
        | some name =>
          ((config.sequence.modifyGet (fun n => (n, n + 1)) : IO Nat) >>= fun n =>
            if validKey s!"{requestId}-s{n}" = true then
              CurlStdin.run (arguments config.connectTimeout (limit timeout config.maxTime) config.maxResponseBytes)
                (configTextWith url method content?
                  (auth.toList ++ [idempotencyLine name s!"{requestId}-s{n}"])) >>= fun x =>
                finish config response x.fst x.snd
            else throw (IO.userError "call idempotency key invalid"))) w := by
  unfold call
  rw [ha]
  dsimp only
  split
  case isFalse hn => exact absurd hurl hn
  case isTrue =>
  rcases hc with ⟨rfl, rfl⟩ | ⟨fields, content, rfl, he, rfl⟩
  · cases config.idempotencyOf destination <;> rfl
  · dsimp only
    rw [he]
    cases config.idempotencyOf destination <;> rfl

/-- `call_success` with its converse: the actual `call` returns `r` at the state `w'` exactly when the right-hand
    side of `call_success` holds. So a configured destination, a URL that passes `Db.isHttpsUrl`, no body or a body
    that `encodeFields` encodes, the one reading of the process counter with a key that passes `validKey` (for a
    destination that declares an idempotency header; otherwise nothing runs before curl), and one run of
    `CurlStdin.run` from the state reached so far, with the fixed `arguments` and that `configTextWith`, which exits
    with code 0 with an output that the actual `finish` accepts, are a successful `call` with that result, ending in
    the state curl left. The calls of
    `ST.Ref.modifyGet` and `CurlStdin.run` stay as equations: nothing is said about the counter or about curl. -/
theorem call_ok_iff (config : Config) (requestId destination : String) (method : CallMethod) (url : String)
    (body? : Option (List (Column × Cell))) (timeout : Option Nat) (response : Cedar.Validation.CedarType)
    (w w' : Void IO.RealWorld) (r : Authz.ExternalResult) :
    call config requestId destination method url body? timeout response w = .ok r w' ↔
      ∃ auth content? idempotency wm output status text,
        config.auth.lookup destination = some auth ∧ isHttpsUrl url = true ∧
        ((body? = none ∧ content? = none) ∨ ∃ fields content, body? = some fields ∧
          encodeFields (config.bodyOf destination) fields = some content ∧ content? = some content) ∧
        ((config.idempotencyOf destination = none ∧ idempotency = [] ∧ wm = w) ∨
          ∃ name n, config.idempotencyOf destination = some name ∧
            (config.sequence.modifyGet (fun n => (n, n + 1)) : IO Nat) w = .ok n wm ∧
            validKey s!"{requestId}-s{n}" = true ∧ idempotency = [idempotencyLine name s!"{requestId}-s{n}"]) ∧
        CurlStdin.run (arguments config.connectTimeout (limit timeout config.maxTime) config.maxResponseBytes)
          (configTextWith url method content? (auth.toList ++ idempotency)) wm = .ok (0, output) w' ∧
        output.utf8ByteSize ≤ config.maxResponseBytes + 16 ∧ splitOutput output = some (status, text) ∧
        ((200 ≤ status ∧ status < 300 ∧ ∃ json value, Json.parse text = .ok json ∧
            decode response json = some value ∧ r = .called value) ∨
          (¬(200 ≤ status ∧ status < 300) ∧ r = .calledError status text)) := by
  refine ⟨call_success config requestId destination method url body? timeout response w w' r, ?_⟩
  rintro ⟨auth, content?, idempotency, wm, output, status, text, ha, hurl, hc, hidem, hrun, hsize, hsplit, hr⟩
  have hfin : finish config response 0 output w' = .ok r w' :=
    (finish_ok_iff config response 0 output w' w' r).mpr ⟨rfl, rfl, hsize, status, text, hsplit, hr⟩
  rw [call_keyed config requestId destination method url body? timeout response w auth content? ha hurl hc]
  rcases hidem with ⟨hi, rfl, rfl⟩ | ⟨name, n, hi, hn, hk, rfl⟩
  · rw [hi]
    exact (IOTrace.bind_of_ok hrun).trans hfin
  · rw [hi]
    refine (IOTrace.bind_of_ok hn).trans ?_
    simp only [hk, ↓reduceIte]
    exact (IOTrace.bind_of_ok hrun).trans hfin

/-- `call_error` with the checks that had passed, and its converse: the actual `call` ends with the error `e` at the
    state `w'` exactly when one of four holds. (1) The destination has no configured authentication entry. (2) It has
    one and the URL did not pass `Db.isHttpsUrl`. (3) It has one, the URL passed and the call's body could not be
    encoded in the destination's declared format (a case that does not arise: `encodeFields_ne_none`). In these three
    the error is fixed and the IO state is unchanged.
    (4) All three checks passed and the call stopped as `CallStopped` says (the counter's reading failed, the key did
    not pass `validKey`, the one run of curl failed, or the actual `finish` rejected its exit code or output). The
    second and third cases say that the destination is configured, and the third that the URL passed its check,
    which `call_error` leaves out. The calls of `ST.Ref.modifyGet`, `CurlStdin.run` and `finish` inside `CallStopped`
    stay as equations (`finish_error_iff` says when the last one holds). -/
theorem call_error_iff (config : Config) (requestId destination : String) (method : CallMethod) (url : String)
    (body? : Option (List (Column × Cell))) (timeout : Option Nat) (response : Cedar.Validation.CedarType)
    (w w' : Void IO.RealWorld) (e : IO.Error) :
    call config requestId destination method url body? timeout response w = .error e w' ↔
      (w' = w ∧ config.auth.lookup destination = none ∧
        e = IO.userError "external destination is not configured") ∨
      (w' = w ∧ (∃ auth, config.auth.lookup destination = some auth) ∧ isHttpsUrl url = false ∧
        e = IO.userError "call url invalid") ∨
      (w' = w ∧ (∃ auth, config.auth.lookup destination = some auth) ∧ isHttpsUrl url = true ∧
        ∃ fields, body? = some fields ∧ encodeFields (config.bodyOf destination) fields = none ∧
          e = IO.userError "call body cannot be encoded") ∨
      (∃ auth content?, config.auth.lookup destination = some auth ∧ isHttpsUrl url = true ∧
        ((body? = none ∧ content? = none) ∨ ∃ fields content, body? = some fields ∧
          encodeFields (config.bodyOf destination) fields = some content ∧ content? = some content) ∧
        CallStopped config requestId destination method url timeout response auth content? w w' e) := by
  constructor
  · intro h
    have h0 := h
    have key : config.auth.lookup destination = none ∨ ∃ auth, config.auth.lookup destination = some auth := by
      rcases hx : config.auth.lookup destination with _ | a
      · exact .inl rfl
      · exact .inr ⟨a, rfl⟩
    rcases key with ha | ⟨auth, ha⟩
    · unfold call at h
      rw [ha] at h
      obtain ⟨rfl, rfl⟩ := IOTrace.throw_error h
      exact .inl ⟨rfl, ha, rfl⟩
    unfold call at h
    rw [ha] at h
    dsimp only at h
    split at h
    case isFalse hurl =>
      obtain ⟨rfl, rfl⟩ := IOTrace.throw_bind_error h
      exact .inr (.inl ⟨rfl, ⟨auth, ha⟩, Bool.eq_false_iff.mpr hurl, rfl⟩)
    case isTrue hurl =>
      rcases call_error config requestId destination method url body? timeout response w w' e h0 with
        ⟨_, ha', _⟩ | ⟨_, hu, _⟩ | ⟨hw, fields, hb, henc, he⟩ | h4
      · rw [ha] at ha'; cases ha'
      · rw [hurl] at hu; cases hu
      · exact .inr (.inr (.inl ⟨hw, ⟨auth, ha⟩, hurl, fields, hb, henc, he⟩))
      · exact .inr (.inr (.inr h4))
  · rintro (⟨rfl, ha, rfl⟩ | ⟨rfl, ⟨auth, ha⟩, hu, rfl⟩ | ⟨rfl, ⟨auth, ha⟩, hurl, fields, rfl, henc, rfl⟩ |
      ⟨auth, content?, ha, hurl, hc, hstop⟩)
    · unfold call
      rw [ha]
      rfl
    · unfold call
      rw [ha]
      dsimp only
      simp only [hu, Bool.false_eq_true, ↓reduceIte]
      rfl
    · unfold call
      rw [ha]
      dsimp only
      simp only [hurl, ↓reduceIte, henc]
      rfl
    · rw [call_keyed config requestId destination method url body? timeout response w auth content? ha hurl hc]
      unfold CallStopped at hstop
      rcases hstop with ⟨hi, ht⟩ | ⟨name, hi, hn | ⟨n, wm, hn, ⟨hk, rfl, rfl⟩ | ⟨hk, ht⟩⟩⟩
      · rw [hi]
        exact transfer_error_of ht
      · rw [hi]
        exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hn)
      · rw [hi]
        refine (IOTrace.bind_of_ok hn).trans ?_
        simp only [hk, Bool.false_eq_true, ↓reduceIte]
        rfl
      · rw [hi]
        refine (IOTrace.bind_of_ok hn).trans ?_
        simp only [hk, ↓reduceIte]
        exact transfer_error_of ht

/-! ## Reading a form-encoded body back

`percentEncode` can be undone, and the text of a form-encoded body determines the pairs it was built from. The reader
`percentDecode` is a definition used only to state this; nyxis never runs it (the destination reads the body). Nothing
is assumed about curl or the destination. -/

/-- The value of a hexadecimal digit as `percentEncode` writes it (`0`–`9`, `A`–`F`); any other character gives 0.
    Used only by `percentDecode`. -/
def hexDigitValue (c : Char) : Nat := "0123456789ABCDEF".toList.idxOf c % 16

/-- A reader of percent-encoded text: `%` followed by two characters gives the byte those two hexadecimal digits name,
    and any other character, including a `%` not followed by two characters, gives its own code (modulo 256;
    `percentEncode` writes ASCII only). Used only to state `percentEncode_decode`. -/
def percentDecode : List Char → List UInt8
  | '%' :: hi :: lo :: rest => UInt8.ofNat (hexDigitValue hi * 16 + hexDigitValue lo) :: percentDecode rest
  | c :: rest => UInt8.ofNat c.toNat :: percentDecode rest
  | [] => []

private theorem percentDecode_plain (c : Char) (rest : List Char) (hc : c ≠ '%') :
    percentDecode (c :: rest) = UInt8.ofNat c.toNat :: percentDecode rest := by
  rw [percentDecode.eq_def]
  split
  · rename_i h; injection h with h _; exact absurd h hc
  · rename_i h; injection h with h1 h2; subst h1; subst h2; rfl
  · rename_i h; cases h

private theorem hexDigitValue_at :
    ∀ k : Fin 16, hexDigitValue ("0123456789ABCDEF".toList.getD k.val '0') = k.val := by
  set_option maxRecDepth 100000 in decide

private theorem percentDecode_piece (b : UInt8) (rest : List Char) :
    percentDecode ((let c := Char.ofNat b.toNat
      if b < 128 && (c.isAlphanum || c == '-' || c == '.' || c == '_' || c == '~') then c.toString
      else String.ofList ['%', "0123456789ABCDEF".toList.getD (b / 16).toNat '0',
        "0123456789ABCDEF".toList.getD (b % 16).toNat '0']).toList ++ rest) = b :: percentDecode rest := by
  dsimp only
  split
  · rename_i hb
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
    have hne : Char.ofNat b.toNat ≠ '%' := by
      intro h
      rw [h] at hb
      exact absurd hb.2 (by decide)
    have hlt : b.toNat < 128 := UInt8.lt_iff_toNat_lt.mp hb.1
    have hval : (Char.ofNat b.toNat).toNat = b.toNat := by
      have : b.toNat.isValidChar := Or.inl (by omega)
      simp [Char.ofNat, this, Char.toNat, Char.ofNatAux]
    simp only [Char.toString, String.toList_singleton, List.cons_append, List.nil_append]
    rw [percentDecode_plain _ _ hne, hval, UInt8.ofNat_toNat]
  · simp only [String.toList_ofList, List.cons_append, List.nil_append]
    rw [percentDecode]
    have h1 : (b / 16).toNat < 16 := by
      rw [UInt8.toNat_div]; have := b.toNat_lt; simp at this ⊢; omega
    have h2 : (b % 16).toNat < 16 := by
      rw [UInt8.toNat_mod]; simp; omega
    have e1 : hexDigitValue ("0123456789ABCDEF".toList.getD (b / 16).toNat '0') = (b / 16).toNat :=
      hexDigitValue_at ⟨_, h1⟩
    have e2 : hexDigitValue ("0123456789ABCDEF".toList.getD (b % 16).toNat '0') = (b % 16).toNat :=
      hexDigitValue_at ⟨_, h2⟩
    rw [e1, e2]
    congr 1
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_div, UInt8.toNat_mod]
    have := b.toNat_lt
    simp
    omega

/-- Reading the text `percentEncode` writes gives back the UTF-8 bytes of the input, whatever the input is. -/
theorem percentEncode_decode (s : String) : percentDecode (percentEncode s).toList = s.toUTF8.toList := by
  simp only [percentEncode, String.toList_join, List.flatMap_map]
  generalize s.toUTF8.toList = bytes
  induction bytes with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatMap_cons]
    refine (percentDecode_piece b _).trans ?_
    exact congrArg _ ih

private theorem byteArray_toList_loop (bs : ByteArray) : ∀ (n i : Nat) (r : List UInt8), bs.size - i = n →
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  intro n
  have hsz : bs.data.toList.length = bs.size := rfl
  induction n with
  | zero =>
    intro i r h
    rw [ByteArray.toList.loop]
    have hi : ¬ i < bs.size := by omega
    have hd : bs.data.toList.drop i = [] := List.drop_eq_nil_of_le (by rw [hsz]; omega)
    simp only [hi, ↓reduceIte, hd, List.append_nil]
  | succ n ih =>
    intro i r h
    rw [ByteArray.toList.loop]
    have hi : i < bs.size := by omega
    have hl : i < bs.data.toList.length := by rw [hsz]; exact hi
    simp only [hi, ↓reduceIte]
    rw [ih (i + 1) _ (by omega), List.drop_eq_getElem_cons hl, List.reverse_cons, List.append_assoc]
    have hg : bs.get! i = bs.data.toList[i] := by
      show bs.data[i]! = _
      rw [getElem!_pos bs.data i hi]
      rfl
    rw [hg]
    rfl

private theorem byteArray_toList (bs : ByteArray) : bs.toList = bs.data.toList := by
  rw [ByteArray.toList, byteArray_toList_loop bs _ 0 [] rfl]; simp

/-- `percentEncode` loses nothing: two strings with the same encoding are the same string. -/
theorem percentEncode_injective (s t : String) (h : percentEncode s = percentEncode t) : s = t := by
  have hb : s.toUTF8.toList = t.toUTF8.toList := by
    rw [← percentEncode_decode, ← percentEncode_decode, h]
  rw [byteArray_toList, byteArray_toList] at hb
  have : s.toUTF8 = t.toUTF8 := by
    cases hs : s.toUTF8; cases ht : t.toUTF8
    rw [hs, ht] at hb
    simp only [Array.toList_inj] at hb
    rw [hb]
  exact String.toByteArray_inj.mp this

/-- Two lists that agree after a prefix free of `c`, each continuing with nothing or with `c`, have the same prefix and
    the same continuation. -/
private theorem prefix_unique (c : Char) : ∀ (a b x y : List Char), c ∉ a → c ∉ b →
    (x = [] ∨ ∃ x', x = c :: x') → (y = [] ∨ ∃ y', y = c :: y') → a ++ x = b ++ y → a = b ∧ x = y := by
  intro a
  induction a with
  | nil =>
    intro b x y _ hb hx hy h
    cases b with
    | nil => exact ⟨rfl, h⟩
    | cons d ds =>
      rcases hx with rfl | ⟨x', rfl⟩
      · cases h
      · simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        exact absurd (h.1 ▸ List.mem_cons_self) hb
  | cons e es ih =>
    intro b x y ha hb hx hy h
    cases b with
    | nil =>
      rcases hy with rfl | ⟨y', rfl⟩
      · cases h
      · simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        exact absurd (h.1 ▸ List.mem_cons_self) ha
    | cons d ds =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := ih ds x y (fun m => ha (List.mem_cons_of_mem _ m))
        (fun m => hb (List.mem_cons_of_mem _ m)) hx hy h.2
      exact ⟨by rw [h.1], rfl⟩

/-- The characters of `"&".intercalate` of a non-empty list: the first string, then each further string after `&`. -/
private theorem intercalate_amp_toList (t : String) (ts : List String) :
    ("&".intercalate (t :: ts)).toList = t.toList ++ ts.flatMap fun u => '&' :: u.toList := by
  induction ts generalizing t with
  | nil => simp [String.intercalate_singleton]
  | cons u us ih =>
    rw [String.intercalate_cons_cons, String.toList_append, String.toList_append, ih u]
    simp

private theorem amp_parts_head (l : List String) : (l.flatMap fun u => '&' :: u.toList) = [] ∨
    ∃ x', (l.flatMap fun u => '&' :: u.toList) = '&' :: x' := by
  cases l with
  | nil => exact .inl rfl
  | cons v vs => exact .inr ⟨v.toList ++ vs.flatMap fun u => '&' :: u.toList, by simp⟩

private theorem amp_parts_injective : ∀ (l m : List String),
    (∀ t ∈ l, '&' ∉ t.toList) → (∀ t ∈ m, '&' ∉ t.toList) →
    (l.flatMap fun u => '&' :: u.toList) = (m.flatMap fun u => '&' :: u.toList) → l = m := by
  intro l
  induction l with
  | nil =>
    intro m _ _ h
    cases m with
    | nil => rfl
    | cons u us => simp at h
  | cons t ts ih =>
    intro m hl hm h
    cases m with
    | nil => simp at h
    | cons u us =>
      simp only [List.flatMap_cons, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := prefix_unique '&' _ _ _ _ (hl t List.mem_cons_self) (hm u List.mem_cons_self)
        (amp_parts_head ts) (amp_parts_head us) h
      rw [String.toList_inj.mp h1, ih us (fun v hv => hl v (List.mem_cons_of_mem _ hv))
        (fun v hv => hm v (List.mem_cons_of_mem _ hv)) h2]

/-- Joining with `&` loses nothing when no string holds `&` and none is empty: the joined text determines the list. -/
private theorem intercalate_amp_injective (l m : List String) (hl : ∀ t ∈ l, '&' ∉ t.toList ∧ t ≠ "")
    (hm : ∀ t ∈ m, '&' ∉ t.toList ∧ t ≠ "") (h : "&".intercalate l = "&".intercalate m) : l = m := by
  have empty : ∀ (t : String) (ts : List String), t ≠ "" → "&".intercalate (t :: ts) ≠ "" := by
    intro t ts ht hc
    have := congrArg String.toList hc
    rw [intercalate_amp_toList] at this
    simp only [String.toList_empty, List.append_eq_nil_iff, String.toList_eq_nil_iff] at this
    exact ht this.1
  cases l with
  | nil =>
    cases m with
    | nil => rfl
    | cons u us => exact absurd h.symm (empty u us (hm u List.mem_cons_self).2)
  | cons t ts =>
    cases m with
    | nil => exact absurd h (empty t ts (hl t List.mem_cons_self).2)
    | cons u us =>
      have h := congrArg String.toList h
      rw [intercalate_amp_toList, intercalate_amp_toList] at h
      obtain ⟨h1, h2⟩ := prefix_unique '&' _ _ _ _ (hl t List.mem_cons_self).1 (hm u List.mem_cons_self).1
        (amp_parts_head ts) (amp_parts_head us) h
      rw [String.toList_inj.mp h1, amp_parts_injective ts us
        (fun v hv => (hl v (List.mem_cons_of_mem _ hv)).1)
        (fun v hv => (hm v (List.mem_cons_of_mem _ hv)).1) h2]

private theorem percentEncode_no_sep (s : String) :
    '&' ∉ (percentEncode s).toList ∧ '=' ∉ (percentEncode s).toList :=
  ⟨fun h => by rcases percentEncode_chars s _ h with h | h | h | h | h | h <;> revert h <;> decide,
   fun h => by rcases percentEncode_chars s _ h with h | h | h | h | h | h <;> revert h <;> decide⟩

/-- The text of a form-encoded body determines its pairs: two lists of pairs written the way `formOfJson` writes them
    (each name and each value through `percentEncode`, `=` between them, `&` between pairs) give the same text only
    when they are the same list, in the same order. -/
theorem formText_injective (p q : List (String × String))
    (h : "&".intercalate (p.map fun (k, v) => percentEncode k ++ "=" ++ percentEncode v) =
      "&".intercalate (q.map fun (k, v) => percentEncode k ++ "=" ++ percentEncode v)) : p = q := by
  have part : ∀ (l : List (String × String)),
      ∀ t ∈ l.map (fun (k, v) => percentEncode k ++ "=" ++ percentEncode v), '&' ∉ t.toList ∧ t ≠ "" := by
    intro l t ht
    simp only [List.mem_map] at ht
    obtain ⟨⟨k, v⟩, _, rfl⟩ := ht
    refine ⟨?_, ?_⟩
    · simp only [String.toList_append, List.mem_append, not_or]
      exact ⟨⟨(percentEncode_no_sep k).1, by decide⟩, (percentEncode_no_sep v).1⟩
    · intro hc
      have := congrArg String.toList hc
      simp at this
  have hmap := intercalate_amp_injective _ _ (part p) (part q) h
  refine (List.map_inj_right ?_).mp hmap
  rintro ⟨k, v⟩ ⟨k', v'⟩ he
  have he := congrArg String.toList he
  simp only [String.toList_append, List.append_assoc] at he
  obtain ⟨h1, h2⟩ := prefix_unique '=' _ _ _ _ (percentEncode_no_sep k).2 (percentEncode_no_sep k').2
    (.inr ⟨_, rfl⟩) (.inr ⟨_, rfl⟩) he
  simp only [List.cons.injEq, true_and] at h2
  rw [percentEncode_injective k k' (String.toList_inj.mp h1), percentEncode_injective v v' (String.toList_inj.mp h2)]

/-- Two JSON objects that `formOfJson` writes as the same text have the same pairs, in the same order. The converse is
    `formOfJson_obj`. That the pairs determine the object is false: for example `formPairs` writes a key `a[b]` and a
    nested object under `a` with key `b` as the same name, and `null` and the empty string as the same value. -/
theorem formOfJson_pairs (kvs kvs' : List (String × Json))
    (h : formOfJson (.obj kvs) = formOfJson (.obj kvs')) :
    ((Json.fieldsOf kvs).map fun (k, v) => formPairs k v).flatten =
      ((Json.fieldsOf kvs').map fun (k, v) => formPairs k v).flatten := by
  rw [formOfJson_obj, formOfJson_obj] at h
  exact formText_injective _ _ (Option.some.inj h)

/-- The one reading of the process counter in `call` (`ST.Ref.modifyGet` on the configuration's reference, the
    equation that `CallStopped` and `call_ok_iff` hold) does not end with an error, from any IO state: it is an
    action of `BaseIO` (`IOTrace.baseIO_ne_error`). So the case of `CallStopped` in which that reading failed holds
    of no run. Says nothing about the value read. -/
theorem sequence_ne_error (config : Config) (w w' : Void IO.RealWorld) (e : IO.Error) :
    (config.sequence.modifyGet (fun n => (n, n + 1)) : IO Nat) w ≠ .error e w' :=
  IOTrace.baseIO_ne_error _ w w' e

end Nyxis.Internal.CallSend
