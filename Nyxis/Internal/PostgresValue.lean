import Nyxis.Db
import Nyxis.Internal.Json
import Std.Data.String.ToInt
import Cedar.Thm.Data.Set
import Cedar.Thm.Data.Map
import Cedar.Thm.Data.LT

/-! The internal JSONB cell format for application Cedar values. This is neither SQL execution nor authorization. Stores
scalars (the primitives `Bool` / `Long` / `String` / entity references, and the extension values `decimal` / `datetime`
/ `duration`), sets of scalars, and records with scalar attributes. Nested sets and records (sets of sets, records
containing sets), `ipaddr`, and sets and records that are not in canonical form (unsorted or with duplicates) are
rejected. The type tag keeps strings distinct from entity references, and integers
distinct from extension values (`decodeScalar_scalarFields`: the written array is read back as the same value).
PostgreSQL JSONB cannot store NUL, so it is rejected. Errors are never computed from the
input: an error of `encode` is one fixed text (`encode_error_text`), and an error of `decode` is that text or the one
it returns when `Json.parse` rejects the stored text (`decode_error_text`). The JSON text is written by `Json.compress`
and read by `Json.parse`, nyxis's own (`Nyxis.Internal.Json`), so the text `encode` returns is decoded to the same
value with no premise (`decode_encode`).

Format (JSON array): `["bool", b]` / `["int", "decimal digits"]` / `["string", s]` /
`["entity", [namespace…], type name, ID]` / `["decimal", "decimal digits of the internal representation"]` /
`["datetime", "milliseconds since the epoch"]` / `["duration", "milliseconds"]` / `["set", [scalar…]]` /
`["record", [[attribute name, scalar]…]]`. All integer kinds use canonical signed 64-bit decimal notation.
-/
namespace Nyxis.Internal.PostgresValue
open Cedar.Spec

private def invalid : Except String α := .error "Unsupported or invalid PostgreSQL cell"

private def text (s : String) : Except String Json :=
  if s.contains '\x00' then invalid else .ok (.str s)

/-- Canonical decimal notation of a signed 64-bit integer. -/
private def int64Text (i : Int64) : Json := .str (toString i.toInt)

/-- The elements of the tagged array for a scalar value (primitives and extension values). Sets, records and `ipaddr`
are rejected. -/
def scalarFields (value : Value) : Except String (Array Json) :=
  match value with
  | .prim (.bool b) => pure #[.str "bool", .bool b]
  | .prim (.int i) => pure #[.str "int", int64Text i]
  | .prim (.string s) => do pure #[.str "string", ← text s]
  | .prim (.entityUID uid) => do
    let path ← uid.ty.path.toArray.mapM text
    pure #[.str "entity", .arr path, ← text uid.ty.id, ← text uid.eid]
  | .ext (.decimal d) => pure #[.str "decimal", int64Text d]
  | .ext (.datetime dt) => pure #[.str "datetime", int64Text dt.val]
  | .ext (.duration du) => pure #[.str "duration", int64Text du.val]
  | _ => invalid

/-- The JSON of a scalar value (a set element or a record attribute value). -/
def scalar (value : Value) : Except String Json := do
  return .arr (← scalarFields value)

/-- The elements of the tagged array for a whole cell. Elements of sets and records are limited to scalars. Sets and
    records are limited to the canonical form (the form of `Set.make` / `Map.make`: sorted, without duplicates). A
    value that is unsorted or has duplicates (possible when built directly with `Set.mk` / `Map.mk`) is rejected
    (`fields_ok_iff`). The reason for the design: decoding returns `Set.make` / `Map.make` of what it reads
    (`decode_ok_iff`); that such a value is well formed is cedar-lean's `Set.make_wf` / `Map.make_wf` and is not
    stated here. -/
def fields (value : Value) : Except String (Array Json) :=
  match value with
  | .set s => do
    unless s.wellFormed do invalid
    pure #[.str "set", .arr (← s.toList.toArray.mapM scalar)]
  | .record m => do
    unless m.wellFormed do invalid
    let pairs ← m.toList.toArray.mapM fun (k, v) => do pure (Json.arr #[← text k, ← scalar v])
    pure #[.str "record", .arr pairs]
  | v => scalarFields v

def encode (value : Value) : Except String String := do
  return (Json.arr (← fields value)).compress

private def string (j : Json) : Except String String := do
  match j with
  | .str s => if s.contains '\x00' then invalid else pure s
  | _ => invalid

/-- From a string in canonical decimal notation to a signed 64-bit integer. -/
private def int64 (j : Json) : Except String Int64 :=
  match j with
  | .str digits =>
    match digits.toInt? with
    | some i =>
      if i < -9223372036854775808 || i > 9223372036854775807 || toString i != digits then
        invalid
      else .ok (Int64.ofInt i)
    | none => invalid
  | _ => invalid

/-- Decodes the tagged array of a scalar. -/
def decodeScalar (json : Json) : Except String Value :=
  match json with
  | .arr fields =>
    match fields.toList with
    | [.str "bool", .bool b] => pure (.prim (.bool b))
    | [.str "int", j] => do return .prim (.int (← int64 j))
    | [.str "string", j] => do return .prim (.string (← string j))
    | [.str "entity", .arr path, name, eid] => do
      let segments ← path.toList.mapM string
      return .prim (.entityUID ⟨⟨← string name, segments⟩, ← string eid⟩)
    | [.str "decimal", j] => do return .ext (.decimal (← int64 j))
    | [.str "datetime", j] => do return .ext (.datetime ⟨← int64 j⟩)
    | [.str "duration", j] => do return .ext (.duration ⟨← int64 j⟩)
    | _ => invalid
  | _ => invalid

/-- A record attribute `[attribute name, scalar]`. -/
private def pair (j : Json) : Except String (Attr × Value) :=
  match j with
  | .arr fields =>
    match fields.toList with
    | [kj, vj] => do return (← string kj, ← decodeScalar vj)
    | _ => invalid
  | _ => invalid

def decode (stored : String) : Except String Value := do
  let json ← (Json.parse stored).mapError (fun _ => "Invalid PostgreSQL cell JSON")
  match json with
  | .arr fields =>
    match fields.toList with
    | [.str "set", .arr elems] => do
      let values ← elems.toList.mapM decodeScalar
      pure (.set (Cedar.Data.Set.make values))
    | [.str "record", .arr pairs] => do
      let kvs ← pairs.toList.mapM pair
      if (kvs.map Prod.fst).eraseDups != kvs.map Prod.fst then invalid
      else pure (.record (Cedar.Data.Map.make kvs))
    | _ => decodeScalar (.arr fields)
  | _ => invalid

/-- Canonical decimal notation within the signed 64-bit range. -/
inductive DecodedInt64 : Json → Int64 → Prop where
  | mk (digits : String) (i : Int)
      (parsed : digits.toInt? = some i)
      (lower : -9223372036854775808 ≤ i) (upper : i ≤ 9223372036854775807)
      (canonical : toString i = digits) :
      DecodedInt64 (.str digits) (Int64.ofInt i)

/-- The parsed JSON of a scalar has exactly one corresponding tag and preserves its value. The decimal notation of
integers and extension values is canonical and within the signed 64-bit range, and each string part contains no NUL.
This relation assumes nothing about external SQL storage. -/
inductive DecodedScalar : Json → Value → Prop where
  | bool (b : Bool) (fields : Array Json)
      (shape : fields.toList = [.str "bool", .bool b]) :
      DecodedScalar (.arr fields) (.prim (.bool b))
  | int (j : Json) (i : Int64) (fields : Array Json)
      (shape : fields.toList = [.str "int", j]) (value : DecodedInt64 j i) :
      DecodedScalar (.arr fields) (.prim (.int i))
  | string (s : String) (fields : Array Json)
      (shape : fields.toList = [.str "string", .str s])
      (noNul : s.contains '\x00' = false) :
      DecodedScalar (.arr fields) (.prim (.string s))
  | entity (path : Array Json) (segments : List String) (name eid : String)
      (fields : Array Json)
      (shape : fields.toList = [.str "entity", .arr path, .str name, .str eid])
      (parts : List.Forall₂ (fun j s => j = .str s ∧ s.contains '\x00' = false)
        path.toList segments)
      (nameNoNul : name.contains '\x00' = false) (eidNoNul : eid.contains '\x00' = false) :
      DecodedScalar (.arr fields) (.prim (.entityUID ⟨⟨name, segments⟩, eid⟩))
  | decimal (j : Json) (d : Int64) (fields : Array Json)
      (shape : fields.toList = [.str "decimal", j]) (value : DecodedInt64 j d) :
      DecodedScalar (.arr fields) (.ext (.decimal d))
  | datetime (j : Json) (ms : Int64) (fields : Array Json)
      (shape : fields.toList = [.str "datetime", j]) (value : DecodedInt64 j ms) :
      DecodedScalar (.arr fields) (.ext (.datetime ⟨ms⟩))
  | duration (j : Json) (ms : Int64) (fields : Array Json)
      (shape : fields.toList = [.str "duration", j]) (value : DecodedInt64 j ms) :
      DecodedScalar (.arr fields) (.ext (.duration ⟨ms⟩))

/-- The relation between the JSON of a record attribute `[attribute name, scalar]` and the decoded (attribute name,
value). -/
def DecodedPair (j : Json) (kv : Attr × Value) : Prop :=
  ∃ fields vj, j = .arr fields ∧ fields.toList = [.str kv.1, vj] ∧
    kv.1.contains '\x00' = false ∧ DecodedScalar vj kv.2

/-- The parsed JSON is either a scalar, a set constructed with `Set.make` from a list of scalars, or a record
constructed with `Map.make` from a list of distinct attribute names and scalars. -/
inductive Decoded : Json → Value → Prop where
  | scalar (json : Json) (value : Value) (h : DecodedScalar json value) : Decoded json value
  | set (elems : Array Json) (values : List Value) (fields : Array Json)
      (shape : fields.toList = [.str "set", .arr elems])
      (parts : List.Forall₂ DecodedScalar elems.toList values) :
      Decoded (.arr fields) (.set (Cedar.Data.Set.make values))
  | record (pairs : Array Json) (kvs : List (Attr × Value)) (fields : Array Json)
      (shape : fields.toList = [.str "record", .arr pairs])
      (parts : List.Forall₂ DecodedPair pairs.toList kvs)
      (unique : (kvs.map Prod.fst).eraseDups = kvs.map Prod.fst) :
      Decoded (.arr fields) (.record (Cedar.Data.Map.make kvs))

private theorem string_success (j : Json) (s : String) (h : string j = .ok s) :
    j = .str s ∧ s.contains '\x00' = false := by
  unfold string at h
  split at h
  · split at h
    · cases h
    · rename_i hn
      cases h
      exact ⟨rfl, by simpa using hn⟩
  · cases h

private theorem mapM_success {α β : Type} (f : α → Except String β) (R : α → β → Prop)
    (hf : ∀ a b, f a = .ok b → R a b) (xs : List α) (ys : List β)
    (h : xs.mapM f = .ok ys) : List.Forall₂ R xs ys := by
  induction xs generalizing ys with
  | nil =>
    change Except.ok [] = Except.ok ys at h
    cases h
    exact .nil
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hx : f x with
    | error e => simp [hx, bind, Except.bind] at h
    | ok y =>
      cases ht : xs.mapM f with
      | error e => simp [hx, ht, bind, Except.bind] at h
      | ok tail =>
        simp only [hx, ht] at h
        change Except.ok (y :: tail) = Except.ok ys at h
        cases h
        exact .cons (hf x y hx) (ih tail ht)

private theorem int64_success (j : Json) (v : Int64) (h : int64 j = .ok v) : DecodedInt64 j v := by
  unfold int64 at h
  split at h
  · rename_i digits
    split at h
    · rename_i i hi
      split at h
      · cases h
      · rename_i bounds
        cases h
        simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or] at bounds
        exact .mk digits i hi (by omega) (by omega) (by simpa using bounds.2)
    · cases h
  · cases h

/-- When the real decodeScalar succeeds, it returns the scalar value of the corresponding tag. Integers and extension
values are in canonical decimal notation within the Int64 range, and strings and each entity namespace element/type
name/ID contain no NUL. -/
theorem decodeScalar_success (json : Json) (value : Value) (h : decodeScalar json = .ok value) :
    DecodedScalar json value := by
  unfold decodeScalar at h
  split at h
  · rename_i fields
    split at h
    · rename_i b hs
      cases h
      exact .bool b fields hs
    · rename_i j hs
      cases hi : int64 j with
      | error e => simp [hi, bind, Except.bind] at h
      | ok i =>
        simp only [hi] at h
        cases h
        exact .int j i fields hs (int64_success j i hi)
    · rename_i j hs
      cases hj : string j with
      | error e => simp [hj, bind, Except.bind] at h
      | ok s =>
        simp only [hj] at h
        cases h
        obtain ⟨rfl, hn⟩ := string_success j s hj
        exact .string s fields hs hn
    · rename_i path name eid hs
      cases ht : path.toList.mapM string with
      | error e => simp [ht, bind, Except.bind] at h
      | ok segments =>
        simp only [ht] at h
        cases hn : string name with
        | error e => simp [hn, bind, Except.bind] at h
        | ok n =>
          simp only [hn] at h
          cases he : string eid with
          | error e => simp [he, bind, Except.bind] at h
          | ok e =>
            simp only [he] at h
            cases h
            obtain ⟨rfl, hnn⟩ := string_success name n hn
            obtain ⟨rfl, hen⟩ := string_success eid e he
            exact .entity path segments n e fields hs
              (mapM_success string _ string_success _ _ ht) hnn hen
    · rename_i j hs
      cases hi : int64 j with
      | error e => simp [hi, bind, Except.bind] at h
      | ok d =>
        simp only [hi] at h
        cases h
        exact .decimal j d fields hs (int64_success j d hi)
    · rename_i j hs
      cases hi : int64 j with
      | error e => simp [hi, bind, Except.bind] at h
      | ok ms =>
        simp only [hi] at h
        cases h
        exact .datetime j ms fields hs (int64_success j ms hi)
    · rename_i j hs
      cases hi : int64 j with
      | error e => simp [hi, bind, Except.bind] at h
      | ok ms =>
        simp only [hi] at h
        cases h
        exact .duration j ms fields hs (int64_success j ms hi)
    · cases h
  · cases h

private theorem pair_success (j : Json) (kv : Attr × Value) (h : pair j = .ok kv) :
    DecodedPair j kv := by
  unfold pair at h
  split at h
  · rename_i fields
    split at h
    · rename_i kj vj hs
      cases hk : string kj with
      | error e => simp [hk, bind, Except.bind] at h
      | ok k =>
        simp only [hk] at h
        cases hv : decodeScalar vj with
        | error e => simp [hv, bind, Except.bind] at h
        | ok v =>
          simp only [hv] at h
          cases h
          obtain ⟨rfl, hn⟩ := string_success kj k hk
          exact ⟨fields, vj, rfl, hs, hn, decodeScalar_success vj v hv⟩
    · cases h
  · cases h

/-- When the real decode succeeds, JSON parsing also succeeds, and it returns the per-tag value for a scalar, Set.make
over a list of scalars for a set, and Map.make over distinct attribute names and a list of scalars for a record.
Integers and extension values are in canonical decimal notation within the Int64 range, and strings, each part of an
entity, and attribute names contain no NUL. Which texts `Json.parse` reads as which JSON is `Json.parse_ok_iff`; the
semantics of the external DB's actual state are not included. -/
theorem decode_success (stored : String) (value : Value) (h : decode stored = .ok value) :
    ∃ json, Json.parse stored = .ok json ∧ Decoded json value := by
  unfold decode at h
  cases hp : Json.parse stored with
  | error e => simp [hp, Except.mapError, bind, Except.bind] at h
  | ok json =>
    simp only [hp, Except.mapError, bind, Except.bind] at h
    refine ⟨json, rfl, ?_⟩
    split at h
    · rename_i fields
      split at h
      · rename_i elems hs
        cases hm : elems.toList.mapM decodeScalar with
        | error e => simp [hm] at h
        | ok values =>
          simp only [hm] at h
          cases h
          exact .set elems values fields hs (mapM_success decodeScalar _ decodeScalar_success _ _ hm)
      · rename_i pairs hs
        cases hm : pairs.toList.mapM pair with
        | error e => simp [hm] at h
        | ok kvs =>
          simp only [hm] at h
          split at h
          · cases h
          · rename_i unique
            cases h
            exact .record pairs kvs fields hs (mapM_success pair _ pair_success _ _ hm)
              (by simpa using unique)
      · exact .scalar _ _ (decodeScalar_success _ _ h)
    · cases h

/-- Converting a Cedar integer in the int-tag decoding relation back to a mathematical integer gives the integer denoted
by the input's canonical decimal notation. Thanks to the range check, the Int64 conversion does not change the value. -/
theorem Decoded.int_value (json : Json) (value : Int64)
    (h : Decoded json (.prim (.int value))) :
    ∃ fields digits, json = .arr fields ∧
      fields.toList = [.str "int", .str digits] ∧
      digits.toInt? = some value.toInt ∧ toString value.toInt = digits := by
  cases h with
  | scalar _ _ hs =>
    cases hs with
    | int j i fields shape hv =>
      cases hv with
      | mk digits i parsed lower upper canonical =>
        have preserved : (Int64.ofInt i).toInt = i :=
          Int64.toInt_ofInt_of_le (by change -9223372036854775808 ≤ i; exact lower)
            (by change i < 9223372036854775808; omega)
        exact ⟨fields, digits, rfl, shape, by rw [preserved]; exact parsed,
          by rw [preserved]; exact canonical⟩

/-- If the real decode returns a Cedar integer, JSON parsing returns the int tag and a canonical decimal string, and the
mathematical integer of that string equals toInt of the returned Cedar integer. Nothing is claimed about agreement
with the external DB. -/
theorem decode_int_success (stored : String) (value : Int64)
    (h : decode stored = .ok (.prim (.int value))) :
    ∃ fields digits, Json.parse stored = .ok (.arr fields) ∧
      fields.toList = [.str "int", .str digits] ∧
      digits.toInt? = some value.toInt ∧ toString value.toInt = digits := by
  obtain ⟨json, parsed, related⟩ := decode_success stored _ h
  obtain ⟨fields, digits, rfl, shape, integer, canonical⟩ := Decoded.int_value json value related
  exact ⟨fields, digits, parsed, shape, integer, canonical⟩

/-! ## Decoding inverts encoding

`encode` writes `(Json.arr fields).compress`, and `decode` parses the stored text and then reads the parsed JSON. The
theorems below are about the two functions on the two sides of the JSON text: whatever `fields` accepts, `decode`
reads back as the same value from any text that parses to that JSON (`decode_fields`; the text may be another one
than `encode` wrote, such as the one PostgreSQL returns for a `jsonb` cell). That `Json.parse` reads `Json.compress`
back is the theorem `Json.parse_compress`, and the array `fields` writes is within its premise (`fields_valid`), so
for the text `encode` itself returns there is no premise (`decode_encode`). -/

private theorem string_text (s : String) (j : Json) (h : text s = .ok j) : string j = .ok s := by
  unfold text at h
  split at h
  · cases h
  · rename_i hn
    cases h
    simp [string, hn, pure, Except.pure]

private theorem int64_text (i : Int64) : int64 (int64Text i) = .ok i := by
  have lo := Int64.le_toInt i
  have hi := Int64.toInt_lt i
  have parsed : (toString i.toInt).toInt? = some i.toInt := Int.toInt?_repr i.toInt
  have bounds : (decide (i.toInt < -9223372036854775808) || decide (i.toInt > 9223372036854775807) ||
      toString i.toInt != toString i.toInt) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_self_eq_false, and_true]
    omega
  simp only [int64, int64Text, parsed, bounds]
  simp

private theorem forall₂_mapM {α β : Type} (g : β → Except String α) (xs : List α) (ys : List β)
    (h : List.Forall₂ (fun a b => g b = .ok a) xs ys) : ys.mapM g = .ok xs := by
  induction h with
  | nil => rfl
  | cons hx _ ih =>
    rw [List.mapM_cons, hx, ih]
    rfl

/-- If mapping `f` over an array built from a list succeeds, mapping an inverse of `f` over the result gives the list
back. -/
private theorem mapM_inverse {α β : Type} (f : α → Except String β) (g : β → Except String α)
    (hfg : ∀ a b, f a = .ok b → g b = .ok a) (xs : List α) (out : Array β)
    (h : xs.toArray.mapM f = .ok out) : out.toList.mapM g = .ok xs := by
  rw [List.mapM_toArray] at h
  cases hm : xs.mapM f with
  | error e => simp [hm] at h
  | ok ys =>
    simp only [hm] at h
    cases h
    exact forall₂_mapM g xs ys (mapM_success f _ hfg xs ys hm)

/-- The tag of a scalar is neither `set` nor `record`. -/
private theorem scalarFields_tag (value : Value) (fs : Array Json) (h : scalarFields value = .ok fs) :
    ∃ tag rest, fs.toList = .str tag :: rest ∧ tag ≠ "set" ∧ tag ≠ "record" := by
  unfold scalarFields at h
  split at h
  · cases h; exact ⟨"bool", _, rfl, by decide, by decide⟩
  · cases h; exact ⟨"int", _, rfl, by decide, by decide⟩
  · rename_i s
    cases ht : text s with
    | error e => simp [ht, bind, Except.bind] at h
    | ok j =>
      simp only [ht, bind, Except.bind, pure, Except.pure] at h
      cases h; exact ⟨"string", _, rfl, by decide, by decide⟩
  · rename_i uid
    cases hp : uid.ty.path.toArray.mapM text with
    | error e => simp [hp, bind, Except.bind] at h
    | ok path =>
      cases hn : text uid.ty.id with
      | error e => simp [hp, hn, bind, Except.bind] at h
      | ok n =>
        cases he : text uid.eid with
        | error e => simp [hp, hn, he, bind, Except.bind] at h
        | ok e =>
          simp only [hp, hn, he, bind, Except.bind, pure, Except.pure] at h
          cases h; exact ⟨"entity", _, rfl, by decide, by decide⟩
  · cases h; exact ⟨"decimal", _, rfl, by decide, by decide⟩
  · cases h; exact ⟨"datetime", _, rfl, by decide, by decide⟩
  · cases h; exact ⟨"duration", _, rfl, by decide, by decide⟩
  · cases h

/-- The real `decodeScalar` reads the array the real `scalarFields` wrote back as the same value. -/
theorem decodeScalar_scalarFields (value : Value) (fs : Array Json) (h : scalarFields value = .ok fs) :
    decodeScalar (.arr fs) = .ok value := by
  unfold scalarFields at h
  split at h
  · cases h; rfl
  · cases h
    simp [decodeScalar, int64_text]
  · rename_i s
    cases ht : text s with
    | error e => simp [ht, bind, Except.bind] at h
    | ok j =>
      simp only [ht, bind, Except.bind, pure, Except.pure] at h
      cases h
      simp [decodeScalar, string_text s j ht]
  · rename_i uid
    cases hp : uid.ty.path.toArray.mapM text with
    | error e => simp [hp, bind, Except.bind] at h
    | ok path =>
      cases hn : text uid.ty.id with
      | error e => simp [hp, hn, bind, Except.bind] at h
      | ok n =>
        cases he : text uid.eid with
        | error e => simp [hp, hn, he, bind, Except.bind] at h
        | ok e =>
          simp only [hp, hn, he, bind, Except.bind, pure, Except.pure] at h
          cases h
          simp [decodeScalar, mapM_inverse text string string_text _ _ hp, string_text _ _ hn,
            string_text _ _ he]
  · cases h
    simp [decodeScalar, int64_text]
  · cases h
    simp [decodeScalar, int64_text]
  · cases h
    simp [decodeScalar, int64_text]
  · cases h

private theorem decodeScalar_scalar (value : Value) (j : Json) (h : scalar value = .ok j) :
    decodeScalar j = .ok value := by
  unfold scalar at h
  cases hf : scalarFields value with
  | error e => simp [hf, bind, Except.bind] at h
  | ok fs =>
    simp only [hf, bind, Except.bind, pure, Except.pure] at h
    cases h
    exact decodeScalar_scalarFields value fs hf

private theorem pair_inverse (k : Attr) (v : Value) (j : Json)
    (h : (do pure (Json.arr #[← text k, ← scalar v]) : Except String Json) = .ok j) :
    pair j = .ok (k, v) := by
  cases hk : text k with
  | error e => simp [hk, bind, Except.bind] at h
  | ok kj =>
    cases hv : scalar v with
    | error e => simp [hk, hv, bind, Except.bind] at h
    | ok vj =>
      simp only [hk, hv, bind, Except.bind, pure, Except.pure] at h
      cases h
      simp [pair, string_text _ _ hk, decodeScalar_scalar _ _ hv]

/-- Attribute names sorted strictly are their own `eraseDups`. -/
private theorem eraseDups_sorted (kvs : List (Attr × Value)) (h : kvs.SortedBy Prod.fst) :
    (kvs.map Prod.fst).eraseDups = kvs.map Prod.fst := by
  induction kvs with
  | nil => rfl
  | cons kv rest ih =>
    rw [List.map_cons, List.eraseDups_cons]
    have keep : (rest.map Prod.fst).filter (fun b => !b == kv.1) = rest.map Prod.fst := by
      rw [List.filter_eq_self]
      intro b hb
      obtain ⟨kv', hmem, rfl⟩ := List.mem_map.mp hb
      have lt := List.sortedBy_implies_head_lt_tail h kv' hmem
      have ne : kv'.1 ≠ kv.1 := fun eq => by
        rw [eq] at lt
        exact Cedar.Data.StrictLT.irreflexive kv.1 lt
      simpa using ne
    rw [keep, ih (List.tail_sortedBy h)]

/-- The real `decode` reads any text that parses to the array the real `fields` wrote back as the same value. `fields`
accepts scalars, well-formed sets of scalars and well-formed records of scalars (and no NUL in any string), so this
covers every value `encode` accepts. The premise `parsed` holds of the text `encode` returns (`decode_encode`); for
another text of the same array it is a statement about that text, decided by `Json.parse_ok_iff`. -/
theorem decode_fields (value : Value) (fs : Array Json) (stored : String)
    (h : fields value = .ok fs) (parsed : Json.parse stored = .ok (.arr fs)) :
    decode stored = .ok value := by
  unfold decode
  simp only [parsed, Except.mapError, bind, Except.bind]
  unfold fields at h
  split at h
  · rename_i s
    cases hw : s.wellFormed with
    | false => simp [hw, invalid, bind, Except.bind] at h
    | true =>
      cases hm : s.toList.toArray.mapM scalar with
      | error e => simp [hw, hm, bind, Except.bind] at h
      | ok elems =>
        simp only [hw, hm, bind, Except.bind, pure, Except.pure] at h
        cases h
        have back := mapM_inverse scalar decodeScalar decodeScalar_scalar _ _ hm
        have wf : s = Cedar.Data.Set.make s.toList := Cedar.Data.Set.wellFormed_correct.mp hw
        simp only [back]
        rw [← wf]
        rfl
  · rename_i m
    cases hw : m.wellFormed with
    | false => simp [hw, invalid, bind, Except.bind] at h
    | true =>
      cases hm : m.toList.toArray.mapM (fun (k, v) => do pure (Json.arr #[← text k, ← scalar v])) with
      | error e =>
        simp only [hm] at h
        simp [hw, bind, Except.bind] at h
      | ok pairs =>
        simp only [hm] at h
        simp only [hw, bind, Except.bind, pure, Except.pure] at h
        cases h
        have back := mapM_inverse _ pair (fun kv j hj => pair_inverse kv.1 kv.2 j hj) _ _ hm
        have wf : m = Cedar.Data.Map.make m.toList := Cedar.Data.Map.wellFormed_correct.mp hw
        have unique := eraseDups_sorted m.toList (Cedar.Data.Map.wf_iff_sorted.mp wf)
        simp only [back, unique]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [← wf]
        rfl
  · obtain ⟨tag, rest, shape, notSet, notRecord⟩ := scalarFields_tag _ _ h
    split
    · rename_i hs
      rw [shape] at hs
      cases hs
      exact absurd rfl notSet
    · rename_i hs
      rw [shape] at hs
      cases hs
      exact absurd rfl notRecord
    · exact decodeScalar_scalarFields _ _ h

private theorem text_valid (s : String) (j : Json) (h : text s = .ok j) (d : Nat) : Json.Valid d j := by
  unfold text at h
  split at h
  · cases h
  · cases h; simp [Json.Valid]

private theorem mapM_all {α β : Type} (f : α → Except String β) (P : β → Prop)
    (hf : ∀ a b, f a = .ok b → P b) (xs : List α) (out : Array β) (h : xs.toArray.mapM f = .ok out) :
    ∀ b ∈ out.toList, P b := by
  rw [List.mapM_toArray] at h
  cases hm : xs.mapM f with
  | error e => simp [hm] at h
  | ok ys =>
    simp only [hm] at h
    cases h
    have all := mapM_success f (fun _ b => P b) hf xs ys hm
    clear hm
    intro b hb
    induction all with
    | nil => simp at hb
    | cons hx _ ih =>
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hx
      · exact ih hb

private theorem scalarFields_valid (value : Value) (fs : Array Json) (h : scalarFields value = .ok fs) (d : Nat) :
    ∀ x ∈ fs.toList, Json.Valid (d + 1) x := by
  unfold scalarFields at h
  split at h
  · cases h
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp [Json.Valid]
  · cases h
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp [Json.Valid, int64Text]
  · rename_i s
    cases ht : text s with
    | error e => simp [ht, bind, Except.bind] at h
    | ok j =>
      simp only [ht, bind, Except.bind, pure, Except.pure] at h
      cases h
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp [Json.Valid]
      · exact text_valid _ _ ht _
  · rename_i uid
    cases hp : uid.ty.path.toArray.mapM text with
    | error e => simp [hp, bind, Except.bind] at h
    | ok path =>
      cases hn : text uid.ty.id with
      | error e => simp [hp, hn, bind, Except.bind] at h
      | ok n =>
        cases he : text uid.eid with
        | error e => simp [hp, hn, he, bind, Except.bind] at h
        | ok e =>
          simp only [hp, hn, he, bind, Except.bind, pure, Except.pure] at h
          cases h
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · simp [Json.Valid]
          · exact (Json.valid_arr d path).mpr (mapM_all text _ (fun a b hb => text_valid a b hb d) _ _ hp)
          · exact text_valid _ _ hn _
          · exact text_valid _ _ he _
  · cases h
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp [Json.Valid, int64Text]
  · cases h
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp [Json.Valid, int64Text]
  · cases h
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp [Json.Valid, int64Text]
  · cases h

private theorem scalar_valid (value : Value) (j : Json) (h : scalar value = .ok j) (d : Nat) :
    Json.Valid (d + 2) j := by
  unfold scalar at h
  cases hf : scalarFields value with
  | error e => simp [hf, bind, Except.bind] at h
  | ok fs =>
    simp only [hf, bind, Except.bind, pure, Except.pure] at h
    cases h
    exact (Json.valid_arr (d + 1) fs).mpr (scalarFields_valid value fs hf d)

/-- The array the real `fields` writes is a value `Json.parse` reads back from its own text (`Json.parse_compress`):
the statement is `Json.Valid Json.maxDepth` (the arrays `fields` writes are nested at most five deep and hold no
object, by its definition). -/
theorem fields_valid (value : Value) (fs : Array Json) (h : fields value = .ok fs) :
    Json.Valid Json.maxDepth (.arr fs) := by
  have hd : Json.maxDepth = 127 + 1 := rfl
  rw [hd, Json.valid_arr]
  unfold fields at h
  split at h
  · rename_i s
    cases hw : s.wellFormed with
    | false => simp [hw, invalid, bind, Except.bind] at h
    | true =>
      cases hm : s.toList.toArray.mapM scalar with
      | error e => simp [hw, hm, bind, Except.bind] at h
      | ok elems =>
        simp only [hw, hm, bind, Except.bind, pure, Except.pure] at h
        cases h
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · simp [Json.Valid]
        · exact (Json.valid_arr 126 elems).mpr (mapM_all scalar _ (fun a b hb => scalar_valid a b hb 124) _ _ hm)
  · rename_i m
    cases hw : m.wellFormed with
    | false => simp [hw, invalid, bind, Except.bind] at h
    | true =>
      cases hm : m.toList.toArray.mapM (fun (k, v) => do pure (Json.arr #[← text k, ← scalar v])) with
      | error e =>
        simp only [hm] at h
        simp [hw, bind, Except.bind] at h
      | ok pairs =>
        simp only [hm] at h
        simp only [hw, bind, Except.bind, pure, Except.pure] at h
        cases h
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · simp [Json.Valid]
        · refine (Json.valid_arr 126 pairs).mpr (mapM_all _ _ ?_ _ _ hm)
          intro kv j hj
          cases hk : text kv.1 with
          | error e => simp [hk, bind, Except.bind] at hj
          | ok kj =>
            cases hv : scalar kv.2 with
            | error e => simp [hk, hv, bind, Except.bind] at hj
            | ok vj =>
              simp only [hk, hv, bind, Except.bind, pure, Except.pure] at hj
              cases hj
              refine (Json.valid_arr 125 _).mpr ?_
              intro y hy
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with rfl | rfl
              · exact text_valid _ _ hk _
              · exact scalar_valid _ _ hv 123
  · exact scalarFields_valid _ _ h 126

/-- Whenever the real `encode` accepts a value, the text it returns is the compressed form of the array `fields`
wrote, `Json.parse` reads that text back as that array, and the real `decode` returns the same value from it. There is
no premise about the JSON reader or writer: both are nyxis's own and `Json.parse_compress` is a theorem. Nothing here
is about what PostgreSQL stores or returns. -/
theorem decode_encode (value : Value) (stored : String) (h : encode value = .ok stored) :
    ∃ fs, fields value = .ok fs ∧ stored = (Json.arr fs).compress ∧
      Json.parse stored = .ok (.arr fs) ∧ decode stored = .ok value := by
  unfold encode at h
  cases hf : fields value with
  | error e => simp [hf, bind, Except.bind] at h
  | ok fs =>
    simp only [hf, bind, Except.bind, pure, Except.pure] at h
    cases h
    have parsed := Json.parse_compress _ (fields_valid value fs hf)
    exact ⟨fs, rfl, rfl, parsed, decode_fields value fs _ hf parsed⟩

/-- The text the real `encode` returns starts with `[` and ends with `]` (it is the text of a JSON array). -/
theorem encode_brackets (value : Value) (stored : String) (h : encode value = .ok stored) :
    ∃ inner, stored.toList = '[' :: inner ++ [']'] := by
  obtain ⟨fs, _, rfl, _, _⟩ := decode_encode value stored h
  exact ⟨_, Json.compress_arr fs⟩

/-! ## The converse of decoding, and what encoding accepts

`decodeScalar_success` and `decode_success` say what a successful decoding returns. The theorems below add the other
direction (a parsed JSON of the decoded shape is decoded to that value) and state exactly which values `scalarFields`,
`fields` and `encode` accept. -/

private theorem int64_decoded (j : Json) (v : Int64) (h : DecodedInt64 j v) : int64 j = .ok v := by
  cases h with
  | mk digits i parsed lower upper canonical =>
    subst canonical
    have bounds : (decide (i < -9223372036854775808) || decide (i > 9223372036854775807) ||
        toString i != toString i) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_self_eq_false, and_true]
      omega
    simp only [int64, parsed, bounds]
    simp

private theorem string_str (s : String) (h : s.contains '\x00' = false) : string (.str s) = .ok s := by
  show (if s.contains '\x00' then invalid else pure s : Except String String) = .ok s
  rw [h]
  rfl

private theorem forall₂_mapM_ok {α β : Type} (f : α → Except String β) (R : α → β → Prop)
    (hf : ∀ a b, R a b → f a = .ok b) (xs : List α) (ys : List β)
    (h : List.Forall₂ R xs ys) : xs.mapM f = .ok ys := by
  induction h with
  | nil => rfl
  | cons hx _ ih =>
    rw [List.mapM_cons, hf _ _ hx, ih]
    rfl

/-- The real `decodeScalar` returns a value exactly when the JSON and the value are in the relation `DecodedScalar`
(the forward direction is `decodeScalar_success`). -/
theorem decodeScalar_ok_iff (json : Json) (value : Value) :
    decodeScalar json = .ok value ↔ DecodedScalar json value := by
  refine ⟨decodeScalar_success json value, fun h => ?_⟩
  cases h with
  | bool b fields shape => simp [decodeScalar, shape, pure, Except.pure]
  | int j i fields shape hv => simp [decodeScalar, shape, int64_decoded j i hv]
  | string s fields shape noNul => simp [decodeScalar, shape, string_str s noNul]
  | entity path segments name eid fields shape parts nameNoNul eidNoNul =>
    have hp : path.toList.mapM string = .ok segments :=
      forall₂_mapM_ok string _ (fun j s h => by obtain ⟨rfl, hn⟩ := h; exact string_str s hn) _ _ parts
    simp [decodeScalar, shape, hp, string_str name nameNoNul, string_str eid eidNoNul]
  | decimal j d fields shape hv => simp [decodeScalar, shape, int64_decoded j d hv]
  | datetime j ms fields shape hv => simp [decodeScalar, shape, int64_decoded j ms hv]
  | duration j ms fields shape hv => simp [decodeScalar, shape, int64_decoded j ms hv]

private theorem pair_decoded (j : Json) (kv : Attr × Value) (h : DecodedPair j kv) : pair j = .ok kv := by
  obtain ⟨fields, vj, rfl, shape, hn, hv⟩ := h
  simp [pair, shape, string_str kv.1 hn, (decodeScalar_ok_iff vj kv.2).mpr hv]

/-- The tag of a JSON in the relation `DecodedScalar` is neither `set` nor `record`. -/
private theorem decodedScalar_tag (json : Json) (value : Value) (h : DecodedScalar json value) :
    ∃ fields tag rest, json = .arr fields ∧ fields.toList = .str tag :: rest ∧
      tag ≠ "set" ∧ tag ≠ "record" := by
  cases h <;> exact ⟨_, _, _, rfl, by assumption, by decide, by decide⟩

/-- The real `decode` returns a value exactly when the stored text parses to a JSON that is in the relation `Decoded`
with the value (the forward direction is `decode_success`). Which texts `Json.parse` accepts and what it returns for
them is `Json.parse_ok_iff`. -/
theorem decode_ok_iff (stored : String) (value : Value) :
    decode stored = .ok value ↔ ∃ json, Json.parse stored = .ok json ∧ Decoded json value := by
  refine ⟨decode_success stored value, ?_⟩
  rintro ⟨json, parsed, h⟩
  cases h with
  | scalar _ _ hs =>
    obtain ⟨fields, tag, rest, rfl, shape, notSet, notRecord⟩ := decodedScalar_tag _ _ hs
    unfold decode
    simp only [parsed, Except.mapError, bind, Except.bind]
    split
    · rename_i hs'
      rw [shape] at hs'
      cases hs'
      exact absurd rfl notSet
    · rename_i hs'
      rw [shape] at hs'
      cases hs'
      exact absurd rfl notRecord
    · exact (decodeScalar_ok_iff _ _).mpr hs
  | set elems values fields shape parts =>
    have hm : elems.toList.mapM decodeScalar = .ok values :=
      forall₂_mapM_ok decodeScalar _ (fun j v h => (decodeScalar_ok_iff j v).mpr h) _ _ parts
    unfold decode
    simp only [parsed, Except.mapError, bind, Except.bind]
    simp only [shape, hm]
    rfl
  | record pairs kvs fields shape parts unique =>
    have hm : pairs.toList.mapM pair = .ok kvs := forall₂_mapM_ok pair _ pair_decoded _ _ parts
    unfold decode
    simp only [parsed, Except.mapError, bind, Except.bind]
    simp only [shape, hm, unique]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- The scalars `scalarFields` accepts: a boolean, an integer, a string without NUL, an entity reference whose
namespace elements, type name and ID contain no NUL, and the extension values `decimal` / `datetime` / `duration`.
Sets, records and `ipaddr` are not scalars of the cell format. -/
def StorableScalar : Value → Prop
  | .prim (.bool _) => True
  | .prim (.int _) => True
  | .prim (.string s) => s.contains '\x00' = false
  | .prim (.entityUID uid) =>
    (∀ p ∈ uid.ty.path, p.contains '\x00' = false) ∧ uid.ty.id.contains '\x00' = false ∧
      uid.eid.contains '\x00' = false
  | .ext (.decimal _) => True
  | .ext (.datetime _) => True
  | .ext (.duration _) => True
  | _ => False

/-- The values `fields` (and so `encode`) accepts: a storable scalar, a well-formed set of storable scalars, and a
well-formed record whose attribute names contain no NUL and whose attribute values are storable scalars. -/
def Storable : Value → Prop
  | .set s => s.wellFormed = true ∧ ∀ v ∈ s.toList, StorableScalar v
  | .record m => m.wellFormed = true ∧ ∀ kv ∈ m.toList, kv.1.contains '\x00' = false ∧ StorableScalar kv.2
  | v => StorableScalar v

private theorem text_ok_iff (s : String) (j : Json) :
    text s = .ok j ↔ s.contains '\x00' = false ∧ j = .str s := by
  unfold text
  cases s.contains '\x00' with
  | true => simp [invalid]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, true_and]
    exact ⟨fun h => h.symm, fun h => h.symm⟩

private theorem mapM_ok_iff {α β : Type} (f : α → Except String β) (xs : List α) :
    (∃ ys, xs.mapM f = .ok ys) ↔ ∀ x ∈ xs, ∃ y, f x = .ok y := by
  induction xs with
  | nil => exact ⟨fun _ x hx => (by cases hx), fun _ => ⟨[], rfl⟩⟩
  | cons x xs ih =>
    constructor
    · rintro ⟨ys, h⟩
      rw [List.mapM_cons] at h
      cases hx : f x with
      | error e => simp [hx, bind, Except.bind] at h
      | ok y =>
        cases ht : xs.mapM f with
        | error e => simp [hx, ht, bind, Except.bind] at h
        | ok tail =>
          intro a ha
          rcases List.mem_cons.mp ha with eq | hm
          · exact ⟨y, by rw [eq]; exact hx⟩
          · exact ih.mp ⟨tail, ht⟩ a hm
    · intro hall
      obtain ⟨y, hy⟩ := hall x List.mem_cons_self
      obtain ⟨tail, ht⟩ := ih.mpr (fun a ha => hall a (List.mem_cons_of_mem _ ha))
      exact ⟨y :: tail, by rw [List.mapM_cons, hy, ht]; rfl⟩

private theorem mapM_toArray_ok_iff {α β : Type} (f : α → Except String β) (xs : List α) :
    (∃ out, xs.toArray.mapM f = .ok out) ↔ ∀ x ∈ xs, ∃ y, f x = .ok y := by
  refine Iff.trans ?_ (mapM_ok_iff f xs)
  rw [List.mapM_toArray]
  cases xs.mapM f with
  | error e => simp
  | ok ys => exact ⟨fun _ => ⟨ys, rfl⟩, fun _ => ⟨ys.toArray, rfl⟩⟩

/-- The real `scalarFields` accepts exactly the storable scalars. -/
theorem scalarFields_ok_iff (value : Value) :
    (∃ fs, scalarFields value = .ok fs) ↔ StorableScalar value := by
  cases value with
  | prim p =>
    cases p with
    | bool b => exact ⟨fun _ => trivial, fun _ => ⟨_, rfl⟩⟩
    | int i => exact ⟨fun _ => trivial, fun _ => ⟨_, rfl⟩⟩
    | string s =>
      constructor
      · rintro ⟨fs, h⟩
        cases ht : text s with
        | error e => simp [scalarFields, ht, bind, Except.bind] at h
        | ok j => exact ((text_ok_iff s j).mp ht).1
      · intro hn
        have ht : text s = .ok (.str s) := (text_ok_iff s _).mpr ⟨hn, rfl⟩
        exact ⟨#[.str "string", .str s], by simp [scalarFields, ht, bind, Except.bind, pure, Except.pure]⟩
    | entityUID uid =>
      constructor
      · rintro ⟨fs, h⟩
        cases hp : uid.ty.path.toArray.mapM text with
        | error e => simp [scalarFields, hp, bind, Except.bind] at h
        | ok path =>
          cases hn : text uid.ty.id with
          | error e => simp [scalarFields, hp, hn, bind, Except.bind] at h
          | ok n =>
            cases he : text uid.eid with
            | error e => simp [scalarFields, hp, hn, he, bind, Except.bind] at h
            | ok e =>
              refine ⟨fun p hmem => ?_, ((text_ok_iff _ _).mp hn).1, ((text_ok_iff _ _).mp he).1⟩
              obtain ⟨j, hj⟩ := (mapM_toArray_ok_iff text _).mp ⟨path, hp⟩ p hmem
              exact ((text_ok_iff _ _).mp hj).1
      · intro hs
        obtain ⟨hpath, hid, heid⟩ := hs
        obtain ⟨path, hp⟩ := (mapM_toArray_ok_iff text uid.ty.path).mpr
          (fun p hmem => ⟨.str p, (text_ok_iff _ _).mpr ⟨hpath p hmem, rfl⟩⟩)
        have hn : text uid.ty.id = .ok (.str uid.ty.id) := (text_ok_iff _ _).mpr ⟨hid, rfl⟩
        have he : text uid.eid = .ok (.str uid.eid) := (text_ok_iff _ _).mpr ⟨heid, rfl⟩
        exact ⟨#[.str "entity", .arr path, .str uid.ty.id, .str uid.eid],
          by simp [scalarFields, hp, hn, he, bind, Except.bind, pure, Except.pure]⟩
  | set s => exact ⟨fun ⟨fs, h⟩ => by simp [scalarFields, invalid] at h, fun h => False.elim h⟩
  | record m => exact ⟨fun ⟨fs, h⟩ => by simp [scalarFields, invalid] at h, fun h => False.elim h⟩
  | ext x =>
    cases x with
    | decimal d => exact ⟨fun _ => trivial, fun _ => ⟨_, rfl⟩⟩
    | ipaddr ip => exact ⟨fun ⟨fs, h⟩ => by simp [scalarFields, invalid] at h, fun h => False.elim h⟩
    | datetime dt => exact ⟨fun _ => trivial, fun _ => ⟨_, rfl⟩⟩
    | duration du => exact ⟨fun _ => trivial, fun _ => ⟨_, rfl⟩⟩

/-- What the real `scalarFields` writes for six kinds of scalar (the kinds an ordering filter is generated for): the tag
    of the kind and then, for an integer, a decimal, a datetime and a duration, the decimal text of its `Int64`
    representation (`toInt` of the integer, of the decimal's internal encoding — the value times 10^4 — and of the
    `val` of a datetime or a duration) as a JSON string; for a boolean, the boolean as a JSON boolean; for a string
    without NUL, the string itself as a JSON
    string. The only premise is the one on the string. -/
theorem scalarFields_ordered :
    (∀ i, scalarFields (.prim (.int i)) = .ok #[.str "int", .str (toString i.toInt)]) ∧
    (∀ d, scalarFields (.ext (.decimal d)) = .ok #[.str "decimal", .str (toString d.toInt)]) ∧
    (∀ d, scalarFields (.ext (.datetime d)) = .ok #[.str "datetime", .str (toString d.val.toInt)]) ∧
    (∀ d, scalarFields (.ext (.duration d)) = .ok #[.str "duration", .str (toString d.val.toInt)]) ∧
    (∀ b, scalarFields (.prim (.bool b)) = .ok #[.str "bool", .bool b]) ∧
    (∀ s, s.contains '\x00' = false → scalarFields (.prim (.string s)) = .ok #[.str "string", .str s]) := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun s hn => ?_⟩
  have ht : text s = .ok (.str s) := (text_ok_iff s _).mpr ⟨hn, rfl⟩
  simp [scalarFields, ht, bind, Except.bind, pure, Except.pure]

private theorem scalar_ok_iff (value : Value) : (∃ j, scalar value = .ok j) ↔ StorableScalar value := by
  refine Iff.trans ?_ (scalarFields_ok_iff value)
  unfold scalar
  cases scalarFields value with
  | error e => simp [bind, Except.bind]
  | ok fs => simp [bind, Except.bind, pure, Except.pure]

private theorem pairJson_ok_iff (k : Attr) (v : Value) :
    (∃ j, (do pure (Json.arr #[← text k, ← scalar v]) : Except String Json) = .ok j) ↔
      k.contains '\x00' = false ∧ StorableScalar v := by
  constructor
  · rintro ⟨j, h⟩
    cases hk : text k with
    | error e => simp [hk, bind, Except.bind] at h
    | ok kj =>
      cases hv : scalar v with
      | error e => simp [hk, hv, bind, Except.bind] at h
      | ok vj => exact ⟨((text_ok_iff _ _).mp hk).1, (scalar_ok_iff v).mp ⟨vj, hv⟩⟩
  · rintro ⟨hk, hv⟩
    obtain ⟨vj, hvj⟩ := (scalar_ok_iff v).mpr hv
    have hkj : text k = .ok (.str k) := (text_ok_iff k _).mpr ⟨hk, rfl⟩
    exact ⟨.arr #[.str k, vj], by simp [hkj, hvj, bind, Except.bind, pure, Except.pure]⟩

/-- The real `fields` accepts exactly the storable values: storable scalars, well-formed sets of storable scalars,
and well-formed records of storable scalars under attribute names without NUL. Every other value is rejected: `ipaddr`,
a string part containing NUL, a set or record that is not in canonical form, and a set or record with an element that
is itself a set, a record or otherwise not a storable scalar. -/
theorem fields_ok_iff (value : Value) : (∃ fs, fields value = .ok fs) ↔ Storable value := by
  cases value with
  | prim p => exact scalarFields_ok_iff (.prim p)
  | ext x => exact scalarFields_ok_iff (.ext x)
  | set s =>
    constructor
    · rintro ⟨fs, h⟩
      cases hw : s.wellFormed with
      | false => simp [fields, hw, invalid, bind, Except.bind] at h
      | true =>
        refine ⟨hw, fun v hv => ?_⟩
        cases hm : s.toList.toArray.mapM scalar with
        | error e => simp [fields, hw, hm, bind, Except.bind] at h
        | ok elems =>
          obtain ⟨j, hj⟩ := (mapM_toArray_ok_iff scalar _).mp ⟨elems, hm⟩ v hv
          exact (scalar_ok_iff v).mp ⟨j, hj⟩
    · intro hs
      obtain ⟨hw, hall⟩ := hs
      obtain ⟨elems, hm⟩ := (mapM_toArray_ok_iff scalar s.toList).mpr
        (fun v hv => (scalar_ok_iff v).mpr (hall v hv))
      exact ⟨#[.str "set", .arr elems], by simp [fields, hw, hm, bind, Except.bind, pure, Except.pure]⟩
  | record m =>
    constructor
    · rintro ⟨fs, h⟩
      cases hw : m.wellFormed with
      | false => simp [fields, hw, invalid, bind, Except.bind] at h
      | true =>
        refine ⟨hw, fun kv hkv => ?_⟩
        cases hm : m.toList.toArray.mapM (fun (k, v) => do pure (Json.arr #[← text k, ← scalar v])) with
        | error e =>
          simp only [fields, hm] at h
          simp [hw, bind, Except.bind] at h
        | ok pairs =>
          obtain ⟨j, hj⟩ := (mapM_toArray_ok_iff _ _).mp ⟨pairs, hm⟩ kv hkv
          exact (pairJson_ok_iff kv.1 kv.2).mp ⟨j, hj⟩
    · intro hs
      obtain ⟨hw, hall⟩ := hs
      obtain ⟨pairs, hm⟩ := (mapM_toArray_ok_iff
        (fun (k, v) => do pure (Json.arr #[← text k, ← scalar v])) m.toList).mpr
        (fun kv hkv => (pairJson_ok_iff kv.1 kv.2).mpr (hall kv hkv))
      refine ⟨#[.str "record", .arr pairs], ?_⟩
      simp only [fields, hm]
      simp [hw, bind, Except.bind, pure, Except.pure]

/-- The real `encode` returns a text exactly for the storable values (the text is then the one `decode_encode`
describes). -/
theorem encode_ok_iff (value : Value) : (∃ stored, encode value = .ok stored) ↔ Storable value := by
  refine Iff.trans ?_ (fields_ok_iff value)
  unfold encode
  cases fields value with
  | error e => simp [bind, Except.bind]
  | ok fs => simp [bind, Except.bind, pure, Except.pure]

/-- The real `encode` rejects exactly the values that are not storable. -/
theorem encode_error_iff (value : Value) : (∃ e, encode value = .error e) ↔ ¬ Storable value := by
  rw [← encode_ok_iff]
  cases encode value with
  | error e => simp
  | ok stored => simp

/-! Which error the functions return. Every error of `scalarFields`, `fields`, `encode` and `decodeScalar` is one fixed
text, and an error of `decode` is that text or the one it returns when `Json.parse` rejects the stored text. Neither
text is computed from the value or from the stored text. -/

/-- Every error of the computation is the one fixed text. -/
private def Fixed {α : Type} (r : Except String α) : Prop :=
  ∀ e, r = .error e → e = "Unsupported or invalid PostgreSQL cell"

private theorem fixed_ok {α : Type} (a : α) : Fixed (Except.ok a : Except String α) := by
  intro e h
  cases h

private theorem fixed_invalid {α : Type} : Fixed (invalid : Except String α) := by
  intro e h
  cases h
  rfl

private theorem fixed_bind {α β : Type} (x : Except String α) (f : α → Except String β)
    (hx : Fixed x) (hf : ∀ a, Fixed (f a)) : Fixed (x >>= f) := by
  intro e h
  cases hxa : x with
  | error e' =>
    rw [hxa] at h
    cases h
    exact hx e hxa
  | ok a =>
    rw [hxa] at h
    exact hf a e h

private theorem fixed_mapM {α β : Type} (f : α → Except String β) (hf : ∀ a, Fixed (f a)) (xs : List α) :
    Fixed (xs.mapM f) := by
  induction xs with
  | nil => exact fixed_ok []
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact fixed_bind _ _ (hf x) (fun y => fixed_bind _ _ ih (fun tail => fixed_ok _))

private theorem fixed_mapM_toArray {α β : Type} (f : α → Except String β) (hf : ∀ a, Fixed (f a))
    (xs : List α) : Fixed (xs.toArray.mapM f) := by
  rw [List.mapM_toArray]
  have h := fixed_mapM f hf xs
  cases hm : xs.mapM f with
  | error e =>
    rw [hm] at h
    intro e' he
    cases he
    exact h e rfl
  | ok ys => exact fixed_ok _

private theorem text_fixed (s : String) : Fixed (text s) := by
  unfold text
  split
  · exact fixed_invalid
  · exact fixed_ok _

private theorem string_fixed (j : Json) : Fixed (string j) := by
  unfold string
  split
  · split
    · exact fixed_invalid
    · exact fixed_ok _
  · exact fixed_invalid

private theorem int64_fixed (j : Json) : Fixed (int64 j) := by
  unfold int64
  split
  · split
    · split
      · exact fixed_invalid
      · exact fixed_ok _
    · exact fixed_invalid
  · exact fixed_invalid

private theorem scalarFields_fixed (value : Value) : Fixed (scalarFields value) := by
  unfold scalarFields
  split
  · exact fixed_ok _
  · exact fixed_ok _
  · exact fixed_bind _ _ (text_fixed _) (fun _ => fixed_ok _)
  · exact fixed_bind _ _ (fixed_mapM_toArray text text_fixed _) (fun _ =>
      fixed_bind _ _ (text_fixed _) (fun _ => fixed_bind _ _ (text_fixed _) (fun _ => fixed_ok _)))
  · exact fixed_ok _
  · exact fixed_ok _
  · exact fixed_ok _
  · exact fixed_invalid

private theorem scalar_fixed (value : Value) : Fixed (scalar value) := by
  unfold scalar
  exact fixed_bind _ _ (scalarFields_fixed value) (fun _ => fixed_ok _)

private theorem fields_fixed (value : Value) : Fixed (fields value) := by
  unfold fields
  split
  · rename_i s
    cases hw : s.wellFormed with
    | false =>
      intro e h
      simp [invalid, bind, Except.bind] at h
      exact h.symm
    | true =>
      simp only [↓reduceIte]
      exact fixed_bind _ _ (fixed_mapM_toArray scalar scalar_fixed _) (fun _ => fixed_ok _)
  · rename_i m
    cases hw : m.wellFormed with
    | false =>
      intro e h
      simp [invalid, bind, Except.bind] at h
      exact h.symm
    | true =>
      simp only [↓reduceIte]
      exact fixed_bind _ _ (fixed_mapM_toArray _ (fun kv =>
        fixed_bind _ _ (text_fixed _) (fun _ => fixed_bind _ _ (scalar_fixed _) (fun _ => fixed_ok _))) _)
        (fun _ => fixed_ok _)
  · exact scalarFields_fixed _

private theorem decodeScalar_fixed (json : Json) : Fixed (decodeScalar json) := by
  unfold decodeScalar
  split
  · split
    · exact fixed_ok _
    · exact fixed_bind _ _ (int64_fixed _) (fun _ => fixed_ok _)
    · exact fixed_bind _ _ (string_fixed _) (fun _ => fixed_ok _)
    · exact fixed_bind _ _ (fixed_mapM string string_fixed _) (fun _ =>
        fixed_bind _ _ (string_fixed _) (fun _ => fixed_bind _ _ (string_fixed _) (fun _ => fixed_ok _)))
    · exact fixed_bind _ _ (int64_fixed _) (fun _ => fixed_ok _)
    · exact fixed_bind _ _ (int64_fixed _) (fun _ => fixed_ok _)
    · exact fixed_bind _ _ (int64_fixed _) (fun _ => fixed_ok _)
    · exact fixed_invalid
  · exact fixed_invalid

private theorem pair_fixed (j : Json) : Fixed (pair j) := by
  unfold pair
  split
  · split
    · exact fixed_bind _ _ (string_fixed _) (fun _ => fixed_bind _ _ (decodeScalar_fixed _) (fun _ => fixed_ok _))
    · exact fixed_invalid
  · exact fixed_invalid

/-- An error of the real `scalarFields` is the one fixed text. -/
theorem scalarFields_error_text (value : Value) (e : String) (h : scalarFields value = .error e) :
    e = "Unsupported or invalid PostgreSQL cell" :=
  scalarFields_fixed value e h

/-- An error of the real `fields` is the one fixed text. -/
theorem fields_error_text (value : Value) (e : String) (h : fields value = .error e) :
    e = "Unsupported or invalid PostgreSQL cell" :=
  fields_fixed value e h

/-- An error of the real `encode` is the one fixed text, whatever the value. With `encode_error_iff`: `encode` returns
exactly this text for every value that is not storable. -/
theorem encode_error_text (value : Value) (e : String) (h : encode value = .error e) :
    e = "Unsupported or invalid PostgreSQL cell" := by
  unfold encode at h
  exact fixed_bind _ _ (fields_fixed value) (fun _ => fixed_ok _) e h

/-- An error of the real `decodeScalar` is the one fixed text. -/
theorem decodeScalar_error_text (json : Json) (e : String) (h : decodeScalar json = .error e) :
    e = "Unsupported or invalid PostgreSQL cell" :=
  decodeScalar_fixed json e h

/-- An error of the real `decode` is one of two fixed texts: one when `Json.parse` rejects the stored text (its own
message, itself a fixed text by `Json.parse_error`, is dropped), and otherwise the same text as on the encoding side.
Which texts `Json.parse` rejects is `Json.parse_ok_iff`. -/
theorem decode_error_text (stored : String) (e : String) (h : decode stored = .error e) :
    ((∃ m, Json.parse stored = .error m) ∧ e = "Invalid PostgreSQL cell JSON") ∨
      ((∃ json, Json.parse stored = .ok json) ∧ e = "Unsupported or invalid PostgreSQL cell") := by
  have hf : ∀ json : Json, Fixed (match json with
      | .arr fields =>
        match fields.toList with
        | [.str "set", .arr elems] => do
          let values ← elems.toList.mapM decodeScalar
          pure (.set (Cedar.Data.Set.make values))
        | [.str "record", .arr pairs] => do
          let kvs ← pairs.toList.mapM pair
          if (kvs.map Prod.fst).eraseDups != kvs.map Prod.fst then invalid
          else pure (.record (Cedar.Data.Map.make kvs))
        | _ => decodeScalar (.arr fields)
      | _ => invalid : Except String Value) := by
    intro json
    split
    · split
      · exact fixed_bind _ _ (fixed_mapM decodeScalar decodeScalar_fixed _) (fun _ => fixed_ok _)
      · refine fixed_bind _ _ (fixed_mapM pair pair_fixed _) (fun kvs => ?_)
        split
        · exact fixed_invalid
        · exact fixed_ok _
      · exact decodeScalar_fixed _
    · exact fixed_invalid
  unfold decode at h
  cases hp : Json.parse stored with
  | error m =>
    rw [hp] at h
    cases h
    exact .inl ⟨⟨m, rfl⟩, rfl⟩
  | ok json =>
    rw [hp] at h
    exact .inr ⟨⟨json, rfl⟩, hf json e h⟩

end Nyxis.Internal.PostgresValue
