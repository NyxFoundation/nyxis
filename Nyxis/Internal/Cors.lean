import Nyxis.Http
import Nyxis.Internal.HttpResponse

/-! Core HTTP middleware (Assumption 1). The configuration comes from the deployment, never from the application's handlers. CORS
is a browser transport policy, not authorization. -/
namespace Nyxis.Internal.Cors
open Std.Async

structure Config where
  allowedOrigins : List String := []
  deriving Inhabited

/-- Accept only explicit HTTP(S) origins. Wildcards, opaque origins, paths and credentials are not accepted. Matching is
exact; there is no suffix matching and no normalization of request input. -/
def validOrigin (s : String) : Bool := Id.run do
  if !(s.startsWith "http://" || s.startsWith "https://") then return false
  let some uri := Std.Http.URI.parse? s | return false
  let some auth := uri.authority | return false
  return auth.userInfo.isNone && !(toString auth.host).isEmpty &&
    s == s!"{uri.scheme}://{auth}" &&
    s.toList.all (fun c => c.isAlphanum || ":/.-[]".contains c) &&
    !(s.endsWith ":")

/-- The comma-separated deployment setting. If it is absent or empty, CORS is disabled. -/
def parse (setting : String) : Except String Config := do
  if setting.isEmpty then return {}
  let origins := (setting.splitOn ",").map (fun s => s.trimAscii.toString)
  if !origins.all validOrigin then throw "NYXIS_CORS_ORIGINS is invalid"
  return { allowedOrigins := origins.eraseDups }

def allowed (config : Config) (headers : Std.Http.Headers) : Option Std.Http.Header.Value := do
  let values ← headers.getAll? .origin
  let [origin] := values.toList | none
  if validOrigin origin.value && config.allowedOrigins.contains origin.value then
    some origin
  else none

def decorate (config : Config) (headers : Std.Http.Headers) (preflight : Bool)
    (response : Std.Http.Response Std.Http.Body.Any) : Std.Http.Response Std.Http.Body.Any := Id.run do
  -- Add Vary even for rejected or missing origins, so that a shared cache cannot reuse an allowance.
  let mut result := { response with line.headers := response.line.headers.insert! "Vary" "Origin" }
  if let some origin := allowed config headers then
    result := { result with line.headers := result.line.headers.insert (Std.Http.Header.Name.ofString! "Access-Control-Allow-Origin") origin }
    if preflight then
      -- Allow Authorization and, by the texts of this list and of `Http.RequestHeader.name` (not stated by a
      -- theorem), every request header passed to handlers. If-Match and
      -- If-None-Match always need the preflight's allowance; Content-Type, Accept and Accept-Language need it
      -- depending on their values.
      result := { result with line.headers := (result.line.headers
        |>.insert! "Access-Control-Allow-Methods" "GET, POST, PUT, PATCH, DELETE, OPTIONS"
        |>.insert! "Access-Control-Allow-Headers"
          "Authorization, Content-Type, Accept, Accept-Language, If-Match, If-None-Match") }
    else
      -- Of the response headers a handler can set, expose ETag and Location, which a page cannot read otherwise.
      result := { result with line.headers := result.line.headers.insert! "Access-Control-Expose-Headers" "ETag, Location" }
  return result

/-- Every OPTIONS request finishes before body reading, authentication, routing and DB IO. Credentials and cookies are
not allowed. Browser clients use the Bearer header. -/
def wrap (config : Config)
    (next : Std.Http.Request Std.Http.Body.Stream →
      ContextAsync (Std.Http.Response Std.Http.Body.Any))
    (req : Std.Http.Request Std.Http.Body.Stream) :
    ContextAsync (Std.Http.Response Std.Http.Body.Any) := do
  if req.line.method == .options then
    let response ← (Std.Http.Response.withStatus .noContent).text ""
    return decorate config req.line.headers true response
  return decorate config req.line.headers false (← next req)

/-- For OPTIONS, build a fixed 204 response that is independent of an arbitrary next step `next`. No handler,
authentication, authorization or DB processing is invoked. -/
theorem wrap_options (config : Config) (next)
    (req : Std.Http.Request Std.Http.Body.Stream) (h : req.line.method = .options) :
    wrap config next req = (do
      let response ← (Std.Http.Response.withStatus .noContent).text ""
      return decorate config req.line.headers true response) := by
  unfold wrap
  rw [h]
  rfl

/-! ## What the decoration adds

The theorems of this section are equations about the pure functions `allowed`, `decorate` and `parse` and about `wrap`.
They say which headers nyxis adds and when. They say nothing about what `validOrigin` accepts or what a browser does
with the headers. What the standard library's reading functions return after the inserts is the section "Reading the
headers back" below; how a server writes the collection to the connection is not stated anywhere here. -/

/-- `allowed` returns an origin only when the request has exactly one `Origin` header, that header is the returned
value, it is a valid origin, and it is one of the configured origins. -/
theorem allowed_some (config : Config) (headers : Std.Http.Headers) (origin : Std.Http.Header.Value)
    (h : allowed config headers = some origin) :
    ∃ values, headers.getAll? .origin = some values ∧ values.toList = [origin] ∧
      validOrigin origin.value = true ∧ origin.value ∈ config.allowedOrigins := by
  unfold allowed at h
  cases hv : headers.getAll? .origin with
  | none => simp [hv] at h
  | some values =>
    simp only [hv, Option.bind_eq_bind, Option.bind_some] at h
    rcases hl : values.toList with _ | ⟨o, _ | ⟨o2, rest⟩⟩
    · simp [hl] at h
    · simp [hl] at h
      obtain ⟨⟨h1, h2⟩, rfl⟩ := h
      exact ⟨values, rfl, hl, h1, h2⟩
    · simp [hl] at h

/-- Without an allowed origin, `decorate` adds `Vary: Origin` and nothing else, for a preflight or not. -/
theorem decorate_denied (config : Config) (headers : Std.Http.Headers) (preflight : Bool)
    (response : Std.Http.Response Std.Http.Body.Any) (h : allowed config headers = none) :
    decorate config headers preflight response =
      { response with line.headers := response.line.headers.insert! "Vary" "Origin" } := by
  simp [decorate, h, Id.run]
  rfl

/-- With an allowed origin, a preflight response gets exactly `Vary`, `Access-Control-Allow-Origin` with the request's own
origin, and the two fixed lists of methods and headers. -/
theorem decorate_preflight (config : Config) (headers : Std.Http.Headers) (origin : Std.Http.Header.Value)
    (response : Std.Http.Response Std.Http.Body.Any) (h : allowed config headers = some origin) :
    decorate config headers true response =
      { response with line.headers := (((response.line.headers.insert! "Vary" "Origin").insert
          (Std.Http.Header.Name.ofString! "Access-Control-Allow-Origin") origin)
        |>.insert! "Access-Control-Allow-Methods" "GET, POST, PUT, PATCH, DELETE, OPTIONS"
        |>.insert! "Access-Control-Allow-Headers"
          "Authorization, Content-Type, Accept, Accept-Language, If-Match, If-None-Match") } := by
  simp [decorate, h, Id.run]
  rfl

/-- With an allowed origin, a response that is not a preflight gets exactly `Vary`, `Access-Control-Allow-Origin` with the
request's own origin, and the fixed `Access-Control-Expose-Headers`. -/
theorem decorate_actual (config : Config) (headers : Std.Http.Headers) (origin : Std.Http.Header.Value)
    (response : Std.Http.Response Std.Http.Body.Any) (h : allowed config headers = some origin) :
    decorate config headers false response =
      { response with line.headers := (((response.line.headers.insert! "Vary" "Origin").insert
          (Std.Http.Header.Name.ofString! "Access-Control-Allow-Origin") origin)
        |>.insert! "Access-Control-Expose-Headers" "ETag, Location") } := by
  simp [decorate, h, Id.run]
  rfl

/-- `decorate` changes only the headers: the status, the version and the body are those of the given response. -/
theorem decorate_rest (config : Config) (headers : Std.Http.Headers) (preflight : Bool)
    (response : Std.Http.Response Std.Http.Body.Any) :
    (decorate config headers preflight response).line.status = response.line.status ∧
    (decorate config headers preflight response).line.version = response.line.version ∧
    (decorate config headers preflight response).body = response.body := by
  cases h : allowed config headers with
  | none => rw [decorate_denied _ _ _ _ h]; exact ⟨rfl, rfl, rfl⟩
  | some o =>
    cases preflight
    · rw [decorate_actual _ _ _ _ h]; exact ⟨rfl, rfl, rfl⟩
    · rw [decorate_preflight _ _ _ _ h]; exact ⟨rfl, rfl, rfl⟩

/-- Every origin of a configuration that `parse` accepted satisfies `validOrigin`. -/
theorem parse_valid (setting : String) (config : Config) (h : parse setting = .ok config) :
    ∀ o ∈ config.allowedOrigins, validOrigin o = true := by
  unfold parse at h
  by_cases he : setting.isEmpty = true
  · simp [he, pure, Except.pure] at h
    subst h
    intro o ho
    cases ho
  · simp [he, pure, Except.pure, bind, Except.bind] at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · rename_i hn
      cases h
      intro o ho
      simp at ho
      obtain ⟨x, hx, rfl⟩ := ho
      cases hval : validOrigin x.trimAscii.copy with
      | true => rfl
      | false => exact absurd ⟨x, hx, hval⟩ hn

/-- The converse of `allowed_some` joined with it: `allowed` returns an origin exactly when the request has exactly one
`Origin` header, that header is the returned value, it is a valid origin, and it is one of the configured origins. -/
theorem allowed_eq_some_iff (config : Config) (headers : Std.Http.Headers) (origin : Std.Http.Header.Value) :
    allowed config headers = some origin ↔
      ∃ values, headers.getAll? .origin = some values ∧ values.toList = [origin] ∧
        validOrigin origin.value = true ∧ origin.value ∈ config.allowedOrigins := by
  constructor
  · exact allowed_some config headers origin
  · rintro ⟨values, hv, hl, h1, h2⟩
    unfold allowed
    simp [hv, hl, h1, h2]

/-- `allowed` returns nothing exactly when no value satisfies the four conditions of `allowed_eq_some_iff`. -/
theorem allowed_eq_none_iff (config : Config) (headers : Std.Http.Headers) :
    allowed config headers = none ↔
      ¬ ∃ origin values, headers.getAll? .origin = some values ∧ values.toList = [origin] ∧
        validOrigin origin.value = true ∧ origin.value ∈ config.allowedOrigins := by
  constructor
  · rintro h ⟨origin, hex⟩
    rw [(allowed_eq_some_iff config headers origin).mpr hex] at h
    cases h
  · intro h
    cases ha : allowed config headers with
    | none => rfl
    | some origin => exact absurd ⟨origin, (allowed_eq_some_iff config headers origin).mp ha⟩ h

/-- What `parse` accepts: the empty setting gives the configuration with no origin; a setting that is not empty is
accepted exactly when every comma-separated item, trimmed, is a valid origin, and the configuration is then those items
in order without repetition. -/
theorem parse_ok_iff (setting : String) (config : Config) :
    parse setting = .ok config ↔
      (setting.isEmpty = true ∧ config.allowedOrigins = []) ∨
      (setting.isEmpty = false ∧
        ((setting.splitOn ",").map (fun s => s.trimAscii.toString)).all validOrigin = true ∧
        config.allowedOrigins = ((setting.splitOn ",").map (fun s => s.trimAscii.toString)).eraseDups) := by
  obtain ⟨origins⟩ := config
  unfold parse
  by_cases he : setting.isEmpty = true
  · simp only [he, ite_true, pure, Except.pure, Except.ok.injEq, Config.mk.injEq]
    simp
  · simp [he, pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    split
    · rename_i hex
      obtain ⟨x, hx, hv⟩ := hex
      simp only [reduceCtorEq, false_iff, not_and]
      intro hall
      rw [hall x hx] at hv
      cases hv
    · rename_i hn
      simp only [Except.ok.injEq, Config.mk.injEq]
      constructor
      · intro h
        refine ⟨fun x hx => ?_, h.symm⟩
        cases hval : validOrigin x.trimAscii.copy with
        | true => rfl
        | false => exact absurd ⟨x, hx, hval⟩ hn
      · intro h
        exact h.2.symm

/-- What `parse` rejects: a setting that is not empty and has an item that, trimmed, is not a valid origin. The error is
one fixed text, which carries no part of the setting. -/
theorem parse_error_iff (setting : String) (message : String) :
    parse setting = .error message ↔
      setting.isEmpty = false ∧
      ((setting.splitOn ",").map (fun s => s.trimAscii.toString)).all validOrigin = false ∧
      message = "NYXIS_CORS_ORIGINS is invalid" := by
  unfold parse
  by_cases he : setting.isEmpty = true
  · simp [he, pure, Except.pure]
  · simp [he, pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    split
    · rename_i hex
      simp only [Except.error.injEq]
      constructor
      · intro h
        exact ⟨hex, h.symm⟩
      · intro h
        exact h.2.symm
    · rename_i hn
      simp only [reduceCtorEq, false_iff, not_and]
      intro hex
      exact absurd hex hn

/-- For a method other than OPTIONS, `wrap` is the next step followed by `decorate` (not a preflight) of its response. -/
theorem wrap_other (config : Config) (next)
    (req : Std.Http.Request Std.Http.Body.Stream) (h : (req.line.method == .options) = false) :
    wrap config next req = (do return decorate config req.line.headers false (← next req)) := by
  unfold wrap
  simp [h]

/-- The CORS layer does not turn a response into a failure. If the next step, whenever it returns, returns a ready
response (never a failure value), then so does the actual `wrap`: for OPTIONS it is the fixed 204 with the decoration,
built without the next step; for any other method it is the next step's response with the decoration, from the state the
next step left. Says nothing about whether the next step or the conversion returns. -/
theorem wrap_ne_error (config : Config)
    (next : Std.Http.Request Std.Http.Body.Stream → ContextAsync (Std.Http.Response Std.Http.Body.Any))
    (req : Std.Http.Request Std.Http.Body.Stream) (ctx : Std.CancellationContext)
    (hnext : ∀ (w₀ w₁ : Void IO.RealWorld)
      (p : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any))),
      (next req ctx).toRawBaseIO w₀ = .mk p w₁ →
        (∃ response, p = .pure (.ok response)) ∧ ∀ e, p.get ≠ .error e)
    (w w' : Void IO.RealWorld)
    (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any)))
    (h : (wrap config next req ctx).toRawBaseIO w = .mk pending w') :
    (∃ response, pending = .pure (.ok response)) ∧ ∀ e, pending.get ≠ .error e := by
  cases ho : (req.line.method == .options) with
  | true =>
    have hw : wrap config next req = (do
        let response ← (Std.Http.Response.withStatus .noContent).text ""
        return decorate config req.line.headers true response) := by
      unfold wrap
      simp [ho]
    rw [hw] at h
    cases hx : ((Std.Http.Response.withStatus .noContent).text "").toRawBaseIO w with
    | mk p w1 =>
      obtain ⟨⟨response, rfl⟩, _⟩ := HttpResponse.text_ne_error _ _ w w1 p hx
      change (EAsync.bind ((Std.Http.Response.withStatus .noContent).text "")
        (fun response => EAsync.pure (decorate config req.line.headers true response))).toRawBaseIO w = _ at h
      simp only [EAsync.bind, BaseAsync.bind, BaseAsync.mk, BaseAsync.toRawBaseIO] at h hx
      simp only [bind, instMonadBaseIO._aux_13, ST.bind] at h
      rw [hx] at h
      change ST.Out.mk (.pure (.ok _)) w1 = .mk pending w' at h
      cases h
      exact ⟨⟨_, rfl⟩, fun e hv => by cases hv⟩
  | false =>
    rw [wrap_other config next req ho] at h
    cases hx : (next req ctx).toRawBaseIO w with
    | mk p w1 =>
      obtain ⟨⟨response, rfl⟩, _⟩ := hnext w w1 p hx
      change (EAsync.bind (next req ctx)
        (fun response => EAsync.pure (decorate config req.line.headers false response))).toRawBaseIO w = _ at h
      simp only [EAsync.bind, BaseAsync.bind, BaseAsync.mk, BaseAsync.toRawBaseIO] at h hx
      simp only [bind, instMonadBaseIO._aux_13, ST.bind] at h
      rw [hx] at h
      change ST.Out.mk (.pure (.ok _)) w1 = .mk pending w' at h
      cases h
      exact ⟨⟨_, rfl⟩, fun e hv => by cases hv⟩

/-! ## Reading the headers back

`decorate` adds headers with `Std.Http.Headers.insert`. The theorems above say which inserts are made. The theorems of
this section say what the standard library's own reading functions (`getAll?`, `get?`, `getLast?`, `toList`) return
after those inserts. `Std.Http.Headers` is a flat array of (name, value) entries with a hash map from a name to the
positions of its entries; an insert appends an entry and its position. The proofs go through the definitions of
`Std.Internal.IndexMultiMap` and the hash map lemmas of the standard library. They say nothing about how a server
writes the collection to the connection. -/

section ReadBack
open Std Std.Internal

variable {α : Type u} {β : Type v} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]

/-- `getAll?` without the dependent types: the positions recorded for the key, each read from the entries. -/
private theorem getAll?_spec (m : IndexMultiMap α β) (k : α) :
    (m.getAll? k).map (·.map some) =
      (m.indexes[k]?).map (fun idxs => idxs.map (fun i => (m.entries[i]?).map (·.2))) := by
  unfold IndexMultiMap.getAll?
  split
  · rename_i h
    have hm : k ∈ m.indexes := h
    have hv := (m.validity k hm).2
    simp only [Option.map_some, IndexMultiMap.getAll]
    rw [HashMap.getElem?_eq_some_getElem hm]
    simp only [Option.map_some, Option.some.injEq]
    apply Array.ext
    · simp
    · intro i h1 h2
      simp
      have := hv ((m.indexes.get k hm)[i]'(by simpa using h1)) (Array.getElem_mem _)
      simp [HashMap.get_eq_getElem] at this ⊢
      rw [Array.getElem?_eq_getElem this]
      simp
  · rename_i h
    have hm : k ∉ m.indexes := h
    simp [HashMap.getElem?_eq_none hm]

private theorem map_some_inj {a b : Option (Array β)} (h : a.map (·.map some) = b.map (·.map some)) : a = b := by
  cases a <;> cases b <;> simp at h
  · rfl
  · rename_i x y
    congr 1
    apply Array.ext
    · simpa using congrArg Array.size h
    · intro i h1 h2
      have := congrArg (fun (a : Array (Option β)) => a[i]?) h
      simpa [h1, h2] using this

private theorem indexes_valid (m : IndexMultiMap α β) (k : α) (idxs : Array Nat) (h : m.indexes[k]? = some idxs) :
    0 < idxs.size ∧ ∀ i ∈ idxs, i < m.entries.size := by
  have hm : k ∈ m.indexes := by
    rw [HashMap.mem_iff_isSome_getElem?, h]; rfl
  have hv := m.validity k hm
  have he : m.indexes.get k hm = idxs := by
    have := HashMap.getElem?_eq_some_getElem hm
    rw [h] at this
    simpa [HashMap.get_eq_getElem] using this.symm
  rw [he] at hv
  exact hv

private theorem multi_getAll?_insert_self (m : IndexMultiMap α β) (k : α) (v : β) :
    (m.insert k v).getAll? k = some (((m.getAll? k).getD #[]).push v) := by
  apply map_some_inj
  rw [getAll?_spec]
  have hs := getAll?_spec m k
  simp only [IndexMultiMap.insert, HashMap.getElem?_alter_self]
  cases hi : m.indexes[k]? with
  | none =>
    rw [hi] at hs
    cases hg : m.getAll? k with
    | some x => rw [hg] at hs; simp at hs
    | none => simp
  | some idxs =>
    rw [hi] at hs
    have hv := (indexes_valid m k idxs hi).2
    cases hg : m.getAll? k with
    | none => rw [hg] at hs; simp at hs
    | some x =>
      rw [hg] at hs
      simp only [Option.map_some, Option.some.injEq] at hs
      simp only [Option.map_some, Option.getD_some, Array.map_push, Option.some.injEq]
      rw [hs]
      simp only [Array.getElem?_push_size, Option.map_some]
      congr 1
      apply Array.map_congr_left
      intro i hi'
      rw [Array.getElem?_push_lt (hv i hi')]
      rw [Array.getElem?_eq_getElem (hv i hi')]

private theorem multi_getAll?_insert_of_ne (m : IndexMultiMap α β) (k k' : α) (v : β) (hne : (k == k') = false) :
    (m.insert k v).getAll? k' = m.getAll? k' := by
  apply map_some_inj
  rw [getAll?_spec, getAll?_spec]
  simp only [IndexMultiMap.insert, HashMap.getElem?_alter, hne]
  cases hi : m.indexes[k']? with
  | none => simp
  | some idxs =>
    have hv := (indexes_valid m k' idxs hi).2
    simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq]
    apply Array.map_congr_left
    intro i hi'
    rw [Array.getElem?_push_lt (hv i hi')]
    rw [Array.getElem?_eq_getElem (hv i hi')]

omit [EquivBEq α] [LawfulHashable α] in
private theorem multi_get?_eq (m : IndexMultiMap α β) (k : α) :
    m.get? k = (m.getAll? k).bind (·[0]?) := by
  unfold IndexMultiMap.get? IndexMultiMap.getAll?
  split
  · rename_i h
    have hm : k ∈ m.indexes := h
    have hp := (m.validity k hm).1
    simp only [Option.bind_some, IndexMultiMap.get, IndexMultiMap.getAll]
    rw [Array.getElem?_eq_getElem (by simpa using hp)]
    simp
    split
    rfl
  · rfl

omit [EquivBEq α] [LawfulHashable α] in
private theorem multi_getAll?_size (m : IndexMultiMap α β) (k : α) (x : Array β) (h : m.getAll? k = some x) :
    0 < x.size := by
  unfold IndexMultiMap.getAll? at h
  split at h
  · rename_i hk
    have hm : k ∈ m.indexes := hk
    have hp := (m.validity k hm).1
    cases h
    simpa [IndexMultiMap.getAll] using hp
  · cases h

end ReadBack

/-- After an insert, all the values of the inserted name are the values it had, in order, and then the inserted
value. -/
theorem headers_getAll?_insert_self (headers : Std.Http.Headers) (name : Std.Http.Header.Name)
    (value : Std.Http.Header.Value) :
    (headers.insert name value).getAll? name = some (((headers.getAll? name).getD #[]).push value) :=
  multi_getAll?_insert_self headers.map name value

/-- An insert does not change the values of any other name. -/
theorem headers_getAll?_insert_of_ne (headers : Std.Http.Headers) (name other : Std.Http.Header.Name)
    (value : Std.Http.Header.Value) (h : name ≠ other) :
    (headers.insert name value).getAll? other = headers.getAll? other :=
  multi_getAll?_insert_of_ne headers.map name other value (by simpa using h)

/-- The single-value lookup `get?` is the first of all the values. -/
theorem headers_get?_eq (headers : Std.Http.Headers) (name : Std.Http.Header.Name) :
    headers.get? name = (headers.getAll? name).bind (·[0]?) :=
  multi_get?_eq headers.map name

/-- The lookup `getLast?` is the last of all the values. -/
theorem headers_getLast?_eq (headers : Std.Http.Headers) (name : Std.Http.Header.Name) :
    headers.getLast? name = (headers.getAll? name).bind (·.back?) := by
  show headers.map.getLast? name = (headers.map.getAll? name).bind (·.back?)
  unfold Std.Internal.IndexMultiMap.getLast?
  cases headers.map.getAll? name <;> rfl

/-- After an insert, the single-value lookup of the inserted name returns the first value the name already had, and
the inserted value when the name had none. -/
theorem headers_get?_insert_self (headers : Std.Http.Headers) (name : Std.Http.Header.Name)
    (value : Std.Http.Header.Value) :
    (headers.insert name value).get? name = some ((headers.get? name).getD value) := by
  rw [headers_get?_eq, headers_get?_eq, headers_getAll?_insert_self]
  cases hg : headers.getAll? name with
  | none => simp
  | some x =>
    have hp := multi_getAll?_size headers.map name x hg
    simp [Array.getElem?_eq_getElem hp, Array.getElem_push_lt hp]

/-- After an insert, the last value of the inserted name is the inserted value. -/
theorem headers_getLast?_insert_self (headers : Std.Http.Headers) (name : Std.Http.Header.Name)
    (value : Std.Http.Header.Value) :
    (headers.insert name value).getLast? name = some value := by
  rw [headers_getLast?_eq, headers_getAll?_insert_self]
  simp

/-- The flat list of entries after an insert is the list before with the inserted entry at the end. (The library's
`fold` and `Encode` walk the same entry array; the server changes the collection further before it encodes it, which
no theorem here covers.) -/
theorem headers_toList_insert (headers : Std.Http.Headers) (name : Std.Http.Header.Name)
    (value : Std.Http.Header.Value) :
    (headers.insert name value).toList = headers.toList ++ [(name, value)] := by
  show (headers.map.entries.push (name, value)).toList = headers.map.entries.toList ++ [(name, value)]
  simp

/-- The entries `decorate` adds, in order. With no allowed origin it is `Vary` alone. -/
def added (config : Config) (headers : Std.Http.Headers) (preflight : Bool) :
    List (Std.Http.Header.Name × Std.Http.Header.Value) :=
  (Std.Http.Header.Name.ofString! "Vary", Std.Http.Header.Value.ofString! "Origin") ::
  match allowed config headers with
  | none => []
  | some origin =>
    (Std.Http.Header.Name.ofString! "Access-Control-Allow-Origin", origin) ::
    if preflight then
      [(Std.Http.Header.Name.ofString! "Access-Control-Allow-Methods",
          Std.Http.Header.Value.ofString! "GET, POST, PUT, PATCH, DELETE, OPTIONS"),
        (Std.Http.Header.Name.ofString! "Access-Control-Allow-Headers",
          Std.Http.Header.Value.ofString!
            "Authorization, Content-Type, Accept, Accept-Language, If-Match, If-None-Match")]
    else
      [(Std.Http.Header.Name.ofString! "Access-Control-Expose-Headers",
          Std.Http.Header.Value.ofString! "ETag, Location")]

/-- The actual `decorate` is the inserts of `added`, in order, into the headers of the given response. -/
theorem decorate_eq_added (config : Config) (headers : Std.Http.Headers) (preflight : Bool)
    (response : Std.Http.Response Std.Http.Body.Any) :
    decorate config headers preflight response =
      { response with line.headers :=
          (added config headers preflight).foldl (fun h p => h.insert p.1 p.2) response.line.headers } := by
  unfold added
  cases h : allowed config headers with
  | none => rw [decorate_denied _ _ _ _ h]; rfl
  | some origin =>
    cases preflight
    · rw [decorate_actual _ _ _ _ h]; rfl
    · rw [decorate_preflight _ _ _ _ h]; rfl

/-- Inserting a list of entries: all the values of a name afterwards are the values it had and then the values of the
entries of that name, in order; a name with no entry in the list keeps what it had. -/
theorem headers_getAll?_foldl (l : List (Std.Http.Header.Name × Std.Http.Header.Value)) (headers : Std.Http.Headers)
    (name : Std.Http.Header.Name) :
    (l.foldl (fun h p => h.insert p.1 p.2) headers).getAll? name =
      if (l.filter (fun p => p.1 == name)).isEmpty then headers.getAll? name
      else some (((headers.getAll? name).getD #[]) ++ ((l.filter (fun p => p.1 == name)).map (·.2)).toArray) := by
  induction l generalizing headers with
  | nil => simp
  | cons p rest ih =>
    rw [List.foldl_cons, ih]
    by_cases hp : p.1 = name
    · subst hp
      rw [headers_getAll?_insert_self]
      simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true,
        Option.getD_some, List.map_cons]
      split
      · rename_i he
        rw [List.isEmpty_iff] at he
        simp [he]
      · simp
    · rw [headers_getAll?_insert_of_ne _ _ _ _ hp]
      have hb : (p.1 == name) = false := by simpa using hp
      simp only [List.filter_cons, hb, Bool.false_eq_true, ↓reduceIte]

/-- The flat list of entries after inserting a list of entries is the list before followed by the inserted entries. -/
theorem headers_toList_foldl (l : List (Std.Http.Header.Name × Std.Http.Header.Value)) (headers : Std.Http.Headers) :
    (l.foldl (fun h p => h.insert p.1 p.2) headers).toList = headers.toList ++ l := by
  induction l generalizing headers with
  | nil => simp
  | cons p rest ih => rw [List.foldl_cons, ih, headers_toList_insert]; simp

/-- What every reader of all the values of a name sees after the actual `decorate`: the values the response had, then
the values nyxis added under that name (`added`), in order. A name nyxis did not add keeps the response's values. -/
theorem decorate_getAll? (config : Config) (headers : Std.Http.Headers) (preflight : Bool)
    (response : Std.Http.Response Std.Http.Body.Any) (name : Std.Http.Header.Name) :
    (decorate config headers preflight response).line.headers.getAll? name =
      if ((added config headers preflight).filter (fun p => p.1 == name)).isEmpty then
        response.line.headers.getAll? name
      else some (((response.line.headers.getAll? name).getD #[]) ++
        (((added config headers preflight).filter (fun p => p.1 == name)).map (·.2)).toArray) := by
  rw [decorate_eq_added]
  exact headers_getAll?_foldl _ _ _

/-- The flat list of entries after the actual `decorate` is the response's entries followed by `added`: nyxis removes
and rewrites no header of the response. -/
theorem decorate_toList (config : Config) (headers : Std.Http.Headers) (preflight : Bool)
    (response : Std.Http.Response Std.Http.Body.Any) :
    (decorate config headers preflight response).line.headers.toList =
      response.line.headers.toList ++ added config headers preflight := by
  rw [decorate_eq_added]
  exact headers_toList_foldl _ _

/-! ### The fixed names and values

`decorate` writes its names and fixed values as text and converts them with `Header.Name.ofString!` and
`Header.Value.ofString!`, which trim, lowercase (names) and validate. The theorems below evaluate those conversions: the
five names are the lowercase texts, they are pairwise different, and the four fixed values are the texts as
written. -/

/-- `String.trimAscii` leaves a text that neither starts nor ends with a whitespace character as it is. -/
private theorem trimAscii_of_ends (s : String) (hh : ∀ c, s.toList.head? = some c → c.isWhitespace = false)
    (hl : ∀ c, s.toList.getLast? = some c → c.isWhitespace = false) :
    s.trimAscii.toString = s := by
  let a := s.toSlice.dropWhile Char.isWhitespace
  have h1 : (s.toSlice.takeWhile Char.isWhitespace).copy ++ a.copy = s := by
    have := String.Slice.takeWhile_append_dropWhile (pat := Char.isWhitespace) (s := s.toSlice)
    rwa [String.copy_toSlice] at this
  have h2 : (a.dropEndWhile Char.isWhitespace).copy ++ (a.takeEndWhile Char.isWhitespace).copy = a.copy :=
    String.Slice.dropEndWhile_append_takeEndWhile
  have ht : s.trimAscii.toString = (a.dropEndWhile Char.isWhitespace).copy := rfl
  have hp : (s.toSlice.takeWhile Char.isWhitespace).all Char.isWhitespace = true := String.Slice.all_takeWhile
  have hq : (a.takeEndWhile Char.isWhitespace).revAll Char.isWhitespace = true :=
    String.Slice.revAll_takeEndWhile
  rw [String.Slice.all_bool_eq, List.all_eq_true] at hp
  rw [String.Slice.revAll_bool_eq, List.all_eq_true] at hq
  have e1 : (s.toSlice.takeWhile Char.isWhitespace).copy = "" := by
    rw [← String.toList_eq_nil_iff]
    cases hc : (s.toSlice.takeWhile Char.isWhitespace).copy.toList with
    | nil => rfl
    | cons c cs =>
      have hw := hp c (by rw [hc]; exact List.mem_cons_self)
      have hm : s.toList.head? = some c := by rw [← h1, String.toList_append, hc]; rfl
      rw [hh c hm] at hw
      cases hw
  rw [e1, String.empty_append] at h1
  have e2 : (a.takeEndWhile Char.isWhitespace).copy = "" := by
    rw [← String.toList_eq_nil_iff]
    cases hc : (a.takeEndWhile Char.isWhitespace).copy.toList with
    | nil => rfl
    | cons c cs =>
      cases hd : (c :: cs).getLast? with
      | none => simp at hd
      | some d =>
        have hw := hq d (by rw [hc]; exact List.mem_of_getLast? hd)
        have hm : s.toList.getLast? = some d := by
          rw [← h1, ← h2, String.toList_append, hc, List.getLast?_append, hd]; rfl
        rw [hl d hm] at hw
        cases hw
  rw [e2, String.append_empty] at h2
  rw [ht, h2, h1]

/-- The name `Header.Name.ofString!` makes of a text that neither starts nor ends with whitespace and whose lowercase
form is a token: the lowercase form. -/
private theorem name_value (s : String) (ht : s.trimAscii.toString = s)
    (hk : Std.Http.Internal.isToken s.toLower = true) :
    (Std.Http.Header.Name.ofString! s).value = s.toLower := by
  unfold Std.Http.Header.Name.ofString! Std.Http.Header.Name.ofString?
  simp only [ht]
  have hc := And.intro hk (Std.Http.Internal.IsLowerCase.isLowerCase_toLower (s := s))
  split <;> rename_i h <;> split at h <;> first | (cases h; rfl) | (exact absurd hc ‹_›) | cases h

/-- The value `Header.Value.ofString!` makes of a valid text that neither starts nor ends with whitespace: the text. -/
private theorem value_value (s : String) (ht : s.trimAscii.toString = s)
    (hv : Std.Http.Header.IsValidHeaderValue s) :
    (Std.Http.Header.Value.ofString! s).value = s := by
  unfold Std.Http.Header.Value.ofString! Std.Http.Header.Value.ofString?
  simp only [ht]
  split <;> rename_i h <;> split at h <;> first | (cases h; rfl) | (exact absurd hv ‹_›) | cases h

private theorem lower_eq (s t : String) (h : s.toList.map Char.toLower = t.toList) : s.toLower = t := by
  rw [← String.toList_inj, String.toLower, String.toList_map, h]

private theorem token_of (t : String) (h : (¬ t.toList.isEmpty ∧ t.toList.all Std.Http.Internal.Char.tchar) ) :
    Std.Http.Internal.isToken t = true := by
  simpa [Std.Http.Internal.isToken] using h

/-- The five names `decorate` uses are these lowercase texts. -/
theorem name_values :
    (Std.Http.Header.Name.ofString! "Vary").value = "vary" ∧
    (Std.Http.Header.Name.ofString! "Access-Control-Allow-Origin").value = "access-control-allow-origin" ∧
    (Std.Http.Header.Name.ofString! "Access-Control-Allow-Methods").value = "access-control-allow-methods" ∧
    (Std.Http.Header.Name.ofString! "Access-Control-Allow-Headers").value = "access-control-allow-headers" ∧
    (Std.Http.Header.Name.ofString! "Access-Control-Expose-Headers").value = "access-control-expose-headers" := by
  have e1 : "Vary".toLower = "vary" := lower_eq _ _ (by decide)
  have e2 : "Access-Control-Allow-Origin".toLower = "access-control-allow-origin" := lower_eq _ _ (by decide)
  have e3 : "Access-Control-Allow-Methods".toLower = "access-control-allow-methods" := lower_eq _ _ (by decide)
  have e4 : "Access-Control-Allow-Headers".toLower = "access-control-allow-headers" := lower_eq _ _ (by decide)
  have e5 : "Access-Control-Expose-Headers".toLower = "access-control-expose-headers" := lower_eq _ _ (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [name_value _ (trimAscii_of_ends _ (by decide) (by decide)) (by rw [e1]; exact token_of _ (by decide)), e1]
  · rw [name_value _ (trimAscii_of_ends _ (by decide) (by decide)) (by rw [e2]; exact token_of _ (by decide)), e2]
  · rw [name_value _ (trimAscii_of_ends _ (by decide) (by decide)) (by rw [e3]; exact token_of _ (by decide)), e3]
  · rw [name_value _ (trimAscii_of_ends _ (by decide) (by decide)) (by rw [e4]; exact token_of _ (by decide)), e4]
  · rw [name_value _ (trimAscii_of_ends _ (by decide) (by decide)) (by rw [e5]; exact token_of _ (by decide)), e5]

/-- The five names `decorate` uses are pairwise different, so the values read under one of them are not those inserted
under another. -/
theorem names_nodup :
    (["Vary", "Access-Control-Allow-Origin", "Access-Control-Allow-Methods", "Access-Control-Allow-Headers",
      "Access-Control-Expose-Headers"].map Std.Http.Header.Name.ofString!).Nodup := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := name_values
  have ne : ∀ (a b : Std.Http.Header.Name), a.value ≠ b.value → a ≠ b :=
    fun a b h e => h (congrArg (·.value) e)
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> apply ne <;>
    simp only [h1, h2, h3, h4, h5] <;> decide

/-- The four fixed values `decorate` inserts are the texts as written. -/
theorem fixed_values :
    (Std.Http.Header.Value.ofString! "Origin").value = "Origin" ∧
    (Std.Http.Header.Value.ofString! "GET, POST, PUT, PATCH, DELETE, OPTIONS").value =
      "GET, POST, PUT, PATCH, DELETE, OPTIONS" ∧
    (Std.Http.Header.Value.ofString!
      "Authorization, Content-Type, Accept, Accept-Language, If-Match, If-None-Match").value =
      "Authorization, Content-Type, Accept, Accept-Language, If-Match, If-None-Match" ∧
    (Std.Http.Header.Value.ofString! "ETag, Location").value = "ETag, Location" := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact value_value _ (trimAscii_of_ends _ (by decide) (by decide)) (by decide)

/-- What a reader of all the `Access-Control-Allow-Origin` values sees after the actual `decorate`. Without an allowed
origin: exactly the values the response already had (nyxis adds none). With an allowed origin: those values and then
the request's own origin as the last one. -/
theorem decorate_allowOrigin (config : Config) (headers : Std.Http.Headers) (preflight : Bool)
    (response : Std.Http.Response Std.Http.Body.Any) :
    (decorate config headers preflight response).line.headers.getAll?
        (Std.Http.Header.Name.ofString! "Access-Control-Allow-Origin") =
      match allowed config headers with
      | none => response.line.headers.getAll? (Std.Http.Header.Name.ofString! "Access-Control-Allow-Origin")
      | some origin => some (((response.line.headers.getAll?
          (Std.Http.Header.Name.ofString! "Access-Control-Allow-Origin")).getD #[]).push origin) := by
  have hn := names_nodup
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hn
  obtain ⟨⟨a1, _, _, _⟩, ⟨a2, a3, a4⟩, _, _⟩ := hn
  have b1 : (Std.Http.Header.Name.ofString! "Vary" ==
    Std.Http.Header.Name.ofString! "Access-Control-Allow-Origin") = false := by simpa using a1
  have b2 : (Std.Http.Header.Name.ofString! "Access-Control-Allow-Methods" ==
    Std.Http.Header.Name.ofString! "Access-Control-Allow-Origin") = false := by simpa using Ne.symm a2
  have b3 : (Std.Http.Header.Name.ofString! "Access-Control-Allow-Headers" ==
    Std.Http.Header.Name.ofString! "Access-Control-Allow-Origin") = false := by simpa using Ne.symm a3
  have b4 : (Std.Http.Header.Name.ofString! "Access-Control-Expose-Headers" ==
    Std.Http.Header.Name.ofString! "Access-Control-Allow-Origin") = false := by simpa using Ne.symm a4
  rw [decorate_getAll?]
  unfold added
  cases allowed config headers with
  | none => simp [b1]
  | some origin => cases preflight <;> simp [b1, b2, b3, b4]

/-- With an allowed origin, after the actual `decorate` the last `Access-Control-Allow-Origin` value is the request's
own origin, and the single-value lookup returns it when the response carried no such header, and otherwise the first
value the response carried. -/
theorem decorate_allowOrigin_single (config : Config) (headers : Std.Http.Headers) (preflight : Bool)
    (response : Std.Http.Response Std.Http.Body.Any) (origin : Std.Http.Header.Value)
    (h : allowed config headers = some origin) :
    (decorate config headers preflight response).line.headers.getLast?
        (Std.Http.Header.Name.ofString! "Access-Control-Allow-Origin") = some origin ∧
    (decorate config headers preflight response).line.headers.get?
        (Std.Http.Header.Name.ofString! "Access-Control-Allow-Origin") =
      some ((response.line.headers.get?
        (Std.Http.Header.Name.ofString! "Access-Control-Allow-Origin")).getD origin) := by
  have ha := decorate_allowOrigin config headers preflight response
  rw [h] at ha
  refine ⟨?_, ?_⟩
  · rw [headers_getLast?_eq, ha]; simp
  · rw [headers_get?_eq, headers_get?_eq, ha]
    cases hg : response.line.headers.getAll? (Std.Http.Header.Name.ofString! "Access-Control-Allow-Origin") with
    | none => simp
    | some x =>
      have hp := multi_getAll?_size response.line.headers.map _ x hg
      simp [Array.getElem?_eq_getElem hp, Array.getElem_push_lt hp]

/-- What a reader of all the `Vary` values sees after the actual `decorate`, for every request: the values the
response already had and then nyxis's `Origin` as the last one. -/
theorem decorate_vary (config : Config) (headers : Std.Http.Headers) (preflight : Bool)
    (response : Std.Http.Response Std.Http.Body.Any) :
    (decorate config headers preflight response).line.headers.getAll? (Std.Http.Header.Name.ofString! "Vary") =
      some (((response.line.headers.getAll? (Std.Http.Header.Name.ofString! "Vary")).getD #[]).push
        (Std.Http.Header.Value.ofString! "Origin")) := by
  have hn := names_nodup
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hn
  obtain ⟨⟨a1, a2, a3, a4⟩, _, _, _⟩ := hn
  have b1 : (Std.Http.Header.Name.ofString! "Access-Control-Allow-Origin" ==
    Std.Http.Header.Name.ofString! "Vary") = false := by simpa using Ne.symm a1
  have b2 : (Std.Http.Header.Name.ofString! "Access-Control-Allow-Methods" ==
    Std.Http.Header.Name.ofString! "Vary") = false := by simpa using Ne.symm a2
  have b3 : (Std.Http.Header.Name.ofString! "Access-Control-Allow-Headers" ==
    Std.Http.Header.Name.ofString! "Vary") = false := by simpa using Ne.symm a3
  have b4 : (Std.Http.Header.Name.ofString! "Access-Control-Expose-Headers" ==
    Std.Http.Header.Name.ofString! "Vary") = false := by simpa using Ne.symm a4
  rw [decorate_getAll?]
  unfold added
  cases allowed config headers with
  | none => simp
  | some origin => cases preflight <;> simp [b1, b2, b3, b4]

/-! ## What reaches the decoration

The reading theorems above hold for an arbitrary response, and with a response that already carries
`Access-Control-Allow-Origin` the single-value lookup returns the response's first value, not the one nyxis added. The
theorems of this section say that the responses nyxis itself builds carry none of the five names: the header entries of
`Nyxis.Http.responseBuilder` (the conversion of a handler's response) are a fixed-shape list under four other names, and
a fixed text reply holds `Content-Type` alone. For such a response the values read back after the actual `decorate` are
only the ones nyxis added. That every response of the layers inside the CORS layer is of one of these two shapes is
stated layer by layer (`ReturnsFresh`; the `_fresh` theorems of `PostgresHttp` and `AppliedGuard`) and composed for the
mounted layers in `ApprovedServer.layers_cors`, under the premise that the body read completes immediately. -/

/-- The empty header collection has no value under any name. -/
theorem headers_getAll?_empty (name : Std.Http.Header.Name) :
    Std.Http.Headers.empty.getAll? name = none := by
  show Std.Internal.IndexMultiMap.getAll? _ name = none
  unfold Std.Internal.IndexMultiMap.getAll?
  split
  · rename_i h
    have hm : name ∈ (∅ : Std.Internal.IndexMultiMap Std.Http.Header.Name Std.Http.Header.Value).indexes := h
    exact absurd hm Std.HashMap.not_mem_emptyWithCapacity
  · rfl

/-- The header entries `Nyxis.Http.responseBuilder` puts on the response line, in order: `Content-Type`, then each of
the other allowed names for which `Nyxis.Http.headerValueOf` returns a value, once (a `Cache-Control` value that is
a valid header value but is not accepted goes on the line as `no-store`). -/
def built (r : Nyxis.Http.Response) : List (Std.Http.Header.Name × Std.Http.Header.Value) :=
  (Std.Http.Header.Name.contentType, Nyxis.Http.contentTypeOf r) ::
    Nyxis.Http.ResponseHeader.all.filterMap fun name =>
      if name == .contentType then none
      else (Nyxis.Http.headerValueOf r name).map fun value => (Nyxis.Http.headerName name, value)

/-- The headers of the actual `Nyxis.Http.responseBuilder` are the inserts of `built`, in order, into the empty
collection. -/
theorem responseBuilder_headers (r : Nyxis.Http.Response) :
    (Nyxis.Http.responseBuilder r).line.headers =
      (built r).foldl (fun h p => h.insert p.1 p.2) Std.Http.Headers.empty := by
  unfold Nyxis.Http.responseBuilder built
  rw [List.foldl_cons]
  have hb : ((Std.Http.Response.withStatus r.status).header Std.Http.Header.Name.contentType
      (Nyxis.Http.contentTypeOf r)).line.headers =
      Std.Http.Headers.empty.insert Std.Http.Header.Name.contentType (Nyxis.Http.contentTypeOf r) := rfl
  rw [← hb]
  generalize ((Std.Http.Response.withStatus r.status).header Std.Http.Header.Name.contentType
    (Nyxis.Http.contentTypeOf r)) = base
  generalize Nyxis.Http.ResponseHeader.all = names
  induction names generalizing base with
  | nil => rfl
  | cons name rest ih =>
    simp only [List.foldl_cons, List.filterMap_cons]
    rw [ih]
    by_cases hc : (name == Nyxis.Http.ResponseHeader.contentType) = true
    · simp [hc]
    · cases hv : Nyxis.Http.headerValueOf r name with
      | none => simp [hc]
      | some value => simp [hc]; rfl

/-- The flat list of header entries of the actual `Nyxis.Http.responseBuilder` is `built`. -/
theorem responseBuilder_toList (r : Nyxis.Http.Response) :
    (Nyxis.Http.responseBuilder r).line.headers.toList = built r := by
  rw [responseBuilder_headers, headers_toList_foldl]
  rfl

/-- Every entry of `built` is under one of four names. -/
theorem built_names (r : Nyxis.Http.Response) (p : Std.Http.Header.Name × Std.Http.Header.Value) (h : p ∈ built r) :
    p.1.value ∈ ["content-type", "cache-control", "etag", "location"] := by
  unfold built at h
  rcases List.mem_cons.mp h with rfl | h
  · exact List.mem_cons_self
  · obtain ⟨name, _, hn⟩ := List.mem_filterMap.mp h
    split at hn
    · cases hn
    · obtain ⟨value, _, rfl⟩ := Option.map_eq_some_iff.mp hn
      cases name <;> first | exact List.mem_cons_self | exact List.mem_cons_of_mem _ List.mem_cons_self |
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) |
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

/-- The response line `Nyxis.Http.responseBuilder` builds has no value under a name other than those four. -/
theorem responseBuilder_getAll?_none (r : Nyxis.Http.Response) (name : Std.Http.Header.Name)
    (h : name.value ∉ ["content-type", "cache-control", "etag", "location"]) :
    (Nyxis.Http.responseBuilder r).line.headers.getAll? name = none := by
  rw [responseBuilder_headers, headers_getAll?_foldl]
  have he : (built r).filter (fun p => p.1 == name) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp hb
    have : p.1 = name := by simpa using hb
    exact h (this ▸ built_names r p hp)
  rw [he]
  simp [headers_getAll?_empty]

/-- A fixed text reply (a builder with a status alone, the `Content-Type` the text conversion adds, and a body) has no
value under a name other than `Content-Type`. -/
theorem fixed_getAll?_none {β : Type} (status : Std.Http.Status) (value : Std.Http.Header.Value) (body : β)
    (name : Std.Http.Header.Name) (h : name.value ≠ "content-type") :
    (((Std.Http.Response.withStatus status).header Std.Http.Header.Name.contentType value).body
      body).line.headers.getAll? name = none := by
  show (Std.Http.Headers.empty.insert Std.Http.Header.Name.contentType value).getAll? name = none
  rw [headers_getAll?_insert_of_ne _ _ _ _ (fun e => h (by rw [← e]; rfl)), headers_getAll?_empty]

/-- The five names `decorate` uses. -/
def names : List Std.Http.Header.Name :=
  ["Vary", "Access-Control-Allow-Origin", "Access-Control-Allow-Methods", "Access-Control-Allow-Headers",
    "Access-Control-Expose-Headers"].map Std.Http.Header.Name.ofString!

/-- A header collection with no value under any of the five names `decorate` uses. -/
def Fresh (headers : Std.Http.Headers) : Prop :=
  ∀ name ∈ names, headers.getAll? name = none

private theorem names_values (name : Std.Http.Header.Name) (h : name ∈ names) :
    name.value ∈ ["vary", "access-control-allow-origin", "access-control-allow-methods",
      "access-control-allow-headers", "access-control-expose-headers"] := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := name_values
  simp only [names, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [h1, h2, h3, h4, h5]

/-- The response line built from a handler's response carries none of the five names. -/
theorem responseBuilder_fresh (r : Nyxis.Http.Response) : Fresh (Nyxis.Http.responseBuilder r).line.headers := by
  intro name hn
  apply responseBuilder_getAll?_none
  have := names_values name hn
  intro hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this hc
  rcases this with e | e | e | e | e <;> rw [e] at hc <;> revert hc <;> decide

/-- Putting a body on a builder does not change the headers, so the response built from a handler's response with any
body carries none of the five names. -/
theorem responseBuilder_body_fresh {β : Type} (r : Nyxis.Http.Response) (body : β) :
    Fresh ((Nyxis.Http.responseBuilder r).body body).line.headers :=
  responseBuilder_fresh r

/-- A fixed text reply carries none of the five names. -/
theorem fixed_fresh {β : Type} (status : Std.Http.Status) (value : Std.Http.Header.Value) (body : β) :
    Fresh (((Std.Http.Response.withStatus status).header Std.Http.Header.Name.contentType value).body
      body).line.headers := by
  intro name hn
  apply fixed_getAll?_none
  have := names_values name hn
  intro hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with e | e | e | e | e <;> rw [e] at hc <;> revert hc <;> decide

/-- After the actual `decorate` of a response that carries none of the five names, all the values of any name are the
response's values when nyxis added none under it, and otherwise exactly the values nyxis added under it. -/
theorem decorate_fresh_getAll? (config : Config) (headers : Std.Http.Headers) (preflight : Bool)
    (response : Std.Http.Response Std.Http.Body.Any) (hf : Fresh response.line.headers)
    (name : Std.Http.Header.Name) (hn : name ∈ names) :
    (decorate config headers preflight response).line.headers.getAll? name =
      if ((added config headers preflight).filter (fun p => p.1 == name)).isEmpty then none
      else some (((added config headers preflight).filter (fun p => p.1 == name)).map (·.2)).toArray := by
  rw [decorate_getAll?, hf name hn]
  simp

/-- After the actual `decorate` of a response that carries none of the five names: the `Access-Control-Allow-Origin`
values are none without an allowed origin and the request's own origin alone with one, the single-value lookup returns
exactly that origin, and the `Vary` values are nyxis's `Origin` alone. -/
theorem decorate_fresh (config : Config) (headers : Std.Http.Headers) (preflight : Bool)
    (response : Std.Http.Response Std.Http.Body.Any) (hf : Fresh response.line.headers) :
    (decorate config headers preflight response).line.headers.getAll?
        (Std.Http.Header.Name.ofString! "Access-Control-Allow-Origin") =
      (allowed config headers).map (fun origin => #[origin]) ∧
    (decorate config headers preflight response).line.headers.get?
        (Std.Http.Header.Name.ofString! "Access-Control-Allow-Origin") = allowed config headers ∧
    (decorate config headers preflight response).line.headers.getAll? (Std.Http.Header.Name.ofString! "Vary") =
      some #[Std.Http.Header.Value.ofString! "Origin"] := by
  have h1 : response.line.headers.getAll? (Std.Http.Header.Name.ofString! "Access-Control-Allow-Origin") = none :=
    hf _ (by simp [names])
  have h2 : response.line.headers.getAll? (Std.Http.Header.Name.ofString! "Vary") = none :=
    hf _ (by simp [names])
  have ha := decorate_allowOrigin config headers preflight response
  rw [h1] at ha
  refine ⟨?_, ?_, ?_⟩
  · rw [ha]; cases allowed config headers <;> simp
  · rw [headers_get?_eq, ha]; cases allowed config headers <;> simp
  · rw [decorate_vary, h2]; simp

/-- The value of the actual `wrap` for OPTIONS: whenever it returns, the result is ready and is the decoration (as a
preflight) of the fixed 204 text reply, which carries none of the five names. So the CORS headers read back from it are
only the ones nyxis added. -/
theorem wrap_options_value (config : Config)
    (next : Std.Http.Request Std.Http.Body.Stream → ContextAsync (Std.Http.Response Std.Http.Body.Any))
    (req : Std.Http.Request Std.Http.Body.Stream) (ho : (req.line.method == .options) = true)
    (ctx : Std.CancellationContext) (w w' : Void IO.RealWorld)
    (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any)))
    (h : (wrap config next req ctx).toRawBaseIO w = .mk pending w') :
    ∃ inner, Fresh inner.line.headers ∧ inner.line.status = .noContent ∧
      pending = .pure (.ok (decorate config req.line.headers true inner)) := by
  have hw : wrap config next req = (do
      let response ← (Std.Http.Response.withStatus .noContent).text ""
      return decorate config req.line.headers true response) := by
    unfold wrap
    simp [ho]
  rw [hw] at h
  cases hx : ((Std.Http.Response.withStatus .noContent).text "").toRawBaseIO w with
  | mk p w1 =>
    obtain ⟨⟨response, rfl⟩, _⟩ := HttpResponse.text_ne_error _ _ w w1 p hx
    obtain ⟨_, full, _, rfl⟩ := HttpResponse.text_success _ _ w w1 _ response hx rfl
    change (EAsync.bind ((Std.Http.Response.withStatus .noContent).text "")
      (fun response => EAsync.pure (decorate config req.line.headers true response))).toRawBaseIO w = _ at h
    simp only [EAsync.bind, BaseAsync.bind, BaseAsync.mk, BaseAsync.toRawBaseIO] at h hx
    simp only [bind, instMonadBaseIO._aux_13, ST.bind] at h
    rw [hx] at h
    change ST.Out.mk (.pure (.ok _)) w1 = .mk pending w' at h
    cases h
    exact ⟨_, fixed_fresh _ _ _, rfl, rfl⟩

/-- The value of the actual `wrap` for a method other than OPTIONS, when the next step returned a ready response: the
decoration (not a preflight) of that response, at the state the next step left. With a next step's response that
carries none of the five names (`responseBuilder_body_fresh`, `fixed_fresh`), `decorate_fresh` reads it back. -/
theorem wrap_other_value (config : Config)
    (next : Std.Http.Request Std.Http.Body.Stream → ContextAsync (Std.Http.Response Std.Http.Body.Any))
    (req : Std.Http.Request Std.Http.Body.Stream) (ho : (req.line.method == .options) = false)
    (ctx : Std.CancellationContext) (w w1 : Void IO.RealWorld) (inner : Std.Http.Response Std.Http.Body.Any)
    (hx : (next req ctx).toRawBaseIO w = .mk (.pure (.ok inner)) w1) :
    (wrap config next req ctx).toRawBaseIO w =
      .mk (.pure (.ok (decorate config req.line.headers false inner))) w1 := by
  rw [wrap_other config next req ho]
  change (EAsync.bind (next req ctx)
    (fun response => EAsync.pure (decorate config req.line.headers false response))).toRawBaseIO w = _
  simp only [EAsync.bind, BaseAsync.bind, BaseAsync.mk, BaseAsync.toRawBaseIO] at hx ⊢
  simp only [bind, instMonadBaseIO._aux_13, ST.bind]
  rw [hx]
  rfl

/-- A returned result that is ready, is a response, and carries none of the five names `decorate` uses. -/
def ReturnsFresh (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any))) : Prop :=
  ∃ response, pending = .pure (.ok response) ∧ Fresh response.line.headers

/-- A fixed text reply followed by the same Full→Any `return` as a real handler: whenever it returns, the result is
ready, is a response and carries none of the five names. -/
theorem text_any_fresh (status : Std.Http.Status) (content : String)
    (ctx : Std.CancellationContext) (w w' : Void IO.RealWorld)
    (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any)))
    (h : (((do return ← (Std.Http.Response.withStatus status).text content) :
      ContextAsync (Std.Http.Response Std.Http.Body.Any)) ctx).toRawBaseIO w = .mk pending w') :
    ReturnsFresh pending := by
  obtain ⟨full, _, rfl⟩ := (HttpResponse.text_any_iff _ content ctx w w' pending).mp h
  exact ⟨_, rfl, fixed_fresh _ _ _⟩

/-- The real conversion of a handler's response followed by the same Full→Any `return` as a real handler: whenever it
returns, the result is ready, is a response and carries none of the five names. -/
theorem toHttpResponse_any_fresh (r : Nyxis.Http.Response)
    (ctx : Std.CancellationContext) (w w' : Void IO.RealWorld)
    (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any)))
    (h : (((do return ← Nyxis.Http.toHttpResponse r) :
      ContextAsync (Std.Http.Response Std.Http.Body.Any)) ctx).toRawBaseIO w = .mk pending w') :
    ReturnsFresh pending := by
  obtain ⟨full, _, rfl⟩ := (HttpResponse.toHttpResponse_any_iff r ctx w w' pending).mp h
  exact ⟨_, rfl, responseBuilder_body_fresh r _⟩

/-- The value of the actual `wrap` for any request, when the next step, whenever it returns, returns a ready response
that carries none of the five names: whenever `wrap` returns, its result is ready and is the decoration (as a
preflight exactly for OPTIONS) of a response that carries none of the five names. -/
theorem wrap_decorated (config : Config)
    (next : Std.Http.Request Std.Http.Body.Stream → ContextAsync (Std.Http.Response Std.Http.Body.Any))
    (req : Std.Http.Request Std.Http.Body.Stream) (ctx : Std.CancellationContext)
    (hnext : ∀ (w₀ w₁ : Void IO.RealWorld)
      (p : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any))),
      (next req ctx).toRawBaseIO w₀ = .mk p w₁ → ReturnsFresh p)
    (w w' : Void IO.RealWorld)
    (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any)))
    (h : (wrap config next req ctx).toRawBaseIO w = .mk pending w') :
    ∃ inner, Fresh inner.line.headers ∧
      pending = .pure (.ok (decorate config req.line.headers (req.line.method == .options) inner)) := by
  cases ho : (req.line.method == .options) with
  | true =>
    obtain ⟨inner, hf, _, hp⟩ := wrap_options_value config next req ho ctx w w' pending h
    exact ⟨inner, hf, hp⟩
  | false =>
    cases hx : (next req ctx).toRawBaseIO w with
    | mk p w1 =>
      obtain ⟨inner, rfl, hf⟩ := hnext w w1 p hx
      rw [wrap_other_value config next req ho ctx w w1 inner hx] at h
      cases h
      exact ⟨inner, hf, rfl⟩

/-- What is read back from the response of the actual `wrap`, under the same hypothesis as `wrap_decorated`: whenever
`wrap` returns, the result is a ready response whose `Access-Control-Allow-Origin` values are none when the request's
origin is not allowed and that origin alone when it is, whose single-value lookup is exactly that, and whose `Vary`
values are nyxis's `Origin` alone. -/
theorem wrap_readback (config : Config)
    (next : Std.Http.Request Std.Http.Body.Stream → ContextAsync (Std.Http.Response Std.Http.Body.Any))
    (req : Std.Http.Request Std.Http.Body.Stream) (ctx : Std.CancellationContext)
    (hnext : ∀ (w₀ w₁ : Void IO.RealWorld)
      (p : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any))),
      (next req ctx).toRawBaseIO w₀ = .mk p w₁ → ReturnsFresh p)
    (w w' : Void IO.RealWorld)
    (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any)))
    (h : (wrap config next req ctx).toRawBaseIO w = .mk pending w') :
    ∃ response, pending = .pure (.ok response) ∧
      response.line.headers.getAll? (Std.Http.Header.Name.ofString! "Access-Control-Allow-Origin") =
        (allowed config req.line.headers).map (fun origin => #[origin]) ∧
      response.line.headers.get? (Std.Http.Header.Name.ofString! "Access-Control-Allow-Origin") =
        allowed config req.line.headers ∧
      response.line.headers.getAll? (Std.Http.Header.Name.ofString! "Vary") =
        some #[Std.Http.Header.Value.ofString! "Origin"] := by
  obtain ⟨inner, hf, rfl⟩ := wrap_decorated config next req ctx hnext w w' pending h
  exact ⟨_, rfl, decorate_fresh config req.line.headers _ inner hf⟩

end Nyxis.Internal.Cors
