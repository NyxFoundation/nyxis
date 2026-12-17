import Std.Http
import Nyxis.Authz

/-! The internal authentication boundary. Not part of the handler API. The conversion from subject to principal and the
Bearer extraction are proven below. Decoding HTTP headers and verifying the JWT remain in Assumptions 1 and 2. The verifier must
return a subject only after the approved JWT implementation has checked the signature, algorithm, issuer, audience and
time claims. This module does not parse JOSE and does not trust a subject supplied by the request. The production
startup passes JwksFetch.verify.
-/
namespace Nyxis.Internal.HttpAuth

/-- The clock is read on every verification (not at startup). Clock and verifier failures are rejected without
diagnostics. Verifying the time claims itself is the responsibility of the approved JWT implementation, not of this
connection code.
-/
def withClock (clock : IO Std.Time.Timestamp)
    (verify : String → Std.Time.Timestamp → IO (Option String))
    (token : String) : IO (Option String) := do
  try
    let now ← clock
    verify token now
  catch _ => return none

/-- `withClock` at the real clock (`Std.Time.Timestamp.now`). The request path does not call it:
    `SupabaseJwt.verifyFresh` passes the real clock to `verifyFreshWithClock`, which hands it to `withClock`. Its
    callers are `SupabaseJwt.Verifier.verify` (called only by a test) and a test (the call graph, not a theorem).
    This time is never supplied by the request. -/
def withCurrentTime (verify : String → Std.Time.Timestamp → IO (Option String)) :
    String → IO (Option String) :=
  withClock Std.Time.Timestamp.now verify

/-- Exactly one Authorization value, holding exactly one opaque Bearer credential. The scheme's
`String.toLower` is compared with `bearer`; the comparison accepts exactly the six letters of `bearer` in order, each
in either ASCII case (`scheme_letters`).
A lookup that yields no value or more than one gives `none` (`bearer_eq_some_iff`), and so does a
value that is not spaces, the scheme, one or more spaces, a token of characters `!` to `~` other than a comma, spaces
(`bearer_layout`); in particular a value with three or more non-empty pieces between spaces (`bearer_pieces`). All of
this happens before verification. Which values the lookup of `Std.Http.Headers` returns for the name, and that it
matches the name ignoring case, is the standard library's and is not proved here. Parsing JOSE is the verifier's
responsibility. -/
def bearer (headers : Std.Http.Headers) : Option String := do
  let values ← headers.getAll? .authorization
  let [value] := values.toList | none
  let [scheme, token] := (value.value.splitOn " ").filter (· != "") | none
  unless scheme.toLower == "bearer" do none
  unless token.toList.all (fun c => '!' ≤ c && c ≤ '~' && c != ',') do none
  return token

/-- `bearer` returning `token` is equivalent to: the Authorization lookup yields a single value; splitting that value on
spaces and dropping empty elements gives exactly two elements, the scheme and that same `token`; the scheme is `bearer`
ignoring case; and every character of `token` is in the range `!` to `~` and is not a comma. `bearer_layout` restates
the split by characters, and `scheme_letters` restates the condition on the scheme by characters. Decoding raw HTTP into
Headers and the header lookup are not covered. -/
theorem bearer_eq_some_iff (headers : Std.Http.Headers) (token : String) :
    bearer headers = some token ↔
      ∃ (values : Array Std.Http.Header.Value) (value : Std.Http.Header.Value) (scheme : String),
        headers.getAll? .authorization = some values ∧ values.toList = [value] ∧
        (value.value.splitOn " ").filter (· != "") = [scheme, token] ∧
        scheme.toLower = "bearer" ∧
        ∀ c ∈ token.toList, '!' ≤ c ∧ c ≤ '~' ∧ c ≠ ',' := by
  unfold bearer
  cases hv : headers.getAll? .authorization with
  | none => simp
  | some values =>
    cases hl : values.toList with
    | nil => simp [hl]
    | cons value rest =>
      cases rest with
      | cons _ _ => simp [hl]
      | nil =>
        cases hs : (value.value.splitOn " ").filter (· != "") with
        | nil => simp [hl, hs]
        | cons scheme rest =>
          cases rest with
          | nil => simp [hl, hs]
          | cons credential rest =>
            cases rest with
            | cons _ _ => simp [hl, hs]
            | nil =>
              simp [hl, hs, List.all_eq_true, Bool.and_eq_true]
              constructor
              · rintro ⟨hb, hc, rfl⟩
                exact ⟨scheme, ⟨rfl, rfl⟩, hb, fun c hm =>
                  ⟨(hc c hm).1.1, (hc c hm).1.2, (hc c hm).2⟩⟩
              · rintro ⟨_, ⟨rfl, rfl⟩, hb, hc⟩
                exact ⟨hb, (fun c hm => ⟨⟨(hc c hm).1, (hc c hm).2.1⟩,
                  (hc c hm).2.2⟩), rfl⟩

/-! ### The Authorization value by characters

`bearer` cuts the value with `String.splitOn` at a space. The theorems below read that cut on the list of characters
(`splitOn_space`) and restate the condition on the value as a layout of characters (`bearer_value_layout`,
`bearer_layout`, `bearer_pieces`). `bearer` itself is not rewritten for this. -/

private theorem atEnd_cons (l : List Char) (c : Char) (m : List Char) :
    String.Pos.Raw.atEnd (String.ofList (l ++ c :: m)) ⟨String.utf8Len l⟩ = false := by
  cases h : String.Pos.Raw.atEnd (String.ofList (l ++ c :: m)) ⟨String.utf8Len l⟩ with
  | false => rfl
  | true => exact absurd ((String.atEnd_of_valid l (c :: m)).mp h) (by simp)

private theorem atEnd_nil (l : List Char) :
    String.Pos.Raw.atEnd (String.ofList l) ⟨String.utf8Len l⟩ = true := by
  have := (String.atEnd_of_valid l []).mpr rfl
  rwa [List.append_nil] at this

private theorem get_cons (l : List Char) (c : Char) (m : List Char) :
    String.Pos.Raw.get (String.ofList (l ++ c :: m)) ⟨String.utf8Len l⟩ = c :=
  String.get_of_valid l (c :: m)

private theorem next_cons (l : List Char) (c : Char) (m : List Char) :
    String.Pos.Raw.next (String.ofList (l ++ c :: m)) ⟨String.utf8Len l⟩ = ⟨String.utf8Len (l ++ [c])⟩ := by
  rw [String.next_of_valid]; simp

private theorem get0 : (0 : String.Pos.Raw).get " " = ' ' := by decide
private theorem next0 : (0 : String.Pos.Raw).next " " = ⟨1⟩ := by decide
private theorem atEnd1 : (⟨1⟩ : String.Pos.Raw).atEnd " " = true := by decide

/-- The scan of `String.splitOnAux` for the separator of one space. `p` is what precedes the piece being read, `q` the
piece read so far (no space in it), `m` what is left: the scan returns the pieces already found followed by the pieces
`List.splitOn` cuts `q ++ m` into, each as a string. -/
private theorem splitOnAux_scan (m : List Char) : ∀ (p q : List Char) (r : List String), ' ' ∉ q →
    (String.ofList (p ++ q ++ m)).splitOnAux " " ⟨String.utf8Len p⟩ ⟨String.utf8Len (p ++ q)⟩ 0 r =
      r.reverse ++ ((q ++ m).splitOn ' ').map String.ofList := by
  induction m with
  | nil =>
    intro p q r hq
    rw [List.append_nil, String.splitOnAux, atEnd_nil]
    have e := String.extract_of_valid p q []
    rw [List.append_nil] at e
    simp only [↓reduceIte, String.utf8Len_append, e, List.reverse_cons, List.append_nil,
      List.splitOn_eq_singleton hq, List.map_cons, List.map_nil]
  | cons c m ih =>
    intro p q r hq
    rw [String.splitOnAux, atEnd_cons, get_cons, get0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hc : c = ' '
    · subst hc
      simp only [beq_self_eq_true, ↓reduceIte, next_cons, next0, atEnd1]
      have e : String.Pos.Raw.extract (String.ofList (p ++ q ++ ' ' :: m)) ⟨String.utf8Len p⟩
          (String.Pos.Raw.unoffsetBy ⟨String.utf8Len (p ++ q ++ [' '])⟩ ⟨1⟩) = String.ofList q := by
        have one : ' '.utf8Size = 1 := by decide
        have e₀ : String.Pos.Raw.unoffsetBy ⟨String.utf8Len (p ++ q ++ [' '])⟩ ⟨1⟩ =
            ⟨String.utf8Len p + String.utf8Len q⟩ := by
          simp [String.Pos.Raw.unoffsetBy, one]
        rw [e₀]
        exact String.extract_of_valid p q (' ' :: m)
      rw [e]
      have step : p ++ q ++ ' ' :: m = (p ++ q ++ [' ']) ++ [] ++ m := by simp
      have := ih (p ++ q ++ [' ']) [] (String.ofList q :: r) (by simp)
      rw [List.append_nil] at this
      rw [step, List.append_nil, this, List.splitOn_append_cons_self_of_not_mem hq]
      simp
    · have hne : (c == ' ') = false := by simpa using hc
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have back : (String.Pos.Raw.unoffsetBy ⟨String.utf8Len (p ++ q)⟩ 0).next
          (String.ofList (p ++ q ++ c :: m)) = ⟨String.utf8Len (p ++ (q ++ [c]))⟩ := by
        have e : String.Pos.Raw.unoffsetBy ⟨String.utf8Len (p ++ q)⟩ 0 = ⟨String.utf8Len (p ++ q)⟩ := rfl
        rw [e, next_cons, List.append_assoc]
      have step : p ++ q ++ c :: m = p ++ (q ++ [c]) ++ m := by simp
      have := ih p (q ++ [c]) r (by simp [hq, Ne.symm hc])
      rw [back, step, this]
      simp

/-- `String.splitOn` at one space, read on the list of characters: its pieces are the pieces `List.splitOn` cuts the
characters into at `' '`, in the same order, each as a string. No premise. Proved by induction along the scan of
`String.splitOnAux` (a definition by well-founded recursion over byte positions; the separator is one character of one
byte, so every position the scan reaches from the start is a character boundary). Only this separator is covered. -/
theorem splitOn_space (s : String) :
    s.splitOn " " = (s.toList.splitOn ' ').map String.ofList := by
  have scan := splitOnAux_scan s.toList [] [] [] (by simp)
  simp only [List.nil_append, String.ofList_toList, List.reverse_nil] at scan
  have z : (⟨String.utf8Len []⟩ : String.Pos.Raw) = 0 := rfl
  rw [z] at scan
  rw [← scan]
  simp [String.splitOn]

private theorem intercalate_blank (n : Nat) :
    [' '].intercalate (([] : List Char) :: List.replicate n []) = List.replicate n ' ' := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.intercalate_cons_cons, ih]; rfl

private theorem intercalate_lead (n : Nat) (a : List Char) (rest : List (List Char)) :
    [' '].intercalate (List.replicate n [] ++ a :: rest) =
      List.replicate n ' ' ++ [' '].intercalate (a :: rest) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => simp [List.intercalate_cons_cons]
    | succ k =>
      rw [List.replicate_succ, List.cons_append]
      rw [List.replicate_succ, List.cons_append] at ih ⊢
      rw [List.intercalate_cons_cons, ih]
      simp [List.replicate_succ]

private theorem filter_head : ∀ (ps : List (List Char)) (a : List Char) (t : List (List Char)),
    ps.filter (· != []) = a :: t →
      ∃ n rest, ps = List.replicate n [] ++ a :: rest ∧ rest.filter (· != []) = t ∧ a ≠ [] := by
  intro ps
  induction ps with
  | nil => intro a t h; simp at h
  | cons x ps ih =>
    intro a t h
    by_cases hx : x = []
    · subst hx
      have h' : ps.filter (· != []) = a :: t := by simpa using h
      obtain ⟨n, rest, e, hr, ha⟩ := ih a t h'
      exact ⟨n + 1, rest, by rw [e, List.replicate_succ, List.cons_append], hr, ha⟩
    · have hne : (x != []) = true := by simpa using hx
      simp only [List.filter_cons, hne, ↓reduceIte] at h
      injection h with h₁ h₂
      subst h₁
      exact ⟨0, ps, rfl, h₂, hx⟩

private theorem filter_none : ∀ (ps : List (List Char)),
    ps.filter (· != []) = [] → ps = List.replicate ps.length [] := by
  intro ps
  induction ps with
  | nil => intro _; rfl
  | cons x ps ih =>
    intro h
    by_cases hx : x = []
    · subst hx
      have h' : ps.filter (· != []) = [] := by simpa using h
      rw [List.length_cons, List.replicate_succ, ← ih h']
    · have hne : (x != []) = true := by simpa using hx
      simp only [List.filter_cons, hne, ↓reduceIte] at h
      cases h

private theorem splitOn_blank (n : Nat) (xs : List Char) :
    ((List.replicate n ' ' ++ xs).splitOn ' ').filter (· != []) = (xs.splitOn ' ').filter (· != []) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, List.splitOn_cons_eq_ite_modifyHead]
    simpa using ih

private theorem splitOn_piece (c : Char) (xs : List Char) : ∀ p ∈ xs.splitOn c, c ∉ p := by
  induction xs with
  | nil => simp [List.splitOn_nil]
  | cons x xs ih =>
    rw [List.splitOn_cons_eq_ite_modifyHead]
    by_cases hx : x = c
    · subst hx
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons]
      rintro p (rfl | hp)
      · simp
      · exact ih p hp
    · have hne : (x == c) = false := by simpa using hx
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hnn := List.splitOn_ne_nil c xs
      generalize List.splitOn c xs = ls at *
      cases ls with
      | nil => exact absurd rfl hnn
      | cons l ls =>
        simp only [List.modifyHead_cons, List.mem_cons]
        rintro p (rfl | hp)
        · simp only [List.mem_cons, not_or]
          exact ⟨fun h => hx h.symm, ih l (by simp)⟩
        · exact ih p (by simp [hp])

private theorem intercalate_tail (b : List Char) (n : Nat) :
    [' '].intercalate (b :: List.replicate n []) = b ++ List.replicate n ' ' := by
  cases n with
  | zero => simp
  | succ k => rw [List.replicate_succ, List.intercalate_cons_cons, intercalate_blank]; simp [List.replicate_succ]

private theorem intercalate_mid (a : List Char) (n : Nat) (b : List Char) (rest : List (List Char)) :
    [' '].intercalate (a :: (List.replicate n [] ++ b :: rest)) =
      a ++ List.replicate (n + 1) ' ' ++ [' '].intercalate (b :: rest) := by
  cases n with
  | zero => simp [List.intercalate_cons_cons]
  | succ k =>
    rw [List.replicate_succ, List.cons_append, List.intercalate_cons_cons, ← List.cons_append,
      ← List.replicate_succ, intercalate_lead]
    simp [List.replicate_succ]

/-- The non-empty pieces of `List.splitOn` at a space are exactly `a` and `b`, in this order, if and only if the list is
spaces, `a`, at least one space, `b`, spaces, with `a` and `b` non-empty and without a space. -/
private theorem words_pair (xs a b : List Char) :
    (xs.splitOn ' ').filter (· != []) = [a, b] ↔
      a ≠ [] ∧ b ≠ [] ∧ ' ' ∉ a ∧ ' ' ∉ b ∧
      ∃ n₁ n₂ n₃, xs = List.replicate n₁ ' ' ++ a ++ List.replicate (n₂ + 1) ' ' ++ b ++
        List.replicate n₃ ' ' := by
  constructor
  · intro h
    have hi := List.intercalate_splitOn (xs := xs) ' '
    have hm := splitOn_piece ' ' xs
    generalize xs.splitOn ' ' = ps at h hi hm
    obtain ⟨n₁, rest, e₁, hr, ha⟩ := filter_head ps a [b] h
    obtain ⟨n₂, rest', e₂, hr', hb⟩ := filter_head rest b [] hr
    have e₃ := filter_none rest' hr'
    subst e₁ e₂
    refine ⟨ha, hb, hm a (by simp), hm b (by simp), n₁, n₂, rest'.length, ?_⟩
    rw [← hi, e₃, intercalate_lead, intercalate_mid, intercalate_tail]
    simp
  · rintro ⟨ha, hb, hsa, hsb, n₁, n₂, n₃, rfl⟩
    have blank : ∀ k, ((List.replicate k ' ').splitOn ' ').filter (· != []) = [] := by
      intro k
      have := splitOn_blank k []
      rw [List.append_nil] at this
      rw [this]; rfl
    have last : ((b ++ List.replicate n₃ ' ').splitOn ' ').filter (· != []) = [b] := by
      cases n₃ with
      | zero => simp [List.splitOn_eq_singleton hsb, hb]
      | succ k =>
        rw [List.replicate_succ, List.splitOn_append_cons_self_of_not_mem hsb]
        simp [hb, blank k]
    have assoc : List.replicate n₁ ' ' ++ a ++ List.replicate (n₂ + 1) ' ' ++ b ++ List.replicate n₃ ' ' =
        List.replicate n₁ ' ' ++ (a ++ ' ' :: (List.replicate n₂ ' ' ++ (b ++ List.replicate n₃ ' '))) := by
      simp [List.replicate_succ]
    rw [assoc, splitOn_blank, List.splitOn_append_cons_self_of_not_mem hsa]
    simp only [List.filter_cons, bne_iff_ne, ne_eq, ha, not_false_eq_true, ↓reduceIte]
    rw [splitOn_blank, last]

/-- The cut of `bearer` and the cut of the characters give the same pair. -/
private theorem value_pieces (value scheme token : String) :
    (value.splitOn " ").filter (· != "") = [scheme, token] ↔
      (value.toList.splitOn ' ').filter (· != []) = [scheme.toList, token.toList] := by
  rw [splitOn_space, List.filter_map]
  have f : ((fun x : String => x != "") ∘ String.ofList) = (fun l : List Char => l != []) := by
    funext l
    cases l with
    | nil => rfl
    | cons c l =>
      have ne : String.ofList (c :: l) ≠ "" := fun h => by
        have := String.ofList_eq_empty_iff.mp h
        cases this
      have h₁ : (String.ofList (c :: l) != "") = true := bne_iff_ne.mpr ne
      have h₂ : ((c :: l) != ([] : List Char)) = true := by simp
      show (String.ofList (c :: l) != "") = ((c :: l) != [])
      rw [h₁, h₂]
  rw [f]
  constructor
  · intro h
    have := congrArg (List.map String.toList) h
    simpa [Function.comp_def] using this
  · intro h
    rw [h]; simp

/-- The condition of `bearer` on the one Authorization value, restated by characters. Splitting the value at spaces and
dropping the empty pieces gives exactly `scheme` and `token` if and only if both are non-empty, neither holds a space,
and the characters of the value are: any number of spaces, the scheme, one or more spaces, the token, any number of
spaces. No premise. `bearer_pieces` states the count of the pieces. Only U+0020 separates: a tab or another blank
character is part of a piece. -/
theorem bearer_value_layout (value scheme token : String) :
    (value.splitOn " ").filter (· != "") = [scheme, token] ↔
      scheme ≠ "" ∧ token ≠ "" ∧ ' ' ∉ scheme.toList ∧ ' ' ∉ token.toList ∧
      ∃ n₁ n₂ n₃, value.toList = List.replicate n₁ ' ' ++ scheme.toList ++ List.replicate (n₂ + 1) ' ' ++
        token.toList ++ List.replicate n₃ ' ' := by
  rw [value_pieces, words_pair]
  simp [← String.toList_eq_nil_iff]

/-- `bearer_eq_some_iff` with the condition on the value restated by `bearer_value_layout`: the actual `bearer` returns
`token` if and only if the Authorization lookup yields a single value whose characters are spaces, a scheme, one or more
spaces, that same `token`, spaces; the scheme and the token are non-empty and hold no space; the scheme is `bearer`
ignoring case; and every character of `token` is in the range `!` to `~` and is not a comma. No premise. The header
lookup of `Std.Http.Headers` (which values it returns for the name, and that the name is matched ignoring case) is not
characterized. The condition `scheme.toLower = "bearer"` is left as it is here; `scheme_letters` restates it by
characters. -/
theorem bearer_layout (headers : Std.Http.Headers) (token : String) :
    bearer headers = some token ↔
      ∃ (values : Array Std.Http.Header.Value) (value : Std.Http.Header.Value) (scheme : String),
        headers.getAll? .authorization = some values ∧ values.toList = [value] ∧
        (scheme ≠ "" ∧ token ≠ "" ∧ ' ' ∉ scheme.toList ∧ ' ' ∉ token.toList ∧
          ∃ n₁ n₂ n₃, value.value.toList = List.replicate n₁ ' ' ++ scheme.toList ++
            List.replicate (n₂ + 1) ' ' ++ token.toList ++ List.replicate n₃ ' ') ∧
        scheme.toLower = "bearer" ∧
        ∀ c ∈ token.toList, '!' ≤ c ∧ c ≤ '~' ∧ c ≠ ',' := by
  simp only [bearer_eq_some_iff, bearer_value_layout]

/-- When the actual `bearer` returns a token, the one Authorization value has exactly two non-empty pieces between
spaces (the pieces `List.splitOn` cuts its characters into at `' '`). So a value with three or more such pieces, as when
two credentials are joined into one value with a space between them, gives `none`, and so does a value with one piece
or none. -/
theorem bearer_pieces (headers : Std.Http.Headers) (token : String) (h : bearer headers = some token) :
    ∃ (values : Array Std.Http.Header.Value) (value : Std.Http.Header.Value),
      headers.getAll? .authorization = some values ∧ values.toList = [value] ∧
      ((value.value.toList.splitOn ' ').filter (· != [])).length = 2 := by
  obtain ⟨values, value, scheme, hh, hl, hp, _, _⟩ := (bearer_eq_some_iff headers token).mp h
  exact ⟨values, value, hh, hl, by rw [(value_pieces _ _ _).mp hp]; rfl⟩

/-- The lower-casing of one character equals a character `d` whose code is from 97 to 122 (`a` to `z`) exactly when the
character is `d` itself or the character whose code is 32 less. -/
private theorem toLower_eq_iff (c d : Char) (hd : 97 ≤ d.val.toNat ∧ d.val.toNat ≤ 122) :
    c.toLower = d ↔ c = d ∨ c.val.toNat + 32 = d.val.toNat := by
  have e : ('a'.val - 'A'.val).toNat = 32 := by decide
  unfold Char.toLower
  split
  next h =>
    have h1 : 65 ≤ c.val.toNat := UInt32.le_iff_toNat_le.mp h.1
    have h2 : c.val.toNat ≤ 90 := UInt32.le_iff_toNat_le.mp h.2
    constructor
    · intro he
      have ht := congrArg (fun x : Char => x.val.toNat) he
      simp only [UInt32.toNat_add] at ht
      rw [e] at ht
      omega
    · rintro (rfl | he)
      · omega
      · apply Char.ext
        apply UInt32.toNat_inj.mp
        simp only [UInt32.toNat_add]
        rw [e]
        omega
  next h =>
    constructor
    · intro he; exact .inl he
    · rintro (rfl | he)
      · rfl
      · exfalso
        apply h
        have hA : 'A'.val.toNat = 65 := by decide
        have hZ : 'Z'.val.toNat = 90 := by decide
        exact ⟨UInt32.le_iff_toNat_le.mpr (by omega), UInt32.le_iff_toNat_le.mpr (by omega)⟩

private theorem toLower_letter (c l u : Char) (hl : 97 ≤ l.val.toNat ∧ l.val.toNat ≤ 122)
    (hu : u.val.toNat + 32 = l.val.toNat) : c.toLower = l ↔ c = l ∨ c = u := by
  rw [toLower_eq_iff c l hl]
  constructor
  · rintro (h | h)
    · exact .inl h
    · exact .inr (Char.ext (UInt32.toNat_inj.mp (by omega)))
  · rintro (h | rfl)
    · exact .inl h
    · exact .inr hu

/-- The condition of `bearer` on the scheme, restated by characters, for every string, with no premise:
`String.toLower` of the scheme is `bearer` if and only if the scheme is exactly six characters and they are, in order,
`b` or `B`, `e` or `E`, `a` or `A`, `r` or `R`, `e` or `E`, `r` or `R`. So a scheme of another length, or one holding
any other character at a place (a NUL, a comma, a non-ASCII letter), does not meet the condition. This is about the
scheme only, the first of the two pieces `bearer` cuts the value into; the value around it is `bearer_layout`'s. -/
theorem scheme_letters (scheme : String) :
    scheme.toLower = "bearer" ↔
      ∃ c₁ c₂ c₃ c₄ c₅ c₆, scheme.toList = [c₁, c₂, c₃, c₄, c₅, c₆] ∧
        (c₁ = 'b' ∨ c₁ = 'B') ∧ (c₂ = 'e' ∨ c₂ = 'E') ∧ (c₃ = 'a' ∨ c₃ = 'A') ∧
        (c₄ = 'r' ∨ c₄ = 'R') ∧ (c₅ = 'e' ∨ c₅ = 'E') ∧ (c₆ = 'r' ∨ c₆ = 'R') := by
  have hb := fun c => toLower_letter c 'b' 'B' (by decide) (by decide)
  have he := fun c => toLower_letter c 'e' 'E' (by decide) (by decide)
  have ha := fun c => toLower_letter c 'a' 'A' (by decide) (by decide)
  have hr := fun c => toLower_letter c 'r' 'R' (by decide) (by decide)
  have key : scheme.toLower = "bearer" ↔
      scheme.toList.map Char.toLower = ['b', 'e', 'a', 'r', 'e', 'r'] := by
    rw [← String.toList_inj, String.toLower, String.toList_map]
    rfl
  rw [key]
  constructor
  · intro h
    obtain ⟨c₁, t₁, hs₁, h₁, h⟩ := List.map_eq_cons_iff.mp h
    obtain ⟨c₂, t₂, hs₂, h₂, h⟩ := List.map_eq_cons_iff.mp h
    obtain ⟨c₃, t₃, hs₃, h₃, h⟩ := List.map_eq_cons_iff.mp h
    obtain ⟨c₄, t₄, hs₄, h₄, h⟩ := List.map_eq_cons_iff.mp h
    obtain ⟨c₅, t₅, hs₅, h₅, h⟩ := List.map_eq_cons_iff.mp h
    obtain ⟨c₆, t₆, hs₆, h₆, h⟩ := List.map_eq_cons_iff.mp h
    rw [List.map_eq_nil_iff.mp h] at hs₆
    exact ⟨c₁, c₂, c₃, c₄, c₅, c₆, by rw [hs₁, hs₂, hs₃, hs₄, hs₅, hs₆], (hb _).mp h₁, (he _).mp h₂,
      (ha _).mp h₃, (hr _).mp h₄, (he _).mp h₅, (hr _).mp h₆⟩
  · rintro ⟨c₁, c₂, c₃, c₄, c₅, c₆, hs, h₁, h₂, h₃, h₄, h₅, h₆⟩
    rw [hs]
    simp only [List.map_cons, List.map_nil, (hb _).mpr h₁, (he _).mpr h₂, (ha _).mpr h₃, (hr _).mpr h₄,
      (he _).mpr h₅, (hr _).mpr h₆]

/-- When the actual `bearer` returns a token, the one Authorization value holds no NUL character. From `bearer_layout`
(the value is spaces, the scheme, spaces, the token, spaces, and the token's characters are from `!` to `~`) and
`scheme_letters` (the scheme's characters are letters of `bearer`). So a value holding a NUL anywhere gives `none`.
What the standard library does with a NUL when it decodes the raw header into the value is not covered. -/
theorem bearer_no_nul (headers : Std.Http.Headers) (token : String) (h : bearer headers = some token) :
    ∃ (values : Array Std.Http.Header.Value) (value : Std.Http.Header.Value),
      headers.getAll? .authorization = some values ∧ values.toList = [value] ∧
      '\x00' ∉ value.value.toList := by
  obtain ⟨values, value, scheme, hh, hl, ⟨_, _, _, _, n₁, n₂, n₃, hv⟩, hs, hc⟩ :=
    (bearer_layout headers token).mp h
  refine ⟨values, value, hh, hl, ?_⟩
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, hl6, h₁, h₂, h₃, h₄, h₅, h₆⟩ := (scheme_letters scheme).mp hs
  rw [hv, hl6]
  simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false, not_or]
  have hne : ('\x00' : Char) ≠ ' ' := by decide
  refine ⟨⟨⟨⟨fun hx => hne hx.2, ?_⟩, fun hx => hne hx.2⟩, ?_⟩, fun hx => hne hx.2⟩
  · rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rcases h₃ with rfl | rfl <;>
      rcases h₄ with rfl | rfl <;> rcases h₅ with rfl | rfl <;> rcases h₆ with rfl | rfl <;> decide
  · intro hm
    exact absurd (hc _ hm).1 (by decide)

/-- Core-only injection of the verifier. `none` and every IO exception become anonymous. Only a verified, non-empty
subject supplies the ID; the entity type is determined by the core configuration, never by the token's claims, headers,
path, body or handler values. No error message, credential or unverified claim is returned to the caller. -/
def principalOf (userType : Cedar.Spec.EntityType)
    (verify : String → IO (Option String)) (headers : Std.Http.Headers) : IO Authz.Principal := do
  let some token := bearer headers | return .anonymous
  try
    let some subject ← verify token | return .anonymous
    if subject.trimAscii.isEmpty || subject.contains '\x00' || userType == Authz.anonymousType then
      return .anonymous
    return .user ⟨userType, subject⟩
  catch _ => return .anonymous

/-- Every case of the conversion from subject to principal. Records the same input, output and IO state of the verifier.
Assumes nothing about JWT cryptography. -/
inductive PrincipalResult (userType : Cedar.Spec.EntityType)
    (verify : String → IO (Option String)) (headers : Std.Http.Headers) :
    Void IO.RealWorld → Authz.Principal → Void IO.RealWorld → Prop where
  | missing (w) (h : bearer headers = none) :
      PrincipalResult userType verify headers w .anonymous w
  | rejected (w w') (token) (ht : bearer headers = some token)
      (hv : verify token w = .ok none w') :
      PrincipalResult userType verify headers w .anonymous w'
  | invalid (w w') (token subject) (ht : bearer headers = some token)
      (hv : verify token w = .ok (some subject) w')
      (hs : (subject.trimAscii.isEmpty || subject.contains '\x00' ||
        userType == Authz.anonymousType) = true) :
      PrincipalResult userType verify headers w .anonymous w'
  | verified (w w') (token subject) (ht : bearer headers = some token)
      (hv : verify token w = .ok (some subject) w')
      (hs : (subject.trimAscii.isEmpty || subject.contains '\x00' ||
        userType == Authz.anonymousType) = false) :
      PrincipalResult userType verify headers w (.user ⟨userType, subject⟩) w'
  | failed (w w') (token) (e : IO.Error) (ht : bearer headers = some token)
      (hv : verify token w = .error e w') :
      PrincipalResult userType verify headers w .anonymous w'

/-- A successful completion of the real principalOf is one of the five cases of PrincipalResult. If no bearer is
obtained from the headers, the IO state is unchanged and the result is anonymous. If one is obtained, the verifier is
called with that token: `none`, an invalid subject or a verifier exception gives anonymous, and a valid subject gives
the user with the core-configured type and that subject. The final IO state equals the verifier's final state. The
success condition of bearer is proven separately in bearer_eq_some_iff. The correctness of the verifier's own signature
and claim checks is not covered. -/
theorem principalOf_success
    (userType : Cedar.Spec.EntityType) (verify : String → IO (Option String))
    (headers : Std.Http.Headers) (w w' : Void IO.RealWorld) (principal : Authz.Principal)
    (h : principalOf userType verify headers w = .ok principal w') :
    PrincipalResult userType verify headers w principal w' := by
  unfold principalOf at h
  cases ht : bearer headers with
  | none =>
    simp only [ht] at h
    change EST.Out.ok .anonymous w = EST.Out.ok principal w' at h
    cases h
    exact .missing _ ht
  | some token =>
    simp only [ht] at h
    change EST.bind (EST.tryCatch (EST.bind (verify token) _) _) _ w = .ok principal w' at h
    unfold EST.bind EST.tryCatch at h
    cases hv : verify token w with
    | error e wv =>
      simp only [hv] at h
      cases h
      exact .failed _ _ _ e ht hv
    | ok subject wv =>
      cases subject with
      | none =>
        simp only [hv] at h
        cases h
        exact .rejected _ _ _ ht hv
      | some subject =>
        cases hs : (subject.trimAscii.isEmpty || subject.contains '\x00' ||
          userType == Authz.anonymousType) with
        | true =>
          simp only [hv, hs, ↓reduceIte] at h
          cases h
          exact .invalid _ _ _ _ ht hv hs
        | false =>
          simp only [hv, hs, Bool.false_eq_true, ↓reduceIte] at h
          cases h
          exact .verified _ _ _ _ ht hv hs

/-- When a PrincipalResult returns a user, its ID is exactly the subject returned by the verifier for the same Bearer
credential, and its type matches the core configuration. The subject is neither whitespace-only nor contains NUL, and
the type is not the reserved anonymous type. -/
theorem PrincipalResult.user_verified
    {userType : Cedar.Spec.EntityType} {verify : String → IO (Option String)}
    {headers : Std.Http.Headers} {w w' : Void IO.RealWorld} {uid : Cedar.Spec.EntityUID}
    (h : PrincipalResult userType verify headers w (.user uid) w') :
    ∃ token subject, bearer headers = some token ∧
      verify token w = .ok (some subject) w' ∧ uid = ⟨userType, subject⟩ ∧
      subject.trimAscii.isEmpty = false ∧ subject.contains '\x00' = false ∧
      userType ≠ Authz.anonymousType := by
  cases h with
  | verified _ token subject ht hv hs =>
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hs
    exact ⟨token, subject, ht, hv, rfl, hs.1.1, hs.1.2, hs.2⟩

/-- In a PrincipalResult that returns a user principal, the verified token is the Bearer credential of a single
Authorization value, and every character of the token is printable ASCII and not a comma. Only that verification's
resulting subject and the core type determine the user ID/type. Via principalOf_success this also applies to successful
completion of the real IO. -/
theorem PrincipalResult.user_bearer
    {userType : Cedar.Spec.EntityType} {verify : String → IO (Option String)}
    {headers : Std.Http.Headers} {w w' : Void IO.RealWorld} {uid : Cedar.Spec.EntityUID}
    (h : PrincipalResult userType verify headers w (.user uid) w') :
    ∃ (token subject : String) (values : Array Std.Http.Header.Value)
        (value : Std.Http.Header.Value) (scheme : String),
      headers.getAll? .authorization = some values ∧ values.toList = [value] ∧
      (value.value.splitOn " ").filter (· != "") = [scheme, token] ∧
      scheme.toLower = "bearer" ∧
      (∀ c ∈ token.toList, '!' ≤ c ∧ c ≤ '~' ∧ c ≠ ',') ∧
      verify token w = .ok (some subject) w' ∧ uid = ⟨userType, subject⟩ ∧
      subject.trimAscii.isEmpty = false ∧ subject.contains '\x00' = false ∧
      userType ≠ Authz.anonymousType := by
  obtain ⟨token, subject, ht, hv, hu, hs⟩ := h.user_verified
  obtain ⟨values, value, scheme, hh, hl, hp, hb, hc⟩ :=
    (bearer_eq_some_iff headers token).mp ht
  exact ⟨token, subject, values, value, scheme, hh, hl, hp, hb, hc, hv, hu, hs⟩

/-- The result of the clock adapter. Keeps the IO sequence of the clock and the verifier as-is. -/
inductive ClockResult (clock : IO Std.Time.Timestamp)
    (verify : String → Std.Time.Timestamp → IO (Option String)) (token : String) :
    Void IO.RealWorld → Option String → Void IO.RealWorld → Prop where
  | clockFailed (w w') (e : IO.Error) (hc : clock w = .error e w') :
      ClockResult clock verify token w none w'
  | verified (w wc w') (now result)
      (hc : clock w = .ok now wc) (hv : verify token now wc = .ok result w') :
      ClockResult clock verify token w result w'
  | verifierFailed (w wc w') (now) (e : IO.Error)
      (hc : clock w = .ok now wc) (hv : verify token now wc = .error e w') :
      ClockResult clock verify token w none w'

/-- A successful completion of withClock is one of: `none` due to a clock exception, a successful verification with the
same token and the time obtained right after reading the clock, or `none` due to a verifier exception. Keeps the IO
states at the start, after reading the clock and at the end. The correctness of the clock value or of JWT verification
itself is not covered. -/
theorem withClock_success
    (clock : IO Std.Time.Timestamp)
    (verify : String → Std.Time.Timestamp → IO (Option String)) (token : String)
    (w w' : Void IO.RealWorld) (result : Option String)
    (h : withClock clock verify token w = .ok result w') :
    ClockResult clock verify token w result w' := by
  unfold withClock at h
  change EST.bind (EST.tryCatch (EST.bind clock _) _) _ w = .ok result w' at h
  unfold EST.tryCatch EST.bind at h
  cases hc : clock w with
  | error e wc =>
    simp only [hc] at h
    cases h
    exact .clockFailed _ _ e hc
  | ok now wc =>
    simp only [hc] at h
    change EST.bind (EST.tryCatch (EST.bind (verify token now) _) _) _ wc = .ok result w' at h
    unfold EST.bind EST.tryCatch at h
    cases hv : verify token now wc with
    | error e wv =>
      simp only [hv] at h
      cases h
      exact .verifierFailed _ _ _ now e hc hv
    | ok value wv =>
      simp only [hv] at h
      cases h
      exact .verified _ _ _ now result hc hv

/-- If the principal conversion with a clock returns a user, verification of the same Bearer token returned the subject
using the clock value obtained in this call. The user ID is that subject, and the type matches the core configuration.
No user is created from a clock or verifier exception. This also applies to withCurrentTime, with clock =
Std.Time.Timestamp.now. -/
theorem principalOf_clock_user
    (userType : Cedar.Spec.EntityType) (clock : IO Std.Time.Timestamp)
    (verify : String → Std.Time.Timestamp → IO (Option String))
    (headers : Std.Http.Headers) (w w' : Void IO.RealWorld) (uid : Cedar.Spec.EntityUID)
    (h : principalOf userType (withClock clock verify) headers w = .ok (.user uid) w') :
    ∃ token subject now wc, bearer headers = some token ∧
      clock w = .ok now wc ∧ verify token now wc = .ok (some subject) w' ∧
      uid = ⟨userType, subject⟩ ∧ subject.trimAscii.isEmpty = false ∧
      subject.contains '\x00' = false ∧ userType ≠ Authz.anonymousType := by
  obtain ⟨token, subject, ht, hv, hu, hs⟩ :=
    (principalOf_success userType _ headers w w' (.user uid) h).user_verified
  have result := withClock_success clock verify token w w' (some subject) hv
  cases result with
  | verified wc _ now _ hc hv =>
    exact ⟨token, subject, now, wc, ht, hc, hv, hu, hs⟩

/-- The actual `principalOf` never ends with an error, whatever the verifier does: a verifier exception is answered as
anonymous. So the caller always gets a principal, and no diagnostic of the verifier reaches it. Termination is not
stated. -/
theorem principalOf_ne_error
    (userType : Cedar.Spec.EntityType) (verify : String → IO (Option String))
    (headers : Std.Http.Headers) (w w' : Void IO.RealWorld) (e : IO.Error) :
    principalOf userType verify headers w ≠ .error e w' := by
  intro h
  unfold principalOf at h
  cases ht : bearer headers with
  | none =>
    simp only [ht] at h
    change EST.Out.ok _ _ = EST.Out.error e w' at h
    cases h
  | some token =>
    simp only [ht] at h
    change EST.bind (EST.tryCatch (EST.bind (verify token) _) _) _ w = .error e w' at h
    unfold EST.bind EST.tryCatch at h
    cases hv : verify token w with
    | error e₀ wv => simp only [hv] at h; cases h
    | ok subject wv =>
      cases subject with
      | none => simp only [hv] at h; cases h
      | some subject =>
        cases hs : (subject.trimAscii.isEmpty || subject.contains '\x00' ||
          userType == Authz.anonymousType) with
        | true => simp only [hv, hs, ↓reduceIte] at h; cases h
        | false => simp only [hv, hs, Bool.false_eq_true, ↓reduceIte] at h; cases h

/-- Forward direction of the `missing` case: without a Bearer credential the actual `principalOf` answers anonymous
and does not call the verifier (the IO state is unchanged). -/
theorem principalOf_missing
    (userType : Cedar.Spec.EntityType) (verify : String → IO (Option String))
    (headers : Std.Http.Headers) (w : Void IO.RealWorld) (ht : bearer headers = none) :
    principalOf userType verify headers w = .ok .anonymous w := by
  cases hres : principalOf userType verify headers w with
  | error e w'' => exact absurd hres (principalOf_ne_error userType verify headers w w'' e)
  | ok principal w'' =>
    have result := principalOf_success userType verify headers w w'' principal hres
    cases result with
    | missing _ => rfl
    | rejected _ token' ht' _ => rw [ht] at ht'; cases ht'
    | invalid _ token' _ ht' _ _ => rw [ht] at ht'; cases ht'
    | verified _ token' _ ht' _ _ => rw [ht] at ht'; cases ht'
    | failed _ token' _ ht' _ => rw [ht] at ht'; cases ht'

/-- Forward direction of the `rejected` case: when the verifier answers `none` for the Bearer credential of the
request, the actual `principalOf` answers anonymous, in the IO state the verifier left. -/
theorem principalOf_rejected
    (userType : Cedar.Spec.EntityType) (verify : String → IO (Option String))
    (headers : Std.Http.Headers) (token : String) (w w' : Void IO.RealWorld)
    (ht : bearer headers = some token) (hv : verify token w = .ok none w') :
    principalOf userType verify headers w = .ok .anonymous w' := by
  cases hres : principalOf userType verify headers w with
  | error e w'' => exact absurd hres (principalOf_ne_error userType verify headers w w'' e)
  | ok principal w'' =>
    have result := principalOf_success userType verify headers w w'' principal hres
    cases result with
    | missing ht' => rw [ht] at ht'; cases ht'
    | rejected _ token' ht' hv' => rw [ht] at ht'; cases ht'; rw [hv] at hv'; cases hv'; rfl
    | invalid _ token' _ ht' hv' _ => rw [ht] at ht'; cases ht'; rw [hv] at hv'; cases hv'
    | verified _ token' _ ht' hv' _ => rw [ht] at ht'; cases ht'; rw [hv] at hv'; cases hv'
    | failed _ token' _ ht' hv' => rw [ht] at ht'; cases ht'; rw [hv] at hv'; cases hv'

/-- The actual `withClock` never ends with an error: a failure of the clock or of the verifier is answered as `none`.
Termination is not stated. -/
theorem withClock_ne_error
    (clock : IO Std.Time.Timestamp)
    (verify : String → Std.Time.Timestamp → IO (Option String)) (token : String)
    (w w' : Void IO.RealWorld) (e : IO.Error) :
    withClock clock verify token w ≠ .error e w' := by
  intro h
  unfold withClock at h
  change EST.bind (EST.tryCatch (EST.bind clock _) _) _ w = .error e w' at h
  unfold EST.tryCatch EST.bind at h
  cases hc : clock w with
  | error e₀ wc => simp only [hc] at h; cases h
  | ok now wc =>
    simp only [hc] at h
    change EST.bind (EST.tryCatch (EST.bind (verify token now) _) _) _ wc = .error e w' at h
    unfold EST.bind EST.tryCatch at h
    cases hv : verify token now wc with
    | error e₁ wv => simp only [hv] at h; cases h
    | ok value wv => simp only [hv] at h; cases h

/-- `principalOf_success` with its converse: the actual `principalOf` returns `principal` at the state `w'` exactly in
the five cases of `PrincipalResult` (no Bearer credential; the verifier answering `none`; a subject that is blank or
holds NUL, or a configured user type equal to the reserved anonymous type; a valid subject; a verifier exception). So
the equations of `bearer` and, when there is a token, of the one call of the verifier determine the principal and the
final IO state. With `principalOf_ne_error` this covers every result. The verifier's own signature and claim checks
are not covered. -/
theorem principalOf_ok_iff
    (userType : Cedar.Spec.EntityType) (verify : String → IO (Option String))
    (headers : Std.Http.Headers) (w w' : Void IO.RealWorld) (principal : Authz.Principal) :
    principalOf userType verify headers w = .ok principal w' ↔
      PrincipalResult userType verify headers w principal w' := by
  refine ⟨principalOf_success userType verify headers w w' principal, ?_⟩
  intro h
  cases h
  case missing ht =>
    unfold principalOf
    simp only [ht]
    rfl
  case rejected token ht hv =>
    unfold principalOf
    simp only [ht]
    change EST.bind (EST.tryCatch (EST.bind (verify token) _) _) _ w = _
    unfold EST.bind EST.tryCatch
    simp only [hv]
    rfl
  case invalid token subject ht hv hs =>
    unfold principalOf
    simp only [ht]
    change EST.bind (EST.tryCatch (EST.bind (verify token) _) _) _ w = _
    unfold EST.bind EST.tryCatch
    simp only [hv, hs, ↓reduceIte]
    rfl
  case verified token subject ht hv hs =>
    unfold principalOf
    simp only [ht]
    change EST.bind (EST.tryCatch (EST.bind (verify token) _) _) _ w = _
    unfold EST.bind EST.tryCatch
    simp only [hv, hs, Bool.false_eq_true, ↓reduceIte]
    rfl
  case failed token e ht hv =>
    unfold principalOf
    simp only [ht]
    change EST.bind (EST.tryCatch (EST.bind (verify token) _) _) _ w = _
    unfold EST.bind EST.tryCatch
    simp only [hv]
    rfl

/-- `withClock_success` with its converse: the actual `withClock` returns `result` at the state `w'` exactly in the
three cases of `ClockResult` (the clock failed; the verifier returned `result` for the same token and the time just
read; the verifier failed). With `withClock_ne_error` this covers every result. The correctness of the clock value and
of the verification itself is not covered. -/
theorem withClock_ok_iff
    (clock : IO Std.Time.Timestamp)
    (verify : String → Std.Time.Timestamp → IO (Option String)) (token : String)
    (w w' : Void IO.RealWorld) (result : Option String) :
    withClock clock verify token w = .ok result w' ↔ ClockResult clock verify token w result w' := by
  refine ⟨withClock_success clock verify token w w' result, ?_⟩
  intro h
  cases h
  case clockFailed e hc =>
    unfold withClock
    change EST.bind (EST.tryCatch (EST.bind clock _) _) _ w = _
    unfold EST.tryCatch EST.bind
    simp only [hc]
    rfl
  case verified wc now hc hv =>
    unfold withClock
    change EST.bind (EST.tryCatch (EST.bind clock _) _) _ w = _
    unfold EST.tryCatch EST.bind
    simp only [hc]
    change EST.bind (EST.tryCatch (EST.bind (verify token now) _) _) _ wc = _
    unfold EST.bind EST.tryCatch
    simp only [hv]
    rfl
  case verifierFailed wc now e hc hv =>
    unfold withClock
    change EST.bind (EST.tryCatch (EST.bind clock _) _) _ w = _
    unfold EST.tryCatch EST.bind
    simp only [hc]
    change EST.bind (EST.tryCatch (EST.bind (verify token now) _) _) _ wc = _
    unfold EST.bind EST.tryCatch
    simp only [hv]
    rfl

end Nyxis.Internal.HttpAuth
