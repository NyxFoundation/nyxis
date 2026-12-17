import JoseLibcrypto
import Nyxis.Internal.HttpAuth
import Nyxis.Internal.IOTrace

/-! Core-only JWT connection code (Assumptions 1 and 2). Callers pass the issuer and the JWKS from trusted configuration and
transport, never from the request. Parsing, key preparation, and signature and claim verification are the approved
library's responsibility. Network transport is supplied by trusted core code. This module must not be imported into
Nyxis's public API or into the set of modules AppCheck trusts.
-/
namespace Nyxis.Internal.SupabaseJwt

/-- Prepared public keys and the configured issuer. The token never chooses the policy. -/
structure Verifier where
  private keys : Jose.KeySet Jose.Backend.libcrypto
  private issuer : String

/-- Prepare from a trusted JWKS document (in production at most once per verification, by the
definition of `verifyFreshWithClock`, as `verifyFresh_ok_iff` states).
A blank or NUL-holding issuer, a document `Jwks.parse` refuses, a set where `Jwks.select none #[.es256]` is empty,
and a set for which `KeySet.ofJwks` answers an error or throws are rejected (`prepare_none_iff`); the answer `none`
carries none of the library's diagnostics or secrets. By the library's definitions, not by these statements: the
selection is empty when the set has no EC key whose `alg` is absent or ES256 (the curve is not checked), and
`KeySet.ofJwks` answers an error at the first key, of any kind, that the backend's `prepare` refuses. -/
def prepare (issuer jwksText : String) : IO (Option Verifier) := do
  if issuer.trimAscii.isEmpty || issuer.contains '\x00' then return none
  try
    let .ok jwks := Jose.Jwks.parse {} jwksText | return none
    if (jwks.select none #[.es256]).isEmpty then return none
    let .ok keys ← Jose.KeySet.ofJwks Jose.Backend.libcrypto jwks | return none
    return some ⟨keys, issuer⟩
  catch _ => return none

/-- If prepare returns a verifier, the configured issuer is stored as is, the approved Jwks.parse of the same input
document succeeds, the ES256 key candidates are non-empty, and it stores exactly the keys returned by KeySet.ofJwks for
that JWKS. The start/end IO states of key preparation also match. The correctness of the library's internal parsing and
cryptography and the transport of the fetched document are not included. -/
theorem prepare_success (issuer document : String) (verifier : Verifier)
    (w w' : Void IO.RealWorld)
    (h : prepare issuer document w = .ok (some verifier) w') :
    issuer.trimAscii.isEmpty = false ∧ issuer.contains '\x00' = false ∧
    verifier.issuer = issuer ∧
    ∃ jwks, Jose.Jwks.parse {} document = .ok jwks ∧
      (jwks.select none #[.es256]).isEmpty = false ∧
      Jose.KeySet.ofJwks Jose.Backend.libcrypto jwks w = .ok (.ok verifier.keys) w' := by
  unfold prepare at h
  cases hi : (issuer.trimAscii.isEmpty || issuer.contains '\x00') with
  | true => simp only [hi, ↓reduceIte] at h; cases h
  | false =>
    simp only [hi, Bool.false_eq_true, ↓reduceIte] at h
    cases hj : Jose.Jwks.parse {} document with
    | error e => simp only [hj] at h; cases h
    | ok jwks =>
      cases he : (jwks.select none #[.es256]).isEmpty with
      | true => simp only [hj, he, ↓reduceIte] at h; cases h
      | false =>
        simp only [hj, he, Bool.false_eq_true, ↓reduceIte] at h
        change EST.bind (EST.tryCatch (EST.bind (Jose.KeySet.ofJwks _ _) _) _) _ w =
          .ok (some verifier) w' at h
        unfold EST.bind EST.tryCatch at h
        cases hk : Jose.KeySet.ofJwks Jose.Backend.libcrypto jwks w with
        | error e wk => simp only [hk] at h; cases h
        | ok result wk =>
          cases result with
          | error e => simp only [hk] at h; cases h
          | ok keys =>
            simp only [hk] at h
            cases h
            simp only [Bool.or_eq_false_iff] at hi
            exact ⟨hi.1, hi.2, rfl, jwks, rfl, he, hk⟩

/-- The actual `prepare` never ends with an error: an exception of the library's key preparation is answered as "no
verifier". Termination is not stated. -/
theorem prepare_ne_error (issuer document : String) (w w' : Void IO.RealWorld) (e : IO.Error) :
    prepare issuer document w ≠ .error e w' := by
  intro h
  unfold prepare at h
  cases hi : (issuer.trimAscii.isEmpty || issuer.contains '\x00') with
  | true => simp only [hi, ↓reduceIte] at h; cases h
  | false =>
    simp only [hi, Bool.false_eq_true, ↓reduceIte] at h
    cases hj : Jose.Jwks.parse {} document with
    | error e₀ => simp only [hj] at h; cases h
    | ok jwks =>
      cases he : (jwks.select none #[.es256]).isEmpty with
      | true => simp only [hj, he, ↓reduceIte] at h; cases h
      | false =>
        simp only [hj, he, Bool.false_eq_true, ↓reduceIte] at h
        change EST.bind (EST.tryCatch (EST.bind (Jose.KeySet.ofJwks _ _) _) _) _ w = .error e w' at h
        unfold EST.bind EST.tryCatch at h
        cases hk : Jose.KeySet.ofJwks Jose.Backend.libcrypto jwks w with
        | error e₁ wk => simp only [hk] at h; cases h
        | ok result wk =>
          cases result with
          | error e₁ => simp only [hk] at h; cases h
          | ok keys => simp only [hk] at h; cases h

/-- The ways `prepare` gives no verifier: the configured issuer is blank or contains NUL, the approved `Jwks.parse`
does not accept the document, the parsed set has no ES256 candidate (in these three nothing was run: the IO state is
unchanged), or the library's `KeySet.ofJwks` for that set answered an error or threw. -/
def Unprepared (issuer document : String) (w w' : Void IO.RealWorld) : Prop :=
  ((issuer.trimAscii.isEmpty || issuer.contains '\x00') = true ∧ w' = w) ∨
  ((issuer.trimAscii.isEmpty || issuer.contains '\x00') = false ∧
    (((∀ jwks, Jose.Jwks.parse {} document ≠ .ok jwks) ∧ w' = w) ∨
      ∃ jwks, Jose.Jwks.parse {} document = .ok jwks ∧
        (((jwks.select none #[.es256]).isEmpty = true ∧ w' = w) ∨
          ((jwks.select none #[.es256]).isEmpty = false ∧
            ((∃ e, Jose.KeySet.ofJwks Jose.Backend.libcrypto jwks w = .ok (.error e) w') ∨
              ∃ e, Jose.KeySet.ofJwks Jose.Backend.libcrypto jwks w = .error e w')))))

/-- A `prepare` that returned no verifier did so in one of the ways of `Unprepared`. No key set of an earlier call is
involved: `prepare` has no state. Why the library rejected the document or the keys is not included. -/
theorem prepare_none (issuer document : String) (w w' : Void IO.RealWorld)
    (h : prepare issuer document w = .ok none w') : Unprepared issuer document w w' := by
  unfold prepare at h
  unfold Unprepared
  cases hi : (issuer.trimAscii.isEmpty || issuer.contains '\x00') with
  | true =>
    simp only [hi, ↓reduceIte] at h
    cases h
    exact .inl ⟨rfl, rfl⟩
  | false =>
    simp only [hi, Bool.false_eq_true, ↓reduceIte] at h
    refine .inr ⟨rfl, ?_⟩
    cases hj : Jose.Jwks.parse {} document with
    | error e₀ =>
      simp only [hj] at h
      cases h
      exact .inl ⟨(fun jwks hj' => by cases hj'), rfl⟩
    | ok jwks =>
      refine .inr ⟨jwks, rfl, ?_⟩
      cases he : (jwks.select none #[.es256]).isEmpty with
      | true =>
        simp only [hj, he, ↓reduceIte] at h
        cases h
        exact .inl ⟨rfl, rfl⟩
      | false =>
        simp only [hj, he, Bool.false_eq_true, ↓reduceIte] at h
        refine .inr ⟨rfl, ?_⟩
        change EST.bind (EST.tryCatch (EST.bind (Jose.KeySet.ofJwks _ _) _) _) _ w = .ok none w' at h
        unfold EST.bind EST.tryCatch at h
        cases hk : Jose.KeySet.ofJwks Jose.Backend.libcrypto jwks w with
        | error e₁ wk =>
          simp only [hk] at h
          cases h
          exact .inr ⟨e₁, rfl⟩
        | ok result wk =>
          cases result with
          | error e₁ =>
            simp only [hk] at h
            cases h
            exact .inl ⟨e₁, rfl⟩
          | ok keys => simp only [hk] at h; cases h

/-- A seam that makes the time explicit, for deterministic checks. The deployment adapters below read the clock anew
in
each verification that reaches `verifyAt` (`FreshResult.checked`). ES256, the issuer, the audience, and leeway 0 are
fixed here. -/
def Verifier.verifyAt (verifier : Verifier) (token : String)
    (now : Std.Time.Timestamp) : IO (Option String) := do
  try
    let policy : Jose.Policy := {
      algs := #[.es256], issuer := verifier.issuer,
      audience := #["authenticated"], leeway := 0 }
    let .ok claims ← Jose.Jwt.verify Jose.Backend.libcrypto policy verifier.keys token now
      | return none
    let some subject := claims.subject | return none
    if subject.trimAscii.isEmpty || subject.contains '\x00' then return none
    return some subject
  catch _ => return none

/-- If verifyAt returns a subject, then for the same keys, token, and time, Jwt.verify of the approved libcrypto backend
succeeded under the fixed policy of ES256 only, the configured issuer, audience authenticated, and leeway 0, and the
subject of those claims was returned unchanged. Subjects that are empty, only ASCII whitespace, or hold a NUL are
rejected. The
correctness of the library's internal cryptographic/claim checks and of the clock value is not included. -/
theorem Verifier.verifyAt_subject
    (verifier : Verifier) (token subject : String) (now : Std.Time.Timestamp)
    (w w' : Void IO.RealWorld)
    (h : verifier.verifyAt token now w = .ok (some subject) w') :
    ∃ claims,
      Jose.Jwt.verify Jose.Backend.libcrypto
        { algs := #[.es256], issuer := verifier.issuer,
          audience := #["authenticated"], leeway := 0 }
        verifier.keys token now {} w = .ok (.ok claims) w' ∧
      claims.subject = some subject ∧ subject.trimAscii.isEmpty = false ∧
      subject.contains '\x00' = false := by
  unfold Verifier.verifyAt at h
  change EST.bind (EST.tryCatch (EST.bind (Jose.Jwt.verify _ _ _ _ _) _) _) _ w =
    .ok (some subject) w' at h
  unfold EST.bind EST.tryCatch at h
  cases hv : Jose.Jwt.verify Jose.Backend.libcrypto
      { algs := #[.es256], issuer := verifier.issuer,
        audience := #["authenticated"], leeway := 0 }
      verifier.keys token now {} w with
  | error e wv => simp only [hv] at h; cases h
  | ok result wv =>
    cases result with
    | error e => simp only [hv] at h; cases h
    | ok claims =>
      cases hs : claims.subject with
      | none => simp only [hv, hs] at h; cases h
      | some value =>
        cases hb : (value.trimAscii.isEmpty || value.contains '\x00') with
        | true => simp only [hv, hs, hb, ↓reduceIte] at h; cases h
        | false =>
          simp only [hv, hs, hb, Bool.false_eq_true, ↓reduceIte] at h
          cases h
          simp only [Bool.or_eq_false_iff] at hb
          exact ⟨claims, rfl, hs, hb⟩

/-- The actual `verifyAt` never ends with an error: an exception of the library's verification is answered as `none`.
Termination is not stated. -/
theorem Verifier.verifyAt_ne_error
    (verifier : Verifier) (token : String) (now : Std.Time.Timestamp)
    (w w' : Void IO.RealWorld) (e : IO.Error) :
    verifier.verifyAt token now w ≠ .error e w' := by
  intro h
  unfold Verifier.verifyAt at h
  change EST.bind (EST.tryCatch (EST.bind (Jose.Jwt.verify _ _ _ _ _) _) _) _ w = .error e w' at h
  unfold EST.bind EST.tryCatch at h
  cases hv : Jose.Jwt.verify Jose.Backend.libcrypto
      { algs := #[.es256], issuer := verifier.issuer,
        audience := #["authenticated"], leeway := 0 }
      verifier.keys token now {} w with
  | error e₀ wv => simp only [hv] at h; cases h
  | ok result wv =>
    cases result with
    | error e₀ => simp only [hv] at h; cases h
    | ok claims =>
      cases hs : claims.subject with
      | none => simp only [hv, hs] at h; cases h
      | some value =>
        cases hb : (value.trimAscii.isEmpty || value.contains '\x00') with
        | true => simp only [hv, hs, hb, ↓reduceIte] at h; cases h
        | false => simp only [hv, hs, hb, Bool.false_eq_true, ↓reduceIte] at h; cases h

/-- Verify against the real clock (no time is held from startup). In the production path, `verifyFresh` uses the same
clock on every fetch. Kept so that checks can exercise the real-clock path with prepared keys. -/
def Verifier.verify (verifier : Verifier) : String → IO (Option String) :=
  HttpAuth.withCurrentTime verifier.verifyAt

/-- Fetch a new document on every verification. No old key set is kept after a failure or removal. The fetch closure is
core configuration and does not take the token, headers, issuer, or URL from the request. Its transport must verify TLS,
the status code, and the size, and impose a deadline. Those transport responsibilities are not implemented in this seam.
The clock is read after the keys are fetched and prepared. -/
def verifyFreshWithClock (issuer : String) (fetch : IO (Option String))
    (clock : IO Std.Time.Timestamp) (token : String) : IO (Option String) := do
  if issuer.trimAscii.isEmpty || issuer.contains '\x00' then return none
  try
    let some document ← fetch | return none
    let some verifier ← prepare issuer document | return none
    return ← HttpAuth.withClock clock verifier.verifyAt token
  catch _ => return none

/-- The refreshing adapter that uses the real clock. There is no shared cache and no fallback to old keys. -/
def verifyFresh (issuer : String) (fetch : IO (Option String)) : String → IO (Option String) :=
  verifyFreshWithClock issuer fetch Std.Time.Timestamp.now

/-- If the refreshing verification returns a subject, then keys for the same issuer were prepared from the document
fetched in this call, the clock was read after that, and verifyAt with those keys returned the same subject for the same
token and the time read. The IO states of start, after fetch, after prepare, after clock, and end are continuous. No
subject is produced from a fetch/prepare/clock/verify failure, and there is no path to old keys. The HTTPS transport of
the fetched document, the key handling inside prepare, the cryptographic/claim checks inside verifyAt, and the
correctness of the clock value are not included. -/
theorem verifyFresh_subject
    (issuer : String) (fetch : IO (Option String)) (clock : IO Std.Time.Timestamp)
    (token subject : String) (w w' : Void IO.RealWorld)
    (h : verifyFreshWithClock issuer fetch clock token w = .ok (some subject) w') :
    issuer.trimAscii.isEmpty = false ∧ issuer.contains '\x00' = false ∧
    ∃ document verifier wf wp wc now,
      fetch w = .ok (some document) wf ∧
      prepare issuer document wf = .ok (some verifier) wp ∧
      clock wp = .ok now wc ∧ verifier.verifyAt token now wc = .ok (some subject) w' := by
  unfold verifyFreshWithClock at h
  cases hi : (issuer.trimAscii.isEmpty || issuer.contains '\x00') with
  | true => simp only [hi, ↓reduceIte] at h; cases h
  | false =>
    simp only [hi, Bool.false_eq_true, ↓reduceIte] at h
    change EST.bind (EST.tryCatch (EST.bind fetch _) _) _ w = .ok (some subject) w' at h
    unfold EST.bind EST.tryCatch at h
    cases hf : fetch w with
    | error e wf => simp only [hf] at h; cases h
    | ok document wf =>
      cases document with
      | none => simp only [hf] at h; cases h
      | some document =>
        simp only [hf] at h
        change EST.bind (EST.tryCatch (EST.bind (prepare issuer document) _) _) _ wf =
          .ok (some subject) w' at h
        unfold EST.bind EST.tryCatch at h
        cases hp : prepare issuer document wf with
        | error e wp => simp only [hp] at h; cases h
        | ok verifier wp =>
          cases verifier with
          | none => simp only [hp] at h; cases h
          | some verifier =>
            simp only [hp] at h
            change EST.bind (EST.tryCatch
              (EST.bind (HttpAuth.withClock clock verifier.verifyAt token) _) _) _ wp =
              .ok (some subject) w' at h
            unfold EST.bind EST.tryCatch at h
            cases hv : HttpAuth.withClock clock verifier.verifyAt token wp with
            | error e wv => simp only [hv] at h; cases h
            | ok result wv =>
              simp only [hv] at h
              cases h
              have checked := HttpAuth.withClock_success clock verifier.verifyAt token
                wp w' (some subject) hv
              cases checked with
              | verified wc _ now _ hc hverified =>
                simp only [Bool.or_eq_false_iff] at hi
                exact ⟨hi.1, hi.2, document, verifier, wf, wp, wc, now,
                  rfl, hp, hc, hverified⟩

/-- Every case of a completed refreshing verification. Records the IO states of the fetch, the key preparation and the
clocked verification as they follow one another. Only `checked` can carry a subject; in the other four the answer is
`none` and nothing after the named step was run. -/
inductive FreshResult (issuer : String) (fetch : IO (Option String))
    (clock : IO Std.Time.Timestamp) (token : String) :
    Void IO.RealWorld → Option String → Void IO.RealWorld → Prop where
  | misconfigured (w) (hi : (issuer.trimAscii.isEmpty || issuer.contains '\x00') = true) :
      FreshResult issuer fetch clock token w none w
  | fetchFailed (w wf) (e : IO.Error)
      (hi : (issuer.trimAscii.isEmpty || issuer.contains '\x00') = false)
      (hf : fetch w = .error e wf) :
      FreshResult issuer fetch clock token w none wf
  | noDocument (w wf)
      (hi : (issuer.trimAscii.isEmpty || issuer.contains '\x00') = false)
      (hf : fetch w = .ok none wf) :
      FreshResult issuer fetch clock token w none wf
  | unprepared (w wf wp) (document : String)
      (hi : (issuer.trimAscii.isEmpty || issuer.contains '\x00') = false)
      (hf : fetch w = .ok (some document) wf)
      (hp : prepare issuer document wf = .ok none wp) :
      FreshResult issuer fetch clock token w none wp
  | checked (w wf wp w') (document : String) (verifier : Verifier) (result : Option String)
      (hi : (issuer.trimAscii.isEmpty || issuer.contains '\x00') = false)
      (hf : fetch w = .ok (some document) wf)
      (hp : prepare issuer document wf = .ok (some verifier) wp)
      (hv : HttpAuth.withClock clock verifier.verifyAt token wp = .ok result w') :
      FreshResult issuer fetch clock token w result w'

/-- A successful completion of the actual refreshing verification is one of the five cases of `FreshResult`: a
misconfigured issuer (nothing fetched), a fetch that threw, a fetch that returned no document, a document from which
`prepare` gave no verifier (the clock is not read and the token is not looked at), or the answer of the clocked
`verifyAt` with the verifier prepared from the document fetched in this call. There is no case that uses keys of an
earlier call. What the fetch, the library and the clock did inside is not included. -/
theorem verifyFresh_result
    (issuer : String) (fetch : IO (Option String)) (clock : IO Std.Time.Timestamp)
    (token : String) (result : Option String) (w w' : Void IO.RealWorld)
    (h : verifyFreshWithClock issuer fetch clock token w = .ok result w') :
    FreshResult issuer fetch clock token w result w' := by
  unfold verifyFreshWithClock at h
  cases hi : (issuer.trimAscii.isEmpty || issuer.contains '\x00') with
  | true =>
    simp only [hi, ↓reduceIte] at h
    cases h
    exact .misconfigured _ hi
  | false =>
    simp only [hi, Bool.false_eq_true, ↓reduceIte] at h
    change EST.bind (EST.tryCatch (EST.bind fetch _) _) _ w = .ok result w' at h
    unfold EST.bind EST.tryCatch at h
    cases hf : fetch w with
    | error e wf =>
      simp only [hf] at h
      cases h
      exact .fetchFailed _ _ e hi hf
    | ok document wf =>
      cases document with
      | none =>
        simp only [hf] at h
        cases h
        exact .noDocument _ _ hi hf
      | some document =>
        simp only [hf] at h
        change EST.bind (EST.tryCatch (EST.bind (prepare issuer document) _) _) _ wf =
          .ok result w' at h
        unfold EST.bind EST.tryCatch at h
        cases hp : prepare issuer document wf with
        | error e wp => exact absurd hp (prepare_ne_error issuer document wf wp e)
        | ok verifier wp =>
          cases verifier with
          | none =>
            simp only [hp] at h
            cases h
            exact .unprepared _ _ _ document hi hf hp
          | some verifier =>
            simp only [hp] at h
            change EST.bind (EST.tryCatch
              (EST.bind (HttpAuth.withClock clock verifier.verifyAt token) _) _) _ wp =
              .ok result w' at h
            unfold EST.bind EST.tryCatch at h
            cases hv : HttpAuth.withClock clock verifier.verifyAt token wp with
            | error e wv => exact absurd hv (HttpAuth.withClock_ne_error clock _ token wp wv e)
            | ok value wv =>
              simp only [hv] at h
              cases h
              exact .checked _ _ _ _ document verifier _ hi hf hp hv

/-- The actual refreshing verification never ends with an error: a failure of the fetch, the key preparation, the
clock or the library is answered as `none`. Termination is not stated. -/
theorem verifyFresh_ne_error
    (issuer : String) (fetch : IO (Option String)) (clock : IO Std.Time.Timestamp)
    (token : String) (w w' : Void IO.RealWorld) (e : IO.Error) :
    verifyFreshWithClock issuer fetch clock token w ≠ .error e w' := by
  intro h
  unfold verifyFreshWithClock at h
  cases hi : (issuer.trimAscii.isEmpty || issuer.contains '\x00') with
  | true => simp only [hi, ↓reduceIte] at h; cases h
  | false =>
    simp only [hi, Bool.false_eq_true, ↓reduceIte] at h
    change EST.bind (EST.tryCatch (EST.bind fetch _) _) _ w = .error e w' at h
    unfold EST.bind EST.tryCatch at h
    cases hf : fetch w with
    | error e₀ wf => simp only [hf] at h; cases h
    | ok document wf =>
      cases document with
      | none => simp only [hf] at h; cases h
      | some document =>
        simp only [hf] at h
        change EST.bind (EST.tryCatch (EST.bind (prepare issuer document) _) _) _ wf =
          .error e w' at h
        unfold EST.bind EST.tryCatch at h
        cases hp : prepare issuer document wf with
        | error e₁ wp => simp only [hp] at h; cases h
        | ok verifier wp =>
          cases verifier with
          | none => simp only [hp] at h; cases h
          | some verifier =>
            simp only [hp] at h
            change EST.bind (EST.tryCatch
              (EST.bind (HttpAuth.withClock clock verifier.verifyAt token) _) _) _ wp =
              .error e w' at h
            unfold EST.bind EST.tryCatch at h
            cases hv : HttpAuth.withClock clock verifier.verifyAt token wp with
            | error e₂ wv => simp only [hv] at h; cases h
            | ok value wv => simp only [hv] at h; cases h

/-- Forward direction of the `noDocument` case: when the fetch of this call returns no document, the actual
refreshing verification answers `none` for every token (by the definition of `verifyFreshWithClock`, not by this
statement: without preparing keys, reading the clock or looking at the token). It ends in the IO state the fetch
left (or, for a misconfigured issuer, without having fetched at all). -/
theorem verifyFresh_no_document
    (issuer : String) (fetch : IO (Option String)) (clock : IO Std.Time.Timestamp)
    (token : String) (w wf : Void IO.RealWorld) (hf : fetch w = .ok none wf) :
    ∃ w', verifyFreshWithClock issuer fetch clock token w = .ok none w' ∧ (w' = wf ∨ w' = w) := by
  cases hres : verifyFreshWithClock issuer fetch clock token w with
  | error e w'' => exact absurd hres (verifyFresh_ne_error issuer fetch clock token w w'' e)
  | ok result w'' =>
    have checked := verifyFresh_result issuer fetch clock token result w w'' hres
    cases checked with
    | misconfigured _ => exact ⟨_, rfl, .inr rfl⟩
    | fetchFailed _ _ _ hf' => rw [hf] at hf'; cases hf'
    | noDocument _ _ hf' => rw [hf] at hf'; cases hf'; exact ⟨_, rfl, .inl rfl⟩
    | unprepared _ _ _ _ hf' _ => rw [hf] at hf'; cases hf'
    | checked _ _ _ _ _ _ _ hf' _ _ => rw [hf] at hf'; cases hf'

/-- If the real principal conversion using the refreshing verification returns a user, its ID is exactly the subject
verified for the same Bearer token with keys fetched and prepared this time and with the clock value read afterwards.
The user type is core configuration, and invalid subjects and the reserved anonymous type are already rejected. The
correctness of the JWT cryptographic/claim checks and of the transport is a separate responsibility. -/
theorem principalOf_fresh_user
    (userType : Cedar.Spec.EntityType) (issuer : String) (fetch : IO (Option String))
    (clock : IO Std.Time.Timestamp) (headers : Std.Http.Headers)
    (w w' : Void IO.RealWorld) (uid : Cedar.Spec.EntityUID)
    (h : HttpAuth.principalOf userType (verifyFreshWithClock issuer fetch clock)
      headers w = .ok (.user uid) w') :
    ∃ token subject document verifier wf wp wc now,
      HttpAuth.bearer headers = some token ∧
      issuer.trimAscii.isEmpty = false ∧ issuer.contains '\x00' = false ∧
      fetch w = .ok (some document) wf ∧
      prepare issuer document wf = .ok (some verifier) wp ∧
      clock wp = .ok now wc ∧ verifier.verifyAt token now wc = .ok (some subject) w' ∧
      uid = ⟨userType, subject⟩ ∧ subject.trimAscii.isEmpty = false ∧
      subject.contains '\x00' = false ∧ userType ≠ Authz.anonymousType := by
  obtain ⟨token, subject, ht, hv, hu, hs⟩ :=
    (HttpAuth.principalOf_success userType _ headers w w' (.user uid) h).user_verified
  obtain ⟨hi, hn, document, verifier, wf, wp, wc, now, hf, hp, hc, hv⟩ :=
    verifyFresh_subject issuer fetch clock token subject w w' hv
  exact ⟨token, subject, document, verifier, wf, wp, wc, now,
    ht, hi, hn, hf, hp, hc, hv, hu, hs⟩

/-- A user ID from the refreshing verification is exactly the subject of the claims obtained when, for keys prepared
with the same issuer from the document fetched in this call, the clock value read after the fetch and the same Bearer
token were passed under the fixed policy to the approved Jwt.verify, which succeeded. The IO states of fetch, prepare,
clock, and library verification are continuous. The correctness of the transport, the key-preparation internals, the
library internals, and the clock value is not included. -/
theorem principalOf_fresh_claims
    (userType : Cedar.Spec.EntityType) (issuer : String) (fetch : IO (Option String))
    (clock : IO Std.Time.Timestamp) (headers : Std.Http.Headers)
    (w w' : Void IO.RealWorld) (uid : Cedar.Spec.EntityUID)
    (h : HttpAuth.principalOf userType (verifyFreshWithClock issuer fetch clock)
      headers w = .ok (.user uid) w') :
    ∃ token subject document verifier wf wp wc now claims,
      HttpAuth.bearer headers = some token ∧
      issuer.trimAscii.isEmpty = false ∧ issuer.contains '\x00' = false ∧
      fetch w = .ok (some document) wf ∧
      prepare issuer document wf = .ok (some verifier) wp ∧
      clock wp = .ok now wc ∧
      Jose.Jwt.verify Jose.Backend.libcrypto
        { algs := #[.es256], issuer := verifier.issuer,
          audience := #["authenticated"], leeway := 0 }
        verifier.keys token now {} wc = .ok (.ok claims) w' ∧
      claims.subject = some subject ∧ uid = ⟨userType, subject⟩ ∧
      subject.trimAscii.isEmpty = false ∧ subject.contains '\x00' = false ∧
      userType ≠ Authz.anonymousType := by
  obtain ⟨token, subject, document, verifier, wf, wp, wc, now,
    ht, hi, hn, hf, hp, hc, hv, hu, hs⟩ :=
    principalOf_fresh_user userType issuer fetch clock headers w w' uid h
  obtain ⟨claims, hv, hsub, _⟩ := verifier.verifyAt_subject token subject now wc w' hv
  exact ⟨token, subject, document, verifier, wf, wp, wc, now, claims,
    ht, hi, hn, hf, hp, hc, hv, hsub, hu, hs⟩

/-- The user ID of the refreshing principal conversion matches claims.subject from a successful verification with keys
prepared by parsing the document fetched this time and with the fixed verification policy that uses exactly the
configured issuer. The IO states of fetch → key preparation → clock → JWT verification are continuous, and the ES256
candidates are non-empty. The correctness of the approved library's internals, the clock value, and the HTTPS transport
is not included. -/
theorem principalOf_fresh_prepared_claims
    (userType : Cedar.Spec.EntityType) (issuer : String) (fetch : IO (Option String))
    (clock : IO Std.Time.Timestamp) (headers : Std.Http.Headers)
    (w w' : Void IO.RealWorld) (uid : Cedar.Spec.EntityUID)
    (h : HttpAuth.principalOf userType (verifyFreshWithClock issuer fetch clock)
      headers w = .ok (.user uid) w') :
    ∃ token subject document jwks keys wf wp wc now claims,
      HttpAuth.bearer headers = some token ∧
      issuer.trimAscii.isEmpty = false ∧ issuer.contains '\x00' = false ∧
      fetch w = .ok (some document) wf ∧
      Jose.Jwks.parse {} document = .ok jwks ∧
      (jwks.select none #[.es256]).isEmpty = false ∧
      Jose.KeySet.ofJwks Jose.Backend.libcrypto jwks wf = .ok (.ok keys) wp ∧
      clock wp = .ok now wc ∧
      Jose.Jwt.verify Jose.Backend.libcrypto
        { algs := #[.es256], issuer := issuer,
          audience := #["authenticated"], leeway := 0 }
        keys token now {} wc = .ok (.ok claims) w' ∧
      claims.subject = some subject ∧ uid = ⟨userType, subject⟩ ∧
      subject.trimAscii.isEmpty = false ∧ subject.contains '\x00' = false ∧
      userType ≠ Authz.anonymousType := by
  obtain ⟨token, subject, document, verifier, wf, wp, wc, now, claims,
    ht, hi, hn, hf, hp, hc, hv, hsub, hu, hs⟩ :=
    principalOf_fresh_claims userType issuer fetch clock headers w w' uid h
  obtain ⟨_, _, he, jwks, hj, hnonempty, hk⟩ :=
    prepare_success issuer document verifier wf wp hp
  rw [he] at hv
  exact ⟨token, subject, document, jwks, verifier.keys, wf, wp, wc, now, claims,
    ht, hi, hn, hf, hj, hnonempty, hk, hc, hv, hsub, hu, hs⟩

/-- `prepare_success` with its converse: the actual `prepare` returns the verifier `verifier` at the state `w'` exactly
when the configured issuer is not blank and holds no NUL, the verifier stores that issuer, the approved `Jwks.parse`
accepts the document, the parsed set has an ES256 candidate, and the library's `KeySet.ofJwks` for that set returned
the keys the verifier stores, from `w` to `w'`. The library call stays an equation of an unspecified function: why it
accepts a document or a key set is not included. -/
theorem prepare_some_iff (issuer document : String) (verifier : Verifier) (w w' : Void IO.RealWorld) :
    prepare issuer document w = .ok (some verifier) w' ↔
      issuer.trimAscii.isEmpty = false ∧ issuer.contains '\x00' = false ∧
      verifier.issuer = issuer ∧
      ∃ jwks, Jose.Jwks.parse {} document = .ok jwks ∧
        (jwks.select none #[.es256]).isEmpty = false ∧
        Jose.KeySet.ofJwks Jose.Backend.libcrypto jwks w = .ok (.ok verifier.keys) w' := by
  refine ⟨prepare_success issuer document verifier w w', ?_⟩
  rintro ⟨h1, h2, hi, jwks, hj, he, hk⟩
  have hi' : (issuer.trimAscii.isEmpty || issuer.contains '\x00') = false := by rw [h1, h2]; rfl
  obtain ⟨keys, issuer'⟩ := verifier
  simp only at hi hk
  subst hi
  unfold prepare
  simp only [hi', Bool.false_eq_true, ↓reduceIte, hj, he]
  change EST.bind (EST.tryCatch (EST.bind (Jose.KeySet.ofJwks _ _) _) _) _ w = _
  unfold EST.bind EST.tryCatch
  simp only [hk]
  rfl

/-- `prepare_none` with its converse: the actual `prepare` returns no verifier at the state `w'` exactly in the ways of
`Unprepared`. With `prepare_some_iff` and `prepare_ne_error` this covers every result of `prepare`. Why the library
rejected the document or the keys is not included. -/
theorem prepare_none_iff (issuer document : String) (w w' : Void IO.RealWorld) :
    prepare issuer document w = .ok none w' ↔ Unprepared issuer document w w' := by
  refine ⟨prepare_none issuer document w w', ?_⟩
  unfold Unprepared
  rintro (⟨hi, rfl⟩ | ⟨hi, (⟨hj, rfl⟩ | ⟨jwks, hj, (⟨he, rfl⟩ | ⟨he, (⟨e, hk⟩ | ⟨e, hk⟩)⟩)⟩)⟩)
  · unfold prepare
    simp only [hi, ↓reduceIte]
    rfl
  · unfold prepare
    simp only [hi, Bool.false_eq_true, ↓reduceIte]
    cases hp : Jose.Jwks.parse {} document with
    | ok jwks => exact absurd hp (hj jwks)
    | error e => rfl
  · unfold prepare
    simp only [hi, Bool.false_eq_true, ↓reduceIte, hj, he]
    rfl
  · unfold prepare
    simp only [hi, Bool.false_eq_true, ↓reduceIte, hj, he]
    change EST.bind (EST.tryCatch (EST.bind (Jose.KeySet.ofJwks _ _) _) _) _ w = _
    unfold EST.bind EST.tryCatch
    simp only [hk]
    rfl
  · unfold prepare
    simp only [hi, Bool.false_eq_true, ↓reduceIte, hj, he]
    change EST.bind (EST.tryCatch (EST.bind (Jose.KeySet.ofJwks _ _) _) _) _ w = _
    unfold EST.bind EST.tryCatch
    simp only [hk]
    rfl

/-- `Verifier.verifyAt_subject` with its converse: the actual `verifyAt` returns the subject `subject` at the state `w'`
exactly when the approved `Jwt.verify` of the libcrypto backend, for the stored keys, the token and the time under the
fixed policy (ES256 only, the stored issuer, audience `authenticated`, leeway 0), succeeded from `w` to `w'` with
claims whose subject is `subject`, and that subject is not blank and holds no NUL. The library call stays an equation
of an unspecified function: why it accepts a token is not included. -/
theorem Verifier.verifyAt_some_iff
    (verifier : Verifier) (token subject : String) (now : Std.Time.Timestamp)
    (w w' : Void IO.RealWorld) :
    verifier.verifyAt token now w = .ok (some subject) w' ↔
      ∃ claims,
        Jose.Jwt.verify Jose.Backend.libcrypto
          { algs := #[.es256], issuer := verifier.issuer,
            audience := #["authenticated"], leeway := 0 }
          verifier.keys token now {} w = .ok (.ok claims) w' ∧
        claims.subject = some subject ∧ subject.trimAscii.isEmpty = false ∧
        subject.contains '\x00' = false := by
  refine ⟨verifier.verifyAt_subject token subject now w w', ?_⟩
  rintro ⟨claims, hv, hs, h1, h2⟩
  have hb : (subject.trimAscii.isEmpty || subject.contains '\x00') = false := by rw [h1, h2]; rfl
  unfold Verifier.verifyAt
  change EST.bind (EST.tryCatch (EST.bind (Jose.Jwt.verify _ _ _ _ _) _) _) _ w = _
  unfold EST.bind EST.tryCatch
  simp only [hv, hs, hb, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- The ways `verifyAt` gives no subject, each ending in the IO state the one library call left: the approved
`Jwt.verify` for the stored keys, the token and the time under the fixed policy threw, answered an error, or succeeded
with claims that carry no subject or a subject that is blank or holds a NUL. -/
def Verifier.Unverified (verifier : Verifier) (token : String) (now : Std.Time.Timestamp)
    (w w' : Void IO.RealWorld) : Prop :=
  (∃ e, Jose.Jwt.verify Jose.Backend.libcrypto
      { algs := #[.es256], issuer := verifier.issuer,
        audience := #["authenticated"], leeway := 0 }
      verifier.keys token now {} w = .error e w') ∨
  (∃ e, Jose.Jwt.verify Jose.Backend.libcrypto
      { algs := #[.es256], issuer := verifier.issuer,
        audience := #["authenticated"], leeway := 0 }
      verifier.keys token now {} w = .ok (.error e) w') ∨
  ∃ claims, Jose.Jwt.verify Jose.Backend.libcrypto
      { algs := #[.es256], issuer := verifier.issuer,
        audience := #["authenticated"], leeway := 0 }
      verifier.keys token now {} w = .ok (.ok claims) w' ∧
    (claims.subject = none ∨
      ∃ value, claims.subject = some value ∧
        (value.trimAscii.isEmpty || value.contains '\x00') = true)

/-- The actual `verifyAt` returns no subject at the state `w'` exactly in the ways of `Unverified`. With
`Verifier.verifyAt_some_iff` and `Verifier.verifyAt_ne_error` this covers every result of `verifyAt`. Why the library
threw or rejected the token is not included. -/
theorem Verifier.verifyAt_none_iff
    (verifier : Verifier) (token : String) (now : Std.Time.Timestamp)
    (w w' : Void IO.RealWorld) :
    verifier.verifyAt token now w = .ok none w' ↔ verifier.Unverified token now w w' := by
  unfold Verifier.Unverified
  constructor
  · intro h
    unfold Verifier.verifyAt at h
    change EST.bind (EST.tryCatch (EST.bind (Jose.Jwt.verify _ _ _ _ _) _) _) _ w = .ok none w' at h
    unfold EST.bind EST.tryCatch at h
    cases hv : Jose.Jwt.verify Jose.Backend.libcrypto
        { algs := #[.es256], issuer := verifier.issuer,
          audience := #["authenticated"], leeway := 0 }
        verifier.keys token now {} w with
    | error e wv =>
      simp only [hv] at h
      cases h
      exact .inl ⟨e, rfl⟩
    | ok result wv =>
      cases result with
      | error e =>
        simp only [hv] at h
        cases h
        exact .inr (.inl ⟨e, rfl⟩)
      | ok claims =>
        cases hs : claims.subject with
        | none =>
          simp only [hv, hs] at h
          cases h
          exact .inr (.inr ⟨claims, rfl, .inl hs⟩)
        | some value =>
          cases hb : (value.trimAscii.isEmpty || value.contains '\x00') with
          | true =>
            simp only [hv, hs, hb, ↓reduceIte] at h
            cases h
            exact .inr (.inr ⟨claims, rfl, .inr ⟨value, hs, hb⟩⟩)
          | false => simp only [hv, hs, hb, Bool.false_eq_true, ↓reduceIte] at h; cases h
  · rintro (⟨e, hv⟩ | ⟨e, hv⟩ | ⟨claims, hv, (hs | ⟨value, hs, hb⟩)⟩)
    · unfold Verifier.verifyAt
      change EST.bind (EST.tryCatch (EST.bind (Jose.Jwt.verify _ _ _ _ _) _) _) _ w = _
      unfold EST.bind EST.tryCatch
      simp only [hv]
      rfl
    · unfold Verifier.verifyAt
      change EST.bind (EST.tryCatch (EST.bind (Jose.Jwt.verify _ _ _ _ _) _) _) _ w = _
      unfold EST.bind EST.tryCatch
      simp only [hv]
      rfl
    · unfold Verifier.verifyAt
      change EST.bind (EST.tryCatch (EST.bind (Jose.Jwt.verify _ _ _ _ _) _) _) _ w = _
      unfold EST.bind EST.tryCatch
      simp only [hv, hs]
      rfl
    · unfold Verifier.verifyAt
      change EST.bind (EST.tryCatch (EST.bind (Jose.Jwt.verify _ _ _ _ _) _) _) _ w = _
      unfold EST.bind EST.tryCatch
      simp only [hv, hs, hb, ↓reduceIte]
      rfl

/-- `verifyFresh_result` with its converse: the actual refreshing verification returns `result` at the state `w'`
exactly in the five cases of `FreshResult`. With `verifyFresh_ne_error` this covers every result of
`verifyFreshWithClock`. What the fetch, the library and the clock did inside is not included. -/
theorem verifyFresh_ok_iff
    (issuer : String) (fetch : IO (Option String)) (clock : IO Std.Time.Timestamp)
    (token : String) (result : Option String) (w w' : Void IO.RealWorld) :
    verifyFreshWithClock issuer fetch clock token w = .ok result w' ↔
      FreshResult issuer fetch clock token w result w' := by
  refine ⟨verifyFresh_result issuer fetch clock token result w w', ?_⟩
  intro h
  cases h with
  | misconfigured hi =>
    unfold verifyFreshWithClock
    simp only [hi, ↓reduceIte]
    rfl
  | fetchFailed _ e hi hf =>
    unfold verifyFreshWithClock
    simp only [hi, Bool.false_eq_true, ↓reduceIte]
    change EST.bind (EST.tryCatch (EST.bind fetch _) _) _ w = _
    unfold EST.bind EST.tryCatch
    simp only [hf]
    rfl
  | noDocument _ hi hf =>
    unfold verifyFreshWithClock
    simp only [hi, Bool.false_eq_true, ↓reduceIte]
    change EST.bind (EST.tryCatch (EST.bind fetch _) _) _ w = _
    unfold EST.bind EST.tryCatch
    simp only [hf]
    rfl
  | unprepared wf _ document hi hf hp =>
    unfold verifyFreshWithClock
    simp only [hi, Bool.false_eq_true, ↓reduceIte]
    change EST.bind (EST.tryCatch (EST.bind fetch _) _) _ w = _
    unfold EST.bind EST.tryCatch
    simp only [hf]
    change EST.bind (EST.tryCatch (EST.bind (prepare issuer document) _) _) _ wf = _
    unfold EST.bind EST.tryCatch
    simp only [hp]
    rfl
  | checked wf wp _ document verifier _ hi hf hp hv =>
    unfold verifyFreshWithClock
    simp only [hi, Bool.false_eq_true, ↓reduceIte]
    change EST.bind (EST.tryCatch (EST.bind fetch _) _) _ w = _
    unfold EST.bind EST.tryCatch
    simp only [hf]
    change EST.bind (EST.tryCatch (EST.bind (prepare issuer document) _) _) _ wf = _
    unfold EST.bind EST.tryCatch
    simp only [hp]
    change EST.bind (EST.tryCatch
      (EST.bind (HttpAuth.withClock clock verifier.verifyAt token) _) _) _ wp = _
    unfold EST.bind EST.tryCatch
    simp only [hv]
    rfl

/-! ### Inside the library's verification of a token

`Jose.Jwt.verify` is a Lean function: the pure `Jose.Jws.prepare` (the parts of the token, its header and the algorithm
compared with the policy), then the backend's signature check for the selected keys, then the pure `Jose.Jwt.check` of
the payload (decoding the claims and checking them against the policy and the instant). The theorems below open it up
to those pure steps and to the one kind of backend call; the theorems above stop at the equation of `Jose.Jwt.verify`. -/

/-- For the library's pure claim check `Jose.Jwt.validate` (the function `Jose.Jwt.verify` runs on the decoded claims):
    it accepts exactly when the issuer claim is present and equals the policy's issuer, the audience claim is present
    and one of its entries is in the policy's audience, the expiry claim is present and the instant, in whole seconds,
    is strictly before it plus the leeway, and a not-before claim, if present, is at most the instant plus the leeway.
    So a token without an expiry, or whose expiry is at or before the instant under leeway 0, is refused. -/
theorem validate_ok_iff (policy : Jose.Policy) (now : Std.Time.Timestamp) (claims : Jose.Claims) :
    Jose.Jwt.validate policy now claims = .ok () ↔
      claims.issuer = some policy.issuer ∧
      (∃ audience, claims.audience = some audience ∧ audience.any (policy.audience.contains ·) = true) ∧
      (∃ expiry, claims.expiry = some expiry ∧
        now.toSecondsSinceUnixEpoch.toInt < expiry + policy.leeway.toInt) ∧
      ∀ notBefore, claims.notBefore = some notBefore →
        notBefore ≤ now.toSecondsSinceUnixEpoch.toInt + policy.leeway.toInt := by
  unfold Jose.Jwt.validate
  cases hi : claims.issuer with
  | none =>
    simp only [bind, Except.bind]
    exact ⟨fun h => (by cases h), fun h => by cases h.1⟩
  | some issuer =>
    by_cases hie : (issuer == policy.issuer) = true
    case neg =>
      simp only [bind, Except.bind, hie, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun h => (by cases h), fun h => ?_⟩
      cases h.1
      exact absurd (beq_self_eq_true _) hie
    cases ha : claims.audience with
    | none =>
      simp only [bind, Except.bind, hie, ↓reduceIte]
      refine ⟨fun h => (by cases h), fun h => ?_⟩
      obtain ⟨_, h, _⟩ := h.2.1
      cases h
    | some audience =>
      by_cases hae : audience.any (policy.audience.contains ·) = true
      case neg =>
        simp only [bind, Except.bind, hie, hae, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun h => (by cases h), fun h => ?_⟩
        obtain ⟨_, h, h'⟩ := h.2.1
        cases h
        exact absurd h' hae
      cases he : claims.expiry with
      | none =>
        simp only [bind, Except.bind, hie, hae, ↓reduceIte]
        refine ⟨fun h => (by cases h), fun h => ?_⟩
        obtain ⟨_, h, _⟩ := h.2.2.1
        cases h
      | some expiry =>
        by_cases hee : now.toSecondsSinceUnixEpoch.toInt < expiry + policy.leeway.toInt
        case neg =>
          simp only [bind, Except.bind, hie, hae, hee, ↓reduceIte]
          refine ⟨fun h => (by cases h), fun h => ?_⟩
          obtain ⟨_, h, h'⟩ := h.2.2.1
          cases h
          exact absurd h' hee
        cases hn : claims.notBefore with
        | none =>
          simp only [bind, Except.bind, hie, hae, hee, ↓reduceIte]
          exact ⟨fun _ => ⟨by rw [eq_of_beq hie], ⟨_, rfl, hae⟩, ⟨_, rfl, hee⟩, fun _ h => by cases h⟩, fun _ => trivial⟩
        | some notBefore =>
          by_cases hne : now.toSecondsSinceUnixEpoch.toInt + policy.leeway.toInt ≥ notBefore
          · simp only [bind, Except.bind, hie, hae, hee, hne, ↓reduceIte]
            exact ⟨fun _ => ⟨by rw [eq_of_beq hie], ⟨_, rfl, hae⟩, ⟨_, rfl, hee⟩, fun _ h => by cases h; exact hne⟩,
              fun _ => trivial⟩
          · simp only [bind, Except.bind, hie, hae, hee, hne, ↓reduceIte]
            exact ⟨fun h => (by cases h), fun h => absurd (h.2.2.2 _ rfl) hne⟩

/-- For the library's `Jose.Jwt.check`: it returns claims exactly when `Jose.Jwt.decode` read them from the payload and
    `Jose.Jwt.validate` accepts them. What `decode` makes of the bytes of a payload is not stated. -/
theorem check_ok_iff (policy : Jose.Policy) (now : Std.Time.Timestamp) (payload : ByteArray)
    (limits : Jose.Limits) (claims : Jose.Claims) :
    Jose.Jwt.check policy now payload limits = .ok claims ↔
      Jose.Jwt.decode limits payload = .ok claims ∧ Jose.Jwt.validate policy now claims = .ok () := by
  unfold Jose.Jwt.check
  cases hd : Jose.Jwt.decode limits payload with
  | error e => simp [bind, Except.bind]
  | ok decoded =>
    cases hv : Jose.Jwt.validate policy now decoded with
    | error e =>
      simp only [bind, Except.bind, hv]
      constructor
      · intro h; cases h
      · rintro ⟨h, h'⟩; cases h; rw [hv] at h'; cases h'
    | ok u =>
      simp only [bind, Except.bind, hv]
      constructor
      · intro h; cases h; exact ⟨rfl, hv⟩
      · rintro ⟨h, _⟩; cases h; rfl

/-- For the library's `Jose.Jwt.verify`, through any backend: it returns claims exactly when `Jose.Jws.verify` returned a
    payload, between the same IO states, and the pure `Jose.Jwt.check` of that payload at the given instant returns those
    claims. The instant is used by the pure check only. -/
theorem jwtVerify_ok_iff (backend : Jose.Backend) (policy : Jose.Policy) (keys : Jose.KeySet backend)
    (token : String) (now : Std.Time.Timestamp) (limits : Jose.Limits) (w w' : Void IO.RealWorld)
    (claims : Jose.Claims) :
    Jose.Jwt.verify backend policy keys token now limits w = .ok (.ok claims) w' ↔
      ∃ payload, Jose.Jws.verify backend policy keys token limits w = .ok (.ok payload) w' ∧
        Jose.Jwt.check policy now payload limits = .ok claims := by
  unfold Jose.Jwt.verify
  constructor
  · intro h
    obtain ⟨r, wm, hr, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
    cases r with
    | error e => cases h
    | ok payload =>
      obtain ⟨hc, rfl⟩ := (IOTrace.pure_ok_iff _ _ _ _).mp h
      exact ⟨payload, hr, hc.symm⟩
  · rintro ⟨payload, hr, hc⟩
    refine (IOTrace.bind_ok _ _ _ _ _).mpr ⟨_, _, hr, ?_⟩
    exact (IOTrace.pure_ok_iff _ _ _ _).mpr ⟨hc.symm, rfl⟩

/-- The steps `R` for the elements of a list, one after another: `Run R l w w'` holds when there is one step for each
    element of `l`, in order, the first starting in the IO state `w`, each next one starting in the state the one before
    ended in, and the last ending in `w'`. For the empty list `w' = w`. -/
inductive Run {α : Type} (R : α → Void IO.RealWorld → Void IO.RealWorld → Prop) :
    List α → Void IO.RealWorld → Void IO.RealWorld → Prop where
  | nil (w : Void IO.RealWorld) : Run R [] w w
  | cons (a : α) (rest : List α) (w wm w' : Void IO.RealWorld) (hstep : R a w wm) (hrest : Run R rest wm w') :
      Run R (a :: rest) w w'

/-- A run followed by one more step is a run of the list with that element at its end. -/
theorem Run.snoc {α : Type} {R : α → Void IO.RealWorld → Void IO.RealWorld → Prop} {l : List α} {a : α}
    {w wm w' : Void IO.RealWorld} (h : Run R l w wm) (hstep : R a wm w') : Run R (l ++ [a]) w w' := by
  induction h with
  | nil w => exact .cons _ _ _ _ _ hstep (.nil _)
  | cons b rest w₁ w₂ w₃ hb _ ih => exact .cons _ _ _ _ _ hb (ih hstep)

/-- Every element of a run has its step, between some two IO states. This forgets the order and the linking of the
    states that `Run` states. -/
theorem Run.mem {α : Type} {R : α → Void IO.RealWorld → Void IO.RealWorld → Prop} {l : List α}
    {w w' : Void IO.RealWorld} (h : Run R l w w') : ∀ a ∈ l, ∃ w₁ w₂, R a w₁ w₂ := by
  induction h with
  | nil w => intro a ha; cases ha
  | cons b rest w₁ w₂ w₃ hb _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, _, hb⟩
    · exact ih a ha

/-- The loop invariant for a `forIn` over a list in `IO` whose body may stop early: `P` relates the elements still to
    come, the state and the IO state reached; a step that yields keeps it for the rest at the IO state the step ended
    in, and a step that stops gives `Q`. -/
private theorem forIn_remaining_at {α σ : Type} (f : α → σ → IO (ForInStep σ))
    (P : List α → σ → Void IO.RealWorld → Prop) (Q : σ → Prop)
    (hf : ∀ a rest s w step w', P (a :: rest) s w → f a s w = .ok step w' →
      (∀ s₂, step = .yield s₂ → P rest s₂ w') ∧ (∀ s₂, step = .done s₂ → Q s₂))
    (l : List α) (s s' : σ) (w w' : Void IO.RealWorld) (h : forIn l s f w = .ok s' w') (hs : P l s w) :
    P [] s' w' ∨ Q s' := by
  induction l generalizing s w with
  | nil =>
    rw [List.forIn_nil] at h
    obtain ⟨rfl, rfl⟩ := (IOTrace.pure_ok_iff _ _ _ _).mp h
    exact .inl hs
  | cons x rest ih =>
    rw [List.forIn_cons] at h
    obtain ⟨step, wm, hstep, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
    obtain ⟨hy, hd⟩ := hf _ _ _ _ _ _ hs hstep
    cases step with
    | done s₂ =>
      obtain ⟨rfl, _⟩ := (IOTrace.pure_ok_iff _ _ _ _).mp h
      exact .inr (hd _ rfl)
    | yield s₂ => exact ih _ _ h (hy _ rfl)

/-- One attempt of a signature check that did not accept: the backend's `verify` call for the key `prepared`, on the
    given algorithm, signing input and signature, returned from the IO state `w` to `w'` an answer other than `true`
    (the answer `false`, or the backend's refusal to check). A call that ended with an IO error is not such an
    attempt. -/
def Declined (backend : Jose.Backend) (alg : Jose.Alg) (signingInput signature : ByteArray)
    (prepared : Jose.Prepared backend) (w w' : Void IO.RealWorld) : Prop :=
  ∃ answer, backend.verify alg prepared.key signingInput signature w = .ok answer w' ∧ answer ≠ .ok true

/-- For the library's `Jose.Jws.verify`, through any backend: when it returned a payload from the IO state `w` to
    `w'`, the pure `Jose.Jws.prepare` accepted the token under the policy (giving the request: the parts as they
    arrived, the algorithm, the `kid` and the signature), the payload is the decoded payload part of that request, and
    the keys the set selects for the request's `kid` and algorithm are, in order, some keys `before`, a key `prepared`
    and the keys `after`, where: starting in `w`, the backend's `verify` call on the request's signing input and
    signature was made for each key of `before` in turn and each returned an answer other than `true` (`Run` of `Declined`: `false` or the
    backend's refusal; none ended with an IO error), and the call
    for `prepared`, starting in the state those left, answered `true` and ended in `w'`. So the IO states of these
    calls are the run's, from `w` to `w'`. One-way. Not stated by this theorem: that no call
    is made for the keys of `after` (by the definition of the loop, not by this statement; the statement only gives that
    the IO state after the accepting call is `w'`), and what the backend's call computes (libcrypto, through the
    FFI). -/
theorem jwsVerify_ok (backend : Jose.Backend) (policy : Jose.Policy) (keys : Jose.KeySet backend)
    (token : String) (limits : Jose.Limits) (w w' : Void IO.RealWorld) (payload : ByteArray)
    (h : Jose.Jws.verify backend policy keys token limits w = .ok (.ok payload) w') :
    ∃ request, Jose.Jws.prepare policy token limits = .ok request ∧
      Jose.Jws.payload request = .ok payload ∧
      ∃ before prepared after w₁,
        (keys.select request.kid #[request.alg]).toList = before ++ prepared :: after ∧
        Run (Declined backend request.alg request.parts.signingInputBytes request.signature) before w w₁ ∧
        backend.verify request.alg prepared.key request.parts.signingInputBytes request.signature w₁ =
          .ok (.ok true) w' := by
  unfold Jose.Jws.verify at h
  cases hp : Jose.Jws.prepare policy token limits with
  | error e => simp only [hp] at h; cases h
  | ok request =>
    simp only [hp] at h
    obtain ⟨s', wm, hloop, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
    rw [← Array.forIn_toList] at hloop
    cases ho : Jose.Jws.outcome s'.fst s'.snd request.kid (keys.select request.kid #[request.alg]).size with
    | error refusal =>
      simp only [ho] at h
      obtain ⟨h, _⟩ := (IOTrace.pure_ok_iff _ _ _ _).mp h
      cases h
    | ok u =>
      simp only [ho] at h
      obtain ⟨hpayload, rfl⟩ := (IOTrace.pure_ok_iff _ _ _ _).mp h
      have hs : s'.fst = true := by
        unfold Jose.Jws.outcome at ho
        cases hv : s'.fst with
        | true => rfl
        | false =>
          simp only [hv, Bool.false_eq_true, ↓reduceIte] at ho
          split at ho
          · cases ho
          · split at ho <;> cases ho
      have hinv := forIn_remaining_at _
        (fun (rest : List (Jose.Prepared backend)) (s : Bool × Option Jose.Error) (wr : Void IO.RealWorld) =>
          ∃ tried, tried ++ rest = (keys.select request.kid #[request.alg]).toList ∧
            ((s.fst = false ∧
                Run (Declined backend request.alg request.parts.signingInputBytes request.signature) tried w wr) ∨
              (s.fst = true ∧ ∃ before prepared after w₁, tried = before ++ prepared :: after ∧
                Run (Declined backend request.alg request.parts.signingInputBytes request.signature) before w w₁ ∧
                backend.verify request.alg prepared.key request.parts.signingInputBytes request.signature w₁ =
                  .ok (.ok true) wr)))
        (fun _ => False) ?_ _ _ _ _ _ hloop ⟨[], rfl, .inl ⟨rfl, .nil _⟩⟩
      · rcases hinv with ⟨tried, htried, hcase⟩ | hfalse
        · rw [List.append_nil] at htried
          subst htried
          rcases hcase with ⟨hf, _⟩ | ⟨_, before, prepared, after, w₁, hsplit, hrun, hcall⟩
          · rw [hs] at hf; cases hf
          · exact ⟨request, rfl, hpayload.symm, before, prepared, after, w₁, hsplit, hrun, hcall⟩
        · exact hfalse.elim
      · intro a rest s w₁ step w₂ ⟨tried, htried, hcase⟩ hstep
        have hnext : (tried ++ [a]) ++ rest = (keys.select request.kid #[request.alg]).toList := by
          rw [List.append_assoc]; exact htried
        cases hf : s.fst with
        | true =>
          simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
          obtain ⟨rfl, rfl⟩ := (IOTrace.pure_ok_iff _ _ _ _).mp hstep
          refine ⟨fun _ hy => ?_, fun _ hd => (by cases hd)⟩
          cases hy
          rcases hcase with ⟨hf', _⟩ | ⟨_, before, prepared, after, w₀, hsplit, hrun, hcall⟩
          · rw [hf] at hf'; cases hf'
          · exact ⟨tried ++ [a], hnext, .inr ⟨rfl, before, prepared, after ++ [a], w₀,
              by rw [hsplit]; simp, hrun, hcall⟩⟩
        | false =>
          simp only [hf, Bool.not_false, ↓reduceIte] at hstep
          obtain ⟨r, wr, hr, hstep⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hstep
          have hrun : Run (Declined backend request.alg request.parts.signingInputBytes request.signature)
              tried w w₁ := by
            rcases hcase with ⟨_, hrun⟩ | ⟨hf', _⟩
            · exact hrun
            · rw [hf] at hf'; cases hf'
          cases r with
          | error refusal =>
            obtain ⟨rfl, rfl⟩ := (IOTrace.pure_ok_iff _ _ _ _).mp hstep
            refine ⟨fun _ hy => ?_, fun _ hd => (by cases hd)⟩
            cases hy
            exact ⟨tried ++ [a], hnext, .inl ⟨rfl, hrun.snoc ⟨_, hr, fun hc => by cases hc⟩⟩⟩
          | ok b =>
            cases b with
            | true =>
              obtain ⟨rfl, rfl⟩ := (IOTrace.pure_ok_iff _ _ _ _).mp hstep
              refine ⟨fun _ hy => ?_, fun _ hd => (by cases hd)⟩
              cases hy
              exact ⟨tried ++ [a], hnext, .inr ⟨rfl, tried, a, [], w₁, rfl, hrun, hr⟩⟩
            | false =>
              obtain ⟨rfl, rfl⟩ := (IOTrace.pure_ok_iff _ _ _ _).mp hstep
              refine ⟨fun _ hy => ?_, fun _ hd => (by cases hd)⟩
              cases hy
              exact ⟨tried ++ [a], hnext, .inl ⟨rfl, hrun.snoc ⟨_, hr, fun hc => by cases hc⟩⟩⟩

/-- For the library's pure `Jose.Jws.prepare`: the algorithm of a request it returned is one of the policy's algorithms.
    The token names the algorithm, and the policy decides whether it is acceptable. -/
theorem jwsPrepare_alg (policy : Jose.Policy) (token : String) (limits : Jose.Limits) (request : Jose.Jws.Request)
    (h : Jose.Jws.prepare policy token limits = .ok request) : policy.algs.contains request.alg = true := by
  unfold Jose.Jws.prepare at h
  simp only [bind, Except.bind] at h
  repeat' split at h
  all_goals first | (cases h; done) | skip
  all_goals (try injection h with h; try subst h)
  all_goals simp_all

/-- The composition for the actual `Verifier.verifyAt`: when it returned a subject from the IO state `w` to `w'`, the
    token passed the library's pure checks for the fixed policy and the given instant, and one backend call of this run
    accepted its signature. `Jose.Jws.prepare` accepted the token under the fixed policy, so its algorithm is ES256;
    the verifier's keys selected for the request's `kid` and algorithm are, in order, some keys `before`, a key
    `prepared` and the keys `after`, where libcrypto's `verify` call on the request's signing input and signature was
    made for each key of `before` in turn starting in `w` without answering `true`, and the call for `prepared`,
    starting in the state those left, answered `true` and ended in `w'`; the claims are those `Jose.Jwt.decode` read
    from the decoded payload part; their issuer is the configured issuer, their audience has the entry
    `authenticated`, their expiry is strictly after the instant in whole seconds, a not-before claim, if present, is at
    most the instant; and the subject returned is the claims' subject. What libcrypto's call computes is not stated. -/
theorem Verifier.verifyAt_checked (verifier : Verifier) (token subject : String) (now : Std.Time.Timestamp)
    (w w' : Void IO.RealWorld) (h : verifier.verifyAt token now w = .ok (some subject) w') :
    ∃ claims request payload,
      Jose.Jws.prepare { algs := #[.es256], issuer := verifier.issuer, audience := #["authenticated"], leeway := 0 }
        token {} = .ok request ∧ request.alg = .es256 ∧
      (∃ before prepared after w₁,
        (verifier.keys.select request.kid #[request.alg]).toList = before ++ prepared :: after ∧
        Run (Declined Jose.Backend.libcrypto request.alg request.parts.signingInputBytes request.signature)
          before w w₁ ∧
        Jose.Backend.libcrypto.verify request.alg prepared.key request.parts.signingInputBytes request.signature w₁ =
          .ok (.ok true) w') ∧
      Jose.Jws.payload request = .ok payload ∧ Jose.Jwt.decode {} payload = .ok claims ∧
      claims.issuer = some verifier.issuer ∧
      (∃ audience, claims.audience = some audience ∧ "authenticated" ∈ audience) ∧
      (∃ expiry, claims.expiry = some expiry ∧ now.toSecondsSinceUnixEpoch.toInt < expiry) ∧
      (∀ notBefore, claims.notBefore = some notBefore → notBefore ≤ now.toSecondsSinceUnixEpoch.toInt) ∧
      claims.subject = some subject := by
  obtain ⟨claims, hv, hs, _, _⟩ := verifier.verifyAt_subject token subject now w w' h
  obtain ⟨payload, hj, hc⟩ := (jwtVerify_ok_iff _ _ _ _ _ _ _ _ _).mp hv
  obtain ⟨request, hp, hpay, hkey⟩ := jwsVerify_ok _ _ _ _ _ _ _ _ hj
  obtain ⟨hd, hval⟩ := (check_ok_iff _ _ _ _ _).mp hc
  obtain ⟨hi, ⟨audience, ha, hany⟩, ⟨expiry, he, hlt⟩, hnbf⟩ := (validate_ok_iff _ _ _).mp hval
  refine ⟨claims, request, payload, hp, ?_, hkey, hpay, hd, hi, ⟨audience, ha, ?_⟩, ⟨expiry, he, ?_⟩, ?_, hs⟩
  · have halg := jwsPrepare_alg _ _ _ _ hp
    simpa using halg
  · obtain ⟨i, hi', hx⟩ : ∃ i, ∃ h : i < audience.size, audience[i] = "authenticated" := by simpa using hany
    exact hx ▸ Array.getElem_mem hi'
  · have hz : (Std.Time.Internal.UnitVal.toInt (0 : Std.Time.Second.Offset)) = 0 := rfl
    change _ < expiry + Std.Time.Internal.UnitVal.toInt (0 : Std.Time.Second.Offset) at hlt
    rw [hz] at hlt
    omega
  · intro notBefore hn
    have hz : (Std.Time.Internal.UnitVal.toInt (0 : Std.Time.Second.Offset)) = 0 := rfl
    have hle := hnbf notBefore hn
    change _ ≤ _ + Std.Time.Internal.UnitVal.toInt (0 : Std.Time.Second.Offset) at hle
    rw [hz] at hle
    omega

/-! ### The text of an accepted token, and where the keys come from

`Jose.Compact.parse` is the library's pure splitting of the compact form, and `Jose.KeySet.ofJwks` is its loop that
prepares the keys of a set through the backend. The theorems below state the first as an equivalence on the text of the
token and the second as what a returned key set holds and which calls prepared it, and compose them for the actual
`Verifier.verifyAt` and `prepare`. -/

private theorem splitDots_join (cs : List Char) :
    cs = (Jose.Compact.splitDots cs).1 ++ ((Jose.Compact.splitDots cs).2.map fun s => '.' :: s).flatten ∧
      '.' ∉ (Jose.Compact.splitDots cs).1 ∧ ∀ s ∈ (Jose.Compact.splitDots cs).2, '.' ∉ s := by
  induction cs with
  | nil => simp [Jose.Compact.splitDots]
  | cons c rest ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    by_cases hc : c = '.'
    · subst hc
      refine ⟨?_, ?_, ?_⟩
      · simp only [Jose.Compact.splitDots, List.map_cons, List.flatten_cons, List.nil_append]
        rw [List.cons_append, ← h1]
      · simp [Jose.Compact.splitDots]
      · intro s hs
        simp only [Jose.Compact.splitDots, List.mem_cons] at hs
        rcases hs with rfl | hs
        · exact h2
        · exact h3 s hs
    · have hs : Jose.Compact.splitDots (c :: rest) =
          (c :: (Jose.Compact.splitDots rest).1, (Jose.Compact.splitDots rest).2) := by
        rw [Jose.Compact.splitDots.eq_def]
        split
        · contradiction
        · rename_i h; injection h with h _; exact absurd h hc
        · rename_i h; injection h with h h'; subst h; subst h'; rfl
      rw [hs]
      refine ⟨?_, ?_, h3⟩
      · simp only [List.cons_append]
        rw [← h1]
      · simp only [List.mem_cons, not_or]
        exact ⟨fun h => hc h.symm, h2⟩

private theorem splitDots_plain (cs : List Char) (h : '.' ∉ cs) : Jose.Compact.splitDots cs = (cs, []) := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.mem_cons, not_or] at h
    have := ih h.2
    rw [Jose.Compact.splitDots.eq_def]
    split
    · contradiction
    · rename_i h'; injection h' with h' _; exact absurd h'.symm h.1
    · rename_i h'; injection h' with h1 h2; subst h1; subst h2; rw [this]

private theorem splitDots_dot (a b : List Char) (h : '.' ∉ a) :
    Jose.Compact.splitDots (a ++ '.' :: b) = (a, (Jose.Compact.splitDots b).1 :: (Jose.Compact.splitDots b).2) := by
  induction a with
  | nil => simp [Jose.Compact.splitDots]
  | cons c rest ih =>
    simp only [List.mem_cons, not_or] at h
    have := ih h.2
    rw [List.cons_append, Jose.Compact.splitDots.eq_def]
    split
    · contradiction
    · rename_i h'; injection h' with h' _; exact absurd h'.symm h.1
    · rename_i h'; injection h' with h1 h2; subst h1; subst h2; rw [this]

/-- The library's pure `Jose.Compact.parse`, as an equivalence on the text of the token: it returns `parts` exactly
    when the token is at most the limit in UTF-8 bytes, has no whitespace character, and is the header part, a dot, the
    payload part, a dot and the signature part, where no part contains a dot and the signature part is not empty. The
    parts are pieces of the text as it arrived; nothing is decoded or trimmed. -/
theorem compactParse_ok_iff (limits : Jose.Limits) (token : String) (parts : Jose.Compact.Parts) :
    Jose.Compact.parse limits token = .ok parts ↔
      token.utf8ByteSize ≤ limits.maxTokenBytes ∧ token.toList.any Char.isWhitespace = false ∧
      token = parts.header ++ "." ++ parts.payload ++ "." ++ parts.signature ∧
      '.' ∉ parts.header.toList ∧ '.' ∉ parts.payload.toList ∧ '.' ∉ parts.signature.toList ∧
      parts.signature ≠ "" := by
  unfold Jose.Compact.parse
  constructor
  · intro h
    split at h
    · cases h
    · rename_i hsize
      split at h
      · cases h
      · rename_i hws
        obtain ⟨hj, hd1, hd2⟩ := splitDots_join token.toList
        split at h
        · rename_i header payload signature heq
          split at h
          · cases h
          · rename_i hne
            injection h with h
            subst h
            rw [heq] at hj hd1 hd2
            refine ⟨by omega, by simpa using hws, ?_, ?_, ?_, ?_, ?_⟩
            · apply String.ext
              simpa using hj
            · simpa using hd1
            · simpa using hd2 payload (by simp)
            · simpa using hd2 signature (by simp)
            · intro he
              apply hne
              have : signature = [] := by simpa using congrArg String.toList he
              simp [this]
        · cases h
  · rintro ⟨hsize, hws, htext, h1, h2, h3, hne⟩
    have hl : token.toList = parts.header.toList ++ '.' :: (parts.payload.toList ++ '.' :: parts.signature.toList) := by
      rw [htext]; simp
    have hsplit : Jose.Compact.splitDots token.toList =
        (parts.header.toList, [parts.payload.toList, parts.signature.toList]) := by
      rw [hl, splitDots_dot _ _ h1, splitDots_dot _ _ h2, splitDots_plain _ h3]
    rw [ite_eq_right_of_eq_false _ _ (by simp; omega), ite_eq_right_of_eq_false _ _ (by simp [hws]), hsplit]
    have hs : parts.signature.toList.isEmpty = false := by
      cases hsig : parts.signature.toList with
      | nil => exact absurd (String.ext (by simpa using hsig)) hne
      | cons _ _ => rfl
    simp [hs]

/-- For the library's pure `Jose.Jws.prepare`: the parts of a request it returned are the parts `Jose.Compact.parse`
    made of the token, and the request's signature is the base64url decoding of the signature part. With
    `compactParse_ok_iff` and the library's definition of `Parts.signingInput` (the header part, a dot, the payload
    part), the signing input of the request is the text of the token before its second dot; this theorem does not state
    that itself. -/
theorem jwsPrepare_parts (policy : Jose.Policy) (token : String) (limits : Jose.Limits) (request : Jose.Jws.Request)
    (h : Jose.Jws.prepare policy token limits = .ok request) :
    Jose.Compact.parse limits token = .ok request.parts ∧
      Jose.Compact.decodePart .signature request.parts.signature = .ok request.signature := by
  unfold Jose.Jws.prepare at h
  simp only [bind, Except.bind] at h
  repeat' split at h
  all_goals first | (cases h; done) | skip
  all_goals (try injection h with h; try subst h)
  all_goals simp_all

/-- For the library's `Jose.KeySet.ofJwks`, through any backend: the key set it returned from the IO state `w` to `w'`
    holds one prepared key for each key of the set it was given, in the same order and with that key beside it; the
    backend's `prepare` call was made for each of them in that order, the first starting in `w`, each next one starting
    in the state the one before ended in and the last ending in `w'`, and each returned the prepared key held beside
    its key (`Run`); and the skipped entries are the given set's. So the IO states of the calls that prepared the keys
    are the run's, from `w` to `w'`. One-way: nothing is stated about the runs that return a
    refusal or end with an IO error, or about what the backend's call computes (libcrypto, through the FFI). -/
theorem keySetOfJwks_ok (backend : Jose.Backend) (set : Jose.Jwks) (keys : Jose.KeySet backend)
    (w w' : Void IO.RealWorld) (h : Jose.KeySet.ofJwks backend set w = .ok (.ok keys) w') :
    keys.keys.toList.map (·.jwk) = set.keys.toList ∧ keys.skipped = set.skipped ∧
      Run (fun (prepared : Jose.Prepared backend) w₁ w₂ => backend.prepare prepared.jwk w₁ = .ok (.ok prepared.key) w₂)
        keys.keys.toList w w' := by
  unfold Jose.KeySet.ofJwks at h
  obtain ⟨s', wm, hloop, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  rw [← Array.forIn_toList] at hloop
  have hinv := forIn_remaining_at _
    (fun (rest : List Jose.Jwk) (s : Option (Except Jose.Error (Jose.KeySet backend)) × Array (Jose.Prepared backend))
        (wr : Void IO.RealWorld) =>
      s.1 = none ∧ s.2.toList.map (·.jwk) ++ rest = set.keys.toList ∧
        Run (fun (prepared : Jose.Prepared backend) w₁ w₂ =>
          backend.prepare prepared.jwk w₁ = .ok (.ok prepared.key) w₂) s.2.toList w wr)
    (fun s => ∃ e, s.1 = some (.error e)) ?_ _ _ _ _ _ hloop ⟨rfl, by simp, .nil _⟩
  · rcases hinv with ⟨hn, hk, hp⟩ | ⟨e, he⟩
    · simp only [hn] at h
      obtain ⟨hkeys, rfl⟩ := (IOTrace.pure_ok_iff _ _ _ _).mp h
      injection hkeys with hkeys
      subst hkeys
      exact ⟨by simpa using hk, rfl, hp⟩
    · simp only [he] at h
      obtain ⟨h, _⟩ := (IOTrace.pure_ok_iff _ _ _ _).mp h
      cases h
  · intro a rest s w₁ step w₂ ⟨_, hk, hp⟩ hstep
    obtain ⟨r, wr, hr, hstep⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hstep
    cases r with
    | error reason =>
      obtain ⟨rfl, _⟩ := (IOTrace.pure_ok_iff _ _ _ _).mp hstep
      exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; exact ⟨reason, rfl⟩)⟩
    | ok converted =>
      obtain ⟨rfl, rfl⟩ := (IOTrace.pure_ok_iff _ _ _ _).mp hstep
      refine ⟨fun _ h => ?_, fun _ h => (by cases h)⟩
      cases h
      refine ⟨rfl, by simpa using hk, ?_⟩
      rw [Array.toList_push]
      exact hp.snoc hr

/-- The composition for the actual `prepare`: the keys of a verifier it returned from the IO state `w` to `w'` are, in
    order, the keys of the set `Jose.Jwks.parse` read from the same document, and libcrypto's `prepare` call was made
    for each of them in that order, the first starting in `w`, each next one starting in the state the one before ended
    in and the last ending in `w'`, each returning the prepared key the verifier holds for it. Which entries of the
    document the library reads as keys, and what the call computes, are not stated. -/
theorem prepare_keys (issuer document : String) (verifier : Verifier) (w w' : Void IO.RealWorld)
    (h : prepare issuer document w = .ok (some verifier) w') :
    ∃ jwks, Jose.Jwks.parse {} document = .ok jwks ∧
      verifier.keys.keys.toList.map (·.jwk) = jwks.keys.toList ∧
      Run (fun (prepared : Jose.Prepared Jose.Backend.libcrypto) w₁ w₂ =>
          Jose.Backend.libcrypto.prepare prepared.jwk w₁ = .ok (.ok prepared.key) w₂)
        verifier.keys.keys.toList w w' := by
  obtain ⟨_, _, _, jwks, hparse, _, hkeys⟩ := prepare_success issuer document verifier w w' h
  obtain ⟨hk, _, hp⟩ := keySetOfJwks_ok _ _ _ _ _ hkeys
  exact ⟨jwks, hparse, hk, hp⟩

/-- The composition for the actual `Verifier.verifyAt`, on the text of the token: when it returned a subject from the
    IO state `w` to `w'`, the token is a header part, a dot, a payload part, a dot and a signature part (no part
    contains a dot); the signature and the payload are the base64url decodings of their parts; libcrypto's `verify`
    call for ES256 on the UTF-8 bytes of the text before the second dot and that signature was made, starting in `w`,
    for some of the verifier's keys `before` in turn without answering `true`, and then for one of the verifier's keys
    `prepared`, starting in the state those left, where it answered `true` and ended in `w'`; and the subject returned
    is the subject of the claims `Jose.Jwt.decode` read from that payload. The other checks on the claims, and where
    `before` and `prepared` stand among the keys selected for the token (`before`, then `prepared`, begin that list), are
    in `Verifier.verifyAt_checked`. What libcrypto's call computes is not stated. -/
theorem Verifier.verifyAt_text (verifier : Verifier) (token subject : String) (now : Std.Time.Timestamp)
    (w w' : Void IO.RealWorld) (h : verifier.verifyAt token now w = .ok (some subject) w') :
    ∃ header payloadPart signaturePart signature payload claims,
      token = header ++ "." ++ payloadPart ++ "." ++ signaturePart ∧
      '.' ∉ header.toList ∧ '.' ∉ payloadPart.toList ∧ '.' ∉ signaturePart.toList ∧
      Jose.Compact.decodePart .signature signaturePart = .ok signature ∧
      Jose.Compact.decodePart .payload payloadPart = .ok payload ∧
      (∃ before prepared w₁, (∀ refused ∈ before, refused ∈ verifier.keys.keys) ∧ prepared ∈ verifier.keys.keys ∧
        Run (Declined Jose.Backend.libcrypto .es256 (header ++ "." ++ payloadPart).toUTF8 signature) before w w₁ ∧
        Jose.Backend.libcrypto.verify .es256 prepared.key (header ++ "." ++ payloadPart).toUTF8 signature w₁ =
          .ok (.ok true) w') ∧
      Jose.Jwt.decode {} payload = .ok claims ∧ claims.subject = some subject := by
  obtain ⟨claims, request, payload, hp, halg, ⟨before, prepared, after, w₁, hsplit, hrun, hv⟩, hpay, hd, _, _, _, _,
    hs⟩ := verifier.verifyAt_checked token subject now w w' h
  obtain ⟨hparse, hsig⟩ := jwsPrepare_parts _ _ _ _ hp
  obtain ⟨_, _, htext, h1, h2, h3, _⟩ := (compactParse_ok_iff _ _ _).mp hparse
  have hsel : ∀ key ∈ before ++ prepared :: after, key ∈ verifier.keys.keys := by
    intro key hkey
    rw [← hsplit] at hkey
    have hmem := Array.mem_toList_iff.mp hkey
    unfold Jose.KeySet.select at hmem
    exact (Array.mem_filter.mp hmem).1
  refine ⟨_, _, _, _, payload, claims, htext, h1, h2, h3, hsig, hpay, ⟨before, prepared, w₁, ?_, ?_, ?_, ?_⟩, hd, hs⟩
  · exact fun key hkey => hsel key (List.mem_append_left _ hkey)
  · exact hsel prepared (List.mem_append_right _ List.mem_cons_self)
  · rw [halg] at hrun
    exact hrun
  · rw [halg] at hv
    exact hv

end Nyxis.Internal.SupabaseJwt
