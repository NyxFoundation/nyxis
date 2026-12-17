import Std.Http
import Nyxis.Internal.Json
import Libcrypto.Hmac
import Nyxis.Authz
import Nyxis.CedarSchema
import Nyxis.Internal.Log
import Nyxis.Internal.IOTrace

/-! Receiving notifications from external services (Assumption 1; connection code, proved only as far as the theorems of this file state). Applications
cannot import this. A service that declares `receive: <path>; signature: <scheme> <ENV_VAR_NAME>; event: …` in its
`@external` gets a route here: a request to that path is verified before authentication and before the handler
(`PostgresHttp.handleReceiving`), using the raw body, the scheme's signature header and the secret from the core settings.
Only a verified request reaches the backend, and its principal is the service (`Route.principal`), never one decided from
a JWT; a request that fails verification gets a fixed response without calling the handler, the authorization layer or
the DB. The secret and the signature header are read only here: they are never passed to handlers (the signature header
is not among `Http.selectHeaders`), never logged, and never put in a response. HMAC-SHA256 and the constant-time
comparison are OpenSSL's libcrypto through the pinned lean-libcrypto binding (Assumption 1).
-/
namespace Nyxis.Internal.Receive

/-- One receiving route: the service's name (the principal is `<name>::"<name>"`), the declared path, scheme and
    notification-ID location, and the secret's value (from the environment variable the sources name). -/
structure Route where
  name : String
  path : String
  scheme : Db.SignatureScheme
  secret : ByteArray
  event : Db.EventIdAt

/-- The receiving configuration: the routes built from the approved sources, and the tolerance in seconds between a
    signed timestamp and the current time (core setting `NYXIS_RECEIVE_TOLERANCE_SECONDS`, default 300). -/
structure Config where
  routes : List Route := []
  tolerance : Nat := 300

/-- The principal of a verified notification: the entity `<name>::"<name>"` of the service's type. -/
def Route.principal (r : Route) : Authz.Principal := .user ⟨⟨r.name, []⟩, r.name⟩

/-- The route of a request path, if it is a receiving path. Every method on that path is handled as a notification
    (anything but `POST` is rejected). -/
def Config.routeOf (c : Config) (path : String) : Option Route :=
  c.routes.find? (·.path == path)

/-- The entity types of the receiving services (to refuse a JWT user type that would coincide with one). -/
def Config.principalTypes (c : Config) : List Cedar.Spec.EntityType :=
  c.routes.map fun r => ⟨r.name, []⟩

/-- Builds the configuration from the approved sources' destinations and the environment. A missing or blank secret, two
    services whose variables hold the same secret (a notification signed for one would verify on the other's path), or
    an invalid tolerance refuses startup with a refusal whose names are declared variable names or the tolerance's
    variable (`Config.load_error_names`; how the line is made of them is the definition `Log.Event.line`). -/
def Config.load (destinations : List (String × Db.Destination)) : IO Config := do
  let mut routes : List Route := []
  let mut seen : List (String × ByteArray) := []
  for (name, d) in destinations do
    let some r := d.receive | continue
    let value := (← IO.getEnv r.secret).getD ""
    if value.trimAscii.isEmpty then
      Log.refuse (.required r.secret)
    let secret := value.toUTF8
    for (other, otherSecret) in seen do
      if otherSecret.data == secret.data then
        Log.refuse (.sharedSecret r.secret other)
    seen := seen ++ [(r.secret, secret)]
    routes := routes ++ [{ name, path := r.path, scheme := r.scheme, secret, event := r.event }]
  -- An integer from 1 to 86400.
  let invalid : IO Nat := Log.refuse (.invalid "NYXIS_RECEIVE_TOLERANCE_SECONDS")
  let tolerance ← match ← IO.getEnv "NYXIS_RECEIVE_TOLERANCE_SECONDS" with
    | none => pure 300
    | some text =>
      match text.trimAscii.toString.toNat? with
      | some n => if 0 < n && n ≤ 86400 then pure n else invalid
      | none => invalid
  return { routes, tolerance }

/-! ### What a successful `Config.load` built -/

/-- `value` is what one read of the environment variable `env` returned, with an absent variable read as the empty
    text. -/
def EnvText (env value : String) : Prop :=
  ∃ o w1 w2, (IO.getEnv env : IO (Option String)) w1 = .ok o w2 ∧ value = o.getD ""

/-- The route `Config.load` builds for the service `name` from its receiving declaration and the text of its secret's
    environment variable: the declared path, scheme and notification-ID location, and the UTF-8 bytes of that text. -/
def routeFor (name : String) (r : Db.Receive) (value : String) : Route :=
  { name, path := r.path, scheme := r.scheme, secret := value.toUTF8, event := r.event }

/-- The routes `Config.load` builds from the declared destinations, in the order of the declarations: none for a
    destination without a receiving declaration, and otherwise `routeFor` of the text read from the declared
    environment variable, which is not blank (not empty after trimming ASCII whitespace). -/
inductive Loaded : List (String × Db.Destination) → List Route → Prop
  | nil : Loaded [] []
  | skip {name d rest routes} : d.receive = none → Loaded rest routes → Loaded ((name, d) :: rest) routes
  | take {name d rest routes r value} : d.receive = some r → EnvText r.secret value →
      value.trimAscii.isEmpty = false → Loaded rest routes →
      Loaded ((name, d) :: rest) (routeFor name r value :: routes)

/-- The secrets of two routes differ as byte arrays (the comparison `Config.load` makes). -/
def DistinctSecret (a b : Route) : Prop := (a.secret.data == b.secret.data) = false

/-- A loop over the secrets seen so far whose every successful step found the secret different from `secret` found
    every one of them different. -/
theorem seenFold_success (secret : ByteArray)
    (g : String × ByteArray → PUnit → IO (ForInStep PUnit))
    (hg : ∀ x s w out w', g x s w = .ok out w' → (x.2.data == secret.data) = false ∧ out = .yield PUnit.unit) :
    ∀ (l : List (String × ByteArray)) (w w' : Void IO.RealWorld) (out : PUnit),
      forIn l PUnit.unit g w = .ok out w' → ∀ p ∈ l, (p.2.data == secret.data) = false := by
  intro l
  induction l with
  | nil => intro w w' out _ p hp; cases hp
  | cons x rest ih =>
    intro w w' out h p hp
    simp only [List.forIn_cons] at h
    obtain ⟨step, wm, hx, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
    obtain ⟨hd, hs⟩ := hg x _ w step wm hx
    subst hs
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hd
    · exact ih wm w' out h p hp

/-- A loop over the declared destinations whose every successful step either skips a destination without a receiving
    declaration or appends its route after comparing its secret with all the secrets seen so far builds `Loaded`
    routes with pairwise different secrets. -/
theorem routeFold_success
    (f : String × Db.Destination → List Route × List (String × ByteArray) →
      IO (ForInStep (List Route × List (String × ByteArray))))
    (hf : ∀ x s w out w', f x s w = .ok out w' →
      (x.2.receive = none ∧ out = .yield s) ∨
      ∃ r value, x.2.receive = some r ∧ EnvText r.secret value ∧ value.trimAscii.isEmpty = false ∧
        (∀ p ∈ s.2, (p.2.data == value.toUTF8.data) = false) ∧
        out = .yield (s.1 ++ [routeFor x.1 r value], s.2 ++ [(r.secret, value.toUTF8)])) :
    ∀ (l : List (String × Db.Destination)) (s : List Route × List (String × ByteArray))
      (w w' : Void IO.RealWorld) (out : List Route × List (String × ByteArray)),
      s.2.map (·.2) = s.1.map (·.secret) → s.1.Pairwise DistinctSecret → forIn l s f w = .ok out w' →
      ∃ added, out.1 = s.1 ++ added ∧ Loaded l added ∧ out.1.Pairwise DistinctSecret := by
  intro l
  induction l with
  | nil =>
    intro s w w' out _ hp h
    simp only [List.forIn_nil] at h
    cases h
    exact ⟨[], by simp, .nil, hp⟩
  | cons x rest ih =>
    intro s w w' out hs hp h
    simp only [List.forIn_cons] at h
    obtain ⟨step, wm, hx, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
    obtain ⟨name, d⟩ := x
    rcases hf (name, d) s w step wm hx with ⟨hn, rfl⟩ | ⟨r, value, hr, he, hv, hd, rfl⟩
    · obtain ⟨added, ho, hrs, hpo⟩ := ih s wm w' out hs hp h
      exact ⟨added, ho, .skip hn hrs, hpo⟩
    · have hp' : (s.1 ++ [routeFor name r value]).Pairwise DistinctSecret := by
        rw [List.pairwise_append]
        refine ⟨hp, List.pairwise_singleton _ _, ?_⟩
        intro a ha b hb
        rw [List.mem_singleton] at hb
        subst hb
        have : a.secret ∈ s.2.map (·.2) := by rw [hs]; exact List.mem_map_of_mem ha
        obtain ⟨p, hpm, hpe⟩ := List.mem_map.mp this
        have := hd p hpm
        rw [hpe] at this
        exact this
      obtain ⟨added, ho, hrs, hpo⟩ := ih _ wm w' out (by simp [hs, routeFor]) hp' h
      exact ⟨_ :: added, by simp [ho], .take hr he hv hrs, hpo⟩

/-- If the actual `Config.load` terminates normally, its routes are exactly the `Loaded` routes of the declared
    destinations (one per receiving declaration, in order, each with a non-blank secret read from the declared
    environment variable), no two routes have the same secret bytes, and the tolerance is between 1 and 86400 seconds.
    Normal termination is the only premise. Not stated: what the environment holds, in which IO states the variables
    were read, that the tolerance is the number of its variable (only its range), and that a refused startup writes
    the refusal's line (what a refused load did is `Config.load_error`). -/
theorem Config.load_success (destinations : List (String × Db.Destination)) (w w' : Void IO.RealWorld) (config : Config)
    (h : Config.load destinations w = .ok config w') :
    Loaded destinations config.routes ∧ config.routes.Pairwise DistinctSecret ∧
      0 < config.tolerance ∧ config.tolerance ≤ 86400 := by
  unfold Config.load at h
  obtain ⟨s, w1, hl, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  obtain ⟨added, ho, hrs, hpo⟩ := routeFold_success _ (by
    intro x s w out w' hx
    obtain ⟨name, d⟩ := x
    dsimp only at hx
    cases hr : d.receive with
    | none =>
      simp only [hr] at hx
      cases hx
      exact .inl ⟨rfl, rfl⟩
    | some r =>
      simp only [hr] at hx
      obtain ⟨o, wm, hg, hx⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hx
      split at hx
      · obtain ⟨we, he⟩ := Log.refuse_result (α := Unit) (.required r.secret) wm
        obtain ⟨a, wn, h1, _⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hx
        rw [he] at h1; cases h1
      · rename_i hv
        obtain ⟨u, wn, hin, hx⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hx
        cases hx
        refine .inr ⟨r, o.getD "", rfl, ⟨o, _, _, hg, rfl⟩, by simpa using hv, ?_, rfl⟩
        refine seenFold_success _ _ ?_ _ _ _ _ hin
        intro y t wy outy wy' hy
        obtain ⟨other, otherSecret⟩ := y
        dsimp only at hy
        split at hy
        · obtain ⟨we, he⟩ := Log.refuse_result (α := PUnit) (.sharedSecret r.secret other) wy
          obtain ⟨a, wz, h1, _⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hy
          rw [he] at h1; cases h1
        · rename_i hne
          cases hy
          exact ⟨by simpa using hne, rfl⟩) destinations ([], []) w w1 s rfl .nil hl
  simp only [List.nil_append] at ho
  dsimp only at h
  obtain ⟨o, w2, hg, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  cases o with
  | none =>
    cases h
    exact ⟨ho ▸ hrs, hpo, (by show 0 < 300; decide), (by show 300 ≤ 86400; decide)⟩
  | some text =>
    dsimp only at h
    cases hm : text.trimAscii.toString.toNat? with
    | none =>
      simp only [hm] at h
      obtain ⟨we, he⟩ := Log.refuse_result (α := Nat) (.invalid "NYXIS_RECEIVE_TOLERANCE_SECONDS") w2
      obtain ⟨a, wz, h1, _⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
      rw [he] at h1; cases h1
    | some n =>
      simp only [hm] at h
      split at h
      · rename_i hb
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        exact ⟨ho ▸ hrs, hpo, hb.1, hb.2⟩
      · obtain ⟨we, he⟩ := Log.refuse_result (α := Nat) (.invalid "NYXIS_RECEIVE_TOLERANCE_SECONDS") w2
        obtain ⟨a, wz, h1, _⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
        rw [he] at h1; cases h1

/-! ### What a refused `Config.load` did

`Config.load` has no other way to fail than the ones listed: its loop reads one environment variable per receiving
declaration, and after the loop it reads the tolerance's variable once. Those reads are actions of `BaseIO`, so they
do not end with an error (`IOTrace.baseIO_ne_error`), and the only failures are the fixed refusals. -/

/-- Why the step of `Config.load` for one declared destination `d` ended with the error `e` at the IO state `w'`, given
    the pairs `seen` (secret variable's name, secret bytes) of the routes built before it. The destination declares
    receiving, and: the text read from its secret's environment variable is blank and the error is the fixed refusal
    `required` naming the variable; or the text is not blank, its UTF-8 bytes equal the bytes of a pair in `seen`, and
    the error is the fixed refusal `sharedSecret` naming the variable and the first component of that pair. In both
    the last IO is the one write of the refusal's line (`Log.emit`), whose names are the variable and that
    component (this definition takes any `seen`; for a failed step in the form `RouteStopped`, from the state and
    with the pairs a `RouteTrace` from no routes and no pairs left, `RouteTrace.stopped_names` states that `e` is
    `sharedSecret` naming the variable and the declared variable name of an earlier receiving destination). A
    destination without a receiving declaration never fails. -/
def RouteFailed (d : Db.Destination) (seen : List (String × ByteArray)) (e : IO.Error) (w' : Void IO.RealWorld) :
    Prop :=
  ∃ r, d.receive = some r ∧
    ((∃ value wm, EnvText r.secret value ∧ value.trimAscii.isEmpty = true ∧
        e = IO.userError (Log.Event.refused (.required r.secret)).line ∧
        Log.emit (.refused (.required r.secret)) wm = .ok () w') ∨
     ∃ value other otherSecret wm, EnvText r.secret value ∧ value.trimAscii.isEmpty = false ∧
        (other, otherSecret) ∈ seen ∧ (otherSecret.data == value.toUTF8.data) = true ∧
        e = IO.userError (Log.Event.refused (.sharedSecret r.secret other)).line ∧
        Log.emit (.refused (.sharedSecret r.secret other)) wm = .ok () w')

/-- Why the read of the tolerance by `Config.load` ended with the error `e` at the IO state `w'`: the variable
    `NYXIS_RECEIVE_TOLERANCE_SECONDS` was present with a text that does not read as a number from 1 to 86400
    (`String.toNat?` after trimming), the error is the fixed refusal `invalid` naming the variable, and the only IO
    after the read is the one write of that line (`Log.emit`). An absent variable never fails. -/
def ToleranceFailed (e : IO.Error) (w' : Void IO.RealWorld) : Prop :=
  ∃ text w1 wm, (IO.getEnv "NYXIS_RECEIVE_TOLERANCE_SECONDS" : IO (Option String)) w1 = .ok (some text) wm ∧
    (∀ n, text.trimAscii.toString.toNat? = some n → ¬(0 < n ∧ n ≤ 86400)) ∧
    e = IO.userError (Log.Event.refused (.invalid "NYXIS_RECEIVE_TOLERANCE_SECONDS")).line ∧
    Log.emit (.refused (.invalid "NYXIS_RECEIVE_TOLERANCE_SECONDS")) wm = .ok () w'

/-- A loop over the secrets seen so far that ends with an error failed at one of them: when every successful step
    continues and every failed step establishes `P` of its element, `P` holds of some element of the list, with the
    loop's error and final state. -/
theorem seenFold_error (P : String × ByteArray → IO.Error → Void IO.RealWorld → Prop)
    (g : String × ByteArray → PUnit → IO (ForInStep PUnit))
    (hok : ∀ x s w out w', g x s w = .ok out w' → out = .yield PUnit.unit)
    (herr : ∀ x s w e w', g x s w = .error e w' → P x e w') :
    ∀ (l : List (String × ByteArray)) (w w' : Void IO.RealWorld) (e : IO.Error),
      forIn l PUnit.unit g w = .error e w' → ∃ x ∈ l, P x e w' := by
  intro l
  induction l with
  | nil =>
    intro w w' e h
    simp only [List.forIn_nil] at h
    cases h
  | cons x rest ih =>
    intro w w' e h
    simp only [List.forIn_cons] at h
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with hx | ⟨step, wm, hx, h⟩
    · exact ⟨x, List.mem_cons.mpr (.inl rfl), herr x _ w e w' hx⟩
    · have hs := hok x _ w step wm hx
      subst hs
      obtain ⟨y, hy, hp⟩ := ih wm w' e h
      exact ⟨y, List.mem_cons.mpr (.inr hy), hp⟩

/-- A loop over the declared destinations that ends with an error stopped at a destination: the steps before
    it completed and built `Loaded` routes, the pairs seen at that point carry exactly the secrets of the routes built
    so far, in order, and the step for that destination failed (`RouteFailed`). The statement gives such a destination
    by existence; that it is the only one, and that no step ran after it, is the `_iff` form with
    `RouteTrace.stop_unique`. -/
theorem routeFold_error
    (f : String × Db.Destination → List Route × List (String × ByteArray) →
      IO (ForInStep (List Route × List (String × ByteArray))))
    (hok : ∀ x s w out w', f x s w = .ok out w' →
      (x.2.receive = none ∧ out = .yield s) ∨
      ∃ r value, x.2.receive = some r ∧ EnvText r.secret value ∧ value.trimAscii.isEmpty = false ∧
        (∀ p ∈ s.2, (p.2.data == value.toUTF8.data) = false) ∧
        out = .yield (s.1 ++ [routeFor x.1 r value], s.2 ++ [(r.secret, value.toUTF8)]))
    (herr : ∀ x s w e w', f x s w = .error e w' → RouteFailed x.2 s.2 e w') :
    ∀ (l : List (String × Db.Destination)) (s : List Route × List (String × ByteArray))
      (w w' : Void IO.RealWorld) (e : IO.Error),
      s.2.map (·.2) = s.1.map (·.secret) → forIn l s f w = .error e w' →
      ∃ before x after added seen, l = before ++ x :: after ∧ Loaded before added ∧
        seen.map (·.2) = (s.1 ++ added).map (·.secret) ∧ RouteFailed x.2 seen e w' := by
  intro l
  induction l with
  | nil =>
    intro s w w' e _ h
    simp only [List.forIn_nil] at h
    cases h
  | cons x rest ih =>
    intro s w w' e hs h
    simp only [List.forIn_cons] at h
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with hx | ⟨step, wm, hx, h⟩
    · exact ⟨[], x, rest, [], s.2, rfl, .nil, by simpa using hs, herr x s w e w' hx⟩
    · obtain ⟨name, d⟩ := x
      rcases hok (name, d) s w step wm hx with ⟨hn, rfl⟩ | ⟨r, value, hr, he, hv, hd, rfl⟩
      · obtain ⟨before, y, after, added, seen, hl, hrs, hseen, hf⟩ := ih s wm w' e hs h
        exact ⟨(name, d) :: before, y, after, added, seen, by rw [hl]; rfl, .skip hn hrs, hseen, hf⟩
      · obtain ⟨before, y, after, added, seen, hl, hrs, hseen, hf⟩ :=
          ih _ wm w' e (by simp [hs, routeFor]) h
        exact ⟨(name, d) :: before, y, after, _ :: added, seen, by rw [hl]; rfl, .take hr he hv hrs,
          by simpa [List.append_assoc] using hseen, hf⟩

/-- The decomposition of a failed loader, for any loop step and continuation with the properties the actual ones
    have. -/
private theorem loadWith_error (destinations : List (String × Db.Destination))
    (f : String × Db.Destination → List Route × List (String × ByteArray) →
      IO (ForInStep (List Route × List (String × ByteArray))))
    (k : List Route × List (String × ByteArray) → IO Config)
    (hok : ∀ x s w out w', f x s w = .ok out w' →
      (x.2.receive = none ∧ out = .yield s) ∨
      ∃ r value, x.2.receive = some r ∧ EnvText r.secret value ∧ value.trimAscii.isEmpty = false ∧
        (∀ p ∈ s.2, (p.2.data == value.toUTF8.data) = false) ∧
        out = .yield (s.1 ++ [routeFor x.1 r value], s.2 ++ [(r.secret, value.toUTF8)]))
    (herr : ∀ x s w e w', f x s w = .error e w' → RouteFailed x.2 s.2 e w')
    (hk : ∀ s w e w', k s w = .error e w' → ToleranceFailed e w')
    (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : (forIn destinations (([] : List Route), ([] : List (String × ByteArray))) f >>= k) w = .error e w') :
    (∃ before name d after routes seen, destinations = before ++ (name, d) :: after ∧ Loaded before routes ∧
      seen.map (·.2) = routes.map (·.secret) ∧ RouteFailed d seen e w') ∨
    ((∃ routes, Loaded destinations routes ∧ routes.Pairwise DistinctSecret) ∧ ToleranceFailed e w') := by
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with hl | ⟨s, w1, hl, h⟩
  · obtain ⟨before, ⟨name, d⟩, after, added, seen, hd, hrs, hseen, hf⟩ :=
      routeFold_error f hok herr destinations ([], []) w w' e rfl hl
    exact .inl ⟨before, name, d, after, added, seen, hd, hrs, by simpa using hseen, hf⟩
  · obtain ⟨added, ho, hrs, hpo⟩ := routeFold_success f hok destinations ([], []) w w1 s rfl .nil hl
    simp only [List.nil_append] at ho
    exact .inr ⟨⟨s.1, ho ▸ hrs, hpo⟩, hk s w1 e w' h⟩

/-- If the actual `Config.load` ends with an error, one of these happened. (1) The loop stopped at a declared
    destination: the destinations before it were processed and built `Loaded` routes, `seen` carries exactly those
    routes' secrets in order, and the step for that destination failed as `RouteFailed` says (a fixed refusal
    `required` or `sharedSecret`). This is given by existence; that the destination is the only one, and that no
    variable of a later destination was read, is the `_iff` form with `RouteTrace.stop_unique`.
    (2) The loop completed over all destinations (their routes are `Loaded` with pairwise different secrets) and the
    read of the tolerance failed as `ToleranceFailed` says. The error and the final state are those of that one
    failure. The reads of the variables do not end with an error (`IOTrace.baseIO_ne_error`). Not stated: what the
    environment holds, that a refusal's line was delivered, and, in this statement, that the variable `sharedSecret`
    names second is the declared variable of an earlier receiving destination whose route holds the equal bytes
    (here only that a pair with that name and those bytes was
    seen; `RouteTrace.stopped_names` states it for the failed step of the `_iff` form). -/
theorem Config.load_error (destinations : List (String × Db.Destination)) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : Config.load destinations w = .error e w') :
    (∃ before name d after routes seen, destinations = before ++ (name, d) :: after ∧ Loaded before routes ∧
      seen.map (·.2) = routes.map (·.secret) ∧ RouteFailed d seen e w') ∨
    ((∃ routes, Loaded destinations routes ∧ routes.Pairwise DistinctSecret) ∧ ToleranceFailed e w') := by
  unfold Config.load at h
  refine loadWith_error destinations _ _ ?_ ?_ ?_ w w' e h
  · intro x s w out w' hx
    obtain ⟨name, d⟩ := x
    dsimp only at hx
    cases hr : d.receive with
    | none =>
      simp only [hr] at hx
      cases hx
      exact .inl ⟨rfl, rfl⟩
    | some r =>
      simp only [hr] at hx
      obtain ⟨o, wm, hg, hx⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hx
      split at hx
      · obtain ⟨we, he⟩ := Log.refuse_result (α := Unit) (.required r.secret) wm
        obtain ⟨a, wn, h1, _⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hx
        rw [he] at h1; cases h1
      · rename_i hv
        obtain ⟨u, wn, hin, hx⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hx
        cases hx
        refine .inr ⟨r, o.getD "", rfl, ⟨o, _, _, hg, rfl⟩, by simpa using hv, ?_, rfl⟩
        refine seenFold_success _ _ ?_ _ _ _ _ hin
        intro y t wy outy wy' hy
        obtain ⟨other, otherSecret⟩ := y
        dsimp only at hy
        split at hy
        · obtain ⟨we, he⟩ := Log.refuse_result (α := PUnit) (.sharedSecret r.secret other) wy
          obtain ⟨a, wz, h1, _⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hy
          rw [he] at h1; cases h1
        · rename_i hne
          cases hy
          exact ⟨by simpa using hne, rfl⟩
  · intro x s w e w' hx
    obtain ⟨name, d⟩ := x
    unfold RouteFailed
    dsimp only at hx
    cases hr : d.receive with
    | none =>
      simp only [hr] at hx
      cases hx
    | some r =>
      simp only [hr] at hx
      refine ⟨r, rfl, ?_⟩
      rcases (IOTrace.bind_error _ _ _ _ _).mp hx with hg | ⟨o, wm, hg, hx⟩
      · exact absurd hg (IOTrace.baseIO_ne_error _ _ _ _)
      · split at hx
        · rename_i hv
          rcases (IOTrace.bind_error _ _ _ _ _).mp hx with h1 | ⟨a, wn, h1, _⟩
          · obtain ⟨rfl, hemit⟩ := Log.refuse_error h1
            exact .inl ⟨o.getD "", wm, ⟨o, _, _, hg, rfl⟩, by simpa using hv, rfl, hemit⟩
          · obtain ⟨we, he⟩ := Log.refuse_result (α := Unit) (.required r.secret) wm
            rw [he] at h1; cases h1
        · rename_i hv
          rcases (IOTrace.bind_error _ _ _ _ _).mp hx with hin | ⟨u, wn, hin, hx⟩
          · have hfold : ∃ y ∈ s.2, (y.2.data == (o.getD "").toUTF8.data) = true ∧
                e = IO.userError (Log.Event.refused (.sharedSecret r.secret y.1)).line ∧
                ∃ wz, Log.emit (.refused (.sharedSecret r.secret y.1)) wz = .ok () w' := by
              refine seenFold_error (fun y e w' => (y.2.data == (o.getD "").toUTF8.data) = true ∧
                e = IO.userError (Log.Event.refused (.sharedSecret r.secret y.1)).line ∧
                ∃ wz, Log.emit (.refused (.sharedSecret r.secret y.1)) wz = .ok () w') _ ?_ ?_ _ _ _ _ hin
              · intro y t wy outy wy' hy
                obtain ⟨other, otherSecret⟩ := y
                dsimp only at hy
                split at hy
                · obtain ⟨we, he⟩ := Log.refuse_result (α := PUnit) (.sharedSecret r.secret other) wy
                  obtain ⟨a, wz, h1, _⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hy
                  rw [he] at h1; cases h1
                · cases hy
                  rfl
              · intro y t wy e' wy' hy
                obtain ⟨other, otherSecret⟩ := y
                dsimp only at hy
                split at hy
                · rename_i heq
                  rcases (IOTrace.bind_error _ _ _ _ _).mp hy with h1 | ⟨a, wz, h1, _⟩
                  · obtain ⟨rfl, hemit⟩ := Log.refuse_error h1
                    exact ⟨by simpa using heq, rfl, wy, hemit⟩
                  · obtain ⟨we, he⟩ := Log.refuse_result (α := PUnit) (.sharedSecret r.secret other) wy
                    rw [he] at h1; cases h1
                · cases hy
            obtain ⟨⟨other, otherSecret⟩, hmem, heq, rfl, wz, hemit⟩ := hfold
            exact .inr ⟨o.getD "", other, otherSecret, wz, ⟨o, _, _, hg, rfl⟩, by simpa using hv, hmem, heq,
              rfl, hemit⟩
          · cases hx
  · intro s w1 e w' h
    unfold ToleranceFailed
    dsimp only at h
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with hg | ⟨o, w2, hg, h⟩
    · exact absurd hg (IOTrace.baseIO_ne_error _ _ _ _)
    · cases o with
      | none => cases h
      | some text =>
        dsimp only at h
        cases hm : text.trimAscii.toString.toNat? with
        | none =>
          simp only [hm] at h
          rcases (IOTrace.bind_error _ _ _ _ _).mp h with h1 | ⟨a, wz, h1, _⟩
          · obtain ⟨rfl, hemit⟩ := Log.refuse_error h1
            exact ⟨text, _, w2, hg, fun n hn => by first | cases hn | (rw [hm] at hn; cases hn), rfl, hemit⟩
          · obtain ⟨we, he⟩ := Log.refuse_result (α := Nat) (.invalid "NYXIS_RECEIVE_TOLERANCE_SECONDS") w2
            rw [he] at h1; cases h1
        | some n =>
          simp only [hm] at h
          split at h
          · cases h
          · rename_i hb
            rcases (IOTrace.bind_error _ _ _ _ _).mp h with h1 | ⟨a, wz, h1, _⟩
            · obtain ⟨rfl, hemit⟩ := Log.refuse_error h1
              refine ⟨text, _, w2, hg, fun n' hn => ?_, rfl, hemit⟩
              have hnn : n = n' := by
                first | exact Option.some.inj hn | (rw [hm] at hn; exact Option.some.inj hn)
              subst hnn
              simpa [Bool.and_eq_true, decide_eq_true_eq] using hb
            · obtain ⟨we, he⟩ := Log.refuse_result (α := Nat) (.invalid "NYXIS_RECEIVE_TOLERANCE_SECONDS") w2
              rw [he] at h1; cases h1

/-! ### Equivalences for the actual `Config.load`

`Config.load_success` and `Config.load_error` state what a returned or refused load implies, with the IO states of the
reads quantified separately. The theorems below state both directions, with the state each read started from and
left linked to the next one, from the call's starting state to its final state. -/

/-- The completed step of `Config.load` for the declared destination `d` of the service `name`, from the IO state `w`
    and the accumulated pair `s` (routes built so far, and the pairs of secret variable's name and secret bytes seen
    so far) to the IO state `w'` and the pair `s'`. Without a receiving declaration there is no IO and nothing changes.
    With one, the one read of the declared environment variable from `w` returned at `w'`; the text read (an absent
    variable read as the empty text) is not blank; its UTF-8 bytes differ from the bytes of every pair seen so far;
    and `s'` is `s` with the route `routeFor` builds from that text and the pair for it appended. The comparison with
    the pairs seen does no IO when every pair differs, so `w'` is the state the read left. Unlike `Loaded`, the
    states are those of the step. -/
def RouteRead (name : String) (d : Db.Destination) (s : List Route × List (String × ByteArray))
    (w : Void IO.RealWorld) (s' : List Route × List (String × ByteArray)) (w' : Void IO.RealWorld) : Prop :=
  match d.receive with
  | none => s' = s ∧ w' = w
  | some r => ∃ o, (IO.getEnv r.secret : IO (Option String)) w = .ok o w' ∧
      (o.getD "").trimAscii.isEmpty = false ∧
      (∀ p ∈ s.2, (p.2.data == (o.getD "").toUTF8.data) = false) ∧
      s' = (s.1 ++ [routeFor name r (o.getD "")], s.2 ++ [(r.secret, (o.getD "").toUTF8)])

/-- The failed step of `Config.load` for the declared destination `d`, from the IO state `w` with the pairs `seen`,
    ending with the error `e` at `w'`. The destination declares receiving and the one read of the declared environment
    variable from `w` returned at a state `wm`. Then either the text read is blank, `e` is the fixed refusal `required`
    naming the variable, and the one call of `Log.emit` for it from `wm` returned at `w'`; or the text is not blank,
    `seen` splits at its first pair whose bytes equal the text's UTF-8 bytes (every pair before it differs), `e` is
    the fixed refusal `sharedSecret` naming the variable and that pair's first component (this definition takes any
    `seen`; when the step starts from the state and with the pairs a `RouteTrace` from no routes and no pairs left,
    `RouteTrace.stopped_names` states that `e` names the variable and the declared variable name of an earlier
    receiving destination), and the one call of `Log.emit` for it from `wm` returned at `w'`. A destination without
    a receiving declaration never fails. Unlike `RouteFailed`,
    the starting state is that of the step and the pair is the first equal one. -/
def RouteStopped (d : Db.Destination) (seen : List (String × ByteArray)) (w : Void IO.RealWorld) (e : IO.Error)
    (w' : Void IO.RealWorld) : Prop :=
  match d.receive with
  | none => False
  | some r => ∃ o wm, (IO.getEnv r.secret : IO (Option String)) w = .ok o wm ∧
      (((o.getD "").trimAscii.isEmpty = true ∧
          e = IO.userError (Log.Event.refused (.required r.secret)).line ∧
          Log.emit (.refused (.required r.secret)) wm = .ok () w') ∨
        ((o.getD "").trimAscii.isEmpty = false ∧
          ∃ before other otherSecret after, seen = before ++ (other, otherSecret) :: after ∧
            (∀ p ∈ before, (p.2.data == (o.getD "").toUTF8.data) = false) ∧
            (otherSecret.data == (o.getD "").toUTF8.data) = true ∧
            e = IO.userError (Log.Event.refused (.sharedSecret r.secret other)).line ∧
            Log.emit (.refused (.sharedSecret r.secret other)) wm = .ok () w'))

/-- The completed steps of the loop of `Config.load` over the declared destinations, from the IO state `w` and the
    accumulated pair `s` to the IO state `w'` and the pair `s'`: one `RouteRead` per destination, in the order of the
    declarations, each starting at the state and the pair the previous one left. -/
inductive RouteTrace : List (String × Db.Destination) → List Route × List (String × ByteArray) →
    Void IO.RealWorld → List Route × List (String × ByteArray) → Void IO.RealWorld → Prop
  | nil (s : List Route × List (String × ByteArray)) (w : Void IO.RealWorld) : RouteTrace [] s w s w
  | cons {d : String × Db.Destination} {rest : List (String × Db.Destination)}
      {s sm s' : List Route × List (String × ByteArray)} {w wm w' : Void IO.RealWorld}
      (step : RouteRead d.1 d.2 s w sm wm) (tail : RouteTrace rest sm wm s' w') : RouteTrace (d :: rest) s w s' w'

/-- The read of the tolerance by `Config.load` from the IO state `w`, returning `n` at `w'`: the one read of
    `NYXIS_RECEIVE_TOLERANCE_SECONDS` from `w` returned at `w'`, and either the variable is absent and `n` is 300, or
    its trimmed text reads as the number `n` (`String.toNat?`), which is from 1 to 86400. -/
def ToleranceRead (w : Void IO.RealWorld) (n : Nat) (w' : Void IO.RealWorld) : Prop :=
  ((IO.getEnv "NYXIS_RECEIVE_TOLERANCE_SECONDS" : IO (Option String)) w = .ok none w' ∧ n = 300) ∨
    ∃ text, (IO.getEnv "NYXIS_RECEIVE_TOLERANCE_SECONDS" : IO (Option String)) w = .ok (some text) w' ∧
      text.trimAscii.toString.toNat? = some n ∧ 0 < n ∧ n ≤ 86400

/-- The failed read of the tolerance by `Config.load` from the IO state `w`, ending with the error `e` at `w'`: the
    one read of `NYXIS_RECEIVE_TOLERANCE_SECONDS` from `w` returned a text at a state `wm`, the trimmed text does not
    read as a number from 1 to 86400, `e` is the fixed refusal `invalid` naming the variable, and the one call of
    `Log.emit` for it from `wm` returned at `w'`. An absent variable never fails. Unlike `ToleranceFailed`, the
    starting state is that of the read. -/
def ToleranceStopped (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop :=
  ∃ text wm, (IO.getEnv "NYXIS_RECEIVE_TOLERANCE_SECONDS" : IO (Option String)) w = .ok (some text) wm ∧
    (∀ n, text.trimAscii.toString.toNat? = some n → ¬(0 < n ∧ n ≤ 86400)) ∧
    e = IO.userError (Log.Event.refused (.invalid "NYXIS_RECEIVE_TOLERANCE_SECONDS")).line ∧
    Log.emit (.refused (.invalid "NYXIS_RECEIVE_TOLERANCE_SECONDS")) wm = .ok () w'

/-- A loop over the secrets seen so far whose step returns exactly when its pair's bytes differ from `secret`, and
    then continues without changing the IO state, returns exactly when every pair's bytes differ, at the state it
    started from. A lemma about a loop with any such step function; `Config.load_ok_iff` and `Config.load_error_iff`
    apply it to the actual loop. -/
theorem seenFold_ok_iff (secret : ByteArray)
    (g : String × ByteArray → PUnit → IO (ForInStep PUnit))
    (hg : ∀ x s w out w', g x s w = .ok out w' ↔
      (x.2.data == secret.data) = false ∧ out = .yield PUnit.unit ∧ w' = w) :
    ∀ (l : List (String × ByteArray)) (w w' : Void IO.RealWorld) (out : PUnit),
      forIn l PUnit.unit g w = .ok out w' ↔ (∀ p ∈ l, (p.2.data == secret.data) = false) ∧ w' = w := by
  intro l
  induction l with
  | nil =>
    intro w w' out
    simp only [List.forIn_nil]
    constructor
    · intro h
      cases h
      exact ⟨fun p hp => (by cases hp), rfl⟩
    · rintro ⟨_, rfl⟩
      rfl
  | cons x rest ih =>
    intro w w' out
    simp only [List.forIn_cons]
    constructor
    · intro h
      obtain ⟨step, wm, hx, h2⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
      obtain ⟨hd, rfl, rfl⟩ := (hg x _ w step wm).mp hx
      obtain ⟨hr, rfl⟩ := (ih _ w' out).mp h2
      refine ⟨fun p hp => ?_, rfl⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hd
      · exact hr p hp
    · rintro ⟨hall, rfl⟩
      refine (IOTrace.bind_ok _ _ _ _ _).mpr ⟨.yield PUnit.unit, _,
        (hg x _ _ _ _).mpr ⟨hall x (List.mem_cons_self ..), rfl, rfl⟩, ?_⟩
      exact (ih _ _ _).mpr ⟨fun p hp => hall p (List.mem_cons_of_mem _ hp), rfl⟩

/-- A loop as in `seenFold_ok_iff` whose step fails exactly when its pair's bytes equal `secret` and `F` holds of the
    pair's name between the step's states ends with an error exactly when the list splits at its first pair with
    equal bytes and `F` holds of that pair's name from the loop's starting state (the steps before it left the state
    unchanged). No step ran for a pair after it. -/
theorem seenFold_error_iff (secret : ByteArray)
    (F : String → Void IO.RealWorld → IO.Error → Void IO.RealWorld → Prop)
    (g : String × ByteArray → PUnit → IO (ForInStep PUnit))
    (hok : ∀ x s w out w', g x s w = .ok out w' ↔
      (x.2.data == secret.data) = false ∧ out = .yield PUnit.unit ∧ w' = w)
    (herr : ∀ x s w e w', g x s w = .error e w' ↔ (x.2.data == secret.data) = true ∧ F x.1 w e w') :
    ∀ (l : List (String × ByteArray)) (w w' : Void IO.RealWorld) (e : IO.Error),
      forIn l PUnit.unit g w = .error e w' ↔
        ∃ before other otherSecret after, l = before ++ (other, otherSecret) :: after ∧
          (∀ p ∈ before, (p.2.data == secret.data) = false) ∧ (otherSecret.data == secret.data) = true ∧
          F other w e w' := by
  intro l
  induction l with
  | nil =>
    intro w w' e
    simp only [List.forIn_nil]
    constructor
    · intro h
      cases h
    · rintro ⟨before, other, otherSecret, after, hl, _⟩
      cases before <;> cases hl
  | cons x rest ih =>
    intro w w' e
    simp only [List.forIn_cons]
    constructor
    · intro h
      rcases (IOTrace.bind_error _ _ _ _ _).mp h with hx | ⟨step, wm, hx, h2⟩
      · obtain ⟨ht, hF⟩ := (herr x _ w e w').mp hx
        exact ⟨[], x.1, x.2, rest, rfl, fun p hp => (by cases hp), ht, hF⟩
      · obtain ⟨hd, rfl, rfl⟩ := (hok x _ w step wm).mp hx
        obtain ⟨before, other, otherSecret, after, hl, hb, ht, hF⟩ := (ih _ w' e).mp h2
        refine ⟨x :: before, other, otherSecret, after, by rw [hl]; rfl, fun p hp => ?_, ht, hF⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hd
        · exact hb p hp
    · rintro ⟨before, other, otherSecret, after, hl, hb, ht, hF⟩
      cases before with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl ((herr _ _ _ e w').mpr ⟨ht, hF⟩))
      | cons b before =>
        simp only [List.cons_append, List.cons.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        refine (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨.yield PUnit.unit, _,
          (hok _ _ _ _ _).mpr ⟨hb _ (List.mem_cons_self ..), rfl, rfl⟩, ?_⟩)
        exact (ih _ _ _).mpr ⟨before, other, otherSecret, after, rfl,
          fun p hp => hb p (List.mem_cons_of_mem _ hp), ht, hF⟩

/-- A loop over the declared destinations whose step returns exactly when a `RouteRead` holds between its states and
    accumulated pairs returns exactly the `RouteTrace`s from the loop's starting state and pair to its final ones. A
    lemma about a loop with any such step function. -/
theorem routeFold_ok_iff
    (f : String × Db.Destination → List Route × List (String × ByteArray) →
      IO (ForInStep (List Route × List (String × ByteArray))))
    (hf : ∀ x s w out w', f x s w = .ok out w' ↔ ∃ s', out = .yield s' ∧ RouteRead x.1 x.2 s w s' w') :
    ∀ (l : List (String × Db.Destination)) (s : List Route × List (String × ByteArray))
      (w w' : Void IO.RealWorld) (out : List Route × List (String × ByteArray)),
      forIn l s f w = .ok out w' ↔ RouteTrace l s w out w' := by
  intro l
  induction l with
  | nil =>
    intro s w w' out
    simp only [List.forIn_nil]
    constructor
    · intro h
      cases h
      exact .nil s w
    · intro ht
      cases ht
      rfl
  | cons x rest ih =>
    intro s w w' out
    simp only [List.forIn_cons]
    constructor
    · intro h
      obtain ⟨step, wm, hx, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
      obtain ⟨sm, rfl, ha⟩ := (hf x s w step wm).mp hx
      exact .cons ha ((ih _ wm w' out).mp h)
    · intro ht
      cases ht with
      | cons ha hr =>
        exact (IOTrace.bind_ok _ _ _ _ _).mpr ⟨_, _, (hf x s w _ _).mpr ⟨_, rfl, ha⟩, (ih _ _ _ _).mpr hr⟩

/-- A loop as in `routeFold_ok_iff` whose step fails exactly when `RouteStopped` holds between its states ends with
    an error exactly when it stopped at one destination: the steps for the destinations before it form a `RouteTrace`
    from the loop's starting state and pair, and the step for that destination failed from the state and with the
    pairs the trace left. No step ran for a destination after it. -/
theorem routeFold_error_iff
    (f : String × Db.Destination → List Route × List (String × ByteArray) →
      IO (ForInStep (List Route × List (String × ByteArray))))
    (hok : ∀ x s w out w', f x s w = .ok out w' ↔ ∃ s', out = .yield s' ∧ RouteRead x.1 x.2 s w s' w')
    (herr : ∀ x s w e w', f x s w = .error e w' ↔ RouteStopped x.2 s.2 w e w') :
    ∀ (l : List (String × Db.Destination)) (s : List Route × List (String × ByteArray))
      (w w' : Void IO.RealWorld) (e : IO.Error),
      forIn l s f w = .error e w' ↔
        ∃ before x after, ∃ (sm : List Route × List (String × ByteArray)) (wm : Void IO.RealWorld),
          l = before ++ x :: after ∧ RouteTrace before s w sm wm ∧ RouteStopped x.2 sm.2 wm e w' := by
  intro l
  induction l with
  | nil =>
    intro s w w' e
    simp only [List.forIn_nil]
    constructor
    · intro h
      cases h
    · rintro ⟨before, x, after, sm, wm, hl, _, _⟩
      cases before <;> cases hl
  | cons x rest ih =>
    intro s w w' e
    simp only [List.forIn_cons]
    constructor
    · intro h
      rcases (IOTrace.bind_error _ _ _ _ _).mp h with hx | ⟨step, wm, hx, h⟩
      · exact ⟨[], x, rest, s, w, rfl, .nil s w, (herr x s w e w').mp hx⟩
      · obtain ⟨sm, rfl, ha⟩ := (hok x s w step wm).mp hx
        obtain ⟨before, y, after, sn, wn, hl, ht, hf⟩ := (ih _ wm w' e).mp h
        exact ⟨x :: before, y, after, sn, wn, by rw [hl]; rfl, .cons ha ht, hf⟩
    · rintro ⟨before, y, after, sn, wn, hl, ht, hf⟩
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

/-- Both equivalences of the loader, for any loop step and continuation that return and fail exactly as the actual
    ones do. -/
private theorem loadWith_iff (destinations : List (String × Db.Destination))
    (f : String × Db.Destination → List Route × List (String × ByteArray) →
      IO (ForInStep (List Route × List (String × ByteArray))))
    (k : List Route × List (String × ByteArray) → IO Config)
    (hok : ∀ x s w out w', f x s w = .ok out w' ↔ ∃ s', out = .yield s' ∧ RouteRead x.1 x.2 s w s' w')
    (herr : ∀ x s w e w', f x s w = .error e w' ↔ RouteStopped x.2 s.2 w e w')
    (hk : ∀ s w config w', k s w = .ok config w' ↔ config.routes = s.1 ∧ ToleranceRead w config.tolerance w')
    (hke : ∀ s w e w', k s w = .error e w' ↔ ToleranceStopped w e w')
    (w : Void IO.RealWorld) :
    (∀ config w', (forIn destinations (([] : List Route), ([] : List (String × ByteArray))) f >>= k) w =
        .ok config w' ↔
      ∃ seen w1, RouteTrace destinations ([], []) w (config.routes, seen) w1 ∧
        ToleranceRead w1 config.tolerance w') ∧
    (∀ e w', (forIn destinations (([] : List Route), ([] : List (String × ByteArray))) f >>= k) w =
        .error e w' ↔
      (∃ before x after, ∃ (sm : List Route × List (String × ByteArray)) (wm : Void IO.RealWorld),
        destinations = before ++ x :: after ∧ RouteTrace before ([], []) w sm wm ∧
          RouteStopped x.2 sm.2 wm e w') ∨
      ∃ s w1, RouteTrace destinations ([], []) w s w1 ∧ ToleranceStopped w1 e w') := by
  refine ⟨fun config w' => ?_, fun e w' => ?_⟩
  · rw [IOTrace.bind_ok]
    constructor
    · rintro ⟨s, w1, hl, h⟩
      obtain ⟨hr, ht⟩ := (hk s w1 config w').mp h
      obtain ⟨routes, seen⟩ := s
      dsimp only at hr
      subst hr
      exact ⟨seen, w1, (routeFold_ok_iff f hok _ _ _ _ _).mp hl, ht⟩
    · rintro ⟨seen, w1, ht, hr⟩
      exact ⟨_, w1, (routeFold_ok_iff f hok _ _ _ _ _).mpr ht, (hk _ w1 config w').mpr ⟨rfl, hr⟩⟩
  · rw [IOTrace.bind_error, routeFold_error_iff f hok herr]
    refine or_congr Iff.rfl ?_
    constructor
    · rintro ⟨s, w1, hl, h⟩
      exact ⟨s, w1, (routeFold_ok_iff f hok _ _ _ _ _).mp hl, (hke s w1 e w').mp h⟩
    · rintro ⟨s, w1, ht, h⟩
      exact ⟨s, w1, (routeFold_ok_iff f hok _ _ _ _ _).mpr ht, (hke s w1 e w').mpr h⟩

/-- The actual loop step and continuation of `Config.load` return and fail exactly as `loadWith_iff` requires. -/
private theorem Config.load_iff (destinations : List (String × Db.Destination)) (w : Void IO.RealWorld) :
    (∀ config w', Config.load destinations w = .ok config w' ↔
      ∃ seen w1, RouteTrace destinations ([], []) w (config.routes, seen) w1 ∧
        ToleranceRead w1 config.tolerance w') ∧
    (∀ e w', Config.load destinations w = .error e w' ↔
      (∃ before x after, ∃ (sm : List Route × List (String × ByteArray)) (wm : Void IO.RealWorld),
        destinations = before ++ x :: after ∧ RouteTrace before ([], []) w sm wm ∧
          RouteStopped x.2 sm.2 wm e w') ∨
      ∃ s w1, RouteTrace destinations ([], []) w s w1 ∧ ToleranceStopped w1 e w') := by
  unfold Config.load
  refine loadWith_iff destinations _ _ ?_ ?_ ?_ ?_ w
  · intro x s w out w'
    obtain ⟨name, d⟩ := x
    unfold RouteRead
    dsimp only
    cases hr : d.receive with
    | none =>
      constructor
      · intro hx
        cases hx
        exact ⟨s, rfl, rfl, rfl⟩
      · rintro ⟨s', rfl, rfl, rfl⟩
        rfl
    | some r =>
      constructor
      · intro hx
        obtain ⟨o, wm, hg, hx⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hx
        split at hx
        · obtain ⟨we, he⟩ := Log.refuse_result (α := Unit) (.required r.secret) wm
          obtain ⟨a, wn, h1, _⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hx
          rw [he] at h1; cases h1
        · rename_i hv
          obtain ⟨u, wn, hin, hx⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hx
          cases hx
          obtain ⟨hall, rfl⟩ := (seenFold_ok_iff _ _ (by
            intro y t wy outy wy'
            obtain ⟨other, otherSecret⟩ := y
            dsimp only
            constructor
            · intro hy
              split at hy
              · obtain ⟨we, he⟩ := Log.refuse_result (α := PUnit) (.sharedSecret r.secret other) wy
                obtain ⟨a, wz, h1, _⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hy
                rw [he] at h1; cases h1
              · rename_i hne
                cases hy
                exact ⟨by simpa using hne, rfl, rfl⟩
            · rintro ⟨hne, rfl, rfl⟩
              have hne' : (otherSecret.data == (o.getD "").toUTF8.data) = false := hne
              simp only [hne', Bool.false_eq_true, ↓reduceIte]
              rfl) _ _ _ _).mp hin
          exact ⟨_, rfl, o, hg, by simpa using hv, hall, rfl⟩
      · rintro ⟨s', rfl, o, hg, hv, hall, rfl⟩
        refine (IOTrace.bind_ok _ _ _ _ _).mpr ⟨o, _, hg, ?_⟩
        simp only [hv, Bool.false_eq_true, ↓reduceIte]
        refine (IOTrace.bind_ok _ _ _ _ _).mpr ⟨PUnit.unit, _, (seenFold_ok_iff _ _ (by
            intro y t wy outy wy'
            obtain ⟨other, otherSecret⟩ := y
            dsimp only
            constructor
            · intro hy
              split at hy
              · obtain ⟨we, he⟩ := Log.refuse_result (α := PUnit) (.sharedSecret r.secret other) wy
                obtain ⟨a, wz, h1, _⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hy
                rw [he] at h1; cases h1
              · rename_i hne
                cases hy
                exact ⟨by simpa using hne, rfl, rfl⟩
            · rintro ⟨hne, rfl, rfl⟩
              have hne' : (otherSecret.data == (o.getD "").toUTF8.data) = false := hne
              simp only [hne', Bool.false_eq_true, ↓reduceIte]
              rfl) _ _ _ _).mpr ⟨hall, rfl⟩, rfl⟩
  · intro x s w e w'
    obtain ⟨name, d⟩ := x
    unfold RouteStopped
    dsimp only
    cases hr : d.receive with
    | none =>
      constructor
      · intro hx
        cases hx
      · intro hx
        exact hx.elim
    | some r =>
      constructor
      · intro hx
        rcases (IOTrace.bind_error _ _ _ _ _).mp hx with hg | ⟨o, wm, hg, hx⟩
        · exact absurd hg (IOTrace.baseIO_ne_error _ _ _ _)
        · split at hx
          · rename_i hv
            rcases (IOTrace.bind_error _ _ _ _ _).mp hx with h1 | ⟨a, wn, h1, _⟩
            · obtain ⟨rfl, hemit⟩ := Log.refuse_error h1
              exact ⟨o, wm, hg, .inl ⟨hv, rfl, hemit⟩⟩
            · obtain ⟨we, he⟩ := Log.refuse_result (α := Unit) (.required r.secret) wm
              rw [he] at h1; cases h1
          · rename_i hv
            rcases (IOTrace.bind_error _ _ _ _ _).mp hx with hin | ⟨u, wn, hin, hx⟩
            · obtain ⟨before, other, otherSecret, after, hl, hb, ht, rfl, hemit⟩ := (seenFold_error_iff _
                (fun other w e w' => e = IO.userError (Log.Event.refused (.sharedSecret r.secret other)).line ∧
              Log.emit (.refused (.sharedSecret r.secret other)) w = .ok () w') _ (by
              intro y t wy outy wy'
              obtain ⟨other, otherSecret⟩ := y
              dsimp only
              constructor
              · intro hy
                split at hy
                · obtain ⟨we, he⟩ := Log.refuse_result (α := PUnit) (.sharedSecret r.secret other) wy
                  obtain ⟨a, wz, h1, _⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hy
                  rw [he] at h1; cases h1
                · rename_i hne
                  cases hy
                  exact ⟨by simpa using hne, rfl, rfl⟩
              · rintro ⟨hne, rfl, rfl⟩
                have hne' : (otherSecret.data == (o.getD "").toUTF8.data) = false := hne
                simp only [hne', Bool.false_eq_true, ↓reduceIte]
                rfl) (by
              intro y t wy e' wy'
              obtain ⟨other, otherSecret⟩ := y
              dsimp only
              constructor
              · intro hy
                split at hy
                · rename_i heq
                  rcases (IOTrace.bind_error _ _ _ _ _).mp hy with h1 | ⟨a, wz, h1, _⟩
                  · obtain ⟨rfl, hemit⟩ := Log.refuse_error h1
                    exact ⟨by simpa using heq, rfl, hemit⟩
                  · obtain ⟨we, he⟩ := Log.refuse_result (α := PUnit) (.sharedSecret r.secret other) wy
                    rw [he] at h1; cases h1
                · cases hy
              · rintro ⟨heq, rfl, hemit⟩
                have heq' : (otherSecret.data == (o.getD "").toUTF8.data) = true := heq
                simp only [heq', ↓reduceIte]
                exact (IOTrace.bind_error _ _ _ _ _).mpr
                  (.inl ((Log.refuse_error_iff _ _ _ _).mpr ⟨rfl, hemit⟩))) _ _ _ _).mp hin
              exact ⟨o, wm, hg,
                .inr ⟨by simpa using hv, before, other, otherSecret, after, hl, hb, ht, rfl, hemit⟩⟩
            · cases hx
      · rintro ⟨o, wm, hg,
          ⟨hv, rfl, hemit⟩ | ⟨hv, before, other, otherSecret, after, hl, hb, ht, rfl, hemit⟩⟩
        · refine (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨o, _, hg, ?_⟩)
          simp only [hv, ↓reduceIte]
          exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl ((Log.refuse_error_iff _ _ _ _).mpr ⟨rfl, hemit⟩))
        · refine (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨o, _, hg, ?_⟩)
          simp only [hv, Bool.false_eq_true, ↓reduceIte]
          exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl ((seenFold_error_iff _
                (fun other w e w' => e = IO.userError (Log.Event.refused (.sharedSecret r.secret other)).line ∧
              Log.emit (.refused (.sharedSecret r.secret other)) w = .ok () w') _ (by
              intro y t wy outy wy'
              obtain ⟨other, otherSecret⟩ := y
              dsimp only
              constructor
              · intro hy
                split at hy
                · obtain ⟨we, he⟩ := Log.refuse_result (α := PUnit) (.sharedSecret r.secret other) wy
                  obtain ⟨a, wz, h1, _⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hy
                  rw [he] at h1; cases h1
                · rename_i hne
                  cases hy
                  exact ⟨by simpa using hne, rfl, rfl⟩
              · rintro ⟨hne, rfl, rfl⟩
                have hne' : (otherSecret.data == (o.getD "").toUTF8.data) = false := hne
                simp only [hne', Bool.false_eq_true, ↓reduceIte]
                rfl) (by
              intro y t wy e' wy'
              obtain ⟨other, otherSecret⟩ := y
              dsimp only
              constructor
              · intro hy
                split at hy
                · rename_i heq
                  rcases (IOTrace.bind_error _ _ _ _ _).mp hy with h1 | ⟨a, wz, h1, _⟩
                  · obtain ⟨rfl, hemit⟩ := Log.refuse_error h1
                    exact ⟨by simpa using heq, rfl, hemit⟩
                  · obtain ⟨we, he⟩ := Log.refuse_result (α := PUnit) (.sharedSecret r.secret other) wy
                    rw [he] at h1; cases h1
                · cases hy
              · rintro ⟨heq, rfl, hemit⟩
                have heq' : (otherSecret.data == (o.getD "").toUTF8.data) = true := heq
                simp only [heq', ↓reduceIte]
                exact (IOTrace.bind_error _ _ _ _ _).mpr
                  (.inl ((Log.refuse_error_iff _ _ _ _).mpr ⟨rfl, hemit⟩))) _ _ _ _).mpr
            ⟨before, other, otherSecret, after, hl, hb, ht, rfl, hemit⟩))
  · intro s w1 config w'
    unfold ToleranceRead
    dsimp only
    constructor
    · intro h
      obtain ⟨o, w2, hg, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
      cases o with
      | none =>
        cases h
        exact ⟨rfl, .inl ⟨hg, rfl⟩⟩
      | some text =>
        dsimp only at h
        cases hm : text.trimAscii.toString.toNat? with
        | none =>
          simp only [hm] at h
          obtain ⟨we, he⟩ := Log.refuse_result (α := Nat) (.invalid "NYXIS_RECEIVE_TOLERANCE_SECONDS") w2
          obtain ⟨a, wz, h1, _⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
          rw [he] at h1; cases h1
        | some n =>
          simp only [hm] at h
          split at h
          · rename_i hb
            cases h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
            exact ⟨rfl, .inr ⟨text, hg, hm, hb.1, hb.2⟩⟩
          · obtain ⟨we, he⟩ := Log.refuse_result (α := Nat) (.invalid "NYXIS_RECEIVE_TOLERANCE_SECONDS") w2
            obtain ⟨a, wz, h1, _⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
            rw [he] at h1; cases h1
    · rintro ⟨hr, ⟨hg, ht⟩ | ⟨text, hg, hm, hp, hle⟩⟩
      · obtain ⟨routes, tolerance⟩ := config
        dsimp only at hr ht hg
        subst hr ht
        exact (IOTrace.bind_ok _ _ _ _ _).mpr ⟨none, _, hg, rfl⟩
      · obtain ⟨routes, tolerance⟩ := config
        dsimp only at hr hm hp hle hg
        subst hr
        refine (IOTrace.bind_ok _ _ _ _ _).mpr ⟨some text, _, hg, ?_⟩
        simp only [hm, hp, hle, decide_true, Bool.and_self, ↓reduceIte]
        rfl
  · intro s w1 e w'
    unfold ToleranceStopped
    dsimp only
    constructor
    · intro h
      rcases (IOTrace.bind_error _ _ _ _ _).mp h with hg | ⟨o, w2, hg, h⟩
      · exact absurd hg (IOTrace.baseIO_ne_error _ _ _ _)
      · cases o with
        | none => cases h
        | some text =>
          dsimp only at h
          cases hm : text.trimAscii.toString.toNat? with
          | none =>
            simp only [hm] at h
            rcases (IOTrace.bind_error _ _ _ _ _).mp h with h1 | ⟨a, wz, h1, _⟩
            · obtain ⟨rfl, hemit⟩ := Log.refuse_error h1
              exact ⟨text, w2, hg, fun n hn => by first | cases hn | (rw [hm] at hn; cases hn), rfl, hemit⟩
            · obtain ⟨we, he⟩ := Log.refuse_result (α := Nat) (.invalid "NYXIS_RECEIVE_TOLERANCE_SECONDS") w2
              rw [he] at h1; cases h1
          | some n =>
            simp only [hm] at h
            split at h
            · cases h
            · rename_i hb
              rcases (IOTrace.bind_error _ _ _ _ _).mp h with h1 | ⟨a, wz, h1, _⟩
              · obtain ⟨rfl, hemit⟩ := Log.refuse_error h1
                refine ⟨text, w2, hg, fun n' hn => ?_, rfl, hemit⟩
                have hnn : n = n' := by
                  first | exact Option.some.inj hn | (rw [hm] at hn; exact Option.some.inj hn)
                subst hnn
                simpa [Bool.and_eq_true, decide_eq_true_eq] using hb
              · obtain ⟨we, he⟩ := Log.refuse_result (α := Nat) (.invalid "NYXIS_RECEIVE_TOLERANCE_SECONDS") w2
                rw [he] at h1; cases h1
    · rintro ⟨text, wm, hg, hz, rfl, hemit⟩
      have hr : (Log.refuse (.invalid "NYXIS_RECEIVE_TOLERANCE_SECONDS") : IO Nat) wm = .error _ w' :=
        (Log.refuse_error_iff _ _ _ _).mpr ⟨rfl, hemit⟩
      refine (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨some text, _, hg, ?_⟩)
      dsimp only
      cases hm : text.trimAscii.toString.toNat? with
      | none => exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hr)
      | some m =>
        have hb : (decide (0 < m) && decide (m ≤ 86400)) = false := by
          have := hz m hm
          simpa [Bool.and_eq_true, decide_eq_true_eq] using this
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hr)

/-- `Config.load_success` strengthened to an equivalence: the actual `Config.load` returns `config` at the state `w'`
    exactly when there are an IO state `w1` and pairs `seen` such that, from the call's starting state `w`, no routes
    and no pairs seen, the loop's steps form a `RouteTrace` over the declared destinations that built the
    configuration's routes (and `seen`) and left `w1`; and from `w1` the read of the tolerance returned the
    configuration's tolerance at `w'` (`ToleranceRead`: 300 for an absent variable, otherwise the number of its text,
    from 1 to 86400). Not stated: what the environment holds. -/
theorem Config.load_ok_iff (destinations : List (String × Db.Destination)) (w w' : Void IO.RealWorld)
    (config : Config) :
    Config.load destinations w = .ok config w' ↔
      ∃ seen w1, RouteTrace destinations ([], []) w (config.routes, seen) w1 ∧
        ToleranceRead w1 config.tolerance w' :=
  (Config.load_iff destinations w).1 config w'

/-- `Config.load_error` strengthened to an equivalence: the actual `Config.load` ends with the error `e` at the state
    `w'` exactly in these cases. (1) The loop stopped at one declared destination: from the call's starting state `w`,
    no routes and no pairs seen, the steps for the destinations before it form a `RouteTrace`, and from the state and
    with the pairs the trace left, the step for that destination failed with `e` at `w'` (`RouteStopped`: the fixed refusal
    `required`, or `sharedSecret` for the first pair seen with equal bytes). (2) The loop's steps form a `RouteTrace`
    over all declared destinations from `w`, and from the state the trace left the read of the tolerance failed with
    `e` at `w'` (`ToleranceStopped`). The two cases are stated as a disjunction; that they exclude each other is
    `Config.loadFailedAt_unique`, and that the destination in (1) is unique is `RouteTrace.stop_unique`, both below.
    Not stated: what the environment holds, and that a refusal's line was delivered (only the one call of
    `Log.emit`). -/
theorem Config.load_error_iff (destinations : List (String × Db.Destination)) (w w' : Void IO.RealWorld)
    (e : IO.Error) :
    Config.load destinations w = .error e w' ↔
      (∃ before x after, ∃ (sm : List Route × List (String × ByteArray)) (wm : Void IO.RealWorld),
        destinations = before ++ x :: after ∧ RouteTrace before ([], []) w sm wm ∧
          RouteStopped x.2 sm.2 wm e w') ∨
      ∃ s w1, RouteTrace destinations ([], []) w s w1 ∧ ToleranceStopped w1 e w' :=
  (Config.load_iff destinations w).2 e w'

/-! ### The cases of `Config.load_error_iff` exclude one another

The steps of the loop are functions of the state they start at, so a trace of the loop is determined by the declared
destinations and the starting state. From that: a loop that stopped at one destination did not complete, it stopped at
one destination only, and a failed load failed at one stage. -/

/-- A list splits in at most one way at its first element satisfying `p`. -/
private theorem firstSplit_unique {α : Type} (p : α → Bool) {before : List α} :
    ∀ {before' : List α} {x x' : α} {after after' : List α},
      before ++ x :: after = before' ++ x' :: after' → (∀ y ∈ before, p y = false) → p x = true →
      (∀ y ∈ before', p y = false) → p x' = true → before = before' ∧ x = x' ∧ after = after' := by
  induction before with
  | nil =>
    intro before' x x' after after' h _ hx hb' _
    cases before' with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      exact ⟨rfl, h.1, h.2⟩
    | cons b bs =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, _⟩ := h
      have hf := hb' _ List.mem_cons_self
      rw [hx] at hf
      cases hf
  | cons b bs ih =>
    intro before' x x' after after' h hb hx hb' hx'
    cases before' with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, _⟩ := h
      have hf := hb _ List.mem_cons_self
      rw [hx'] at hf
      cases hf
    | cons b' bs' =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, rfl, rfl⟩ := ih h (fun y hy => hb y (List.mem_cons_of_mem _ hy)) hx
        (fun y hy => hb' y (List.mem_cons_of_mem _ hy)) hx'
      exact ⟨rfl, rfl, rfl⟩

/-- A step of the loop of `Config.load` is determined by the destination, the accumulated pair and the state it starts
    at: two `RouteRead`s from the same pair and state have the same resulting pair and the same final state (the step
    is no IO, or the one read of the declared environment variable, which is a function of its starting state). -/
theorem RouteRead.unique {name : String} {d : Db.Destination} {s s₁ s₂ : List Route × List (String × ByteArray)}
    {w w₁ w₂ : Void IO.RealWorld} (a : RouteRead name d s w s₁ w₁) (b : RouteRead name d s w s₂ w₂) :
    s₁ = s₂ ∧ w₁ = w₂ := by
  unfold RouteRead at a b
  cases hr : d.receive with
  | none =>
    rw [hr] at a b
    obtain ⟨rfl, rfl⟩ := a
    obtain ⟨rfl, rfl⟩ := b
    exact ⟨rfl, rfl⟩
  | some r =>
    rw [hr] at a b
    obtain ⟨o, ho, _, _, rfl⟩ := a
    obtain ⟨o', ho', _, _, rfl⟩ := b
    rw [ho] at ho'
    cases ho'
    exact ⟨rfl, rfl⟩

/-- A step that returned did not fail: from one state and with the pairs seen so far, a `RouteRead` and a
    `RouteStopped` for the same destination do not both hold (the one read of the environment variable has one
    result; the text read is blank or not; and when every pair seen differs from it, no pair seen equals it). -/
theorem RouteRead.not_stopped {name : String} {d : Db.Destination} {s s' : List Route × List (String × ByteArray)}
    {w w₁ w' : Void IO.RealWorld} {e : IO.Error} (a : RouteRead name d s w s' w₁) :
    ¬ RouteStopped d s.2 w e w' := by
  intro b
  unfold RouteRead at a
  unfold RouteStopped at b
  cases hr : d.receive with
  | none =>
    rw [hr] at b
    exact b
  | some r =>
    rw [hr] at a b
    obtain ⟨o, ho, he, hall, _⟩ := a
    obtain ⟨o', wm, ho', hb⟩ := b
    rw [ho] at ho'
    cases ho'
    rcases hb with ⟨he', _⟩ | ⟨_, before, other, otherSecret, after, hs, _, heq, _⟩
    · rw [he] at he'
      cases he'
    · have hf := hall (other, otherSecret) (by rw [hs]; exact List.mem_append_right _ List.mem_cons_self)
      exact Bool.false_ne_true (hf.symm.trans heq)

/-- A failed step is determined by the destination, the pairs seen so far and the state it starts at: two
    `RouteStopped`s from the same pairs and state have the same error and the same final state (the same read, the
    same branch, the same first pair with equal bytes, and the one call of `Log.emit` from the state the read left). -/
theorem RouteStopped.unique {d : Db.Destination} {seen : List (String × ByteArray)} {w w₁ w₂ : Void IO.RealWorld}
    {e₁ e₂ : IO.Error} (a : RouteStopped d seen w e₁ w₁) (b : RouteStopped d seen w e₂ w₂) :
    e₁ = e₂ ∧ w₁ = w₂ := by
  unfold RouteStopped at a b
  cases hr : d.receive with
  | none =>
    rw [hr] at a
    exact a.elim
  | some r =>
    rw [hr] at a b
    obtain ⟨o, wm, ho, ha⟩ := a
    obtain ⟨o', wm', ho', hb⟩ := b
    rw [ho] at ho'
    cases ho'
    rcases ha with ⟨he, rfl, hl⟩ | ⟨he, before, other, otherSecret, after, rfl, hbefore, heq, rfl, hl⟩
    · rcases hb with ⟨_, rfl, hl'⟩ | ⟨he', _⟩
      · rw [hl] at hl'
        cases hl'
        exact ⟨rfl, rfl⟩
      · rw [he] at he'
        cases he'
    · rcases hb with ⟨he', _⟩ | ⟨_, before', other', otherSecret', after', hs, hbefore', heq', rfl, hl'⟩
      · rw [he] at he'
        cases he'
      · obtain ⟨rfl, hx, rfl⟩ := firstSplit_unique
          (fun q : String × ByteArray => q.2.data == (o.getD "").toUTF8.data) hs hbefore heq hbefore' heq'
        cases hx
        rw [hl] at hl'
        cases hl'
        exact ⟨rfl, rfl⟩

/-- The trace of the loop of `Config.load` is determined by the declared destinations, the starting pair and the
    starting state: two `RouteTrace`s over the same destinations from the same pair and state have the same resulting
    pair and the same final state. -/
theorem RouteTrace.unique {l : List (String × Db.Destination)} {s s₁ : List Route × List (String × ByteArray)}
    {w w₁ : Void IO.RealWorld} (t₁ : RouteTrace l s w s₁ w₁) :
    ∀ {s₂ : List Route × List (String × ByteArray)} {w₂ : Void IO.RealWorld},
      RouteTrace l s w s₂ w₂ → s₁ = s₂ ∧ w₁ = w₂ := by
  induction t₁ with
  | nil s w =>
    intro s₂ w₂ t₂
    cases t₂
    exact ⟨rfl, rfl⟩
  | cons step tail ih =>
    intro s₂ w₂ t₂
    cases t₂ with
    | cons step' tail' =>
      obtain ⟨rfl, rfl⟩ := RouteRead.unique step step'
      obtain ⟨rfl, rfl⟩ := ih tail'
      exact ⟨rfl, rfl⟩

/-- A loop that stopped at one destination did not complete: if the steps for the destinations before `x` form a
    `RouteTrace` from the pair `s` and the state `w`, and the step for `x` failed from the state and with the pairs
    the trace left, there is no `RouteTrace` from `s` and `w` over a list that continues with `x`, whatever follows
    `x`. -/
theorem RouteTrace.not_stopped {before : List (String × Db.Destination)}
    {s sm : List Route × List (String × ByteArray)} {w wm : Void IO.RealWorld} (t : RouteTrace before s w sm wm) :
    ∀ {x : String × Db.Destination} {after : List (String × Db.Destination)} {e : IO.Error}
      {w' : Void IO.RealWorld} {s₁ : List Route × List (String × ByteArray)} {w₁ : Void IO.RealWorld},
      RouteStopped x.2 sm.2 wm e w' → ¬ RouteTrace (before ++ x :: after) s w s₁ w₁ := by
  induction t with
  | nil s w =>
    intro x after e w' s₁ w₁ st full
    cases full with
    | cons step tail => exact step.not_stopped st
  | cons step tail ih =>
    intro x after e w' s₁ w₁ st full
    rw [List.cons_append] at full
    cases full with
    | cons step' tail' =>
      obtain ⟨rfl, rfl⟩ := RouteRead.unique step step'
      exact ih st tail'

/-- The destination at which the loop of `Config.load` stopped is determined by the declared destinations, the
    starting pair and the starting state: if one list of destinations splits in two ways into the destinations before
    one, that one and those after it, and in both the steps before form a `RouteTrace` from `s` and `w` and the step
    for that destination failed from the state and with the pairs the trace left, then the two splits, the pairs, the
    states, the error and the final state are the same. -/
theorem RouteTrace.stop_unique {before : List (String × Db.Destination)}
    {s sm : List Route × List (String × ByteArray)} {w wm : Void IO.RealWorld} (t : RouteTrace before s w sm wm) :
    ∀ {x x' : String × Db.Destination} {after before' after' : List (String × Db.Destination)} {e e' : IO.Error}
      {w' w'' wm' : Void IO.RealWorld} {sm' : List Route × List (String × ByteArray)},
      before ++ x :: after = before' ++ x' :: after' → RouteStopped x.2 sm.2 wm e w' →
      RouteTrace before' s w sm' wm' → RouteStopped x'.2 sm'.2 wm' e' w'' →
      before = before' ∧ x = x' ∧ after = after' ∧ sm = sm' ∧ wm = wm' ∧ e = e' ∧ w' = w'' := by
  induction t with
  | nil s w =>
    intro x x' after before' after' e e' w' w'' wm' sm' hl st t' st'
    cases t' with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      obtain ⟨rfl, rfl⟩ := RouteStopped.unique st st'
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | cons step' tail' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hl
      obtain ⟨rfl, _⟩ := hl
      exact absurd st step'.not_stopped
  | cons step tail ih =>
    intro x x' after before' after' e e' w' w'' wm' sm' hl st t' st'
    cases t' with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hl
      obtain ⟨rfl, _⟩ := hl
      exact absurd st' step.not_stopped
    | cons step' tail' =>
      simp only [List.cons_append, List.cons.injEq] at hl
      obtain ⟨rfl, hl⟩ := hl
      obtain ⟨rfl, rfl⟩ := RouteRead.unique step step'
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := ih hl st tail' st'
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A failed read of the tolerance is determined by the state it starts at: two `ToleranceStopped`s from the same
    state have the same error and the same final state. -/
theorem ToleranceStopped.unique {w w₁ w₂ : Void IO.RealWorld} {e₁ e₂ : IO.Error} (a : ToleranceStopped w e₁ w₁)
    (b : ToleranceStopped w e₂ w₂) : e₁ = e₂ ∧ w₁ = w₂ := by
  obtain ⟨text, wm, ht, _, rfl, hl⟩ := a
  obtain ⟨text', wm', ht', _, rfl, hl'⟩ := b
  rw [ht] at ht'
  cases ht'
  rw [hl] at hl'
  cases hl'
  exact ⟨rfl, rfl⟩

/-- The two places at which `Config.load` can end with an error: the loop over the declared destinations, or the
    read of the tolerance. -/
inductive Config.LoadStage where
  | destination
  | tolerance
  deriving DecidableEq

/-- The two cases of `Config.load_error_iff`, one per `Config.LoadStage`: from the starting state `w`, the load ended
    with the error `e` at the state `w'` at that stage. `destination`: the loop stopped at one declared destination
    (`RouteTrace` over those before it, then `RouteStopped`). `tolerance`: the loop's steps form a `RouteTrace` over
    all declared destinations, and the read of the tolerance failed from the state the trace left
    (`ToleranceStopped`). -/
def Config.LoadFailedAt (destinations : List (String × Db.Destination)) (w : Void IO.RealWorld) (e : IO.Error)
    (w' : Void IO.RealWorld) : Config.LoadStage → Prop
  | .destination => ∃ before x after, ∃ (sm : List Route × List (String × ByteArray)) (wm : Void IO.RealWorld),
      destinations = before ++ x :: after ∧ RouteTrace before ([], []) w sm wm ∧ RouteStopped x.2 sm.2 wm e w'
  | .tolerance => ∃ s w1, RouteTrace destinations ([], []) w s w1 ∧ ToleranceStopped w1 e w'

/-- `Config.load_error_iff` by stage: the actual `Config.load` ends with the error `e` at the state `w'` exactly when
    it failed at one of the two stages (`Config.LoadFailedAt`). The right-hand side is that of
    `Config.load_error_iff`, with its disjunction written as the choice of a stage. -/
theorem Config.load_error_iff_stage (destinations : List (String × Db.Destination)) (w w' : Void IO.RealWorld)
    (e : IO.Error) :
    Config.load destinations w = .error e w' ↔ ∃ stage, Config.LoadFailedAt destinations w e w' stage := by
  rw [Config.load_error_iff]
  constructor
  · rintro (h | h)
    · exact ⟨.destination, h⟩
    · exact ⟨.tolerance, h⟩
  · rintro ⟨stage, h⟩
    cases stage with
    | destination => exact .inl h
    | tolerance => exact .inr h

/-- The cases of `Config.load_error_iff` exclude each other: the stage at which a load failed is determined by the
    declared destinations and the starting state. Two failures from the same state `w` (with any errors and final
    states) are at the same stage. With `RouteTrace.stop_unique`, a failure at the stage `destination` is also at one
    destination only. -/
theorem Config.loadFailedAt_unique {destinations : List (String × Db.Destination)} {w w' w'' : Void IO.RealWorld}
    {e e' : IO.Error} {i j : Config.LoadStage} (hi : Config.LoadFailedAt destinations w e w' i)
    (hj : Config.LoadFailedAt destinations w e' w'' j) : i = j := by
  have stop : ∀ {e₁ e₂ : IO.Error} {v₁ v₂ : Void IO.RealWorld},
      Config.LoadFailedAt destinations w e₁ v₁ .destination →
      ¬ Config.LoadFailedAt destinations w e₂ v₂ .tolerance := by
    rintro e₁ e₂ v₁ v₂ ⟨before, x, after, sm, wm, rfl, t, st⟩ ⟨s, w1, full, _⟩
    exact t.not_stopped st full
  cases i <;> cases j
  · rfl
  · exact absurd hj (stop hi)
  · exact absurd hi (stop hj)
  · rfl

/-! ### The names in a refusal of `Config.load`

The pairs the loop of `Config.load` has seen are built by its completed steps, and each completed step appends the
declared variable's name with the bytes it read (read off `RouteRead`). The theorems below state that the second
name in the refusal `sharedSecret` is the declared variable name of a receiving destination before the one at which
the loop stopped. -/

/-- Where the routes and the pairs of a trace of the loop of `Config.load` come from. Over a `RouteTrace` from the
    pair `s` to the pair `s'`: every route of `s` is a route of `s'`; and every pair of `s'` is a pair of `s`, or is,
    for one of the trace's destinations that declares receiving, the declared name of its secret's environment
    variable with the UTF-8 bytes of a text one read of that variable returned (`EnvText`), and the route `routeFor`
    builds for that destination from that text is a route of `s'`. Not stated: that the read is the one the trace's
    step made (`EnvText` quantifies its own states), that the text is not blank (`RouteRead` has it; it is dropped
    here), and the order of the pairs and of the routes. -/
theorem RouteTrace.seen_declared {l : List (String × Db.Destination)}
    {s s' : List Route × List (String × ByteArray)} {w w' : Void IO.RealWorld} (t : RouteTrace l s w s' w') :
    (∀ q ∈ s.1, q ∈ s'.1) ∧
    ∀ p ∈ s'.2, p ∈ s.2 ∨ ∃ x ∈ l, ∃ r value, x.2.receive = some r ∧ EnvText r.secret value ∧
      p = (r.secret, value.toUTF8) ∧ routeFor x.1 r value ∈ s'.1 := by
  induction t with
  | nil s w => exact ⟨fun q hq => hq, fun p hp => .inl hp⟩
  | @cons d rest s sm s' w wm w' step tail ih =>
    obtain ⟨hroutes, hpairs⟩ := ih
    unfold RouteRead at step
    cases hr : d.2.receive with
    | none =>
      simp only [hr] at step
      obtain ⟨rfl, rfl⟩ := step
      refine ⟨hroutes, fun p hp => ?_⟩
      rcases hpairs p hp with h | ⟨x, hx, r, value, hxr, henv, hp', hin⟩
      · exact .inl h
      · exact .inr ⟨x, List.mem_cons_of_mem _ hx, r, value, hxr, henv, hp', hin⟩
    | some r =>
      simp only [hr] at step
      obtain ⟨o, hread, _, _, rfl⟩ := step
      refine ⟨fun q hq => hroutes q (List.mem_append_left _ hq), fun p hp => ?_⟩
      rcases hpairs p hp with h | ⟨x, hx, r', value, hxr, henv, hp', hin⟩
      · rcases List.mem_append.mp h with h | h
        · exact .inl h
        · rw [List.mem_singleton] at h
          exact .inr ⟨d, List.mem_cons_self, r, o.getD "", hr, ⟨o, w, wm, hread, rfl⟩, h,
            hroutes _ (List.mem_append_right _ (List.mem_singleton_self _))⟩
      · exact .inr ⟨x, List.mem_cons_of_mem _ hx, r', value, hxr, henv, hp', hin⟩

/-- The names in the refusal of a step of `Config.load` that failed after a trace from no routes and no pairs. If
    the steps for the destinations `before` form a `RouteTrace` from the state `w`, no routes and no pairs seen, and
    the step for the destination `d` failed with `e` at `w'` from the state and with the pairs the trace left
    (`RouteStopped`), then `d` declares receiving, the one read of its declared variable from the trace's final state
    returned at a state `wr`, and either the text read is blank, `e` is the fixed refusal `required` naming that
    variable and the one call of `Log.emit` for it from `wr` returned at `w'`; or the text is not blank and there is
    a destination among `before` that declares receiving, such that the UTF-8 bytes of a text one read of its
    declared variable returned (`EnvText`) equal the bytes of the text read for `d`, the route `routeFor` builds for
    it from that text is among the routes the trace built, `e` is the fixed refusal `sharedSecret` naming the
    variable declared for `d` and the variable declared for that destination, and the one call of `Log.emit` for it
    from `wr` returned at `w'`. Not stated: which of the destinations before it is the one named when several hold
    equal bytes (`RouteStopped` states that the pair is the first equal one of the pairs seen; the order of the pairs
    is not related to the order of the destinations here), that the earlier read is the one the trace's step made,
    that the earlier text is not blank, and that the two names differ (two destinations may declare the same
    variable). -/
theorem RouteTrace.stopped_names {before : List (String × Db.Destination)}
    {sm : List Route × List (String × ByteArray)} {w wm w' : Void IO.RealWorld} {d : Db.Destination} {e : IO.Error}
    (t : RouteTrace before ([], []) w sm wm) (st : RouteStopped d sm.2 wm e w') :
    ∃ r o wr, d.receive = some r ∧ (IO.getEnv r.secret : IO (Option String)) wm = .ok o wr ∧
      (((o.getD "").trimAscii.isEmpty = true ∧
          e = IO.userError (Log.Event.refused (.required r.secret)).line ∧
          Log.emit (.refused (.required r.secret)) wr = .ok () w') ∨
        ((o.getD "").trimAscii.isEmpty = false ∧
          ∃ y ∈ before, ∃ r' value, y.2.receive = some r' ∧ EnvText r'.secret value ∧
            routeFor y.1 r' value ∈ sm.1 ∧ (value.toUTF8.data == (o.getD "").toUTF8.data) = true ∧
            e = IO.userError (Log.Event.refused (.sharedSecret r.secret r'.secret)).line ∧
            Log.emit (.refused (.sharedSecret r.secret r'.secret)) wr = .ok () w')) := by
  unfold RouteStopped at st
  cases hr : d.receive with
  | none => simp only [hr] at st
  | some r =>
    simp only [hr] at st
    obtain ⟨o, wr, hread, hcase⟩ := st
    refine ⟨r, o, wr, rfl, hread, ?_⟩
    rcases hcase with hblank | ⟨hfull, pre, other, otherSecret, post, hseen, _, heq, he, hl⟩
    · exact .inl hblank
    · have hmem : (other, otherSecret) ∈ sm.2 := by
        rw [hseen]
        exact List.mem_append_right _ List.mem_cons_self
      rcases t.seen_declared.2 _ hmem with hnil | ⟨y, hy, r', value, hyr, henv, hp, hin⟩
      · cases hnil
      · cases hp
        exact .inr ⟨hfull, y, hy, r', value, hyr, henv, hin, heq, he, hl⟩

/-- The names in a refusal of the actual `Config.load`. If `Config.load` ends with the error `e` at the state `w'`,
    one of these holds. (1) The declared destinations split at a destination that declares receiving, and `e` is
    the fixed refusal `required` naming its declared variable. (2) They split at a destination that declares
    receiving, and `e` is the fixed refusal `sharedSecret` naming its declared variable and the declared variable of
    a receiving destination before it. (3) `e` is the fixed refusal `invalid` naming
    `NYXIS_RECEIVE_TOLERANCE_SECONDS`. In each case there is a state from which a call of `Log.emit` for that refusal
    returns at `w'`. So every name in the refusal is the name of a variable declared in the destinations or the fixed
    name of the tolerance's variable. Not stated: what `Log.Event.line` makes of the names (it is the definition in
    `Log.lean`); that the call of `Log.emit` is the run's one call, from the state the read left, and the texts read
    (those are `Config.load_error_iff` and `RouteTrace.stopped_names`); that the destination is the only one and that
    the cases exclude one another (`RouteTrace.stop_unique` and `Config.loadFailedAt_unique`, for the cases of
    `Config.load_error_iff`); that the two names of `sharedSecret` differ (two destinations may declare the same
    variable); and that the line was delivered. -/
theorem Config.load_error_names (destinations : List (String × Db.Destination)) (w w' : Void IO.RealWorld)
    (e : IO.Error) (h : Config.load destinations w = .error e w') :
    (∃ before x after r, destinations = before ++ x :: after ∧ x.2.receive = some r ∧
        ((e = IO.userError (Log.Event.refused (.required r.secret)).line ∧
            ∃ wr, Log.emit (.refused (.required r.secret)) wr = .ok () w') ∨
          ∃ y ∈ before, ∃ r', y.2.receive = some r' ∧
            e = IO.userError (Log.Event.refused (.sharedSecret r.secret r'.secret)).line ∧
            ∃ wr, Log.emit (.refused (.sharedSecret r.secret r'.secret)) wr = .ok () w')) ∨
      (e = IO.userError (Log.Event.refused (.invalid "NYXIS_RECEIVE_TOLERANCE_SECONDS")).line ∧
        ∃ wr, Log.emit (.refused (.invalid "NYXIS_RECEIVE_TOLERANCE_SECONDS")) wr = .ok () w') := by
  rcases (Config.load_error_iff destinations w w' e).mp h with
    ⟨before, x, after, sm, wm, hl, t, st⟩ | ⟨s, w1, _, text, wr, _, _, he, hemit⟩
  · obtain ⟨r, o, wr, hr, _, hcase⟩ := t.stopped_names st
    refine .inl ⟨before, x, after, r, hl, hr, ?_⟩
    rcases hcase with ⟨_, he, hemit⟩ | ⟨_, y, hy, r', value, hyr, _, _, _, he, hemit⟩
    · exact .inl ⟨he, wr, hemit⟩
    · exact .inr ⟨y, hy, r', hyr, he, wr, hemit⟩
  · exact .inr ⟨he, wr, hemit⟩

/-- The values of a request header (names are already lowercase in `Std.Http.Headers`). -/
def headerValues (headers : Std.Http.Headers) (name : String) : List String :=
  headers.toList.filterMap fun (n, v) => if n.value == name.toLower then some v.value else none

/-- Decodes lowercase or uppercase hex. `none` for odd length or a non-hex character. -/
def bytesOfHex (s : String) : Option ByteArray := do
  let digit (c : Char) : Option UInt8 :=
    if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat).toUInt8
    else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10).toUInt8
    else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10).toUInt8
    else none
  let cs := s.toList
  unless cs.length % 2 == 0 do none
  let rec go : List Char → ByteArray → Option ByteArray
    | hi :: lo :: rest, acc => do go rest (acc.push ((← digit hi) * 16 + (← digit lo)))
    | _, acc => some acc
  go cs ByteArray.empty

/-- A text without its leading and trailing whitespace (`Char.isWhitespace`), as a list of characters. -/
def trimChars (cs : List Char) : List Char :=
  ((cs.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

/-- The value of an item `<key>=<value>`: the piece is trimmed and must contain exactly one `=`, with the key before it.
    `none` for any other piece. -/
def fieldOf (key piece : List Char) : Option (List Char) :=
  match (trimChars piece).splitOn '=' with
  | [k, v] => if k = key then some v else none
  | _ => none

/-- Decodes every `v1` value as an HMAC-SHA256 tag (64 hex digits). `none` if any of them is not. -/
def tagsOf : List (List Char) → Option (List ByteArray)
  | [] => some []
  | v :: vs =>
    if v.length = 64 then
      match bytesOfHex (String.ofList v), tagsOf vs with
      | some tag, some rest => some (tag :: rest)
      | _, _ => none
    else none

/-- Parses a `stripe-v1` signature header `t=<unix seconds>,v1=<hex>[,v1=<hex>…]` (other schemes' items such as `v0` are
    ignored). `none` unless there is exactly one `t` (a decimal integer of at most 12 digits) and at least one `v1`
    (64 hex digits = an HMAC-SHA256 tag). Written over the list of characters with `List.splitOn`, so that
    `parseStripeV1_eq_some` can state what it returns in terms of the header's text. -/
def parseStripeV1 (value : String) : Option (Nat × List ByteArray) :=
  let pieces := value.toList.splitOn ','
  match pieces.filterMap (fieldOf ['t']) with
  | [v] =>
    if !v.isEmpty && v.length ≤ 12 && v.all Char.isDigit then
      match tagsOf (pieces.filterMap (fieldOf ['v', '1'])) with
      | some (tag :: tags) => some (Nat.ofDigitChars 10 v 0, tag :: tags)
      | _ => none
    else none
  | _ => none

/-- Reads the notification ID from the declared place: a single non-empty header value (at most 256 characters), or a
    top-level key of the JSON object body whose value is a non-empty string (at most 256 characters, without NUL) or
    a number that denotes an integer of at most 256 digits (`JsonNumber.toInt?`; the ID is the integer's decimal
    text, so `1`, `1.0` and `10e-1` are the same ID). A body `Json.parse` rejects has no ID. -/
def eventIdOf (event : Db.EventIdAt) (headers : Std.Http.Headers) (body : String) : Option String :=
  let ok (s : String) : Bool := !s.isEmpty && s.length ≤ 256 && !s.contains '\x00'
  match event with
  | .header name =>
    match headerValues headers name with
    | [v] => let v := v.trimAscii.toString; if ok v then some v else none
    | _ => none
  | .body key =>
    match Json.parse body with
    | .ok json =>
      match json.get? key with
      | some (.str s) => if ok s then some s else none
      | some (.num n) => n.toInt?.map toString
      | _ => none
    | _ => none

/-- Why a notification was rejected (a fixed classification; no request content). -/
inductive Rejection where
  /-- Not `POST`. -/
  | method
  /-- No signature header, more than one, or a malformed one. -/
  | missingSignature
  /-- The signed time is outside the tolerance. -/
  | stale
  /-- No `v1` tag matches the HMAC of the signed payload under the secret. -/
  | badSignature
  /-- The declared place holds no notification ID. -/
  | missingEventId
  deriving Repr, DecidableEq

/-- The log class of a rejection (`Log.Event.receiveRejected`). -/
def Rejection.log : Rejection → Log.ReceiveRejection
  | .method => .method
  | .missingSignature => .missingSignature
  | .stale => .stale
  | .badSignature => .badSignature
  | .missingEventId => .missingEventId

/-- The result of verifying a notification: accepted with its notification ID, or rejected. -/
inductive Verdict where
  | accepted (eventId : String)
  | rejected (reason : Rejection)
  deriving Repr, DecidableEq

/-- Verifies a notification at the time `now` (Unix seconds): the method, the scheme's signature over the raw body, the
    signed time against the tolerance, and the presence of the notification ID. The comparison of tags is constant-time
    (`Libcrypto.Hmac.verify`). The signed payload is built from the parsed values: the decimal text of the parsed time
    (the header's own digits when they have no leading zero, `timeText_eq`; the case with a leading zero is not
    stated), a `.`, and the UTF-8 bytes of the body
    text (the received bytes when the text was decoded from them as UTF-8, `body_bytes`). -/
def verifyAt (r : Route) (tolerance : Nat) (method : Std.Http.Method) (headers : Std.Http.Headers) (body : String)
    (now : Int) : IO Verdict := do
  unless method == .post do return .rejected .method
  match r.scheme with
  | .stripeV1 =>
    let [header] := headerValues headers "stripe-signature" | return .rejected .missingSignature
    let some (t, tags) := parseStripeV1 header | return .rejected .missingSignature
    unless (now - (t : Int)).natAbs ≤ tolerance do return .rejected .stale
    let payload := (toString t ++ "." ++ body).toUTF8
    let mut valid := false
    for tag in tags do
      if ← Libcrypto.Hmac.verify .sha256 r.secret payload tag then valid := true
    unless valid do return .rejected .badSignature
    match eventIdOf r.event headers body with
    | some id => return .accepted id
    | none => return .rejected .missingEventId

/-- Verifies with the real clock (never a time supplied by the request). Any exception (clock, libcrypto) rejects the
    notification as a bad signature, without diagnostics. A rejection writes its class to the log
    (`Log.Event.receiveRejected`; neither the service, the path, the headers nor the body). -/
def verify (r : Route) (tolerance : Nat) (method : Std.Http.Method) (headers : Std.Http.Headers) (body : String) :
    IO Verdict := do
  let verdict ← try
      let now ← Std.Time.Timestamp.now
      verifyAt r tolerance method headers body now.toSecondsSinceUnixEpoch.val
    catch _ => pure (.rejected .badSignature)
  if let .rejected reason := verdict then Log.emit (.receiveRejected reason.log)
  return verdict

/-- The tag loop of `verifyAt`: if it ends with `true` after starting from `false`, some tag of the list made the check
    return `true` in some IO state. The loop never resets the flag, and an exception of the check ends the loop with
    that exception. -/
theorem tagLoop_true (check : ByteArray → IO Bool) (tags : List ByteArray) (v : Bool)
    (w w' : Void IO.RealWorld)
    (h : (forIn tags v fun tag s => do
        let c ← check tag
        if c = true then pure (ForInStep.yield true) else pure (ForInStep.yield s) : IO Bool) w = .ok true w') :
    v = true ∨ ∃ tag ∈ tags, ∃ wa wb, check tag wa = .ok true wb := by
  induction tags generalizing v w with
  | nil =>
    simp only [List.forIn_nil] at h
    change EST.Out.ok v w = EST.Out.ok true w' at h
    cases h
    exact .inl rfl
  | cons tag tags ih =>
    simp only [List.forIn_cons] at h
    change EST.bind (EST.bind (check tag) _) _ w = .ok true w' at h
    unfold EST.bind at h
    cases hc : check tag w with
    | error e we => simp only [hc] at h; cases h
    | ok c wc =>
      cases c with
      | true =>
        exact .inr ⟨tag, List.mem_cons_self, w, wc, hc⟩
      | false =>
        simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        change (forIn tags v _ : IO Bool) wc = .ok true w' at h
        rcases ih v wc h with hv | ⟨t, ht, wa, wb, hw⟩
        · exact .inl hv
        · exact .inr ⟨t, List.mem_cons_of_mem _ ht, wa, wb, hw⟩

/-- What an accepted verdict of the actual `verifyAt` establishes. If `verifyAt` terminates normally with `accepted id`,
    then the method is `POST`; the request has exactly one `stripe-signature` header, and it parses to a time `t` and a
    list of tags; `t` is within the tolerance of `now`; for some tag of that list, libcrypto's `Hmac.verify` with
    SHA-256, the route's secret and the payload `(toString t ++ "." ++ body).toUTF8` (the body text handed to
    `verifyAt`; the received bytes are `verifyAt_accepted_payload`) returned `true`; and `id` is the notification ID
    read from the declared place. Normal termination is the only premise. Not included: that `Hmac.verify` computes
    HMAC-SHA256 and compares in constant time (libcrypto and its binding), the IO state in which the matching check ran
    (an existential witness), the correctness of `now`, and that the secret is known only to the service. -/
theorem verifyAt_accepted (r : Route) (tolerance : Nat) (method : Std.Http.Method) (headers : Std.Http.Headers)
    (body : String) (now : Int) (id : String) (w w' : Void IO.RealWorld)
    (h : verifyAt r tolerance method headers body now w = .ok (.accepted id) w') :
    (method == .post) = true ∧
    ∃ header t tags,
      headerValues headers "stripe-signature" = [header] ∧
      parseStripeV1 header = some (t, tags) ∧
      (now - (t : Int)).natAbs ≤ tolerance ∧
      (∃ tag ∈ tags, ∃ wa wb,
        Libcrypto.Hmac.verify .sha256 r.secret (toString t ++ "." ++ body).toUTF8 tag wa = .ok true wb) ∧
      eventIdOf r.event headers body = some id := by
  unfold verifyAt at h
  split at h
  case isFalse => cases h
  case isTrue hm =>
    refine ⟨hm, ?_⟩
    rcases r with ⟨name, path, scheme, secret, event⟩
    cases scheme
    dsimp only at h ⊢
    rcases hh : headerValues headers "stripe-signature" with _ | ⟨header, _ | ⟨h2, rest⟩⟩
    · simp only [hh] at h; cases h
    · simp only [hh] at h
      rcases hp : parseStripeV1 header with _ | ⟨t, tags⟩
      · simp only [hp] at h; cases h
      · simp only [hp] at h
        split at h
        case isFalse => cases h
        case isTrue ht =>
          refine ⟨header, t, tags, rfl, hp, ht, ?_⟩
          change EST.bind _ _ w = .ok (Verdict.accepted id) w' at h
          unfold EST.bind at h
          split at h
          case h_2 => cases h
          case h_1 valid wl hl =>
            cases valid with
            | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
            | true =>
              simp only [↓reduceIte] at h
              rcases tagLoop_true _ tags false w wl hl with hf | hex
              · cases hf
              · refine ⟨hex, ?_⟩
                rcases he : eventIdOf event headers body with _ | id'
                · simp only [he] at h; cases h
                · simp only [he] at h; cases h; rfl
    · simp only [hh] at h; cases h

/-- An accepted verdict of the actual `verify` comes from the real clock: the clock read succeeded and `verifyAt`
    accepted at that time, from the IO state right after the read and ending in the same final state (an accepted
    verdict writes no log line). A failed clock read or any exception of the check yields a rejection, never an
    acceptance. The value the clock returns is not part of the statement. -/
theorem verify_accepted (r : Route) (tolerance : Nat) (method : Std.Http.Method) (headers : Std.Http.Headers)
    (body : String) (id : String) (w w' : Void IO.RealWorld)
    (h : verify r tolerance method headers body w = .ok (.accepted id) w') :
    ∃ now wn, Std.Time.Timestamp.now w = .ok now wn ∧
      verifyAt r tolerance method headers body now.toSecondsSinceUnixEpoch.val wn = .ok (.accepted id) w' := by
  unfold verify at h
  obtain ⟨verdict, wv, hv, hrest⟩ := (IOTrace.bind_ok _ _ w w' _).mp h
  cases verdict with
  | rejected reason =>
    dsimp only at hrest
    obtain ⟨u, wu, _, hp⟩ := (IOTrace.bind_ok _ _ wv w' _).mp hrest
    change EST.Out.ok (Verdict.rejected reason) wu = EST.Out.ok (Verdict.accepted id) w' at hp
    cases hp
  | accepted id' =>
    change EST.Out.ok (Verdict.accepted id') wv = EST.Out.ok (Verdict.accepted id) w' at hrest
    cases hrest
    change EST.tryCatch (EST.bind Std.Time.Timestamp.now _) _ w = .ok (Verdict.accepted id) w' at hv
    unfold EST.tryCatch EST.bind at hv
    cases hn : Std.Time.Timestamp.now w with
    | error e we =>
      simp only [hn] at hv
      change EST.Out.ok (Verdict.rejected Rejection.badSignature) we = _ at hv
      cases hv
    | ok now wn =>
      simp only [hn] at hv
      refine ⟨now, wn, rfl, ?_⟩
      split at hv
      · rename_i hok; rw [hok, hv]
      · rename_i herr
        change EST.Out.ok (Verdict.rejected Rejection.badSignature) _ = _ at hv
        cases hv

/-- The actual `verify` never ends with an exception, whatever the clock, the check and the log do: a failed clock read
    and any exception of the check become the rejection `badSignature`, writing the rejection's log line does not
    fail (`Log.emit_success`), and an accepted verdict writes nothing. Says nothing about whether `verify` returns. -/
theorem verify_ne_error (r : Route) (tolerance : Nat) (method : Std.Http.Method) (headers : Std.Http.Headers)
    (body : String) (w w' : Void IO.RealWorld) (e : IO.Error) :
    verify r tolerance method headers body w ≠ .error e w' := by
  intro h
  unfold verify at h
  rcases (IOTrace.bind_error _ _ w w' e).mp h with h1 | ⟨verdict, wv, _, h2⟩
  · exact IOTrace.tryCatch_pure_ne_error _ _ w w' e h1
  · cases verdict with
    | rejected reason =>
      dsimp only at h2
      rcases (IOTrace.bind_error _ _ wv w' e).mp h2 with h3 | ⟨u, wu, _, h4⟩
      · obtain ⟨we, he⟩ := Log.emit_success (.receiveRejected reason.log) wv
        rw [he] at h3
        cases h3
      · change EST.Out.ok (Verdict.rejected reason) wu = EST.Out.error e w' at h4
        cases h4
    | accepted id =>
      change EST.Out.ok (Verdict.accepted id) wv = EST.Out.error e w' at h2
      cases h2

/-- A run of the tag loop of `verifyAt` from the flag `v` and the IO state `w`, with its outcome: the checks are called
    in the order of the list, each from the state the previous one left; a check that returns `true` sets the flag, one
    that returns `false` leaves it, and an exception of a check ends the loop with that exception without calling the
    checks of the later tags. One constructor per step of the loop. -/
inductive TagRun (check : ByteArray → IO Bool) :
    List ByteArray → Bool → Void IO.RealWorld → EST.Out IO.Error IO.RealWorld Bool → Prop
  | done (v : Bool) (w : Void IO.RealWorld) : TagRun check [] v w (.ok v w)
  | hit {tag : ByteArray} {tags : List ByteArray} {v : Bool} {w wc : Void IO.RealWorld}
      {out : EST.Out IO.Error IO.RealWorld Bool} :
      check tag w = .ok true wc → TagRun check tags true wc out → TagRun check (tag :: tags) v w out
  | miss {tag : ByteArray} {tags : List ByteArray} {v : Bool} {w wc : Void IO.RealWorld}
      {out : EST.Out IO.Error IO.RealWorld Bool} :
      check tag w = .ok false wc → TagRun check tags v wc out → TagRun check (tag :: tags) v w out
  | raised {tag : ByteArray} {tags : List ByteArray} {v : Bool} {w we : Void IO.RealWorld} {e : IO.Error} :
      check tag w = .error e we → TagRun check (tag :: tags) v w (.error e we)

/-- Every start of the tag loop has a run (the outcome is read off the results of the checks). -/
private theorem tagRun_total (check : ByteArray → IO Bool) (tags : List ByteArray) (v : Bool)
    (w : Void IO.RealWorld) : ∃ out, TagRun check tags v w out := by
  induction tags generalizing v w with
  | nil => exact ⟨_, .done v w⟩
  | cons tag tags ih =>
    cases hc : check tag w with
    | error e we => exact ⟨_, .raised hc⟩
    | ok c wc =>
      cases c with
      | true => obtain ⟨out, ho⟩ := ih true wc; exact ⟨out, .hit hc ho⟩
      | false => obtain ⟨out, ho⟩ := ih v wc; exact ⟨out, .miss hc ho⟩

/-- The tag loop ends with the outcome of its run. -/
private theorem tagLoop_of_run (check : ByteArray → IO Bool) (tags : List ByteArray) (v : Bool)
    (w : Void IO.RealWorld) (out : EST.Out IO.Error IO.RealWorld Bool) (h : TagRun check tags v w out) :
    (forIn tags v fun tag s => do
        let c ← check tag
        if c = true then pure (ForInStep.yield true) else pure (ForInStep.yield s) : IO Bool) w = out := by
  induction h with
  | done v w => simp only [List.forIn_nil]; rfl
  | hit hc _ ih =>
    simp only [List.forIn_cons]
    refine Eq.trans ?_ ih
    change EST.bind (EST.bind (check _) _) _ _ = _
    unfold EST.bind
    simp only [hc, ↓reduceIte]
    rfl
  | miss hc _ ih =>
    simp only [List.forIn_cons]
    refine Eq.trans ?_ ih
    change EST.bind (EST.bind (check _) _) _ _ = _
    unfold EST.bind
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    rfl
  | raised hc =>
    simp only [List.forIn_cons]
    change EST.bind (EST.bind (check _) _) _ _ = _
    unfold EST.bind
    simp only [hc]

/-- The tag loop of `verifyAt`, as an equivalence: the loop ends with `out` — a flag and a state, or an exception and a
    state — exactly when `TagRun` holds for `out`. No premise. The states of the checks are linked: each check runs from
    the state the previous one left, and the loop's final state is the last check's. Says nothing about what a check
    computes or whether it returns. -/
theorem tagLoop_iff (check : ByteArray → IO Bool) (tags : List ByteArray) (v : Bool)
    (w : Void IO.RealWorld) (out : EST.Out IO.Error IO.RealWorld Bool) :
    (forIn tags v fun tag s => do
        let c ← check tag
        if c = true then pure (ForInStep.yield true) else pure (ForInStep.yield s) : IO Bool) w = out ↔
      TagRun check tags v w out := by
  refine ⟨fun h => ?_, tagLoop_of_run check tags v w out⟩
  obtain ⟨o, ho⟩ := tagRun_total check tags v w
  rw [← h, tagLoop_of_run check tags v w o ho]
  exact ho

/-- The outcomes of `verifyAt` from the IO state `w`, one constructor per way it ends. Rejections before the tag loop
    leave the state unchanged: `method` (not `POST`), `noHeader` (the request does not have exactly one
    `stripe-signature` value), `malformed` (the single value does not parse), `stale` (the parsed time is outside the
    tolerance of `now`). After them the tag loop runs from `w` over the parsed tags with libcrypto's `Hmac.verify`
    under SHA-256, the route's secret and the payload `<t>.<body>` (`TagRun`), and the final state is the loop's:
    `badSignature` (the loop ended with the flag `false`), `missingEventId` and `accepted` (the flag is `true`, and the
    declared place holds no notification ID or holds `id`), `raised` (a check threw, and `verifyAt` ends with that
    exception). -/
inductive Verified (r : Route) (tolerance : Nat) (method : Std.Http.Method) (headers : Std.Http.Headers)
    (body : String) (now : Int) (w : Void IO.RealWorld) : EST.Out IO.Error IO.RealWorld Verdict → Prop
  | method : (method == .post) = false → Verified r tolerance method headers body now w (.ok (.rejected .method) w)
  | noHeader : (method == .post) = true →
      (∀ header, headerValues headers "stripe-signature" ≠ [header]) →
      Verified r tolerance method headers body now w (.ok (.rejected .missingSignature) w)
  | malformed {header : String} : (method == .post) = true →
      headerValues headers "stripe-signature" = [header] → parseStripeV1 header = none →
      Verified r tolerance method headers body now w (.ok (.rejected .missingSignature) w)
  | stale {header : String} {t : Nat} {tags : List ByteArray} : (method == .post) = true →
      headerValues headers "stripe-signature" = [header] → parseStripeV1 header = some (t, tags) →
      ¬ (now - (t : Int)).natAbs ≤ tolerance →
      Verified r tolerance method headers body now w (.ok (.rejected .stale) w)
  | badSignature {header : String} {t : Nat} {tags : List ByteArray} {w' : Void IO.RealWorld} :
      (method == .post) = true →
      headerValues headers "stripe-signature" = [header] → parseStripeV1 header = some (t, tags) →
      (now - (t : Int)).natAbs ≤ tolerance →
      TagRun (Libcrypto.Hmac.verify .sha256 r.secret (toString t ++ "." ++ body).toUTF8) tags false w (.ok false w') →
      Verified r tolerance method headers body now w (.ok (.rejected .badSignature) w')
  | missingEventId {header : String} {t : Nat} {tags : List ByteArray} {w' : Void IO.RealWorld} :
      (method == .post) = true →
      headerValues headers "stripe-signature" = [header] → parseStripeV1 header = some (t, tags) →
      (now - (t : Int)).natAbs ≤ tolerance →
      TagRun (Libcrypto.Hmac.verify .sha256 r.secret (toString t ++ "." ++ body).toUTF8) tags false w (.ok true w') →
      eventIdOf r.event headers body = none →
      Verified r tolerance method headers body now w (.ok (.rejected .missingEventId) w')
  | accepted {header : String} {t : Nat} {tags : List ByteArray} {w' : Void IO.RealWorld} {id : String} :
      (method == .post) = true →
      headerValues headers "stripe-signature" = [header] → parseStripeV1 header = some (t, tags) →
      (now - (t : Int)).natAbs ≤ tolerance →
      TagRun (Libcrypto.Hmac.verify .sha256 r.secret (toString t ++ "." ++ body).toUTF8) tags false w (.ok true w') →
      eventIdOf r.event headers body = some id →
      Verified r tolerance method headers body now w (.ok (.accepted id) w')
  | raised {header : String} {t : Nat} {tags : List ByteArray} {w' : Void IO.RealWorld} {e : IO.Error} :
      (method == .post) = true →
      headerValues headers "stripe-signature" = [header] → parseStripeV1 header = some (t, tags) →
      (now - (t : Int)).natAbs ≤ tolerance →
      TagRun (Libcrypto.Hmac.verify .sha256 r.secret (toString t ++ "." ++ body).toUTF8) tags false w (.error e w') →
      Verified r tolerance method headers body now w (.error e w')

/-- Every call has an outcome among the cases of `Verified`. -/
private theorem verified_total (r : Route) (tolerance : Nat) (method : Std.Http.Method) (headers : Std.Http.Headers)
    (body : String) (now : Int) (w : Void IO.RealWorld) :
    ∃ out, Verified r tolerance method headers body now w out := by
  cases hm : method == .post with
  | false => exact ⟨_, .method hm⟩
  | true =>
    rcases hh : headerValues headers "stripe-signature" with _ | ⟨header, _ | ⟨h2, rest⟩⟩
    · exact ⟨_, .noHeader hm (fun header h => by rw [hh] at h; cases h)⟩
    · rcases hp : parseStripeV1 header with _ | ⟨t, tags⟩
      · exact ⟨_, .malformed hm hh hp⟩
      · by_cases ht : (now - (t : Int)).natAbs ≤ tolerance
        · obtain ⟨o, ho⟩ := tagRun_total
            (Libcrypto.Hmac.verify .sha256 r.secret (toString t ++ "." ++ body).toUTF8) tags false w
          rcases o with ⟨valid, w'⟩ | ⟨e, w'⟩
          · cases valid with
            | false => exact ⟨_, .badSignature hm hh hp ht ho⟩
            | true =>
              rcases he : eventIdOf r.event headers body with _ | id
              · exact ⟨_, .missingEventId hm hh hp ht ho he⟩
              · exact ⟨_, .accepted hm hh hp ht ho he⟩
          · exact ⟨_, .raised hm hh hp ht ho⟩
        · exact ⟨_, .stale hm hh hp ht⟩
    · exact ⟨_, .noHeader hm (fun header h => by rw [hh] at h; cases h)⟩

/-- The actual `verifyAt` ends with the outcome of each case of `Verified`. -/
private theorem verifyAt_of_verified (r : Route) (tolerance : Nat) (method : Std.Http.Method)
    (headers : Std.Http.Headers) (body : String) (now : Int) (w : Void IO.RealWorld)
    (out : EST.Out IO.Error IO.RealWorld Verdict) (h : Verified r tolerance method headers body now w out) :
    verifyAt r tolerance method headers body now w = out := by
  rcases r with ⟨name, path, scheme, secret, event⟩
  cases scheme
  unfold verifyAt
  cases h with
  | method hm => simp only [hm]; rfl
  | noHeader hm hh =>
    simp only [hm]
    rcases hv : headerValues headers "stripe-signature" with _ | ⟨header, _ | ⟨h2, rest⟩⟩
    · rfl
    · exact absurd hv (hh header)
    · rfl
  | malformed hm hh hp => simp only [hm, hh, hp]; rfl
  | stale hm hh hp ht => simp only [hm, hh, hp, ht]; rfl
  | badSignature hm hh hp ht hl =>
    simp only [hm, hh, hp, ht, ↓reduceIte]
    exact (IOTrace.bind_of_ok (tagLoop_of_run _ _ _ _ _ hl)).trans rfl
  | missingEventId hm hh hp ht hl he =>
    simp only [hm, hh, hp, ht, ↓reduceIte]
    refine (IOTrace.bind_of_ok (tagLoop_of_run _ _ _ _ _ hl)).trans ?_
    dsimp only at he
    simp only [he, ↓reduceIte]
    rfl
  | accepted hm hh hp ht hl he =>
    simp only [hm, hh, hp, ht, ↓reduceIte]
    refine (IOTrace.bind_of_ok (tagLoop_of_run _ _ _ _ _ hl)).trans ?_
    dsimp only at he
    simp only [he, ↓reduceIte]
    rfl
  | raised hm hh hp ht hl =>
    simp only [hm, hh, hp, ht, ↓reduceIte]
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl (tagLoop_of_run _ _ _ _ _ hl))

/-- The actual `verifyAt`, as an equivalence over every outcome: `verifyAt` ends with `out` — a verdict and a state, or
    an exception and a state — exactly when one of the cases of `Verified` holds for `out`. No premise. This is the
    converse of `verifyAt_accepted` with the states of the tag checks linked, and it describes each rejection and the
    exception. Not included: what `Hmac.verify` computes (libcrypto and its binding), what `headerValues` returns for
    a given request, the correctness of `now`, and whether `verifyAt` returns. What `eventIdOf` reads from a body is
    `eventIdOf_body` with `Json.parse_ok_iff`. -/
theorem verifyAt_iff (r : Route) (tolerance : Nat) (method : Std.Http.Method) (headers : Std.Http.Headers)
    (body : String) (now : Int) (w : Void IO.RealWorld) (out : EST.Out IO.Error IO.RealWorld Verdict) :
    verifyAt r tolerance method headers body now w = out ↔ Verified r tolerance method headers body now w out := by
  refine ⟨fun h => ?_, verifyAt_of_verified r tolerance method headers body now w out⟩
  obtain ⟨o, ho⟩ := verified_total r tolerance method headers body now w
  rw [← h, verifyAt_of_verified r tolerance method headers body now w o ho]
  exact ho

/-- The verdict of the `try … catch` of `verify` from the IO state `w`, with the state it leaves: `clock` (reading the
    clock failed; the verdict is the rejection `badSignature`, at the state the failed read left), `verdict` (the clock
    was read and `verifyAt`, called with that time's Unix seconds from the state after the read, returned the
    verdict), `raised` (the clock was read and `verifyAt` threw; the verdict is the rejection `badSignature`, at the
    state the exception left). -/
inductive Checked (r : Route) (tolerance : Nat) (method : Std.Http.Method) (headers : Std.Http.Headers)
    (body : String) (w : Void IO.RealWorld) : Verdict → Void IO.RealWorld → Prop
  | clock {e : IO.Error} {we : Void IO.RealWorld} : Std.Time.Timestamp.now w = .error e we →
      Checked r tolerance method headers body w (.rejected .badSignature) we
  | verdict {now : Std.Time.Timestamp} {wn wv : Void IO.RealWorld} {verdict : Verdict} :
      Std.Time.Timestamp.now w = .ok now wn →
      verifyAt r tolerance method headers body now.toSecondsSinceUnixEpoch.val wn = .ok verdict wv →
      Checked r tolerance method headers body w verdict wv
  | raised {now : Std.Time.Timestamp} {wn we : Void IO.RealWorld} {e : IO.Error} :
      Std.Time.Timestamp.now w = .ok now wn →
      verifyAt r tolerance method headers body now.toSecondsSinceUnixEpoch.val wn = .error e we →
      Checked r tolerance method headers body w (.rejected .badSignature) we

/-- The `try … catch` of `verify` returns a verdict exactly in the cases of `Checked`. -/
private theorem checked_iff (r : Route) (tolerance : Nat) (method : Std.Http.Method) (headers : Std.Http.Headers)
    (body : String) (w wv : Void IO.RealWorld) (verdict : Verdict) :
    (try
        let now ← Std.Time.Timestamp.now
        verifyAt r tolerance method headers body now.toSecondsSinceUnixEpoch.val
      catch _ => pure (.rejected .badSignature) : IO Verdict) w = .ok verdict wv ↔
      Checked r tolerance method headers body w verdict wv := by
  change EST.tryCatch (EST.bind Std.Time.Timestamp.now _) _ w = .ok verdict wv ↔ _
  unfold EST.tryCatch EST.bind
  constructor
  · intro h
    cases hn : Std.Time.Timestamp.now w with
    | error e we =>
      simp only [hn] at h
      change EST.Out.ok (Verdict.rejected Rejection.badSignature) we = _ at h
      cases h
      exact .clock hn
    | ok now wn =>
      simp only [hn] at h
      cases hv : verifyAt r tolerance method headers body now.toSecondsSinceUnixEpoch.val wn with
      | ok v wo =>
        simp only [hv] at h
        cases h
        exact .verdict hn hv
      | error e we =>
        simp only [hv] at h
        change EST.Out.ok (Verdict.rejected Rejection.badSignature) we = _ at h
        cases h
        exact .raised hn hv
  · intro h
    cases h with
    | clock hn => simp only [hn]; rfl
    | verdict hn hv => simp only [hn, hv]
    | raised hn hv => simp only [hn, hv]; rfl

/-- The normal results of `verify` from the IO state `w` to `w'`: an accepted verdict of the check, with nothing run
    after it; or a rejected verdict of the check followed by the one call of `Log.emit` with the rejection's log class,
    from the state the check left to `w'`. -/
inductive Answered (r : Route) (tolerance : Nat) (method : Std.Http.Method) (headers : Std.Http.Headers)
    (body : String) (w w' : Void IO.RealWorld) : Verdict → Prop
  | accepted {id : String} : Checked r tolerance method headers body w (.accepted id) w' →
      Answered r tolerance method headers body w w' (.accepted id)
  | rejected {reason : Rejection} {wv : Void IO.RealWorld} :
      Checked r tolerance method headers body w (.rejected reason) wv →
      Log.emit (.receiveRejected reason.log) wv = .ok () w' →
      Answered r tolerance method headers body w w' (.rejected reason)

/-- The actual `verify`, as an equivalence: `verify` returns `verdict` at the state `w'` exactly when `Answered` holds.
    No premise. With `verify_ne_error` (it never ends with an exception) this covers every outcome of `verify`. It is
    the converse of `verify_accepted`, and it describes the rejections: each is produced by one of the clock, the check
    and an exception of the check, and the log line is written after it. Not included: the value the clock
    returns, what the log call does to the state (delivery of the line), and whether `verify` returns. -/
theorem verify_ok_iff (r : Route) (tolerance : Nat) (method : Std.Http.Method) (headers : Std.Http.Headers)
    (body : String) (verdict : Verdict) (w w' : Void IO.RealWorld) :
    verify r tolerance method headers body w = .ok verdict w' ↔
      Answered r tolerance method headers body w w' verdict := by
  unfold verify
  constructor
  · intro h
    obtain ⟨v, wv, hv, hrest⟩ := (IOTrace.bind_ok _ _ w w' _).mp h
    have hc := (checked_iff r tolerance method headers body w wv v).mp hv
    cases v with
    | rejected reason =>
      dsimp only at hrest
      obtain ⟨u, wu, hlog, hp⟩ := (IOTrace.bind_ok _ _ wv w' _).mp hrest
      change EST.Out.ok (Verdict.rejected reason) wu = EST.Out.ok verdict w' at hp
      cases hp
      exact .rejected hc hlog
    | accepted id =>
      change EST.Out.ok (Verdict.accepted id) wv = EST.Out.ok verdict w' at hrest
      cases hrest
      exact .accepted hc
  · intro h
    cases h with
    | accepted hc =>
      exact (IOTrace.bind_of_ok ((checked_iff r tolerance method headers body w w' _).mpr hc)).trans rfl
    | rejected hc hlog =>
      refine (IOTrace.bind_of_ok ((checked_iff r tolerance method headers body w _ _).mpr hc)).trans ?_
      exact (IOTrace.bind_of_ok hlog).trans rfl

/-- The loop of `bytesOfHex`: a successful run appends one byte per two characters and ends only when fewer than two
    characters remain. -/
private theorem go_size (digit : Char → Option UInt8) (cs : List Char) (acc r : ByteArray)
    (h : bytesOfHex.go digit cs acc = some r) : 2 * r.size + cs.length % 2 = 2 * acc.size + cs.length := by
  fun_induction bytesOfHex.go digit cs acc with
  | case1 hi lo rest acc ih =>
    rcases hh : digit hi with _ | a
    · simp [hh] at h
    · rcases hl : digit lo with _ | b
      · simp [hh, hl] at h
      · simp only [hh, hl, Option.bind_eq_bind, Option.bind_some] at h
        have := ih a b h
        simp only [ByteArray.size_push, List.length_cons] at this ⊢
        omega
  | case2 t acc hne =>
    cases h
    rcases t with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp
    · simp
    · exact (hne a b rest rfl).elim

/-- A successful `bytesOfHex` returns exactly one byte per two characters of its input. The values of the bytes are
    `bytesOfHex_values`. -/
theorem bytesOfHex_size (s : String) (b : ByteArray) (h : bytesOfHex s = some b) : 2 * b.size = s.length := by
  unfold bytesOfHex at h
  dsimp only at h
  split at h
  · rename_i he
    have := go_size _ _ _ _ h
    simp only [beq_iff_eq] at he
    have hlen : s.toList.length = s.length := String.length_toList
    rw [hlen] at this he
    simp only [ByteArray.size_empty] at this
    omega
  · simp at h

/-- No piece of `List.splitOn` contains the separator. With the standard library's `List.intercalate_splitOn` (joining
    the pieces with the separator gives the text back), the pieces are the texts between the separators. -/
theorem splitOn_not_mem (c : Char) (xs : List Char) : ∀ p ∈ xs.splitOn c, c ∉ p := by
  induction xs with
  | nil => simp [List.splitOn_nil]
  | cons x xs ih =>
    rw [List.splitOn_cons_eq_ite_modifyHead]
    split
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · simp
      · exact ih p hp
    · rename_i hne
      have hnn := List.splitOn_ne_nil c xs
      generalize List.splitOn c xs = ls at *
      cases ls with
      | nil => exact (hnn rfl).elim
      | cons l ls =>
        intro p hp
        simp only [List.modifyHead_cons, List.mem_cons] at hp
        rcases hp with rfl | hp
        · have := ih l (by simp)
          simp only [List.mem_cons, not_or]
          exact ⟨fun h => hne (by simp [h]), this⟩
        · exact ih p (by simp [hp])

/-- A text splits into exactly two pieces at a separator exactly when it is the first piece, one separator and the
    second piece, and neither piece contains the separator. -/
theorem splitOn_eq_pair (c : Char) (xs k v : List Char) :
    xs.splitOn c = [k, v] ↔ xs = k ++ c :: v ∧ c ∉ k ∧ c ∉ v := by
  constructor
  · intro h
    have hi := List.intercalate_splitOn (xs := xs) c
    have hm := splitOn_not_mem c xs
    rw [h] at hi hm
    refine ⟨?_, hm k (by simp), hm v (by simp)⟩
    rw [← hi]; simp [List.intercalate_cons_cons]
  · rintro ⟨rfl, hk, hv⟩
    rw [List.splitOn_append_cons_self_of_not_mem hk, List.splitOn_eq_singleton hv]

/-- What the actual `fieldOf` reads: `fieldOf key piece = some v` exactly when the trimmed piece is the text `<key>=<v>`
    with no `=` in the key or the value. -/
theorem fieldOf_eq_some (key piece v : List Char) :
    fieldOf key piece = some v ↔ trimChars piece = key ++ '=' :: v ∧ '=' ∉ key ∧ '=' ∉ v := by
  constructor
  · intro h
    unfold fieldOf at h
    split at h
    · rename_i k v' heq
      split at h
      · rename_i hk; cases h; subst hk
        exact (splitOn_eq_pair _ _ _ _).mp heq
      · cases h
    · cases h
  · intro h
    have := (splitOn_eq_pair '=' _ _ _).mpr h
    unfold fieldOf
    rw [this]; simp

private theorem dropWhile_head (p : Char → Bool) (l : List Char) (c : Char)
    (h : (l.dropWhile p).head? = some c) : p c = false := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.dropWhile_cons] at h
    split at h
    · exact ih h
    · rename_i hx; simp only [List.head?_cons, Option.some.injEq] at h; subst h; simpa using hx

private theorem takeWhile_all (p : Char → Bool) (l : List Char) : ∀ c ∈ l.takeWhile p, p c = true := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.takeWhile_cons]
    split
    · rename_i hx
      intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact hx
      · exact ih c hc
    · simp

/-- What the actual `trimChars` removes: the piece is whitespace, the trimmed text, whitespace; and the trimmed text
    neither begins nor ends with whitespace. -/
theorem trimChars_spec (piece : List Char) :
    (∃ a b, piece = a ++ trimChars piece ++ b ∧ (∀ c ∈ a, c.isWhitespace = true) ∧ ∀ c ∈ b, c.isWhitespace = true) ∧
    (∀ c, (trimChars piece).head? = some c → c.isWhitespace = false) ∧
    ∀ c, (trimChars piece).getLast? = some c → c.isWhitespace = false := by
  have h1 := List.takeWhile_append_dropWhile (p := Char.isWhitespace) (l := piece)
  have h2 := List.takeWhile_append_dropWhile (p := Char.isWhitespace) (l := (piece.dropWhile Char.isWhitespace).reverse)
  have h3 : piece.dropWhile Char.isWhitespace =
      trimChars piece ++ (((piece.dropWhile Char.isWhitespace).reverse).takeWhile Char.isWhitespace).reverse := by
    have := congrArg List.reverse h2
    simp only [List.reverse_append, List.reverse_reverse] at this
    exact this.symm
  have hlast : ∀ c, (trimChars piece).getLast? = some c → c.isWhitespace = false := by
    intro c hc
    unfold trimChars at hc
    rw [List.getLast?_reverse] at hc
    exact dropWhile_head _ _ _ hc
  refine ⟨⟨piece.takeWhile Char.isWhitespace,
    (((piece.dropWhile Char.isWhitespace).reverse).takeWhile Char.isWhitespace).reverse, ?_, ?_, ?_⟩, ?_, hlast⟩
  · rw [List.append_assoc, ← h3, h1]
  · exact takeWhile_all _ _
  · intro c hc; exact takeWhile_all _ _ c (List.mem_reverse.mp hc)
  · intro c hc
    rcases ht : trimChars piece with _ | ⟨x, rest⟩
    · rw [ht] at hc; simp at hc
    · rw [ht] at hc h3
      simp only [List.head?_cons, Option.some.injEq] at hc; subst hc
      exact dropWhile_head Char.isWhitespace piece x (by rw [h3]; rfl)

/-- The actual `tagsOf` succeeds exactly when every value has 64 characters and `bytesOfHex` decodes it; the tags are
    the decoded values, in the same order. -/
theorem tagsOf_eq_some (vs : List (List Char)) (tags : List ByteArray) :
    tagsOf vs = some tags ↔
      List.Forall₂ (fun v tag => v.length = 64 ∧ bytesOfHex (String.ofList v) = some tag) vs tags := by
  induction vs generalizing tags with
  | nil =>
    simp only [tagsOf, Option.some.injEq]
    constructor
    · rintro rfl; exact .nil
    · intro h; cases h; rfl
  | cons v vs ih =>
    constructor
    · intro h
      rw [tagsOf] at h
      split at h
      · rename_i hlen
        split at h
        · rename_i tag rest hb hr
          cases h
          exact .cons ⟨hlen, hb⟩ ((ih rest).mp hr)
        · cases h
      · cases h
    · intro h
      cases h with
      | cons hh ht =>
        simp only [tagsOf, hh.1, ite_true, hh.2, (ih _).mpr ht]

/-- What the actual `parseStripeV1` returns, in terms of the header's text. With the pieces of the header between its
    commas (`List.splitOn`; see `splitOn_not_mem`) and `fieldOf` reading a piece as `<key>=<value>` (`fieldOf_eq_some`,
    `trimChars_spec`): the parser returns `(t, tags)` exactly when exactly one piece is a `t` item, its value is one to
    twelve decimal digits whose value is `t`, and the `v1` items, in the header's order, are at least one, each of 64
    characters, and `tags` are their `bytesOfHex` decodings (the bytes: `bytesOfHex_values`). Not included: that
    `Char.isWhitespace` and this reading are the sender's format (there is no formal grammar of the header). -/
theorem parseStripeV1_eq_some (value : String) (t : Nat) (tags : List ByteArray) :
    parseStripeV1 value = some (t, tags) ↔
      ∃ v, (value.toList.splitOn ',').filterMap (fieldOf ['t']) = [v] ∧
        v ≠ [] ∧ v.length ≤ 12 ∧ (∀ c ∈ v, c.isDigit = true) ∧ t = Nat.ofDigitChars 10 v 0 ∧ tags ≠ [] ∧
        List.Forall₂ (fun v tag => v.length = 64 ∧ bytesOfHex (String.ofList v) = some tag)
          ((value.toList.splitOn ',').filterMap (fieldOf ['v', '1'])) tags := by
  constructor
  · intro h
    unfold parseStripeV1 at h
    dsimp only at h
    split at h
    · rename_i v hv
      split at h
      · rename_i hc
        split at h
        · rename_i tag rest ht
          cases h
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.isEmpty_eq_false_iff,
            List.all_eq_true] at hc
          exact ⟨v, hv, hc.1.1, hc.1.2, hc.2, rfl, by simp, (tagsOf_eq_some _ _).mp ht⟩
        · cases h
      · cases h
    · cases h
  · rintro ⟨v, hv, hne, hlen, hd, rfl, hts, hf⟩
    unfold parseStripeV1
    dsimp only
    rw [hv]
    have hc : (!v.isEmpty && decide (v.length ≤ 12) && v.all Char.isDigit) = true := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.isEmpty_eq_false_iff,
        List.all_eq_true]
      exact ⟨⟨hne, hlen⟩, hd⟩
    simp only [hc, ite_true, (tagsOf_eq_some _ _).mpr hf]
    cases tags with
    | nil => exact (hts rfl).elim
    | cons tag rest => rfl

/-- Every right-hand element of related lists has a related left-hand element. -/
private theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} {l : List α} {r : List β} (h : List.Forall₂ R l r) :
    ∀ b ∈ r, ∃ a ∈ l, R a b := by
  induction h with
  | nil => intro b hb; cases hb
  | cons hab _ ih =>
    intro b hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hr⟩ := ih b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

/-- What the actual `parseStripeV1` returns: at least one tag, and every tag is exactly 32 bytes (the length of an
    HMAC-SHA256 tag), so a shortened tag never reaches the comparison. The bound on the time is `parseStripeV1_time`;
    that the tags are the header's `v1` items is `parseStripeV1_eq_some`. -/
theorem parseStripeV1_tags (value : String) (t : Nat) (tags : List ByteArray)
    (h : parseStripeV1 value = some (t, tags)) : tags ≠ [] ∧ ∀ tag ∈ tags, tag.size = 32 := by
  obtain ⟨_, _, _, _, _, _, hne, hf⟩ := (parseStripeV1_eq_some _ _ _).mp h
  refine ⟨hne, ?_⟩
  intro tag ht
  obtain ⟨v, _, hlen, hb⟩ := forall₂_mem_right hf tag ht
  have := bytesOfHex_size _ _ hb
  rw [String.length_ofList] at this
  omega

/-- The decimal text of an integer is not empty. -/
private theorem int_toString_ne_empty (n : Int) : toString n ≠ "" := by
  cases n with
  | ofNat m => exact Nat.repr_ne_empty
  | negSucc m =>
    change "-" ++ Nat.repr (m + 1) ≠ ""
    intro h
    have := congrArg String.length h
    simp at this

/-- What the actual `eventIdOf` returns: the notification ID is never empty, and it is either at most 256 characters
    without a NUL character (a header value or a JSON string), or the decimal text of an integer read from the declared
    key of the JSON body (an integer of at most 256 digits: `eventIdOf_body` with `JsonNumber.toInt?_eq_some`).
    Which value is read from which place is `eventIdOf_header` and `eventIdOf_body`. -/
theorem eventIdOf_some (event : Db.EventIdAt) (headers : Std.Http.Headers) (body id : String)
    (h : eventIdOf event headers body = some id) :
    id ≠ "" ∧ ((id.length ≤ 256 ∧ id.contains '\x00' = false) ∨
      ∃ key n, event = .body key ∧ id = toString (n : Int)) := by
  have hok : ∀ s : String, (!s.isEmpty && decide (s.length ≤ 256) && !s.contains '\x00') = true →
      s ≠ "" ∧ ((s.length ≤ 256 ∧ s.contains '\x00' = false) ∨
        ∃ key n, event = .body key ∧ s = toString (n : Int)) := by
    intro s hs
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hs
    refine ⟨?_, .inl ⟨hs.1.2, hs.2⟩⟩
    intro he
    rw [he] at hs
    simp at hs
  unfold eventIdOf at h
  dsimp only at h
  split at h
  · split at h
    · split at h
      · rename_i hv; cases h; exact hok _ hv
      · cases h
    · cases h
  · split at h
    · split at h
      · split at h
        · rename_i hv; cases h; exact hok _ hv
        · cases h
      · rcases Option.map_eq_some_iff.mp h with ⟨i, _, rfl⟩
        exact ⟨int_toString_ne_empty _, .inr ⟨_, _, rfl, rfl⟩⟩
      · cases h
    · cases h

/-- For an accepted verdict of the actual `verifyAt`: the notification ID is not empty, and the tag for which
    libcrypto's `Hmac.verify` returned `true` is exactly 32 bytes. Normal termination is the only premise. -/
theorem verifyAt_accepted_bounds (r : Route) (tolerance : Nat) (method : Std.Http.Method)
    (headers : Std.Http.Headers) (body : String) (now : Int) (id : String) (w w' : Void IO.RealWorld)
    (h : verifyAt r tolerance method headers body now w = .ok (.accepted id) w') :
    id ≠ "" ∧
    ∃ (t : Nat) (tag : ByteArray), tag.size = 32 ∧ ∃ wa wb,
      Libcrypto.Hmac.verify .sha256 r.secret (toString t ++ "." ++ body).toUTF8 tag wa = .ok true wb := by
  obtain ⟨_, _, t, tags, _, hp, _, ⟨tag, htag, wa, wb, hv⟩, hid⟩ :=
    verifyAt_accepted r tolerance method headers body now id w w' h
  exact ⟨(eventIdOf_some _ _ _ _ hid).1, t, tag, (parseStripeV1_tags _ _ _ hp).2 tag htag, wa, wb, hv⟩

/-- The value of a hex digit by its code point: `0`–`9` are 0–9, `a`–`f` and `A`–`F` are 10–15; `none` otherwise. A
    specification for `bytesOfHex_values`; the implementation does not call it. -/
def hexValue (c : Char) : Option Nat :=
  if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (c.toNat - 48)
  else if 97 ≤ c.toNat ∧ c.toNat ≤ 102 then some (c.toNat - 87)
  else if 65 ≤ c.toNat ∧ c.toNat ≤ 70 then some (c.toNat - 55)
  else none

/-- A hex digit's value is below 16. -/
theorem hexValue_lt (c : Char) (n : Nat) (h : hexValue c = some n) : n < 16 := by
  unfold hexValue at h
  repeat' split at h
  all_goals (cases h; try omega)

/-- The loop of `bytesOfHex` keeps the bytes it already has and appends, for the `j`-th pair of characters, the byte
    `digit hi * 16 + digit lo`. -/
private theorem go_values (digit : Char → Option UInt8) (cs : List Char) (acc r : ByteArray)
    (h : bytesOfHex.go digit cs acc = some r) :
    (∀ i, i < acc.size → r.data[i]? = acc.data[i]?) ∧
    ∀ j, acc.size + j < r.size → ∃ hi lo a b, cs[2 * j]? = some hi ∧ cs[2 * j + 1]? = some lo ∧
      digit hi = some a ∧ digit lo = some b ∧ r.data[acc.size + j]? = some (a * 16 + b) := by
  fun_induction bytesOfHex.go digit cs acc with
  | case1 hi lo rest acc ih =>
    rcases hh : digit hi with _ | a
    · simp [hh] at h
    · rcases hl : digit lo with _ | b
      · simp [hh, hl] at h
      · simp only [hh, hl, Option.bind_eq_bind, Option.bind_some] at h
        obtain ⟨hpre, hpost⟩ := ih a b h
        simp only [ByteArray.size_push, ByteArray.data_push] at hpre hpost
        have hsz : acc.data.size = acc.size := rfl
        refine ⟨?_, ?_⟩
        · intro i hi'
          rw [hpre i (by omega), Array.getElem?_push, hsz]
          simp [Nat.ne_of_lt hi']
        · intro j hj
          cases j with
          | zero =>
            refine ⟨hi, lo, a, b, rfl, rfl, hh, hl, ?_⟩
            rw [Nat.add_zero, hpre acc.size (by omega), Array.getElem?_push]
            simp [hsz]
          | succ k =>
            obtain ⟨hi2, lo2, a2, b2, h1, h2, h3, h4, h5⟩ := hpost k (by omega)
            refine ⟨hi2, lo2, a2, b2, ?_, ?_, h3, h4, ?_⟩
            · rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]; simpa using h1
            · rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by omega]; simpa using h2
            · rw [show acc.size + (k + 1) = acc.size + 1 + k by omega]; exact h5
  | case2 t acc hne =>
    cases h
    exact ⟨fun _ _ => rfl, fun j hj => by omega⟩

/-- The digit function inside `bytesOfHex` is `hexValue`. -/
private theorem digit_eq_hexValue (c : Char) :
    (if ('0' ≤ c && c ≤ '9') = true then some (c.toNat - '0'.toNat).toUInt8
      else if ('a' ≤ c && c ≤ 'f') = true then some (c.toNat - 'a'.toNat + 10).toUInt8
      else if ('A' ≤ c && c ≤ 'F') = true then some (c.toNat - 'A'.toNat + 10).toUInt8
      else none) = (hexValue c).map Nat.toUInt8 := by
  have e : ∀ a b : Char, (decide (a ≤ b) = true) = (a.toNat ≤ b.toNat) := by
    intro a b
    rw [decide_eq_true_eq]; exact propext (Iff.trans Char.le_def UInt32.le_iff_toNat_le)
  unfold hexValue
  simp only [Bool.and_eq_true, e]
  have h0 : '0'.toNat = 48 := rfl
  have h9 : '9'.toNat = 57 := rfl
  have ha : 'a'.toNat = 97 := rfl
  have hf : 'f'.toNat = 102 := rfl
  have hA : 'A'.toNat = 65 := rfl
  have hF : 'F'.toNat = 70 := rfl
  simp only [h0, h9, ha, hf, hA, hF]
  repeat' split
  all_goals first
    | rfl
    | (simp only [Option.map_some, Option.some.injEq]; congr 1; omega)

/-- The bytes of a successful `bytesOfHex`: byte `i` is `16 * hi + lo`, where `hi` and `lo` are the values
    (`hexValue`) of the characters at positions `2 * i` and `2 * i + 1` of the input. With `bytesOfHex_size` this
    determines the result: it is the big-endian reading of the hex text, and upper and lower case give the same
    bytes. -/
theorem bytesOfHex_values (s : String) (b : ByteArray) (h : bytesOfHex s = some b) (i : Nat) (hi : i < b.size) :
    ∃ c d x y, s.toList[2 * i]? = some c ∧ s.toList[2 * i + 1]? = some d ∧
      hexValue c = some x ∧ hexValue d = some y ∧ (b.data[i]?).map UInt8.toNat = some (16 * x + y) := by
  unfold bytesOfHex at h
  dsimp only at h
  split at h
  · have hfun : (fun c : Char =>
        if ('0' ≤ c && c ≤ '9') = true then some (c.toNat - '0'.toNat).toUInt8
        else if ('a' ≤ c && c ≤ 'f') = true then some (c.toNat - 'a'.toNat + 10).toUInt8
        else if ('A' ≤ c && c ≤ 'F') = true then some (c.toNat - 'A'.toNat + 10).toUInt8
        else none) = fun c => (hexValue c).map Nat.toUInt8 := funext digit_eq_hexValue
    rw [hfun] at h
    obtain ⟨c, d, a, e, h1, h2, h3, h4, h5⟩ := (go_values _ _ _ _ h).2 i (by simpa using hi)
    rcases hx : hexValue c with _ | x
    · simp [hx] at h3
    · rcases hy : hexValue d with _ | y
      · simp [hy] at h4
      · simp only [hx, hy, Option.map_some, Option.some.injEq] at h3 h4
        refine ⟨c, d, x, y, h1, h2, hx, hy, ?_⟩
        have hx' := hexValue_lt _ _ hx
        have hy' := hexValue_lt _ _ hy
        simp only [ByteArray.size_empty, Nat.zero_add] at h5
        rw [h5, ← h3, ← h4]
        simp
        omega
  · simp at h

/-- The loop of `bytesOfHex` on an even number of characters returns a result exactly when `digit` has a value for
    every character. -/
private theorem go_some_iff (digit : Char → Option UInt8) (cs : List Char) (acc : ByteArray)
    (he : cs.length % 2 = 0) :
    (bytesOfHex.go digit cs acc).isSome = true ↔ ∀ c ∈ cs, (digit c).isSome = true := by
  fun_induction bytesOfHex.go digit cs acc with
  | case1 hi lo rest acc ih =>
    have he' : rest.length % 2 = 0 := by
      simp only [List.length_cons] at he
      omega
    rcases hh : digit hi with _ | a
    · simp [hh]
    · rcases hl : digit lo with _ | b
      · simp [hh, hl]
      · simp only [Option.bind_eq_bind, Option.bind_some]
        rw [ih a b he']
        simp [hh, hl]
  | case2 t acc hne =>
    rcases t with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp
    · simp at he
    · exact (hne a b rest rfl).elim

/-- The texts `bytesOfHex` decodes: it returns a result exactly when the text has an even number of characters and
    every character has a `hexValue`. The result itself is given by `bytesOfHex_size` and `bytesOfHex_values`. -/
theorem bytesOfHex_some_iff (s : String) :
    (∃ b, bytesOfHex s = some b) ↔ s.length % 2 = 0 ∧ ∀ c ∈ s.toList, ∃ n, hexValue c = some n := by
  have hlen : s.toList.length = s.length := String.length_toList
  rw [← Option.isSome_iff_exists]
  unfold bytesOfHex
  dsimp only
  split
  · rename_i he
    simp only [beq_iff_eq] at he
    have hfun : (fun c : Char =>
        if ('0' ≤ c && c ≤ '9') = true then some (c.toNat - '0'.toNat).toUInt8
        else if ('a' ≤ c && c ≤ 'f') = true then some (c.toNat - 'a'.toNat + 10).toUInt8
        else if ('A' ≤ c && c ≤ 'F') = true then some (c.toNat - 'A'.toNat + 10).toUInt8
        else none) = fun c => (hexValue c).map Nat.toUInt8 := funext digit_eq_hexValue
    rw [hfun]
    refine (go_some_iff _ _ _ he).trans ?_
    simp only [Option.isSome_map, Option.isSome_iff_exists]
    rw [← hlen]
    exact ⟨fun h => ⟨he, h⟩, fun h => h.2⟩
  · rename_i he
    simp only [beq_iff_eq] at he
    rw [← hlen]
    simp [he]

/-- The `v1` values `tagsOf` decodes: it returns tags exactly when every value has 64 characters and every character
    of every value has a `hexValue`. The tags themselves are given by `tagsOf_eq_some`. -/
theorem tagsOf_some_iff (vs : List (List Char)) :
    (∃ tags, tagsOf vs = some tags) ↔ ∀ v ∈ vs, v.length = 64 ∧ ∀ c ∈ v, ∃ n, hexValue c = some n := by
  induction vs with
  | nil => simp [tagsOf]
  | cons v vs ih =>
    have hb : (∃ b, bytesOfHex (String.ofList v) = some b) ↔
        v.length % 2 = 0 ∧ ∀ c ∈ v, ∃ n, hexValue c = some n := by
      simpa using bytesOfHex_some_iff (String.ofList v)
    unfold tagsOf
    by_cases hl : v.length = 64
    · have hb' : (∃ b, bytesOfHex (String.ofList v) = some b) ↔ ∀ c ∈ v, ∃ n, hexValue c = some n := by
        rw [hb, hl]
        simp
      simp only [hl, ↓reduceIte, List.forall_mem_cons, true_and]
      rw [← ih, ← hb']
      cases bytesOfHex (String.ofList v) <;> cases tagsOf vs <;> simp
    · simp [hl]

/-- Reading decimal digits one by one stays below the next power of ten. -/
private theorem ofDigitChars_lt (l : List Char) (init : Nat) (hl : ∀ c ∈ l, c.isDigit = true) :
    Nat.ofDigitChars 10 l init + 1 ≤ 10 ^ l.length * (init + 1) := by
  induction l generalizing init with
  | nil => simp [Nat.ofDigitChars_nil]
  | cons c cs ih =>
    rw [Nat.ofDigitChars_cons]
    have hc := hl c List.mem_cons_self
    have := ih (10 * init + (c.toNat - '0'.toNat)) (fun d hd => hl d (List.mem_cons_of_mem _ hd))
    have hd : c.toNat - '0'.toNat ≤ 9 := by
      have h0 : '0'.toNat = 48 := rfl
      simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le] at hc
      have h9 : c.toNat ≤ 57 := hc.2
      omega
    rw [List.length_cons, Nat.pow_succ]
    calc Nat.ofDigitChars 10 cs (10 * init + (c.toNat - '0'.toNat)) + 1
        ≤ 10 ^ cs.length * (10 * init + (c.toNat - '0'.toNat) + 1) := this
      _ ≤ 10 ^ cs.length * (10 * (init + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 10 ^ cs.length * 10 * (init + 1) := by rw [Nat.mul_assoc]

/-- The time the actual `parseStripeV1` returns is below `10 ^ 12` (the parser accepts at most 12 digits for `t`).
    That the time is the value of the header's `t` item is `parseStripeV1_eq_some`. -/
theorem parseStripeV1_time (value : String) (t : Nat) (tags : List ByteArray)
    (h : parseStripeV1 value = some (t, tags)) : t < 10 ^ 12 := by
  obtain ⟨v, _, _, hlen, hd, rfl, _⟩ := (parseStripeV1_eq_some _ _ _).mp h
  have := ofDigitChars_lt v 0 hd
  have hp : 10 ^ v.length ≤ 10 ^ 12 := Nat.pow_le_pow_right (by omega) hlen
  omega

/-- For an accepted verdict of the actual `verifyAt`, the signed time that was compared with the clock and written into
    the signed payload is below `10 ^ 12`. -/
theorem verifyAt_accepted_time (r : Route) (tolerance : Nat) (method : Std.Http.Method)
    (headers : Std.Http.Headers) (body : String) (now : Int) (id : String) (w w' : Void IO.RealWorld)
    (h : verifyAt r tolerance method headers body now w = .ok (.accepted id) w') :
    ∃ (t : Nat) (tag : ByteArray), t < 10 ^ 12 ∧ (now - (t : Int)).natAbs ≤ tolerance ∧ ∃ wa wb,
      Libcrypto.Hmac.verify .sha256 r.secret (toString t ++ "." ++ body).toUTF8 tag wa = .ok true wb := by
  obtain ⟨_, _, t, tags, _, hp, ht, ⟨tag, _, wa, wb, hv⟩, _⟩ :=
    verifyAt_accepted r tolerance method headers body now id w w' h
  exact ⟨t, tag, parseStripeV1_time _ _ _ hp, ht, wa, wb, hv⟩

/-- For an accepted verdict of the actual `verifyAt`, the signed time and the matching tag are items written in the
    request's single `stripe-signature` header: the time is the decimal value of the digits `v` of the header's only `t`
    item, and the tag for which libcrypto's `Hmac.verify` returned `true` is the `bytesOfHex` decoding of the value of
    one of the header's `v1` items (a piece between the header's commas). Normal termination is the only premise. -/
theorem verifyAt_accepted_items (r : Route) (tolerance : Nat) (method : Std.Http.Method)
    (headers : Std.Http.Headers) (body : String) (now : Int) (id : String) (w w' : Void IO.RealWorld)
    (h : verifyAt r tolerance method headers body now w = .ok (.accepted id) w') :
    ∃ header v piece hex tag,
      headerValues headers "stripe-signature" = [header] ∧
      (header.toList.splitOn ',').filterMap (fieldOf ['t']) = [v] ∧ (∀ c ∈ v, c.isDigit = true) ∧
      piece ∈ header.toList.splitOn ',' ∧ fieldOf ['v', '1'] piece = some hex ∧
      bytesOfHex (String.ofList hex) = some tag ∧
      ∃ wa wb, Libcrypto.Hmac.verify .sha256 r.secret
        (toString (Nat.ofDigitChars 10 v 0) ++ "." ++ body).toUTF8 tag wa = .ok true wb := by
  obtain ⟨_, header, t, tags, hh, hp, _, ⟨tag, htag, wa, wb, hv⟩, _⟩ :=
    verifyAt_accepted r tolerance method headers body now id w w' h
  obtain ⟨v, hvt, _, _, hd, rfl, _, hf⟩ := (parseStripeV1_eq_some _ _ _).mp hp
  obtain ⟨hex, hmem, _, hb⟩ := forall₂_mem_right hf tag htag
  obtain ⟨piece, hpiece, hfield⟩ := List.mem_filterMap.mp hmem
  exact ⟨header, v, piece, hex, tag, hh, hvt, hd, hpiece, hfield, hb, wa, wb, hv⟩

/-- A decimal digit's code point is between `0` and `9`. -/
private theorem digit_bounds (c : Char) (h : c.isDigit = true) : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le] at h
  exact h

private theorem char_of_toNat (c d : Char) (h : c.toNat = d.toNat) : c = d :=
  Char.ext (UInt32.toNat_inj.mp h)

/-- Writing the value of a decimal digit gives the digit back. -/
private theorem digitChar_digit (c : Char) (h : c.isDigit = true) : Nat.digitChar (c.toNat - '0'.toNat) = c := by
  have hb := digit_bounds c h
  have h0 : '0'.toNat = 48 := rfl
  rw [h0]
  apply char_of_toNat
  have : c.toNat = 48 ∨ c.toNat = 49 ∨ c.toNat = 50 ∨ c.toNat = 51 ∨ c.toNat = 52 ∨ c.toNat = 53 ∨ c.toNat = 54 ∨
      c.toNat = 55 ∨ c.toNat = 56 ∨ c.toNat = 57 := by omega
  rcases this with e | e | e | e | e | e | e | e | e | e <;> rw [e] <;> rfl

/-- Reading more decimal digits after a positive number, then writing the result, appends those digits. -/
private theorem toDigits_ofDigitChars_pos (l : List Char) (m : Nat) (hl : ∀ c ∈ l, c.isDigit = true) (hm : 0 < m) :
    Nat.toDigits 10 (Nat.ofDigitChars 10 l m) = Nat.toDigits 10 m ++ l := by
  induction l generalizing m with
  | nil => simp [Nat.ofDigitChars_nil]
  | cons c cs ih =>
    have hc := hl c List.mem_cons_self
    have hb := digit_bounds c hc
    have h0 : '0'.toNat = 48 := rfl
    rw [Nat.ofDigitChars_cons, ih _ (fun d hd => hl d (List.mem_cons_of_mem _ hd)) (by omega),
      Nat.toDigits_eq_ite (by omega) (n := 10 * m + _)]
    have hlt : ¬ (10 * m + (c.toNat - '0'.toNat) < 10) := by omega
    have hdiv : (10 * m + (c.toNat - '0'.toNat)) / 10 = m := by omega
    have hmod : (10 * m + (c.toNat - '0'.toNat)) % 10 = c.toNat - '0'.toNat := by omega
    simp only [hlt, ↓reduceIte, hdiv, hmod, digitChar_digit c hc, List.append_assoc, List.singleton_append]

/-- The time text of the signed payload. `verifyAt` writes the parsed time back as decimal text (`toString t`); when the
    digits `v` of the header's `t` item have no leading zero (they are `0`, or begin with another digit), that text is
    exactly those digits. The case of digits with a leading zero is not stated. -/
theorem timeText_eq (v : List Char) (hd : ∀ c ∈ v, c.isDigit = true)
    (hz : v = ['0'] ∨ ∃ c cs, v = c :: cs ∧ c ≠ '0') :
    toString (Nat.ofDigitChars 10 v 0) = String.ofList v := by
  apply String.ext
  change (Nat.repr _).toList = _
  rw [Nat.toList_repr, String.toList_ofList]
  rcases hz with rfl | ⟨c, cs, rfl, hc⟩
  · rfl
  · have hcd := hd c List.mem_cons_self
    have hb := digit_bounds c hcd
    have h0 : '0'.toNat = 48 := rfl
    have hpos : 0 < c.toNat - '0'.toNat := by
      rcases Nat.eq_or_lt_of_le hb.1 with e | e
      · exact (hc (char_of_toNat c '0' e.symm)).elim
      · omega
    rw [Nat.ofDigitChars_cons, Nat.mul_zero, Nat.zero_add,
      toDigits_ofDigitChars_pos cs _ (fun d hd' => hd d (List.mem_cons_of_mem _ hd')) hpos,
      Nat.toDigits_eq_ite (by omega)]
    have : c.toNat - '0'.toNat < 10 := by omega
    simp only [this, ↓reduceIte, digitChar_digit c hcd, List.singleton_append]

/-- The bytes of the signed payload of `verifyAt`: the UTF-8 of the time text, one `.`, and the UTF-8 of the body. -/
theorem payload_bytes (t : Nat) (body : String) :
    (toString t ++ "." ++ body).toUTF8 = (toString t).toUTF8 ++ ".".toUTF8 ++ body.toUTF8 := by
  simp only [String.toUTF8_eq_toByteArray, String.toByteArray_append]

/-- A text decoded from bytes by the standard library's strict `String.fromUTF8?` (the decoding
    `Std.Http.Body.Stream.readAll` applies to a request body read as a `String`) has exactly those bytes as its UTF-8.
    So the body part of the signed payload is the received bytes whenever the body text came from that decoding. -/
theorem body_bytes (raw : ByteArray) (body : String) (h : String.fromUTF8? raw = some body) : body.toUTF8 = raw := by
  unfold String.fromUTF8? at h
  split at h
  · cases h; rfl
  · cases h

/-- For an accepted verdict of the actual `verifyAt`, the bytes that libcrypto's `Hmac.verify` accepted a tag for: the
    UTF-8 of the decimal text of the value of the header's only `t` item, one `.`, and — for any bytes `raw` that decode
    (`String.fromUTF8?`) to the body text — exactly `raw`. When the digits of the `t` item have no leading zero, the
    time text is those digits themselves. The premises are normal termination and the decoding of `raw`. Not included:
    that the body text handed to `verifyAt` was decoded from the bytes the client sent (the standard library's
    `readAll`, whose internals are not proved). -/
theorem verifyAt_accepted_payload (r : Route) (tolerance : Nat) (method : Std.Http.Method)
    (headers : Std.Http.Headers) (body : String) (now : Int) (id : String) (w w' : Void IO.RealWorld)
    (h : verifyAt r tolerance method headers body now w = .ok (.accepted id) w')
    (raw : ByteArray) (hraw : String.fromUTF8? raw = some body) :
    ∃ header v tag,
      headerValues headers "stripe-signature" = [header] ∧
      (header.toList.splitOn ',').filterMap (fieldOf ['t']) = [v] ∧
      (∃ wa wb, Libcrypto.Hmac.verify .sha256 r.secret
        ((toString (Nat.ofDigitChars 10 v 0)).toUTF8 ++ ".".toUTF8 ++ raw) tag wa = .ok true wb) ∧
      ((v = ['0'] ∨ ∃ c cs, v = c :: cs ∧ c ≠ '0') → toString (Nat.ofDigitChars 10 v 0) = String.ofList v) := by
  obtain ⟨header, v, _, _, tag, hh, hvt, hd, _, _, _, wa, wb, hv⟩ :=
    verifyAt_accepted_items r tolerance method headers body now id w w' h
  rw [payload_bytes, body_bytes raw body hraw] at hv
  exact ⟨header, v, tag, hh, hvt, ⟨wa, wb, hv⟩, timeText_eq v hd⟩

/-- What a found route is: `Config.routeOf` returns the first route of the configuration whose path is the request's
    path. The routes before it have other paths. -/
theorem Config.routeOf_some (c : Config) (path : String) (r : Route) (h : c.routeOf path = some r) :
    r.path = path ∧ ∃ before after, c.routes = before ++ r :: after ∧ ∀ x ∈ before, x.path ≠ path := by
  unfold Config.routeOf at h
  obtain ⟨hp, before, after, hl, hb⟩ := List.find?_eq_some_iff_append.mp h
  refine ⟨by simpa using hp, before, after, hl, ?_⟩
  intro x hx
  simpa using hb x hx

/-- A path is not a receiving path exactly when no route of the configuration has it. -/
theorem Config.routeOf_none (c : Config) (path : String) :
    c.routeOf path = none ↔ ∀ r ∈ c.routes, r.path ≠ path := by
  unfold Config.routeOf
  simp [List.find?_eq_none]

/-- A route with the request's path makes `Config.routeOf` return a route (the first such one). -/
theorem Config.routeOf_of_mem (c : Config) (path : String) (r : Route) (hr : r ∈ c.routes) (hp : r.path = path) :
    ∃ r', c.routeOf path = some r' := by
  cases h : c.routeOf path with
  | some r' => exact ⟨r', rfl⟩
  | none => exact absurd hp ((Config.routeOf_none c path).mp h r hr)

/-- The place a notification ID declared in a header is read from, exactly: `eventIdOf` returns `id` for a header
    declaration exactly when `headerValues` has a single value for that name, `id` is that value without the
    surrounding ASCII whitespace (`String.trimAscii`), and `id` is non-empty, at most 256 characters and without NUL.
    Not stated: what `headerValues` returns for a request (the standard library's header table). -/
theorem eventIdOf_header (name : String) (headers : Std.Http.Headers) (body id : String) :
    eventIdOf (.header name) headers body = some id ↔
      ∃ v, headerValues headers name = [v] ∧ id = v.trimAscii.toString ∧
        id.isEmpty = false ∧ id.length ≤ 256 ∧ id.contains '\x00' = false := by
  unfold eventIdOf
  dsimp only
  constructor
  · intro h
    split at h
    · rename_i v hv
      split at h
      · rename_i hok
        cases h
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
        exact ⟨v, hv, rfl, hok.1.1, hok.1.2, hok.2⟩
      · cases h
    · cases h
  · rintro ⟨v, hv, rfl, h1, h2, h3⟩
    rw [hv]
    simp only [h1, h3, Bool.not_false, Bool.and_true, decide_eq_true_eq.mpr h2, ite_true]

/-- The place a notification ID declared in the body is read from, exactly: `eventIdOf` returns `id` for a body
    declaration exactly when `Json.parse` reads the body and the value it holds under the declared key
    (`Json.get?`: the value of an object's member with that key, nothing for a value that is not an object) is either
    the string `id` (non-empty, at most 256 characters, without NUL) or a number that denotes an integer whose decimal
    text is `id` (`JsonNumber.toInt?_eq_some` says which numbers denote which integer). Which texts `Json.parse` reads
    as which value is `Json.parse_ok_iff`. -/
theorem eventIdOf_body (key : String) (headers : Std.Http.Headers) (body id : String) :
    eventIdOf (.body key) headers body = some id ↔
      ∃ json, Json.parse body = .ok json ∧
        ((json.get? key = some (.str id) ∧ id.isEmpty = false ∧ id.length ≤ 256 ∧ id.contains '\x00' = false) ∨
          ∃ n i, json.get? key = some (.num n) ∧ n.toInt? = some i ∧ id = toString i) := by
  unfold eventIdOf
  dsimp only
  constructor
  · intro h
    split at h
    · rename_i json hk
      split at h
      · rename_i s hs
        split at h
        · rename_i hok
          cases h
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
          exact ⟨json, hk, .inl ⟨hs, hok.1.1, hok.1.2, hok.2⟩⟩
        · cases h
      · rename_i n hn
        rcases Option.map_eq_some_iff.mp h with ⟨i, hi, rfl⟩
        exact ⟨json, hk, .inr ⟨n, i, hn, hi, rfl⟩⟩
      · cases h
    · cases h
  · rintro ⟨json, hk, ⟨hs, h1, h2, h3⟩ | ⟨n, i, hn, hi, rfl⟩⟩
    · rw [hk]
      simp only [hs, h1, h3, Bool.not_false, Bool.and_true, decide_eq_true_eq.mpr h2, ite_true]
    · rw [hk]
      simp only [hn, hi, Option.map_some]

/-- Everything of a loaded route except the secret comes from the declarations: the routes `Config.load` builds have,
    in order, the name of each destination that declares receiving and the path, scheme and notification-ID location
    of its declaration. -/
theorem Loaded.declared {destinations : List (String × Db.Destination)} {routes : List Route}
    (h : Loaded destinations routes) :
    routes.map (fun r => (r.name, r.path, r.scheme, r.event)) =
      destinations.filterMap (fun x => x.2.receive.map fun r => (x.1, r.path, r.scheme, r.event)) := by
  induction h with
  | nil => rfl
  | skip hn _ ih => simpa [List.filterMap_cons, hn] using ih
  | take hr _ _ _ ih => simpa [List.filterMap_cons, hr, routeFor] using ih

/-- The paths of the loaded routes are the declared receiving paths, in the order of the declarations. -/
theorem Loaded.paths {destinations : List (String × Db.Destination)} {routes : List Route}
    (h : Loaded destinations routes) :
    routes.map (·.path) = (destinations.filterMap (·.2.receive)).map (·.path) := by
  induction h with
  | nil => rfl
  | skip hn _ ih => simpa [List.filterMap_cons, hn] using ih
  | take hr _ _ _ ih => simpa [List.filterMap_cons, hr, routeFor] using ih

/-- If no two receiving declarations have the same path, no two loaded routes have the same path. -/
theorem Loaded.pairwise_path {destinations : List (String × Db.Destination)} {routes : List Route}
    (h : Loaded destinations routes)
    (hd : (destinations.filterMap (·.2.receive)).Pairwise (fun a b => a.path ≠ b.path)) :
    routes.Pairwise (fun a b => a.path ≠ b.path) := by
  have h1 : (routes.map (·.path)).Pairwise (· ≠ ·) := by
    rw [h.paths]; exact List.pairwise_map.mpr hd
  exact List.pairwise_map.mp h1

/-- With pairwise different paths, the route found for a path is the only route with that path: `Config.routeOf`
    returns `r` exactly when `r` is a route of the configuration whose path is the request's path. -/
theorem Config.routeOf_unique (c : Config) (hp : c.routes.Pairwise (fun a b => a.path ≠ b.path))
    (path : String) (r : Route) :
    c.routeOf path = some r ↔ r ∈ c.routes ∧ r.path = path := by
  constructor
  · intro h
    obtain ⟨hpath, before, after, hl, _⟩ := Config.routeOf_some c path r h
    exact ⟨by rw [hl]; simp, hpath⟩
  · rintro ⟨hr, rfl⟩
    unfold Config.routeOf
    generalize c.routes = l at hp hr
    induction l with
    | nil => cases hr
    | cons x rest ih =>
      obtain ⟨hx, hrest⟩ := List.pairwise_cons.mp hp
      rcases List.mem_cons.mp hr with rfl | hr
      · simp
      · have hne : (x.path == r.path) = false := by simpa using hx r hr
        rw [List.find?_cons, hne]
        exact ih hrest hr

/-- The found route under the build-time condition: if the actual `Config.load` terminates normally on destinations
    whose receiving declarations have pairwise different paths, `Config.routeOf` returns `r` exactly when `r` is a
    loaded route with the request's path, and at most one route has it. -/
theorem Config.load_routeOf (destinations : List (String × Db.Destination)) (w w' : Void IO.RealWorld) (config : Config)
    (h : Config.load destinations w = .ok config w')
    (hd : (destinations.filterMap (·.2.receive)).Pairwise (fun a b => a.path ≠ b.path))
    (path : String) (r : Route) :
    config.routeOf path = some r ↔ r ∈ config.routes ∧ r.path = path :=
  Config.routeOf_unique config ((Config.load_success destinations w w' config h).1.pairwise_path hd) path r

/-- The found route for a parsed schema, without the premise about the paths: if `CedarSchema.parse` returns a schema
    and the actual `Config.load` terminates normally on that schema's destinations, `Config.routeOf` returns `r`
    exactly when `r` is a loaded route with the request's path. The premise of `Config.load_routeOf` is
    `CedarSchema.parse_receivePaths`. -/
theorem Config.load_routeOf_of_parse (source : String) (schema : Authz.Schema) (w w' : Void IO.RealWorld)
    (config : Config) (hs : CedarSchema.parse source = .ok schema)
    (h : Config.load schema.destinations w = .ok config w') (path : String) (r : Route) :
    config.routeOf path = some r ↔ r ∈ config.routes ∧ r.path = path :=
  Config.load_routeOf schema.destinations w w' config h (CedarSchema.parse_receivePaths source schema hs) path r

/-- No route at the two health paths, for a parsed schema: if `CedarSchema.parse` returns a schema and the actual
    `Config.load` terminates normally on that schema's destinations, `CedarSchema.validReceivePath` accepts the path
    of every loaded route (`CedarSchema.parse_receiveValid`; a route's path is its declaration's, `Loaded.paths`), and
    so `Config.routeOf` finds no route for `/health` and none for `/health/ready`. -/
theorem Config.load_health_of_parse (source : String) (schema : Authz.Schema) (w w' : Void IO.RealWorld)
    (config : Config) (hs : CedarSchema.parse source = .ok schema)
    (h : Config.load schema.destinations w = .ok config w') :
    (∀ r ∈ config.routes, CedarSchema.validReceivePath r.path = true) ∧
      config.routeOf "/health" = none ∧ config.routeOf "/health/ready" = none := by
  have hv : ∀ r ∈ config.routes, CedarSchema.validReceivePath r.path = true := by
    intro r hr
    have hm : r.path ∈ config.routes.map (·.path) := List.mem_map.mpr ⟨r, hr, rfl⟩
    rw [(Config.load_success schema.destinations w w' config h).1.paths] at hm
    obtain ⟨d, hd, hp⟩ := List.mem_map.mp hm
    obtain ⟨x, hx, hxd⟩ := List.mem_filterMap.mp hd
    rw [← hp]
    exact CedarSchema.parse_receiveValid source schema hs x hx d hxd
  refine ⟨hv, (Config.routeOf_none _ _).mpr fun r hr => ?_, (Config.routeOf_none _ _).mpr fun r hr => ?_⟩
  · exact (CedarSchema.validReceivePath_ne_health _ (hv r hr)).1
  · exact (CedarSchema.validReceivePath_ne_health _ (hv r hr)).2

/-- The names of the loaded routes are names of destinations that declare receiving (`Loaded.declared`, read for one
    route). -/
theorem Loaded.name_mem {destinations : List (String × Db.Destination)} {routes : List Route}
    (h : Loaded destinations routes) (r : Route) (hr : r ∈ routes) :
    ∃ x ∈ destinations, x.1 = r.name ∧ x.2.receive.isSome = true := by
  have hm : (r.name, r.path, r.scheme, r.event) ∈ routes.map (fun r => (r.name, r.path, r.scheme, r.event)) :=
    List.mem_map.mpr ⟨r, hr, rfl⟩
  rw [h.declared] at hm
  obtain ⟨x, hx, hxr⟩ := List.mem_filterMap.mp hm
  cases hrec : x.2.receive with
  | none => simp [hrec] at hxr
  | some d =>
    simp only [hrec, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hxr
    exact ⟨x, hx, hxr.1, by simp [hrec]⟩

/-- No receiving route has a reserved name, for a parsed schema: if `CedarSchema.parse` returns a schema and the
    actual `Config.load` terminates normally on that schema's destinations, the name of every loaded route is neither
    `Anonymous` nor `Service` (`CedarSchema.parse_unreserved`; a route's name is its declaration's, `Loaded.declared`),
    and so the principal of the route (`Route.principal`) is not the service principal `Authz.Principal.service id`
    for any `id`, and its entity type is neither `Authz.serviceType` nor `Authz.anonymousType`. Not stated here: that
    an accepted notification is handled with `Route.principal` (`PostgresHttp.afterVerdict_accepted` with
    `PostgresHttp.dispatch_received_read_safety`), and that the schema a running server holds is the value
    `CedarSchema.parse` returned for the approved source (the build-time command embeds it; no theorem). -/
theorem Config.load_unreserved_of_parse (source : String) (schema : Authz.Schema) (w w' : Void IO.RealWorld)
    (config : Config) (hs : CedarSchema.parse source = .ok schema)
    (h : Config.load schema.destinations w = .ok config w') :
    ∀ r ∈ config.routes, r.name ≠ "Anonymous" ∧ r.name ≠ "Service" ∧
      (∀ id, r.principal ≠ Authz.Principal.service id) ∧
      r.principal.uid.ty ≠ Authz.serviceType ∧ r.principal.uid.ty ≠ Authz.anonymousType := by
  intro r hr
  obtain ⟨x, hx, hname, -⟩ := (Config.load_success schema.destinations w w' config h).1.name_mem r hr
  have hres := (CedarSchema.isReserved_nil_eq_false x.1).mp (CedarSchema.parse_unreserved source schema hs x hx)
  rw [hname] at hres
  refine ⟨hres.1, hres.2, fun id hp => ?_, fun hp => ?_, fun hp => ?_⟩
  · simp only [Route.principal, Authz.Principal.service, Authz.serviceType, Authz.Principal.user.injEq,
      Cedar.Spec.EntityUID.mk.injEq, Cedar.Spec.Name.mk.injEq] at hp
    exact hres.2 hp.1.1
  · simp only [Route.principal, Authz.Principal.uid, Authz.serviceType, Cedar.Spec.Name.mk.injEq] at hp
    exact hres.2 hp.1
  · simp only [Route.principal, Authz.Principal.uid, Authz.anonymousType, Cedar.Spec.Name.mk.injEq] at hp
    exact hres.1 hp.1

end Nyxis.Internal.Receive
