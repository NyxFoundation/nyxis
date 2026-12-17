import Nyxis.Approved
import Nyxis.Internal.PostgresHttp
import Nyxis.Internal.JwksFetch
import Nyxis.Internal.Jobs
import Nyxis.Internal.Outbox
import Nyxis.Internal.AppliedGuard
import Nyxis.Internal.Startup
import Nyxis.Internal.RequestLog

/-! Real startup (Assumptions 1 and 3). The theorems below state the order of its steps and what the mounted layers do;
what `Http.serve` and the started threads do is outside them. Import this only from the startup code, after the application audit.
The authorization inputs are built only from the declaration, and there is no argument accepting an arbitrary App or
verifier. Human approval of the declared sources, and the startup code's choice of that declaration, remain under Assumption 3.
-/
namespace Nyxis.Internal.ApprovedServer

/-- Deployment configuration: the declared Cedar sources, the PostgreSQL shape built from the sources (with a proof that
it matches the declaration), and the entity type given to JWT principals (with a proof that it is neither the reserved
type `Anonymous` nor the reserved type `Service` (service principal)). -/
structure Deployment where
  sources : Approved
  shape : PostgresShape.Shape
  shape_valid : PostgresShape.validateSchema shape sources.schema = .ok ()
  userType : Cedar.Spec.EntityType
  user_not_anonymous : userType ≠ Authz.anonymousType
  user_not_service : userType ≠ Authz.serviceType

variable (deployment : Deployment)

/-- Start the server. Checks once the version of curl used for fetching the JWKS (and for issuing/sending external
    effects), starts on separate threads the scheduled jobs (`jobs`; run through the same staged path at a fixed
    interval as the service principal of the `service` configuration) and the outbox's internal loop (only when the
    sources declare `async` calls; sends the `pending` rows of `_nyxis_outbox` with the interval and retries of the
    `outbox` configuration), and then mounts only the App built from the declaration. The external-effect configuration
    (`external`) is core configuration, and a `sync` effect whose kind is not configured makes the request fail (by
    the definitions; the fixed 503 at the entry) (if `async` is declared but there is no external API call
    configuration (`external.calls` is none), startup is refused after the scheduled jobs have been started
    (`Refused.outbox`; `Outbox.check_error_iff`)). The receiving routes come
    from the declared sources and
    their secrets from the environment (`Receive.Config.load`; a missing secret refuses startup naming only the
    variable), and startup is refused if the JWT user type is one of the receiving services' types. Before anything is
    started, `AppliedGuard.start` checks that the database's recorded sources parse to the declared schema and policies.
    Other sources, missing history or unreadable history refuse startup. If no connection opens, the guard starts
    unchecked and checks the sources when a connection becomes available. `AppliedGuard.wrap` checks application
    requests and, once another applied version is detected, refuses them with the fixed 503. Each transaction of a
    request, a received notification and a scheduled-job run runs `AppliedGuard.pin guard` first after its checked `BEGIN`; a
    request or notification whose transaction the pin refused because other sources were applied gets the same fixed
    503 `applied sources changed`: for an authenticated request `AppliedGuard.pin_verified_changed` (through `PostgresHttp.handleVerified`),
    for an accepted notification `AppliedGuard.pin_notified_changed` (through `PostgresHttp.handleReceiving`), each stating that the
    computation is the one `wrap` builds for `changed`, under immediate-read premises and not stating what the server library sends
    (the pieces: `PostgresRun.handleStaged_gate_changed`, `AppliedGuard.pin_request_changed`; a scheduled-job run has no
    response and discards it as it discards any failure). `GET /health` passes
    without a check, `GET /health/ready` is answered by the guard, and OPTIONS is answered by CORS. Outside every other layer,
    `RequestLog.wrap` hands, by its definition, at most one fixed-class line per request (method,
    the name read back from the line's reference, which by the definitions of the layers (not by a theorem;
    `layers_note`) only `PostgresHttp.noting` sets, to `PostgresHttp.actionName` of the request, status,
    milliseconds, an ID drawn for the line) to `Log.emit` (exactly one unless the read of
    the random source for the line's ID fails; `logged_result`, under an immediate body read); both authenticated backends hand that name
    (`PostgresHttp.actionName`, and nothing else) to the request's `note` before they run (`PostgresHttp.noting`). -/
def serve (port : UInt16) (conninfo issuer : String) (router : Http.Router) (cors : Cors.Config := {})
    (external : ExternalSend.Config := {}) (jobs : List Runtime.Job := []) (service : Option Jobs.Config := none)
    (outbox : Outbox.Config := {}) : IO Unit := do
  JwksFetch.requireCurl
  let receive ← Receive.Config.load deployment.sources.schema.destinations
  if receive.principalTypes.contains deployment.userType then
    Log.refuse .userTypeReceiving
  let guard ← AppliedGuard.start conninfo deployment.sources
  Jobs.start (AppliedGuard.pin guard) conninfo (deployment.sources.app router jobs) deployment.shape external service
  Outbox.start conninfo deployment.sources.schema external.calls outbox
  Http.serve port (Std.Http.Server.Handler.ofFn
    (RequestLog.wrap fun note => Cors.wrap cors (AppliedGuard.wrap guard (PostgresHttp.handleReceiving receive
      Generated.fresh
      (fun service eventId => PostgresHttp.noting note (deployment.sources.app router jobs)
        (PostgresRun.handleReceived (AppliedGuard.pin guard) conninfo (deployment.sources.app router jobs) deployment.shape external
          service eventId))
      (PostgresHttp.handleVerified (AppliedGuard.pin guard) conninfo (deployment.sources.app router jobs) deployment.shape
        external deployment.userType (JwksFetch.verify issuer) note))))) (Log.emit (.started port))

/-- The real serve, after checking the curl version, loading the receiving configuration from the declared sources
(refusing startup if the user type is a receiving service's type), creating the applied-sources guard
(`AppliedGuard.start`, which may start unchecked if the database cannot be connected to), starting the scheduled jobs, and starting the
outbox's internal loop (with the declared sources, the destination keys of the configuration, and the configured
outbox), registers a handler that wraps in CORS the receiving front (`handleReceiving`: requests to a declared receiving
path are verified there and continue with the service's principal; all other requests go unchanged to the next) and
behind it the handleVerified that uses the declared Cedar sources, the checked shape, the configured external effects,
the configured userType, and the production JWKS verifier for the configured issuer, with the applied-sources guard
(`AppliedGuard.wrap`) between CORS and the receiving front. OPTIONS gets a fixed response; every other request that the
guard admits (`GET /health` always) goes to the receiving front, and every non-receiving one to the same handleVerified.
Both backends are given the `note` of that request's log line (`RequestLog.wrap`), which, by the
definitions (`layers_note` states a weaker consequence: the layers depend on `note` only through its values at action
names of requests with this request's method, path, query string and selected headers), receives only the
request's action name before the backend runs
(`PostgresHttp.noting`). Scheduled jobs also flow to the same declared App
(same sources, router, and scheduled jobs). The outside-world behavior of server registration/transport and of the
internal loop is not part of this definitional equality. -/
theorem serve_handler (port : UInt16) (conninfo issuer : String) (router : Http.Router) (cors : Cors.Config)
    (external : ExternalSend.Config) (jobs : List Runtime.Job) (service : Option Jobs.Config) (outbox : Outbox.Config) :
    serve deployment port conninfo issuer router cors external jobs service outbox = (do
      JwksFetch.requireCurl
      let receive ← Receive.Config.load deployment.sources.schema.destinations
      if receive.principalTypes.contains deployment.userType then
        Log.refuse .userTypeReceiving
      let guard ← AppliedGuard.start conninfo deployment.sources
      Jobs.start (AppliedGuard.pin guard) conninfo (deployment.sources.app router jobs) deployment.shape external service
      Outbox.start conninfo deployment.sources.schema external.calls outbox
      Http.serve port (Std.Http.Server.Handler.ofFn
        (RequestLog.wrap fun note => Cors.wrap cors (AppliedGuard.wrap guard (PostgresHttp.handleReceiving receive
          Generated.fresh
          (fun service eventId => PostgresHttp.noting note (deployment.sources.app router jobs)
            (PostgresRun.handleReceived (AppliedGuard.pin guard) conninfo (deployment.sources.app router jobs) deployment.shape external
              service eventId))
          (PostgresHttp.handleVerified (AppliedGuard.pin guard) conninfo (deployment.sources.app router jobs) deployment.shape
            external deployment.userType (JwksFetch.verify issuer) note))))) (Log.emit (.started port))) := rfl

/-- The handler that `serve` mounts once the receiving configuration is loaded and the applied-sources guard is started
(the same expression as in `serve`; used to state `serve_success` and `serve_error`). -/
def mounted (conninfo issuer : String) (router : Http.Router) (cors : Cors.Config) (external : ExternalSend.Config)
    (jobs : List Runtime.Job) (receive : Receive.Config) (guard : AppliedGuard.Guard) :=
  Std.Http.Server.Handler.ofFn
    (RequestLog.wrap fun note => Cors.wrap cors (AppliedGuard.wrap guard (PostgresHttp.handleReceiving receive
      Generated.fresh
      (fun service eventId => PostgresHttp.noting note (deployment.sources.app router jobs)
        (PostgresRun.handleReceived (AppliedGuard.pin guard) conninfo (deployment.sources.app router jobs) deployment.shape external
          service eventId))
      (PostgresHttp.handleVerified (AppliedGuard.pin guard) conninfo (deployment.sources.app router jobs) deployment.shape
        external deployment.userType (JwksFetch.verify issuer) note))))

/-- Every step of `serve` before the listener completed, each starting in the IO state the one before left: the curl
check, the load of the receiving configuration `receive` from the declared destinations, the applied-sources guard
`guard`, the start of the scheduled jobs and the start of the outbox's internal loop, in this order; and the JWT user
type is not the type of a receiving service of `receive`. -/
def Prepared (conninfo : String) (router : Http.Router) (external : ExternalSend.Config) (jobs : List Runtime.Job)
    (service : Option Jobs.Config) (outbox : Outbox.Config) (receive : Receive.Config) (guard : AppliedGuard.Guard)
    (w w' : Void IO.RealWorld) : Prop :=
  ∃ w₁ w₂ w₃ w₄,
    JwksFetch.requireCurl w = .ok () w₁ ∧
    Receive.Config.load deployment.sources.schema.destinations w₁ = .ok receive w₂ ∧
    receive.principalTypes.contains deployment.userType = false ∧
    AppliedGuard.start conninfo deployment.sources w₂ = .ok guard w₃ ∧
    Jobs.start (AppliedGuard.pin guard) conninfo (deployment.sources.app router jobs) deployment.shape external service w₃ = .ok () w₄ ∧
    Outbox.start conninfo deployment.sources.schema external.calls outbox w₄ = .ok () w'

/-- `serve` stopped with the error `e` before the listener, at one step, every earlier step having completed in
consecutive IO states and no later step having run: the curl check failed (`curl`); the load of the receiving
configuration failed (`receive`); the JWT user type is the type of a receiving service, and the error is the fixed
refusal `userTypeReceiving` after the one `Log.emit` of its line (`userType`); the applied-sources guard failed to start
(`guard`; nothing has been started on another thread yet); the start of the scheduled jobs failed (`jobs`); or the start
of the outbox's internal loop failed (`outbox`; the scheduled jobs' start had completed). -/
inductive Refused (conninfo : String) (router : Http.Router) (external : ExternalSend.Config)
    (jobs : List Runtime.Job) (service : Option Jobs.Config) (outbox : Outbox.Config) :
    Void IO.RealWorld → IO.Error → Void IO.RealWorld → Prop where
  | curl {w w' : Void IO.RealWorld} {e : IO.Error} :
      JwksFetch.requireCurl w = .error e w' → Refused conninfo router external jobs service outbox w e w'
  | receive {w w₁ w' : Void IO.RealWorld} {e : IO.Error} :
      JwksFetch.requireCurl w = .ok () w₁ →
      Receive.Config.load deployment.sources.schema.destinations w₁ = .error e w' →
      Refused conninfo router external jobs service outbox w e w'
  | userType {receive : Receive.Config} {w w₁ w₂ w' : Void IO.RealWorld} :
      JwksFetch.requireCurl w = .ok () w₁ →
      Receive.Config.load deployment.sources.schema.destinations w₁ = .ok receive w₂ →
      receive.principalTypes.contains deployment.userType = true →
      Log.emit (.refused .userTypeReceiving) w₂ = .ok () w' →
      Refused conninfo router external jobs service outbox w
        (IO.userError (Log.Event.refused .userTypeReceiving).line) w'
  | guard {receive : Receive.Config} {w w₁ w₂ w' : Void IO.RealWorld} {e : IO.Error} :
      JwksFetch.requireCurl w = .ok () w₁ →
      Receive.Config.load deployment.sources.schema.destinations w₁ = .ok receive w₂ →
      receive.principalTypes.contains deployment.userType = false →
      AppliedGuard.start conninfo deployment.sources w₂ = .error e w' →
      Refused conninfo router external jobs service outbox w e w'
  | jobs {receive : Receive.Config} {guard : AppliedGuard.Guard} {w w₁ w₂ w₃ w' : Void IO.RealWorld} {e : IO.Error} :
      JwksFetch.requireCurl w = .ok () w₁ →
      Receive.Config.load deployment.sources.schema.destinations w₁ = .ok receive w₂ →
      receive.principalTypes.contains deployment.userType = false →
      AppliedGuard.start conninfo deployment.sources w₂ = .ok guard w₃ →
      Jobs.start (AppliedGuard.pin guard) conninfo (deployment.sources.app router jobs) deployment.shape external service w₃ = .error e w' →
      Refused conninfo router external jobs service outbox w e w'
  | outbox {receive : Receive.Config} {guard : AppliedGuard.Guard} {w w₁ w₂ w₃ w₄ w' : Void IO.RealWorld}
      {e : IO.Error} :
      JwksFetch.requireCurl w = .ok () w₁ →
      Receive.Config.load deployment.sources.schema.destinations w₁ = .ok receive w₂ →
      receive.principalTypes.contains deployment.userType = false →
      AppliedGuard.start conninfo deployment.sources w₂ = .ok guard w₃ →
      Jobs.start (AppliedGuard.pin guard) conninfo (deployment.sources.app router jobs) deployment.shape external service w₃ = .ok () w₄ →
      Outbox.start conninfo deployment.sources.schema external.calls outbox w₄ = .error e w' →
      Refused conninfo router external jobs service outbox w e w'

/-- A `serve` that returned normally completed every step before the listener in order (`Prepared`), and then the
actual `Http.serve` on the given port, with the handler `mounted` built from the loaded receiving configuration and the
started guard and with the one `Log.emit` of the line `started` as its callback, returned normally from the state the
last step left. What `Http.serve` does (binding, the server loop, when the callback runs, why it returns) is not
stated. -/
theorem serve_success (port : UInt16) (conninfo issuer : String) (router : Http.Router) (cors : Cors.Config)
    (external : ExternalSend.Config) (jobs : List Runtime.Job) (service : Option Jobs.Config) (outbox : Outbox.Config)
    (w w' : Void IO.RealWorld)
    (h : serve deployment port conninfo issuer router cors external jobs service outbox w = .ok () w') :
    ∃ receive guard wp, Prepared deployment conninfo router external jobs service outbox receive guard w wp ∧
      Http.serve port (mounted deployment conninfo issuer router cors external jobs receive guard)
        (Log.emit (.started port)) wp = .ok () w' := by
  unfold serve at h
  obtain ⟨u, w₁, hc, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  cases u
  obtain ⟨receive, w₂, hl, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  cases hu : receive.principalTypes.contains deployment.userType with
  | true =>
    simp only [hu, ↓reduceIte] at h
    obtain ⟨a, wn, hr, _⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
    obtain ⟨we, he⟩ := Log.refuse_result (α := Unit) .userTypeReceiving w₂
    rw [he] at hr
    cases hr
  | false =>
    simp only [hu, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨guard, w₃, hg, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
    obtain ⟨u, w₄, hj, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
    cases u
    obtain ⟨u, w₅, ho, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
    cases u
    exact ⟨receive, guard, w₅, ⟨w₁, w₂, w₃, w₄, hc, hl, hu, hg, hj, ho⟩, h⟩

/-- A `serve` that ended with an error either stopped before the listener at one step (`Refused`: nothing after
that step ran, so a refusal by the curl check, the receiving configuration, the user type or the guard happened before
any thread was started), or completed every step before the listener (`Prepared`) and the actual `Http.serve`, with the
same handler and callback as in `serve_success`, ended with that error. Why `Http.serve` fails is not stated. -/
theorem serve_error (port : UInt16) (conninfo issuer : String) (router : Http.Router) (cors : Cors.Config)
    (external : ExternalSend.Config) (jobs : List Runtime.Job) (service : Option Jobs.Config) (outbox : Outbox.Config)
    (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : serve deployment port conninfo issuer router cors external jobs service outbox w = .error e w') :
    Refused deployment conninfo router external jobs service outbox w e w' ∨
      ∃ receive guard wp, Prepared deployment conninfo router external jobs service outbox receive guard w wp ∧
        Http.serve port (mounted deployment conninfo issuer router cors external jobs receive guard)
          (Log.emit (.started port)) wp = .error e w' := by
  unfold serve at h
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with hc | ⟨u, w₁, hc, h⟩
  · exact .inl (.curl hc)
  cases u
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with hl | ⟨receive, w₂, hl, h⟩
  · exact .inl (.receive hc hl)
  cases hu : receive.principalTypes.contains deployment.userType with
  | true =>
    simp only [hu, ↓reduceIte] at h
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with hr | ⟨a, wn, hr, _⟩
    · obtain ⟨rfl, hemit⟩ := Log.refuse_error hr
      exact .inl (.userType hc hl hu hemit)
    · obtain ⟨we, he⟩ := Log.refuse_result (α := Unit) .userTypeReceiving w₂
      rw [he] at hr
      cases hr
  | false =>
    simp only [hu, Bool.false_eq_true, ↓reduceIte] at h
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with hg | ⟨guard, w₃, hg, h⟩
    · exact .inl (.guard hc hl hu hg)
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with hj | ⟨u, w₄, hj, h⟩
    · exact .inl (.jobs hc hl hu hg hj)
    cases u
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with ho | ⟨u, w₅, ho, h⟩
    · exact .inl (.outbox hc hl hu hg hj ho)
    cases u
    exact .inr ⟨receive, guard, w₅, ⟨w₁, w₂, w₃, w₄, hc, hl, hu, hg, hj, ho⟩, h⟩

/-- `serve_success` with its converse, for the actual `serve`: it returns normally at `w'` exactly when every step
before the listener completed in order (`Prepared`) and the actual `Http.serve`, with the handler `mounted` and the one
`Log.emit` of the line `started` as its callback, returned normally at `w'` from the state the last step left. The
right-hand side holds the call of `Http.serve` as an equation of the actual function; what `Http.serve` does is not
stated. -/
theorem serve_ok_iff (port : UInt16) (conninfo issuer : String) (router : Http.Router) (cors : Cors.Config)
    (external : ExternalSend.Config) (jobs : List Runtime.Job) (service : Option Jobs.Config) (outbox : Outbox.Config)
    (w w' : Void IO.RealWorld) :
    serve deployment port conninfo issuer router cors external jobs service outbox w = .ok () w' ↔
      ∃ receive guard wp, Prepared deployment conninfo router external jobs service outbox receive guard w wp ∧
        Http.serve port (mounted deployment conninfo issuer router cors external jobs receive guard)
          (Log.emit (.started port)) wp = .ok () w' := by
  refine ⟨serve_success deployment port conninfo issuer router cors external jobs service outbox w w', ?_⟩
  rintro ⟨receive, guard, wp, ⟨w₁, w₂, w₃, w₄, hc, hl, hu, hg, hj, ho⟩, h⟩
  unfold serve
  refine (IOTrace.bind_ok _ _ _ _ _).mpr ⟨(), w₁, hc, ?_⟩
  refine (IOTrace.bind_ok _ _ _ _ _).mpr ⟨receive, w₂, hl, ?_⟩
  simp only [hu, Bool.false_eq_true, ↓reduceIte]
  refine (IOTrace.bind_ok _ _ _ _ _).mpr ⟨guard, w₃, hg, ?_⟩
  refine (IOTrace.bind_ok _ _ _ _ _).mpr ⟨(), w₄, hj, ?_⟩
  exact (IOTrace.bind_ok _ _ _ _ _).mpr ⟨(), wp, ho, h⟩

/-- `serve_error` with its converse, for the actual `serve`: it ends with the error `e` at `w'` exactly when it stopped
before the listener at one step (`Refused`), or every step before the listener completed (`Prepared`) and the actual
`Http.serve`, with the same handler and callback, ended with that error at `w'`. The right-hand side holds the call of
`Http.serve` as an equation of the actual function; why `Http.serve` fails is not stated. -/
theorem serve_error_iff (port : UInt16) (conninfo issuer : String) (router : Http.Router) (cors : Cors.Config)
    (external : ExternalSend.Config) (jobs : List Runtime.Job) (service : Option Jobs.Config) (outbox : Outbox.Config)
    (w w' : Void IO.RealWorld) (e : IO.Error) :
    serve deployment port conninfo issuer router cors external jobs service outbox w = .error e w' ↔
      (Refused deployment conninfo router external jobs service outbox w e w' ∨
        ∃ receive guard wp, Prepared deployment conninfo router external jobs service outbox receive guard w wp ∧
          Http.serve port (mounted deployment conninfo issuer router cors external jobs receive guard)
            (Log.emit (.started port)) wp = .error e w') := by
  refine ⟨serve_error deployment port conninfo issuer router cors external jobs service outbox w w' e, ?_⟩
  rintro (hr | ⟨receive, guard, wp, ⟨w₁, w₂, w₃, w₄, hc, hl, hu, hg, hj, ho⟩, h⟩)
  · unfold serve
    cases hr with
    | curl hc => exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hc)
    | receive hc hl =>
      exact (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨(), _, hc, (IOTrace.bind_error _ _ _ _ _).mpr (.inl hl)⟩)
    | userType hc hl hu he =>
      refine (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨(), _, hc, ?_⟩)
      refine (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨_, _, hl, ?_⟩)
      simp only [hu, ↓reduceIte]
      exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl ((Log.refuse_error_iff _ _ _ _).mpr ⟨rfl, he⟩))
    | guard hc hl hu hg =>
      refine (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨(), _, hc, ?_⟩)
      refine (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨_, _, hl, ?_⟩)
      simp only [hu, Bool.false_eq_true, ↓reduceIte]
      exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hg)
    | jobs hc hl hu hg hj =>
      refine (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨(), _, hc, ?_⟩)
      refine (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨_, _, hl, ?_⟩)
      simp only [hu, Bool.false_eq_true, ↓reduceIte]
      refine (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨_, _, hg, ?_⟩)
      exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hj)
    | outbox hc hl hu hg hj ho =>
      refine (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨(), _, hc, ?_⟩)
      refine (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨_, _, hl, ?_⟩)
      simp only [hu, Bool.false_eq_true, ↓reduceIte]
      refine (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨_, _, hg, ?_⟩)
      refine (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨(), _, hj, ?_⟩)
      exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl ho)
  · unfold serve
    refine (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨(), w₁, hc, ?_⟩)
    refine (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨receive, w₂, hl, ?_⟩)
    simp only [hu, Bool.false_eq_true, ↓reduceIte]
    refine (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨guard, w₃, hg, ?_⟩)
    refine (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨(), w₄, hj, ?_⟩)
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨(), wp, ho, h⟩)

open Std.Async PostgresHttp

/-- If the real server's JWT entry `handleVerified` answers a non-health request and the standard readAll returns the
body as an immediate success, then that request's authentication/DB processing (staged execution) and the
response construction run in continuous IO states. On backend success, each SQL statement of the issued operations is
generated from an operation authorized, for the same principal, on the state that operation holds, under the
deployment.sources.schema/policies built from the declaration (not an App passed in by the router), and passes the shape
check. The user principal equals the configured userType attached to claims.subject obtained, for the token in the same
header, by a successful run of this request's JWKS fetch → parse/key preparation → real clock → library verification
with fixed ES256, the configured issuer, audience authenticated, and leeway 0; the configured userType is neither the
reserved type Anonymous nor the reserved type Service (scheduled-job principal). This is the entry reached by
non-receiving paths; accepted notifications use `handleReceived` and are covered separately by
`PostgresHttp.dispatch_received_read_safety`. Each IO state continues into the start/end of authentication. The server-generated values (current
time and unique ID; Generated.fresh) are determined from the end state of authentication; the request carries that
principal and those generated values, and is not a scheduled-job trigger (`job := none`: the handler is chosen by
routing). Right after generation, the request's action name (`PostgresHttp.actionName`, a pure function of the declared
App and that request) is handed to the log line's `note`, which terminates normally. From the end state of that, a new
connection, BEGIN, the gate (`gate conn`, which returns), the record of the staged execution of the routed
request (per call: the point lookup, the shape check of the fetched rows, the closure check, the decision using only the
fetched rows, the pre-check of issuing, SQL execution/result matching in plan order, issuing/sending the recorded
external effects), the health check, and COMMIT/idle continue to the backend end state. The response can be reproduced
by a replayer that does not receive the Store, from only the request and each stage's result list, and each successful
single-row read result (`Outcome.ok (some row)`) is the row that a read authorized for the same principal under the
declared sources points to among the
rows fetched at that stage (no trust needed; there is no other input through which rows fetched for authorization
decisions reach the response). If the SELECTs of each stage read that stage's snapshot of the whole state
(SnapshotRequest; the premise about PostgreSQL that stays under Assumption 1), the response is exactly the response of handleRequest by the declared App on the same initial state,
and the list of operations corresponding to the SQL (principal, action, operation) and the list of external-effect
records match its issued list and recorded list. The Full/Any structure of the returned HTTP response is also preserved.
The other form of backend success is a fixed 502 that reflects only a failure where an external API call's response did
not match the declared type, and a fixed 503 `applied sources changed` that reflects only a failure whose error is the value
`PostgresRun.changedError` (the gate's refusal after other sources were applied; that no other failure carries that value is not a theorem; the same response `AppliedGuard.wrap` gives, `PostgresHttp.respond_changed_wire`); in those cases the
transaction of the same gated body has failed with that exception. On any other backend failure only the fixed 503
`backend unavailable` is constructed. There is no argument for substituting an arbitrary App/verifier. The statement holds for every gate; the real server
passes `AppliedGuard.pin guard` (`serve_handler`). Immediate body
success and HTTP response success are premises. readAll internals/task continuation, JWT/TLS/clock internals, the actual
external DB state (that point-lookup results are the current rows), SQL semantics, Full consumption/transport, and the
response structure after CORS adds headers are not proven here. Non-leakage across all HTTP requests, and that the
statement of the theorem faithfully expresses the intended proposition, are not claimed. -/
theorem readAll_response
    (gate : PostgresRun.Gate) (conninfo issuer : String) (router : Http.Router) (jobs : List Runtime.Job) (external : ExternalSend.Config)
    (note : Option String → IO Unit)
    (req : Std.Http.Request Std.Http.Body.Stream)
    (hn : (req.line.method == .get && Http.pathOf req.line.uri == "/health") = false)
    (ctx : Std.CancellationContext) (w wb w' : Void IO.RealWorld) (body : String)
    (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any)))
    (value : Std.Http.Response Std.Http.Body.Any)
    (hr : ((Std.Http.Body.Stream.readAll req.body (maximumSize := some Http.maxBodyBytes) :
      ContextAsync String) ctx).toRawBaseIO w = .mk (.pure (.ok body)) wb)
    (h : (handleVerified gate conninfo (deployment.sources.app router jobs) deployment.shape external
      deployment.userType (JwksFetch.verify issuer) note req ctx).toRawBaseIO w =
      .mk pending w') (hv : pending.get = .ok value) :
    ∃ result wd,
      dispatch (HttpAuth.principalOf deployment.userType (JwksFetch.verify issuer)) Generated.fresh
        (noting note (deployment.sources.app router jobs)
          (PostgresRun.handleStaged gate conninfo (deployment.sources.app router jobs) deployment.shape external))
        req.line.headers { method := req.line.method, path := Http.pathOf req.line.uri, body, query := Http.queryOf req.line.uri, headers := Http.selectHeaders req.line.headers }
        wb = .ok result wd ∧
      (respond result ctx).toRawBaseIO wd = .mk pending w' ∧
      (∀ response, result = .ok response →
        ∃ principal wa,
          (HttpAuth.principalOf deployment.userType (JwksFetch.verify issuer) req.line.headers wb = .ok principal wa ∨
            (principal = .anonymous ∧ ∃ e,
              HttpAuth.principalOf deployment.userType (JwksFetch.verify issuer) req.line.headers wb = .error e wa)) ∧
          (principal = .anonymous ∨ ∃ uid token subject document jwks keys wf wp wc now claims,
            principal = .user uid ∧ deployment.userType ≠ Authz.serviceType ∧
            HttpAuth.bearer req.line.headers = some token ∧
            issuer.trimAscii.isEmpty = false ∧ issuer.contains '\x00' = false ∧
            JwksFetch.fetch issuer wb = .ok (some document) wf ∧
            Jose.Jwks.parse {} document = .ok jwks ∧
            (jwks.select none #[.es256]).isEmpty = false ∧
            Jose.KeySet.ofJwks Jose.Backend.libcrypto jwks wf = .ok (.ok keys) wp ∧
            Std.Time.Timestamp.now wp = .ok now wc ∧
            Jose.Jwt.verify Jose.Backend.libcrypto
              { algs := #[.es256], issuer := issuer,
                audience := #["authenticated"], leeway := 0 }
              keys token now {} wc = .ok (.ok claims) wa ∧
            claims.subject = some subject ∧ uid = ⟨deployment.userType, subject⟩ ∧
            subject.trimAscii.isEmpty = false ∧ subject.contains '\x00' = false ∧
            deployment.userType ≠ Authz.anonymousType) ∧
          ∃ generated wg, Generated.fresh wa = .ok generated wg ∧
          let request : Runtime.AuthenticatedRequest :=
            { principal, generated, request := { method := req.line.method, path := Http.pathOf req.line.uri, body, query := Http.queryOf req.line.uri, headers := Http.selectHeaders req.line.headers } }
          request.job = none ∧
          ∃ wn, note (actionName (deployment.sources.app router jobs) request) wg = .ok () wn ∧
          PostgresRun.handleStaged gate conninfo (deployment.sources.app router jobs) deployment.shape external request wn
            = .ok response wd ∧
          PostgresShape.validateSchema deployment.shape deployment.sources.schema = .ok () ∧
          ((∃ conn wc w₀ w₁ w₂ wt w₃ w₄ w₅ knowns commands externals exts,
            Postgres.connect conninfo wn = .ok conn wc ∧
            (Postgres.driver conn).status wc = .ok .idle w₀ ∧
            (Postgres.driver conn).command "BEGIN ISOLATION LEVEL SERIALIZABLE" w₀ = .ok "BEGIN" w₁ ∧
            (Postgres.driver conn).status w₁ = .ok .inTransaction w₂ ∧
            gate conn w₂ = .ok () wt ∧
            PostgresRun.StagedRequest (deployment.sources.app router jobs) deployment.shape
              (PostgresRun.driver conn external) request knowns commands externals exts response wt w₃ ∧
            (Postgres.driver conn).status w₃ = .ok .inTransaction w₄ ∧
            (Postgres.driver conn).command "COMMIT" w₄ = .ok "COMMIT" w₅ ∧
            (Postgres.driver conn).status w₅ = .ok .idle wd ∧
            (∀ i command, (i, command) ∈ commands →
              i.principal = principal ∧ Authz.Authorized deployment.sources.schema deployment.sources.policies i ∧
              PostgresShape.validateOperation deployment.shape i.store i.op = .ok () ∧
              PostgresSql.operation deployment.sources.schema i.op = .ok command) ∧
            (∀ e ∈ externals, e.principal = principal ∧ e.generated = generated ∧
              Authz.ExternalAuthorized deployment.sources.schema deployment.sources.policies e) ∧
            (ReadSafety.replayRequest (deployment.sources.app router jobs) request
                (PostgresRun.requestStagedOutcomes (deployment.sources.app router jobs) request knowns exts) = some response ∧
              ∀ row, Outcome.ok (some row) ∈
                  PostgresRun.requestStagedOutcomes (deployment.sources.app router jobs) request knowns exts →
                ∃ i ∈ commands.map Prod.fst,
                  i.principal = principal ∧ Authz.Authorized deployment.sources.schema deployment.sources.policies i ∧
                  ∃ table key, i.op = .read table key ∧ i.store.find? table key = some row) ∧
            (∀ full : Db.Store, PostgresRun.SnapshotRequest (deployment.sources.app router jobs) deployment.shape
                (PostgresRun.driver conn external) full request knowns exts wt →
              response = (Runtime.handleRequest (deployment.sources.app router jobs) full
                { request with externals := exts }).result ∧
              (commands.map Prod.fst).map (fun i => (i.principal, i.generated, i.action, i.op))
                = (Runtime.handleRequest (deployment.sources.app router jobs) full
                    { request with externals := exts }).issued.map
                    (fun i => (i.principal, i.generated, i.action, i.op)) ∧
              externals.map Authz.External.view
                = (Runtime.handleRequest (deployment.sources.app router jobs) full
                    { request with externals := exts }).external.map Authz.External.view)) ∨
           (response = PostgresRun.gatewayResponse ∧ ∃ e, CallSend.isInvalidResponse e = true ∧
            Postgres.withTransaction conninfo
              (PostgresRun.gated gate
                (PostgresRun.stagedBody (deployment.sources.app router jobs) deployment.shape external request)) wn
              = .error e wd) ∨
           (response = PostgresRun.changedResponse ∧ ∃ e, PostgresRun.isChanged e = true ∧
            Postgres.withTransaction conninfo
              (PostgresRun.gated gate
                (PostgresRun.stagedBody (deployment.sources.app router jobs) deployment.shape external request)) wn
              = .error e wd))) ∧
      let selected : Http.Response := match result with
        | .ok r => r
        | .error _ => ⟨.serviceUnavailable, "backend unavailable", []⟩
      value.line.status = selected.status ∧ ∃ full,
        (Std.Http.Body.Full.ofByteArray selected.body.toUTF8).toRawBaseIO wd =
          .mk (.pure (.ok full)) w' ∧
        value = (Http.responseBuilder selected).body
            (Std.Http.Body.Any.ofReplayableBody full) := by
  obtain ⟨result, wd, hd, hrsp, hs, hhttp⟩ :=
    PostgresHttp.handleVerified_readAll_response gate conninfo (deployment.sources.app router jobs)
      deployment.shape external deployment.userType (JwksFetch.verify issuer) note req hn ctx w wb w' body pending value
      hr h hv
  refine ⟨result, wd, hd, hrsp, ?_, hhttp⟩
  intro response hresponse
  obtain ⟨principal, wa, ha, hp, generated, wg, hg, wn, hnote, hdb, hvalid, hstaged⟩ := hs response hresponse
  refine ⟨principal, wa, ha, ?_, generated, wg, hg, rfl, wn, hnote, hdb, hvalid, hstaged⟩
  rcases hp with hanon | ⟨uid, token, subject, huser, _⟩
  · exact Or.inl hanon
  · subst principal
    have hauth : HttpAuth.principalOf deployment.userType (JwksFetch.verify issuer)
        req.line.headers wb = .ok (.user uid) wa := by
      rcases ha with ha | ⟨hfalse, _⟩
      · exact ha
      · cases hfalse
    obtain ⟨token, subject, document, jwks, keys, wf, wp, wc, now, claims, hclaims⟩ :=
      SupabaseJwt.principalOf_fresh_prepared_claims deployment.userType issuer
        (JwksFetch.fetch issuer) Std.Time.Timestamp.now req.line.headers wb wa uid hauth
    exact Or.inr ⟨uid, token, subject, document, jwks, keys, wf, wp, wc, now, claims,
      rfl, deployment.user_not_service, hclaims⟩

/-- Every layer of the mounted handler inside the request's log line, for any request: the expression below is the one
`serve` hands to `RequestLog.wrap` (`serve_handler`, `mounted`), for the `note` of one request. If the standard readAll
of the request's body with the same bound completes immediately from every IO state (with a body or with an exception),
then whenever these layers return, their result is ready and is a response, never a failure value: CORS
(`Cors.wrap_ne_error`), the applied-sources guard (`AppliedGuard.wrap_ne_error`), the receiving front
(`PostgresHttp.handleReceiving_ne_error`) and the authenticated entry (`PostgresHttp.handleAuthenticatedWith_ne_error`)
each answer a failure of what they call with a fixed response or do not fail. So under that hypothesis the only
failure value `RequestLog.wrap` can pass on to the HTTP library is that of its one read of the random source for the
line's ID (`logged_result`). The hypothesis about the read is not a property nyxis proves of the HTTP library; a read returned as a task is
not covered. Says nothing about whether the layers return, nor about consuming and sending the response. -/
theorem layers_ne_error
    (conninfo issuer : String) (router : Http.Router) (cors : Cors.Config) (external : ExternalSend.Config)
    (jobs : List Runtime.Job) (receive : Receive.Config) (guard : AppliedGuard.Guard)
    (note : Option String → IO Unit)
    (req : Std.Http.Request Std.Http.Body.Stream) (ctx : Std.CancellationContext)
    (hread : ∀ w₀ : Void IO.RealWorld, ∃ result wb,
      ((Std.Http.Body.Stream.readAll req.body (maximumSize := some Http.maxBodyBytes) :
        ContextAsync String) ctx).toRawBaseIO w₀ = .mk (.pure result) wb)
    (w w' : Void IO.RealWorld)
    (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any)))
    (h : (Cors.wrap cors (AppliedGuard.wrap guard (PostgresHttp.handleReceiving receive
      Generated.fresh
      (fun service eventId => PostgresHttp.noting note (deployment.sources.app router jobs)
        (PostgresRun.handleReceived (AppliedGuard.pin guard) conninfo (deployment.sources.app router jobs) deployment.shape external
          service eventId))
      (PostgresHttp.handleVerified (AppliedGuard.pin guard) conninfo (deployment.sources.app router jobs) deployment.shape
        external deployment.userType (JwksFetch.verify issuer) note))) req ctx).toRawBaseIO w = .mk pending w') :
    (∃ response, pending = .pure (.ok response)) ∧ ∀ e, pending.get ≠ .error e :=
  Cors.wrap_ne_error cors _ req ctx
    (fun w₀ w₁ p h₁ => AppliedGuard.wrap_ne_error guard _ req ctx
      (fun w₂ w₃ q h₂ => PostgresHttp.handleReceiving_ne_error receive Generated.fresh _ _ req ctx hread
        (fun w₄ w₅ r h₃ => PostgresHttp.handleAuthenticatedWith_ne_error _ _ _ req ctx hread w₄ w₅ r h₃)
        w₂ w₃ q h₂)
      w₀ w₁ p h₁)
    w w' pending h

/-- The CORS headers of every response of the mounted layers, for any request: the expression below is the one of
`layers_ne_error`. Under the same hypothesis — the standard readAll of the request's body with the same bound completes
immediately from every IO state — whenever these layers return, the result is a ready response that is the actual
`Cors.decorate` (as a preflight exactly for OPTIONS) of a response carrying none of the five names the decoration uses,
so what the library's lookups read back from it is only what nyxis added: the `Access-Control-Allow-Origin` values are
none when the request's origin is not allowed (`Cors.allowed`) and that origin alone when it is, the single-value
lookup is exactly that, and the `Vary` values are `Origin` alone. Every response inside the CORS layer carries none
of the five names (it is
a fixed text reply or the conversion of a handler's response; `AppliedGuard.wrap_fresh`,
`PostgresHttp.handleReceiving_fresh`,
`PostgresHttp.handleAuthenticatedWith_fresh`), and a handler can set only the four names of `Http.ResponseHeader`.
The hypothesis about the read is not a property nyxis proves of the HTTP library; a read returned as a task is not
covered. Says nothing about whether the layers return, about how the server writes the headers to the connection, nor
about what a browser does with them. -/
theorem layers_cors
    (conninfo issuer : String) (router : Http.Router) (cors : Cors.Config) (external : ExternalSend.Config)
    (jobs : List Runtime.Job) (receive : Receive.Config) (guard : AppliedGuard.Guard)
    (note : Option String → IO Unit)
    (req : Std.Http.Request Std.Http.Body.Stream) (ctx : Std.CancellationContext)
    (hread : ∀ w₀ : Void IO.RealWorld, ∃ result wb,
      ((Std.Http.Body.Stream.readAll req.body (maximumSize := some Http.maxBodyBytes) :
        ContextAsync String) ctx).toRawBaseIO w₀ = .mk (.pure result) wb)
    (w w' : Void IO.RealWorld)
    (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any)))
    (h : (Cors.wrap cors (AppliedGuard.wrap guard (PostgresHttp.handleReceiving receive
      Generated.fresh
      (fun service eventId => PostgresHttp.noting note (deployment.sources.app router jobs)
        (PostgresRun.handleReceived (AppliedGuard.pin guard) conninfo (deployment.sources.app router jobs) deployment.shape external
          service eventId))
      (PostgresHttp.handleVerified (AppliedGuard.pin guard) conninfo (deployment.sources.app router jobs) deployment.shape
        external deployment.userType (JwksFetch.verify issuer) note))) req ctx).toRawBaseIO w = .mk pending w') :
    ∃ inner, Cors.Fresh inner.line.headers ∧
      pending = .pure (.ok (Cors.decorate cors req.line.headers (req.line.method == .options) inner)) ∧
      (Cors.decorate cors req.line.headers (req.line.method == .options) inner).line.headers.getAll?
          (Std.Http.Header.Name.ofString! "Access-Control-Allow-Origin") =
        (Cors.allowed cors req.line.headers).map (fun origin => #[origin]) ∧
      (Cors.decorate cors req.line.headers (req.line.method == .options) inner).line.headers.get?
          (Std.Http.Header.Name.ofString! "Access-Control-Allow-Origin") = Cors.allowed cors req.line.headers ∧
      (Cors.decorate cors req.line.headers (req.line.method == .options) inner).line.headers.getAll?
          (Std.Http.Header.Name.ofString! "Vary") = some #[Std.Http.Header.Value.ofString! "Origin"] := by
  obtain ⟨inner, hf, hp⟩ := Cors.wrap_decorated cors _ req ctx
    (fun w₀ w₁ p h₁ => AppliedGuard.wrap_fresh guard _ req ctx
      (fun w₂ w₃ q h₂ => PostgresHttp.handleReceiving_fresh receive Generated.fresh _ _ req ctx hread
        (fun w₄ w₅ r h₃ => PostgresHttp.handleAuthenticatedWith_fresh _ _ _ req ctx hread w₄ w₅ r h₃)
        w₂ w₃ q h₂)
      w₀ w₁ p h₁)
    w w' pending h
  exact ⟨inner, hf, hp, Cors.decorate_fresh cors req.line.headers _ inner hf⟩

/-- The whole function `serve` mounts (`mounted`: the request's log line around every layer), for any request. Under
the same hypothesis as `layers_ne_error` — the standard readAll of the request's body with the same bound completes
immediately from every IO state — whenever the mounted function returns, it did what `RequestLog.Returned` says: the
first clock read completed, and then either the one read of the random source for the line's ID failed (the result is
that failure value, no layer inside was called and no line was written), or the layers inside were called once with
this request's `note`, returned a response ready, exactly one request line was handed to `Log.emit`, and the result is
that response. So the only failure value the HTTP library receives from the mounted function is that of the random
source (`RequestLog.freshId_error`); every failure of the layers inside reaches it as a response. The hypothesis about
the read is not a property nyxis proves of the HTTP library; a read returned as a task is not covered. Says nothing
about whether the function returns, which response it is (`readAll_response` and the theorems of the layers), nor
about consuming and sending the response. -/
theorem logged_result
    (conninfo issuer : String) (router : Http.Router) (cors : Cors.Config) (external : ExternalSend.Config)
    (jobs : List Runtime.Job) (receive : Receive.Config) (guard : AppliedGuard.Guard)
    (req : Std.Http.Request Std.Http.Body.Stream) (ctx : Std.CancellationContext)
    (hread : ∀ w₀ : Void IO.RealWorld, ∃ result wb,
      ((Std.Http.Body.Stream.readAll req.body (maximumSize := some Http.maxBodyBytes) :
        ContextAsync String) ctx).toRawBaseIO w₀ = .mk (.pure result) wb)
    (w w' : Void IO.RealWorld)
    (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any)))
    (h : (RequestLog.wrap (fun note => Cors.wrap cors (AppliedGuard.wrap guard (PostgresHttp.handleReceiving receive
      Generated.fresh
      (fun service eventId => PostgresHttp.noting note (deployment.sources.app router jobs)
        (PostgresRun.handleReceived (AppliedGuard.pin guard) conninfo (deployment.sources.app router jobs) deployment.shape external
          service eventId))
      (PostgresHttp.handleVerified (AppliedGuard.pin guard) conninfo (deployment.sources.app router jobs) deployment.shape
        external deployment.userType (JwksFetch.verify issuer) note)))) req ctx).toRawBaseIO w = .mk pending w') :
    RequestLog.Returned (fun note => Cors.wrap cors (AppliedGuard.wrap guard (PostgresHttp.handleReceiving receive
      Generated.fresh
      (fun service eventId => PostgresHttp.noting note (deployment.sources.app router jobs)
        (PostgresRun.handleReceived (AppliedGuard.pin guard) conninfo (deployment.sources.app router jobs) deployment.shape external
          service eventId))
      (PostgresHttp.handleVerified (AppliedGuard.pin guard) conninfo (deployment.sources.app router jobs) deployment.shape
        external deployment.userType (JwksFetch.verify issuer) note)))) req ctx w w' pending :=
  RequestLog.wrap_result _ req ctx
    (fun note w₀ w₁ p h₁ =>
      (layers_ne_error deployment conninfo issuer router cors external jobs receive guard note req ctx hread
        w₀ w₁ p h₁).1)
    w w' pending h

/-! ### What the mounted layers do with `note`

`RequestLog.wrap` hands the layers inside the `set` of the cell it reads back for the line's action field. The theorem
below says which values of `note` those layers can depend on, for one request. -/

private theorem dispatch_backend
    (authenticate : Std.Http.Headers → IO Authz.Principal) (generate : IO Authz.Generated)
    (b₁ b₂ : Runtime.AuthenticatedRequest → IO Http.Response) (headers : Std.Http.Headers) (request : Http.Request)
    (h : ∀ principal generated, b₁ { principal, generated, request } = b₂ { principal, generated, request }) :
    dispatch authenticate generate b₁ headers request = dispatch authenticate generate b₂ headers request := by
  unfold dispatch
  simp only [h]

private theorem afterBody_backend
    (authenticate : Std.Http.Headers → IO Authz.Principal) (generate : IO Authz.Generated)
    (b₁ b₂ : Runtime.AuthenticatedRequest → IO Http.Response) (headers : Std.Http.Headers)
    (method : Std.Http.Method) (path query : String)
    (h : ∀ principal generated body,
      b₁ { principal, generated, request := { method, path, body, query, headers := Http.selectHeaders headers } } =
        b₂ { principal, generated, request := { method, path, body, query, headers := Http.selectHeaders headers } })
    (body : Except IO.Error String) :
    afterBody authenticate generate b₁ headers method path query body =
      afterBody authenticate generate b₂ headers method path query body := by
  unfold afterBody
  cases body with
  | error e => rfl
  | ok body =>
    simp only [dispatch_backend authenticate generate b₁ b₂ headers _ (fun principal generated => h principal generated body)]

/-- **The layers inside the request's log line use `note` only on action names of this request.** The expression is
the one `serve` hands to `RequestLog.wrap` (`serve_handler`, `mounted`). Take two functions `note₁` and `note₂` that
agree on the action name (`PostgresHttp.actionName`, for the App built from the declaration) of every authenticated
request that carries the method, the path, the query string and the selected headers of the HTTP request `req` —
whatever its principal, its generated values and its body. Then the layers, applied to `req`, are the same computation
with `note₁` as with `note₂`. So the layers depend on `note` only through its values at such names (or at `none`, when
`actionName` gives none); by their definitions (not by this theorem) CORS, the applied-sources guard, the receiving
front and the authenticated entry reach `note` only through `PostgresHttp.noting`, which calls it with `actionName`.
The premise is the agreement of the two functions on those names and nothing else; there is no
premise about the read of the body or about any IO state. Says nothing about how many times `note` is called or from
which IO state (for a completed request that is `readAll_response` and `PostgresHttp.dispatch_received_read_safety`),
nor about what the cell of `RequestLog.wrap` returns when it is read back (the runtime's reference). -/
theorem layers_note
    (conninfo issuer : String) (router : Http.Router) (cors : Cors.Config) (external : ExternalSend.Config)
    (jobs : List Runtime.Job) (receive : Receive.Config) (guard : AppliedGuard.Guard)
    (note₁ note₂ : Option String → IO Unit)
    (req : Std.Http.Request Std.Http.Body.Stream)
    (h : ∀ principal generated body,
      note₁ (actionName (deployment.sources.app router jobs)
        { principal, generated, request := { method := req.line.method, path := Http.pathOf req.line.uri, body, query := Http.queryOf req.line.uri, headers := Http.selectHeaders req.line.headers } }) =
      note₂ (actionName (deployment.sources.app router jobs)
        { principal, generated, request := { method := req.line.method, path := Http.pathOf req.line.uri, body, query := Http.queryOf req.line.uri, headers := Http.selectHeaders req.line.headers } })) :
    Cors.wrap cors (AppliedGuard.wrap guard (PostgresHttp.handleReceiving receive
      Generated.fresh
      (fun service eventId => PostgresHttp.noting note₁ (deployment.sources.app router jobs)
        (PostgresRun.handleReceived (AppliedGuard.pin guard) conninfo (deployment.sources.app router jobs) deployment.shape external
          service eventId))
      (PostgresHttp.handleVerified (AppliedGuard.pin guard) conninfo (deployment.sources.app router jobs) deployment.shape
        external deployment.userType (JwksFetch.verify issuer) note₁))) req =
    Cors.wrap cors (AppliedGuard.wrap guard (PostgresHttp.handleReceiving receive
      Generated.fresh
      (fun service eventId => PostgresHttp.noting note₂ (deployment.sources.app router jobs)
        (PostgresRun.handleReceived (AppliedGuard.pin guard) conninfo (deployment.sources.app router jobs) deployment.shape external
          service eventId))
      (PostgresHttp.handleVerified (AppliedGuard.pin guard) conninfo (deployment.sources.app router jobs) deployment.shape
        external deployment.userType (JwksFetch.verify issuer) note₂))) req := by
  have hnoting : ∀ (backend : Runtime.AuthenticatedRequest → IO Http.Response) principal generated body,
      noting note₁ (deployment.sources.app router jobs) backend
        { principal, generated, request := { method := req.line.method, path := Http.pathOf req.line.uri, body, query := Http.queryOf req.line.uri, headers := Http.selectHeaders req.line.headers } } =
      noting note₂ (deployment.sources.app router jobs) backend
        { principal, generated, request := { method := req.line.method, path := Http.pathOf req.line.uri, body, query := Http.queryOf req.line.uri, headers := Http.selectHeaders req.line.headers } } := by
    intro backend principal generated body
    unfold noting
    rw [h principal generated body]
  have hverified :
      PostgresHttp.handleVerified (AppliedGuard.pin guard) conninfo (deployment.sources.app router jobs) deployment.shape
        external deployment.userType (JwksFetch.verify issuer) note₁ req =
      PostgresHttp.handleVerified (AppliedGuard.pin guard) conninfo (deployment.sources.app router jobs) deployment.shape
        external deployment.userType (JwksFetch.verify issuer) note₂ req := by
    unfold handleVerified handleAuthenticatedWith
    simp only [afterBody_backend _ _ _ _ _ _ _ _ (hnoting _)]
  have hreceiving :
      PostgresHttp.handleReceiving receive Generated.fresh
        (fun service eventId => PostgresHttp.noting note₁ (deployment.sources.app router jobs)
          (PostgresRun.handleReceived (AppliedGuard.pin guard) conninfo (deployment.sources.app router jobs) deployment.shape external
            service eventId))
        (PostgresHttp.handleVerified (AppliedGuard.pin guard) conninfo (deployment.sources.app router jobs) deployment.shape
          external deployment.userType (JwksFetch.verify issuer) note₁) req =
      PostgresHttp.handleReceiving receive Generated.fresh
        (fun service eventId => PostgresHttp.noting note₂ (deployment.sources.app router jobs)
          (PostgresRun.handleReceived (AppliedGuard.pin guard) conninfo (deployment.sources.app router jobs) deployment.shape external
            service eventId))
        (PostgresHttp.handleVerified (AppliedGuard.pin guard) conninfo (deployment.sources.app router jobs) deployment.shape
          external deployment.userType (JwksFetch.verify issuer) note₂) req := by
    have hverdict : ∀ (route : Receive.Route) text verdict,
        afterVerdict route Generated.fresh
          (fun eventId => PostgresHttp.noting note₁ (deployment.sources.app router jobs)
            (PostgresRun.handleReceived (AppliedGuard.pin guard) conninfo (deployment.sources.app router jobs) deployment.shape external
              route.name eventId))
          req.line.headers req.line.method (Http.pathOf req.line.uri) (Http.queryOf req.line.uri) text verdict =
        afterVerdict route Generated.fresh
          (fun eventId => PostgresHttp.noting note₂ (deployment.sources.app router jobs)
            (PostgresRun.handleReceived (AppliedGuard.pin guard) conninfo (deployment.sources.app router jobs) deployment.shape external
              route.name eventId))
          req.line.headers req.line.method (Http.pathOf req.line.uri) (Http.queryOf req.line.uri) text verdict := by
      intro route text verdict
      cases verdict with
      | rejected reason => cases reason <;> rfl
      | accepted eventId =>
        unfold afterVerdict
        exact afterBody_backend _ _ _ _ _ _ _ _ (hnoting _) _
    unfold handleReceiving
    simp only [hverified, hverdict]
  unfold Cors.wrap AppliedGuard.wrap
  simp only [hreceiving]

/-! ### Requests whose result does not depend on `note`

`layers_note` says that the layers depend on `note` only through its values at action names. For the requests that
`Unnamed` lists, the layers, run from the IO state it names, return the same result for any two `note`s
(`layers_unnamed`). -/

private theorem bind_congr_at {α β : Type} (x₁ x₂ : EAsync IO.Error α) (f : α → EAsync IO.Error β)
    (w : Void IO.RealWorld) (h : x₁.toRawBaseIO w = x₂.toRawBaseIO w) :
    (EAsync.bind x₁ f).toRawBaseIO w = (EAsync.bind x₂ f).toRawBaseIO w := by
  simp only [EAsync.bind, BaseAsync.bind, BaseAsync.mk, BaseAsync.toRawBaseIO] at h ⊢
  simp only [bind, instMonadBaseIO._aux_13, ST.bind]
  rw [h]

private theorem cors_congr (cors : Cors.Config)
    (next₁ next₂ : Std.Http.Request Std.Http.Body.Stream → ContextAsync (Std.Http.Response Std.Http.Body.Any))
    (req : Std.Http.Request Std.Http.Body.Stream) (ctx : Std.CancellationContext) (w : Void IO.RealWorld)
    (h : (next₁ req ctx).toRawBaseIO w = (next₂ req ctx).toRawBaseIO w) :
    (Cors.wrap cors next₁ req ctx).toRawBaseIO w = (Cors.wrap cors next₂ req ctx).toRawBaseIO w := by
  unfold Cors.wrap
  cases ho : (req.line.method == .options) with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    change (EAsync.bind (next₁ req ctx) _).toRawBaseIO w = (EAsync.bind (next₂ req ctx) _).toRawBaseIO w
    exact bind_congr_at _ _ _ w h

private theorem guard_ready (guard : AppliedGuard.Guard)
    (next₁ next₂ : Std.Http.Request Std.Http.Body.Stream → ContextAsync (Std.Http.Response Std.Http.Body.Any))
    (req : Std.Http.Request Std.Http.Body.Stream)
    (hm : req.line.method = .get) (hp : Http.pathOf req.line.uri = AppliedGuard.readyPath) :
    AppliedGuard.wrap guard next₁ req = AppliedGuard.wrap guard next₂ req := by
  simp only [AppliedGuard.wrap, hm, hp, AppliedGuard.readyPath, BEq.beq, decide_true, String.reduceEq]
  rfl

/-- The requests `layers_unnamed` is about, for one request, one cancellation context and the IO state `w` from which
the layers run. By the definitions of the layers (not by a statement about this type) these are requests that end
before an authenticated backend runs. Each case is stated with the results of the actual functions:
`options` — the method is OPTIONS (CORS answers: `Cors.wrap_options`); `health` — `GET /health`, and that path is not
a receiving path of the configuration (a premise of this case: `Receive.Config.load_health_of_parse` proves it of a
configuration loaded from a parsed schema); `ready` — the readiness route `GET /health/ready` (the guard answers:
`AppliedGuard.wrap_ready`); `refused` — neither of the two health routes, and the guard's `AppliedGuard.admit`, run
from `w`, returned a decision other than `admit`; `unreadable` — neither health route, `admit` returned `admit`, and
the standard readAll of the body bounded by `Http.maxBodyBytes`, run from the state `admit` left, completed
immediately with an exception (on a receiving path or on any other); `rejected` — neither health route, `admit`
returned `admit`, the path is a receiving path, that readAll completed immediately with a text, and the actual
`Receive.verify` of the route, run from the state the read left, returned a rejection. The last three cases do not ask
that the method is not OPTIONS (an OPTIONS request is the case `options` whatever else holds). Not a list of every
request without a name: for example it does not cover a read returned as a task, a failure of `Generated.fresh`, a
request for which `PostgresHttp.actionName` gives no name, or `GET /health` on a path that is a receiving path. -/
inductive Unnamed (receive : Receive.Config) (guard : AppliedGuard.Guard)
    (req : Std.Http.Request Std.Http.Body.Stream) (ctx : Std.CancellationContext) (w : Void IO.RealWorld) : Prop where
  | options : req.line.method = .options → Unnamed receive guard req ctx w
  | health : req.line.method = .get → Http.pathOf req.line.uri = "/health" →
      receive.routeOf (Http.pathOf req.line.uri) = none → Unnamed receive guard req ctx w
  | ready : req.line.method = .get → Http.pathOf req.line.uri = AppliedGuard.readyPath →
      Unnamed receive guard req ctx w
  | refused {decision : AppliedGuard.Decision} {wa : Void IO.RealWorld} :
      (req.line.method == .get && Http.pathOf req.line.uri == "/health") = false →
      (req.line.method == .get && Http.pathOf req.line.uri == AppliedGuard.readyPath) = false →
      AppliedGuard.admit guard w = .ok decision wa → decision ≠ .admit → Unnamed receive guard req ctx w
  | unreadable {wa wb : Void IO.RealWorld} {e : IO.Error} :
      (req.line.method == .get && Http.pathOf req.line.uri == "/health") = false →
      (req.line.method == .get && Http.pathOf req.line.uri == AppliedGuard.readyPath) = false →
      AppliedGuard.admit guard w = .ok .admit wa →
      ((Std.Http.Body.Stream.readAll req.body (maximumSize := some Http.maxBodyBytes) :
        ContextAsync String) ctx).toRawBaseIO wa = .mk (.pure (.error e)) wb → Unnamed receive guard req ctx w
  | rejected {wa wb wv : Void IO.RealWorld} {route : Receive.Route} {text : String} {reason : Receive.Rejection} :
      (req.line.method == .get && Http.pathOf req.line.uri == "/health") = false →
      (req.line.method == .get && Http.pathOf req.line.uri == AppliedGuard.readyPath) = false →
      AppliedGuard.admit guard w = .ok .admit wa →
      receive.routeOf (Http.pathOf req.line.uri) = some route →
      ((Std.Http.Body.Stream.readAll req.body (maximumSize := some Http.maxBodyBytes) :
        ContextAsync String) ctx).toRawBaseIO wa = .mk (.pure (.ok text)) wb →
      Receive.verify route receive.tolerance req.line.method req.line.headers text wb = .ok (.rejected reason) wv →
      Unnamed receive guard req ctx w

/-- **For a request of `Unnamed`, the layers inside the request's log line return the same result for any two `note`s.**
The expression is the one `serve` hands to `RequestLog.wrap` (`serve_handler`, `mounted`). For any two functions `note₁` and `note₂`
— there is no premise about them — the layers applied to the request and the cancellation context, run from the IO
state `w` of `Unnamed`, return the same task and the same final IO state with `note₁` as with `note₂`. The premise is
`Unnamed` and nothing else. Says nothing about what the cell of `RequestLog.wrap` returns when it is read back (the
runtime's reference), nor that no layer calls `note` for such a request (read from the definitions of the layers, not
stated), so not that the written line of such a request has no name; nor about which response the layers build
(`Cors.wrap_options`, `AppliedGuard.wrap_iff`, `PostgresHttp.handleReceiving_route_iff` and the theorems next to them). -/
theorem layers_unnamed
    (conninfo issuer : String) (router : Http.Router) (cors : Cors.Config) (external : ExternalSend.Config)
    (jobs : List Runtime.Job) (receive : Receive.Config) (guard : AppliedGuard.Guard)
    (note₁ note₂ : Option String → IO Unit)
    (req : Std.Http.Request Std.Http.Body.Stream) (ctx : Std.CancellationContext) (w : Void IO.RealWorld)
    (h : Unnamed receive guard req ctx w) :
    (Cors.wrap cors (AppliedGuard.wrap guard (PostgresHttp.handleReceiving receive
      Generated.fresh
      (fun service eventId => PostgresHttp.noting note₁ (deployment.sources.app router jobs)
        (PostgresRun.handleReceived (AppliedGuard.pin guard) conninfo (deployment.sources.app router jobs) deployment.shape external
          service eventId))
      (PostgresHttp.handleVerified (AppliedGuard.pin guard) conninfo (deployment.sources.app router jobs) deployment.shape
        external deployment.userType (JwksFetch.verify issuer) note₁))) req ctx).toRawBaseIO w =
    (Cors.wrap cors (AppliedGuard.wrap guard (PostgresHttp.handleReceiving receive
      Generated.fresh
      (fun service eventId => PostgresHttp.noting note₂ (deployment.sources.app router jobs)
        (PostgresRun.handleReceived (AppliedGuard.pin guard) conninfo (deployment.sources.app router jobs) deployment.shape external
          service eventId))
      (PostgresHttp.handleVerified (AppliedGuard.pin guard) conninfo (deployment.sources.app router jobs) deployment.shape
        external deployment.userType (JwksFetch.verify issuer) note₂))) req ctx).toRawBaseIO w := by
  cases h with
  | options hm => rw [Cors.wrap_options _ _ _ hm, Cors.wrap_options _ _ _ hm]
  | health hm hp hroute =>
    refine cors_congr cors _ _ req ctx w ?_
    rw [AppliedGuard.wrap_health guard _ req hm hp, AppliedGuard.wrap_health guard _ req hm hp,
      handleReceiving_other _ _ _ _ req hroute, handleReceiving_other _ _ _ _ req hroute]
    unfold handleVerified
    rw [handleAuthenticatedWith_health _ _ _ req hm hp, handleAuthenticatedWith_health _ _ _ req hm hp]
  | ready hm hp =>
    refine cors_congr cors _ _ req ctx w ?_
    rw [guard_ready guard _ _ req hm hp]
  | refused hh hr ha hd =>
    refine cors_congr cors _ _ req ctx w ?_
    rename_i decision wa
    cases decision with
    | admit => exact absurd rfl hd
    | changed => rw [AppliedGuard.wrap_changed guard _ req hh hr ctx w wa ha,
        AppliedGuard.wrap_changed guard _ req hh hr ctx w wa ha]
    | unavailable => rw [AppliedGuard.wrap_unavailable guard _ req hh hr ctx w wa ha,
        AppliedGuard.wrap_unavailable guard _ req hh hr ctx w wa ha]
  | unreadable hh hr ha hread =>
    refine cors_congr cors _ _ req ctx w ?_
    rename_i wa wb e
    rw [AppliedGuard.wrap_admit guard _ req hh hr ctx w wa ha, AppliedGuard.wrap_admit guard _ req hh hr ctx w wa ha]
    cases hroute : receive.routeOf (Http.pathOf req.line.uri) with
    | none =>
      rw [handleReceiving_other _ _ _ _ req hroute, handleReceiving_other _ _ _ _ req hroute]
      unfold handleVerified
      rw [handleAuthenticatedWith_readAll_ready _ _ _ req hh ctx wa wb _ hread,
        handleAuthenticatedWith_readAll_ready _ _ _ req hh ctx wa wb _ hread]
      rfl
    | some route =>
      rw [handleReceiving_route_readAll_ready _ _ _ _ req route hroute ctx wa wb _ hread,
        handleReceiving_route_readAll_ready _ _ _ _ req route hroute ctx wa wb _ hread]
  | rejected hh hr ha hroute hread hv =>
    refine cors_congr cors _ _ req ctx w ?_
    rename_i wa wb wv route text reason
    rw [AppliedGuard.wrap_admit guard _ req hh hr ctx w wa ha, AppliedGuard.wrap_admit guard _ req hh hr ctx w wa ha,
      handleReceiving_route_readAll_ready _ _ _ _ req route hroute ctx wa wb _ hread,
      handleReceiving_route_readAll_ready _ _ _ _ req route hroute ctx wa wb _ hread]
    dsimp only
    rw [immediateIO_bind_ok _ _ ctx wb wv _ hv, immediateIO_bind_ok _ _ ctx wb wv _ hv]
    cases reason <;> rfl

end Nyxis.Internal.ApprovedServer
