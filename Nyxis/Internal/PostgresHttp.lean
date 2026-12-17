import Nyxis.Http
import Nyxis.Internal.Cors
import Nyxis.Internal.PostgresRun
import Nyxis.Internal.HttpAuth
import Nyxis.Internal.HttpResponse
import Nyxis.Internal.Generated
import Nyxis.Internal.Receive

/-! Glue code from HTTP to PostgreSQL (Assumption 1; the processing after the body is read is partially proved). Applications
cannot import this. Startup (`ApprovedServer`) selects the approved JWT verifier; the connection string is not
determined from any field of the request, and the principal is the anonymous one or the user whose subject that verifier
returned for the request's bearer token (for a dispatch that returned a response, `dispatch_verified_read_safety`; on a receiving route, the route's own
principal). Server-generated values (the current time and unique IDs)
are determined exactly once, right after authentication, by `generate` (`Generated.fresh` in production), and never from
any field of the request. The external-effect settings (Supabase Storage, the mail relay and the external API destinations) are core settings and are never
determined from any field of the request. The HTTP entry point builds requests with `job := none` (the record `dispatch`
builds leaves the field at its default, `dispatch_success`), so scheduled jobs are never started from here, and the
service principal never becomes the principal of an HTTP request: on the authenticated path the user type is not the
service type (`ApprovedServer.Deployment.user_not_service`; `ApprovedServer.readAll_response`); on a receiving route the
principal has the route's own type, which is not `Service` for a route loaded from the destinations of a schema that
`CedarSchema.parse` returned (`Receive.Config.load_unreserved_of_parse`, with `Receive.Config.routeOf_some` for the
route a path selects; that the schema the server holds is such a
value is the build-time embedding, which no theorem states).
-/
namespace Nyxis.Internal.PostgresHttp
open Std.Async

/-- The IO stage the HTTP handler uses after the bounded body read has succeeded. An authentication exception becomes
anonymous. Server-generated values are determined by `generate` after authentication. Exceptions from `generate` and the
backend are kept only to select a fixed HTTP error response and are never emitted as response content. -/
def dispatch
    (authenticate : Std.Http.Headers → IO Authz.Principal)
    (generate : IO Authz.Generated)
    (backend : Runtime.AuthenticatedRequest → IO Http.Response)
    (headers : Std.Http.Headers) (request : Http.Request) : IO (Except IO.Error Http.Response) := do
  let principal ← try authenticate headers catch _ => pure .anonymous
  try
    let generated ← generate
    .ok <$> backend { principal, generated, request }
  catch e => pure (.error e)

/-- If the dispatch that the real HTTP handler calls after reading the body terminates normally, it uses only the
principal returned by authenticating the same headers, or the anonymous principal on an authentication exception; from
the IO state right after that it determines the server-generated values (`generate`), and the backend call with the same
method/path/query string/selected request headers/body and that principal and those generated values runs from the IO
state right after that. A success response is exactly the backend's result, and the final IO state is equal too. A
failure value is exactly the exception from `generate` or the backend. The correctness of the authenticator's JWT
verification, the correctness of the clock/randomness, body reading, Async execution and HTTP transport are not
included. -/
theorem dispatch_success
    (authenticate : Std.Http.Headers → IO Authz.Principal)
    (generate : IO Authz.Generated)
    (backend : Runtime.AuthenticatedRequest → IO Http.Response)
    (headers : Std.Http.Headers) (request : Http.Request)
    (w w' : Void IO.RealWorld) (result : Except IO.Error Http.Response)
    (h : dispatch authenticate generate backend headers request w = .ok result w') :
    ∃ principal wa,
      (authenticate headers w = .ok principal wa ∨
        (principal = .anonymous ∧ ∃ e, authenticate headers w = .error e wa)) ∧
      (match result with
      | .ok response => ∃ generated wg, generate wa = .ok generated wg ∧
          backend { principal, generated, request } wg = .ok response w'
      | .error e => generate wa = .error e w' ∨ ∃ generated wg, generate wa = .ok generated wg ∧
          backend { principal, generated, request } wg = .error e w') := by
  unfold dispatch at h
  change EST.bind (EST.tryCatch (authenticate headers) (fun _ => EST.pure .anonymous))
    (fun principal => EST.tryCatch
      (EST.bind generate (fun generated =>
        EST.bind (backend { principal, generated, request }) (fun response => EST.pure (.ok response))))
      (fun e => EST.pure (.error e))) w = .ok result w' at h
  unfold EST.bind EST.tryCatch at h
  cases ha : authenticate headers w with
  | ok principal wa =>
    cases hg : generate wa with
    | ok generated wg =>
      cases hb : backend { principal, generated, request } wg with
      | ok response wb =>
        simp only [ha, hg, hb, EST.pure] at h
        cases h
        exact ⟨principal, wa, Or.inl rfl, generated, wg, hg, hb⟩
      | error e wb =>
        simp only [ha, hg, hb, EST.pure] at h
        cases h
        exact ⟨principal, wa, Or.inl rfl, Or.inr ⟨generated, wg, hg, hb⟩⟩
    | error e wg =>
      simp only [ha, hg, EST.pure] at h
      cases h
      exact ⟨principal, wa, Or.inl rfl, Or.inl hg⟩
  | error e wa =>
    cases hg : generate wa with
    | ok generated wg =>
      cases hb : backend { principal := .anonymous, generated, request } wg with
      | ok response wb =>
        simp only [ha, hg, hb, EST.pure] at h
        cases h
        exact ⟨.anonymous, wa, Or.inr ⟨rfl, e, rfl⟩, generated, wg, hg, hb⟩
      | error err wb =>
        simp only [ha, hg, hb, EST.pure] at h
        cases h
        exact ⟨.anonymous, wa, Or.inr ⟨rfl, e, rfl⟩, Or.inr ⟨generated, wg, hg, hb⟩⟩
    | error err wg =>
      simp only [ha, hg, EST.pure] at h
      cases h
      exact ⟨.anonymous, wa, Or.inr ⟨rfl, e, rfl⟩, Or.inl hg⟩

/-- The dispatch that the real HTTP handler calls after reading the body never ends with an exception, whatever the
authenticator, `generate` and the backend do: an authentication exception is replaced by the anonymous principal, and an
exception from `generate` or the backend is returned as the failure value (`dispatch_success` says which). Says nothing
about whether the three terminate. -/
theorem dispatch_ne_error
    (authenticate : Std.Http.Headers → IO Authz.Principal)
    (generate : IO Authz.Generated)
    (backend : Runtime.AuthenticatedRequest → IO Http.Response)
    (headers : Std.Http.Headers) (request : Http.Request)
    (w w' : Void IO.RealWorld) (e : IO.Error) :
    dispatch authenticate generate backend headers request w ≠ .error e w' := by
  intro h
  unfold dispatch at h
  change EST.bind (EST.tryCatch (authenticate headers) (fun _ => EST.pure .anonymous))
    (fun principal => EST.tryCatch
      (EST.bind generate (fun generated =>
        EST.bind (backend { principal, generated, request }) (fun response => EST.pure (Except.ok response))))
      (fun e => EST.pure (Except.error e))) w = .error e w' at h
  unfold EST.bind EST.tryCatch at h
  cases ha : authenticate headers w with
  | ok principal wa =>
    cases hg : generate wa with
    | ok generated wg =>
      cases hb : backend { principal, generated, request } wg <;>
        (simp only [ha, hg, hb, EST.pure] at h; cases h)
    | error e₁ wg => simp only [ha, hg, EST.pure] at h; cases h
  | error e₀ wa =>
    cases hg : generate wa with
    | ok generated wg =>
      cases hb : backend { principal := .anonymous, generated, request } wg <;>
        (simp only [ha, hg, hb, EST.pure] at h; cases h)
    | error e₁ wg => simp only [ha, hg, EST.pure] at h; cases h

/-- Whether an action's name is written to the log: a Cedar identifier (ASCII letters, digits and `_`, not starting with
a digit) of at most 64 characters. A name declared as a string that is not of this form is not written. -/
def loggableName (name : String) : Bool :=
  match name.toList with
  | [] => false
  | c :: rest =>
    (c.isAlpha || c == '_') && rest.all (fun c => c.isAlphanum || c == '_') && rest.length < 64

/-- The action's name for the request's log line (`Log.Event.request`): the action that the handler selected for the
request (`App.handlerOf`) calls first, when that action is declared in the approved schema and its name is a loggable
identifier. A pure function of the App and the authenticated request; the handler is not run (a handler is a value whose
head is either its answer or its first call). `none` when no handler is selected, when the handler answers without
calling an action, or when the first call names something that is not a declared action with such a name (so a value
the handler took from the request never reaches the log). -/
def actionName (app : Runtime.App) (request : Runtime.AuthenticatedRequest) : Option String :=
  match app.handlerOf request with
  | some (.call action _ _ _ _) =>
    if app.schema.actions.any (fun declared => declared.action == action) && loggableName action.eid then
      some action.eid
    else none
  | _ => none

/-- What `loggableName` accepts, exactly: a name whose first character is an ASCII letter or `_`, whose other characters
are ASCII letters, digits or `_`, and that has fewer than 64 characters after the first. -/
theorem loggableName_iff (name : String) :
    loggableName name = true ↔
      ∃ c rest, name.toList = c :: rest ∧ (c.isAlpha = true ∨ c = '_') ∧
        (∀ d ∈ rest, d.isAlphanum = true ∨ d = '_') ∧ rest.length < 64 := by
  unfold loggableName
  cases name.toList with
  | nil => simp
  | cons c rest => simp [and_assoc]

/-- A name `loggableName` accepts is not empty, has at most 64 characters, and every one of its characters is an ASCII
letter, a digit or `_` (so it holds no line break, no space and no quote). -/
theorem loggableName_chars (name : String) (h : loggableName name = true) :
    name.toList ≠ [] ∧ name.toList.length ≤ 64 ∧ ∀ c ∈ name.toList, c.isAlphanum = true ∨ c = '_' := by
  obtain ⟨c, rest, hl, hc, hr, hn⟩ := (loggableName_iff name).mp h
  rw [hl]
  refine ⟨by simp, by simp; omega, ?_⟩
  intro d hd
  rcases List.mem_cons.mp hd with rfl | hd
  · rcases hc with hc | hc
    · left; simp [Char.isAlphanum, hc]
    · exact .inr hc
  · exact hr d hd

/-- `actionName` returns a name exactly when the selected handler's head is a call of an action that is declared in the
App's schema and whose name `loggableName` accepts, and the name returned is that action's name. In every other case
(no handler, a handler that answers without a call, an undeclared action, a name that is not loggable) it returns
`none`. -/
theorem actionName_eq_some_iff (app : Runtime.App) (request : Runtime.AuthenticatedRequest) (name : String) :
    actionName app request = some name ↔
      ∃ action key values query k,
        app.handlerOf request = some (.call action key values query k) ∧
          (∃ declared ∈ app.schema.actions, declared.action = action) ∧
          loggableName name = true ∧ action.eid = name := by
  unfold actionName
  constructor
  · intro h
    split at h
    · rename_i action key values query k hh
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hc
        cases h
        exact ⟨action, key, values, query, k, hh, hc.1, hc.2, rfl⟩
      · cases h
    · cases h
  · rintro ⟨action, key, values, query, k, hh, hd, hl, rfl⟩
    simp only [hh]
    have hc :
        (app.schema.actions.any (fun declared => declared.action == action) && loggableName action.eid) = true := by
      simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
      exact ⟨hd, hl⟩
    simp [hc]

/-- A name `actionName` returns is the name of an action declared in the App's schema, is not empty, has at most 64
characters, and consists of ASCII letters, digits and `_` only. So the text that `noting` hands to the log line's `note`
is such a declared name or nothing, whatever the request holds. -/
theorem actionName_declared (app : Runtime.App) (request : Runtime.AuthenticatedRequest) (name : String)
    (h : actionName app request = some name) :
    (∃ declared ∈ app.schema.actions, declared.action.eid = name) ∧ name.toList ≠ [] ∧
      name.toList.length ≤ 64 ∧ ∀ c ∈ name.toList, c.isAlphanum = true ∨ c = '_' := by
  obtain ⟨action, _, _, _, _, _, ⟨declared, hm, rfl⟩, hl, rfl⟩ := (actionName_eq_some_iff app request name).mp h
  exact ⟨⟨declared, hm, rfl⟩, loggableName_chars _ hl⟩

/-- A backend that first hands the request's action name (`actionName`) to `note` and then runs `backend` on the same
request. `note` receives only that name: not the principal, the generated values or the request. The real server passes
the per-request cell of `RequestLog.wrap`. -/
def noting (note : Option String → IO Unit) (app : Runtime.App)
    (backend : Runtime.AuthenticatedRequest → IO Http.Response) (request : Runtime.AuthenticatedRequest) :
    IO Http.Response := do
  note (actionName app request)
  backend request

/-- If a noting backend terminates normally, `note` terminated normally on the request's action name, and `backend` ran
on the same request from the IO state right after that and returned the same response and final IO state. -/
theorem noting_success (note : Option String → IO Unit) (app : Runtime.App)
    (backend : Runtime.AuthenticatedRequest → IO Http.Response) (request : Runtime.AuthenticatedRequest)
    (w w' : Void IO.RealWorld) (response : Http.Response)
    (h : noting note app backend request w = .ok response w') :
    ∃ wn, note (actionName app request) w = .ok () wn ∧ backend request wn = .ok response w' := by
  unfold noting at h
  change EST.bind (note (actionName app request)) (fun _ => backend request) w = .ok response w' at h
  unfold EST.bind at h
  cases hn : note (actionName app request) w with
  | ok u wn =>
    simp only [hn] at h
    exact ⟨wn, rfl, h⟩
  | error e wn =>
    simp only [hn] at h
    cases h

/-- If a noting backend ends with an exception, either `note` failed with that exception on the request's action name
and `backend` did not run (the final IO state is the one `note` left), or `note` terminated normally and `backend`
failed with that exception on the same request from the IO state right after that. -/
theorem noting_error (note : Option String → IO Unit) (app : Runtime.App)
    (backend : Runtime.AuthenticatedRequest → IO Http.Response) (request : Runtime.AuthenticatedRequest)
    (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : noting note app backend request w = .error e w') :
    note (actionName app request) w = .error e w' ∨
      ∃ wn, note (actionName app request) w = .ok () wn ∧ backend request wn = .error e w' := by
  unfold noting at h
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with hn | ⟨u, wn, hn, hb⟩
  · exact .inl hn
  · cases u
    exact .inr ⟨wn, hn, hb⟩

/-- When the production dispatch after reading the body returns a success response, the principal is the result of
verifying the same headers with HttpAuth.principalOf (anonymous on an authentication exception), the request's action
name (`actionName`) is handed to the log line's `note` right after the server-generated values are determined
(`noting`; `note` terminates normally), and the real
PostgresRun.handleStaged (staged execution) given the same request terminates normally with the same response from the
IO state right after that. For a
user, it matches the subject returned by the verifier for the same bearer token and the type from the core settings;
this also proves that whitespace-only/NUL-containing subjects and the reserved anonymous type were rejected. Here we
additionally compose the conclusion of handleStaged_success: the model/shape consistency check succeeds, and from a new
connection, idle, BEGIN/inTransaction, the gate (`gate conn`, which returns), the record of the staged execution of the routed request (for each call: point
lookups, shape check of the fetched rows, closure check, decision using only the fetched rows, pre-check of issuance,
SQL execution in plan order and matching), the health check, and COMMIT/idle succeed in consecutive IO states. Each SQL
statement of an issued operation is generated from an operation authorized for the same principal on the state that
operation holds (that this state is built from the rows fetched at that stage, with the stage's earlier operations applied for a
later one, is `PostgresRun.StagedRequest.issued`), and
it also passes the shape check (no trust). The response can be reproduced by a replayer that
does not receive the Store, from only the request and each stage's result list, and each successful single-row read
result (`Outcome.ok (some row)`) is a row that an authorized read for the same principal points to among the rows fetched
at that stage (no trust; there is no other input through which rows fetched for the authorization decision reach the
response). If the SELECTs of each stage read that stage's snapshot of the whole state (SnapshotRequest; the premise about
PostgreSQL, from which the consistency of each fetched record is derived), the response is
exactly the response of handleRequest on the same initial state, and the list of operations corresponding to the SQL
(principal, action, operation) matches handleRequest's issued list. The other success response is the fixed 502
(`PostgresRun.gatewayResponse`) that maps only the failure where an external API call's response did not match its
declared type; in that case the `Postgres.withTransaction` call of the same gated body ended with that exception.
The third success response is the fixed 503 `applied sources changed` (`PostgresRun.changedResponse`), the same response
`AppliedGuard.wrap` gives for the decision `changed` (`respond_changed_wire`), that maps only a failure whose error is
`PostgresRun.changedError` (a refusing gate); in that case that `Postgres.withTransaction` call ended with it.
Body reading/HTTP
conversion/Async execution/transport, and the behavior of the JWT verifier and the external DB, are unproved. -/
theorem dispatch_verified_read_safety
    (gate : PostgresRun.Gate) (conninfo : String) (app : Runtime.App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config)
    (userType : Cedar.Spec.EntityType) (verify : String → IO (Option String))
    (generate : IO Authz.Generated) (note : Option String → IO Unit)
    (headers : Std.Http.Headers) (request : Http.Request)
    (w w' : Void IO.RealWorld) (response : Http.Response)
    (h : dispatch (HttpAuth.principalOf userType verify) generate
      (noting note app (PostgresRun.handleStaged gate conninfo app shape external)) headers request w =
        .ok (.ok response) w') :
    ∃ principal wa,
      (HttpAuth.principalOf userType verify headers w = .ok principal wa ∨
        (principal = .anonymous ∧ ∃ e,
          HttpAuth.principalOf userType verify headers w = .error e wa)) ∧
      (principal = .anonymous ∨ ∃ uid token subject,
        principal = .user uid ∧ HttpAuth.bearer headers = some token ∧
        verify token w = .ok (some subject) wa ∧ uid = ⟨userType, subject⟩ ∧
        subject.trimAscii.isEmpty = false ∧ subject.contains '\x00' = false ∧
        userType ≠ Authz.anonymousType) ∧
      ∃ generated wg, generate wa = .ok generated wg ∧
      let authenticated : Runtime.AuthenticatedRequest := { principal, generated, request }
      ∃ wn, note (actionName app authenticated) wg = .ok () wn ∧
      PostgresRun.handleStaged gate conninfo app shape external authenticated wn = .ok response w' ∧
      PostgresShape.validateSchema shape app.schema = .ok () ∧
      ((∃ conn wc w₀ w₁ w₂ wt w₃ w₄ w₅ knowns commands externals exts,
        Postgres.connect conninfo wn = .ok conn wc ∧
        (Postgres.driver conn).status wc = .ok .idle w₀ ∧
        (Postgres.driver conn).command "BEGIN ISOLATION LEVEL SERIALIZABLE" w₀ = .ok "BEGIN" w₁ ∧
        (Postgres.driver conn).status w₁ = .ok .inTransaction w₂ ∧
        gate conn w₂ = .ok () wt ∧
        PostgresRun.StagedRequest app shape (PostgresRun.driver conn external) authenticated
          knowns commands externals exts response wt w₃ ∧
        (Postgres.driver conn).status w₃ = .ok .inTransaction w₄ ∧
        (Postgres.driver conn).command "COMMIT" w₄ = .ok "COMMIT" w₅ ∧
        (Postgres.driver conn).status w₅ = .ok .idle w' ∧
        (∀ i command, (i, command) ∈ commands →
          i.principal = principal ∧ Authz.Authorized app.schema app.policies i ∧
          PostgresShape.validateOperation shape i.store i.op = .ok () ∧
          PostgresSql.operation app.schema i.op = .ok command) ∧
        (∀ e ∈ externals, e.principal = principal ∧ e.generated = generated ∧
          Authz.ExternalAuthorized app.schema app.policies e) ∧
        (ReadSafety.replayRequest app authenticated
            (PostgresRun.requestStagedOutcomes app authenticated knowns exts) = some response ∧
          ∀ row, Outcome.ok (some row) ∈ PostgresRun.requestStagedOutcomes app authenticated knowns exts →
            ∃ i ∈ commands.map Prod.fst,
              i.principal = principal ∧ Authz.Authorized app.schema app.policies i ∧
              ∃ table key, i.op = .read table key ∧ i.store.find? table key = some row) ∧
        (∀ full : Db.Store, PostgresRun.SnapshotRequest app shape (PostgresRun.driver conn external) full
            authenticated knowns exts wt →
          response = (Runtime.handleRequest app full { authenticated with externals := exts }).result ∧
          (commands.map Prod.fst).map (fun i => (i.principal, i.generated, i.action, i.op))
            = (Runtime.handleRequest app full { authenticated with externals := exts }).issued.map
                (fun i => (i.principal, i.generated, i.action, i.op)) ∧
          externals.map Authz.External.view
            = (Runtime.handleRequest app full { authenticated with externals := exts }).external.map
                Authz.External.view)) ∨
       (response = PostgresRun.gatewayResponse ∧ ∃ e, CallSend.isInvalidResponse e = true ∧
        Postgres.withTransaction conninfo (PostgresRun.gated gate (PostgresRun.stagedBody app shape external authenticated)) wn
          = .error e w') ∨
       (response = PostgresRun.changedResponse ∧ ∃ e, PostgresRun.isChanged e = true ∧
        Postgres.withTransaction conninfo (PostgresRun.gated gate (PostgresRun.stagedBody app shape external authenticated)) wn
          = .error e w')) := by
  obtain ⟨principal, wa, ha, generated, wg, hg, hnoting⟩ := dispatch_success _ _ _ _ _ _ _ _ h
  obtain ⟨wn, hnote, hb⟩ := noting_success _ _ _ _ _ _ _ hnoting
  obtain ⟨hvalid, hstaged⟩ :=
    PostgresRun.handleStaged_success gate conninfo app shape external { principal, generated, request } wn w' response hb
  have provenance : principal = .anonymous ∨ ∃ uid token subject,
      principal = .user uid ∧ HttpAuth.bearer headers = some token ∧
      verify token w = .ok (some subject) wa ∧ uid = ⟨userType, subject⟩ ∧
      subject.trimAscii.isEmpty = false ∧ subject.contains '\x00' = false ∧
      userType ≠ Authz.anonymousType := by
    cases ha with
    | inl authenticated =>
      have result := HttpAuth.principalOf_success userType verify headers w wa principal authenticated
      cases principal with
      | anonymous => exact Or.inl rfl
      | user uid =>
        obtain ⟨token, subject, ht, hv, hu, hs⟩ := result.user_verified
        exact Or.inr ⟨uid, token, subject, rfl, ht, hv, hu, hs⟩
    | inr failed => exact Or.inl failed.1
  exact ⟨principal, wa, ha, provenance, generated, wg, hg, wn, hnote, hb, hvalid, hstaged⟩

/-- The response continuation used after dispatch. A backend error only selects a fixed response; its diagnostic text is
never passed into building the response. The gate's refusal does not reach this as an error: `PostgresRun.handleStaged`
returns it as the response `PostgresRun.changedResponse`, built here by `Http.toHttpResponse` and the same as the one
`AppliedGuard.wrap` builds (`respond_changed_wire`). -/
def respond (result : Except IO.Error Http.Response) :
    ContextAsync (Std.Http.Response Std.Http.Body.Any) := do
  match result with
  | .error _ => return ← Std.Http.Response.serviceUnavailable.text "backend unavailable"
  | .ok response => return ← Http.toHttpResponse response

/-- If the real handler's response continuation after dispatch succeeds, the HTTP response is built only from the model
response's status code and body when the backend succeeded, and only from the fixed 503 and fixed body when the backend
failed. The structure matches all the way through building the Full from the fixed Content-Type and the same UTF-8 bytes
and converting it to Any, and the IO state at the end of building is preserved too. No body or header is added based on
the exception content. Reachability of this continuation from dispatch, correspondence with the return value of the
whole async bind, Full consumption/external Mutex behavior/sending are not included. -/
theorem respond_success (result : Except IO.Error Http.Response)
    (ctx : Std.CancellationContext) (w w' : Void IO.RealWorld)
    (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any)))
    (response : Std.Http.Response Std.Http.Body.Any)
    (h : (respond result ctx).toRawBaseIO w = .mk pending w')
    (hv : pending.get = .ok response) :
    let selected : Http.Response := match result with
      | .ok r => r
      | .error _ => ⟨.serviceUnavailable, "backend unavailable", []⟩
    response.line.status = selected.status ∧ ∃ full,
      (Std.Http.Body.Full.ofByteArray selected.body.toUTF8).toRawBaseIO w =
        .mk (.pure (.ok full)) w' ∧
      response = (Http.responseBuilder selected).body
          (Std.Http.Body.Any.ofReplayableBody full) := by
  cases result with
  | ok r => exact HttpResponse.toHttpResponse_any_success r ctx w w' pending response h hv
  | error e =>
    exact HttpResponse.text_any_success Std.Http.Response.serviceUnavailable
      "backend unavailable" ctx w w' pending response h hv

/-- The response built for `PostgresRun.changedResponse` (a transaction that ended with the gate's refusal) is the one
`AppliedGuard.wrap` builds for `Decision.changed`, `Std.Http.Response.serviceUnavailable.text changedBody` followed by
the same Full→Any `return`: the two computations return the task `pending` at the state `w'` from the same starting
state in exactly the same cases, so the status, the headers (Content-Type `text/plain; charset=utf-8` and no other),
the body bytes and their wrapping are the same. Not stated: what the server library does with that response after
that. -/
theorem respond_changed_wire (ctx : Std.CancellationContext) (w w' : Void IO.RealWorld)
    (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any))) :
    (respond (.ok PostgresRun.changedResponse) ctx).toRawBaseIO w = .mk pending w' ↔
      (((do return ← Std.Http.Response.serviceUnavailable.text PostgresRun.changedBody) :
        ContextAsync (Std.Http.Response Std.Http.Body.Any)) ctx).toRawBaseIO w = .mk pending w' := by
  have hb : Http.responseBuilder PostgresRun.changedResponse = Std.Http.Response.serviceUnavailable.header
      Std.Http.Header.Name.contentType (Std.Http.Header.Value.ofString! "text/plain; charset=utf-8") := rfl
  change (((do return ← Http.toHttpResponse PostgresRun.changedResponse) :
    ContextAsync (Std.Http.Response Std.Http.Body.Any)) ctx).toRawBaseIO w = _ ↔ _
  rw [HttpResponse.toHttpResponse_any_iff, HttpResponse.text_any_iff, hb]
  rfl

/-- The response continuation on failure is the same computation regardless of the exception value. From the same
starting IO state, differences in error diagnostics do not change the response that is built. -/
theorem respond_error_independent (e₁ e₂ : IO.Error) :
    respond (.error e₁) = respond (.error e₂) := rfl

/-- An explicit form of the standard immediate IO lift. The IO action runs synchronously as with the previous IO lift,
but the completed result does not register a new task before the response is built. Exceptions and the IO state are
preserved. -/
def immediateIO {α : Type} (action : IO α) : ContextAsync α :=
  fun _ => EAsync.lift action

/-- If the composition of the immediate IO lift and a continuation succeeds, the original IO terminates normally from
the same starting state, and the continuation, from that value and the state right after, returns the same task/final
state as the whole. There is no path by which the continuation turns an IO exception into success. No task-registration
axiom is used. -/
theorem immediateIO_bind_success {α β : Type} (action : IO α)
    (next : α → ContextAsync β) (ctx : Std.CancellationContext)
    (w w' : Void IO.RealWorld) (pending : MaybeTask (Except IO.Error β)) (value : β)
    (h : ((immediateIO action >>= next) ctx).toRawBaseIO w = .mk pending w')
    (hv : pending.get = .ok value) :
    ∃ a wa, action w = .ok a wa ∧
      (next a ctx).toRawBaseIO wa = .mk pending w' := by
  change (EAsync.bind (EAsync.lift action) (fun a => next a ctx)).toRawBaseIO w = _ at h
  have hl : (EAsync.lift action).toRawBaseIO w =
      match action w with
      | .ok a wa => .mk (.pure (.ok a)) wa
      | .error e wa => .mk (.pure (.error e)) wa := by
    change (match action.toBaseIO w with
      | .mk a wa => ST.Out.mk (MaybeTask.pure a) wa) = _
    cases ha : action w <;> simp only [EIO.toBaseIO, ha]
  simp only [EAsync.bind, BaseAsync.bind, BaseAsync.mk, BaseAsync.toRawBaseIO] at h
  simp only [bind, instMonadBaseIO._aux_13, ST.bind] at h
  change EAsync.lift action w = _ at hl
  rw [hl] at h
  cases ha : action w with
  | ok a wa =>
    simp only [ha] at h
    exact ⟨a, wa, rfl, h⟩
  | error e wa =>
    simp only [ha] at h
    change ST.Out.mk (.pure (.error e)) wa = .mk pending w' at h
    cases h
    cases hv

/-- If the composition of the immediate IO lift and a continuation ends with a failure value, either the original IO
failed with that exception from the same starting state, the continuation did not run, and the whole is the already
completed failure in the state the IO left; or the original IO terminated normally and the continuation, from that value
and the state right after, returns the same task/final state as the whole (so the failure is the continuation's). -/
theorem immediateIO_bind_error {α β : Type} (action : IO α)
    (next : α → ContextAsync β) (ctx : Std.CancellationContext)
    (w w' : Void IO.RealWorld) (pending : MaybeTask (Except IO.Error β)) (e : IO.Error)
    (h : ((immediateIO action >>= next) ctx).toRawBaseIO w = .mk pending w')
    (hv : pending.get = .error e) :
    (action w = .error e w' ∧ pending = .pure (.error e)) ∨
      ∃ a wa, action w = .ok a wa ∧ (next a ctx).toRawBaseIO wa = .mk pending w' := by
  change (EAsync.bind (EAsync.lift action) (fun a => next a ctx)).toRawBaseIO w = _ at h
  have hl : (EAsync.lift action).toRawBaseIO w =
      match action w with
      | .ok a wa => .mk (.pure (.ok a)) wa
      | .error e wa => .mk (.pure (.error e)) wa := by
    change (match action.toBaseIO w with
      | .mk a wa => ST.Out.mk (MaybeTask.pure a) wa) = _
    cases ha : action w <;> simp only [EIO.toBaseIO, ha]
  simp only [EAsync.bind, BaseAsync.bind, BaseAsync.mk, BaseAsync.toRawBaseIO] at h
  simp only [bind, instMonadBaseIO._aux_13, ST.bind] at h
  change EAsync.lift action w = _ at hl
  rw [hl] at h
  cases ha : action w with
  | ok a wa =>
    simp only [ha] at h
    exact .inr ⟨a, wa, rfl, h⟩
  | error e₀ wa =>
    simp only [ha] at h
    change ST.Out.mk (.pure (.error e₀)) wa = .mk pending w' at h
    cases h
    cases hv
    exact .inl ⟨rfl, rfl⟩

/-- What the composition of the immediate IO lift and a continuation returns, without assuming how it ended: either
the IO failed from the same starting state, the continuation did not run, and the whole is the already completed failure
with that exception in the state the IO left; or the IO terminated normally and the whole is the continuation's task and
final state from that value and the state right after. -/
theorem immediateIO_bind_result {α β : Type} (action : IO α)
    (next : α → ContextAsync β) (ctx : Std.CancellationContext)
    (w w' : Void IO.RealWorld) (pending : MaybeTask (Except IO.Error β))
    (h : ((immediateIO action >>= next) ctx).toRawBaseIO w = .mk pending w') :
    (∃ e, action w = .error e w' ∧ pending = .pure (.error e)) ∨
      ∃ a wa, action w = .ok a wa ∧ (next a ctx).toRawBaseIO wa = .mk pending w' := by
  change (EAsync.bind (EAsync.lift action) (fun a => next a ctx)).toRawBaseIO w = _ at h
  have hl : (EAsync.lift action).toRawBaseIO w =
      match action w with
      | .ok a wa => .mk (.pure (.ok a)) wa
      | .error e wa => .mk (.pure (.error e)) wa := by
    change (match action.toBaseIO w with
      | .mk a wa => ST.Out.mk (MaybeTask.pure a) wa) = _
    cases ha : action w <;> simp only [EIO.toBaseIO, ha]
  simp only [EAsync.bind, BaseAsync.bind, BaseAsync.mk, BaseAsync.toRawBaseIO] at h
  simp only [bind, instMonadBaseIO._aux_13, ST.bind] at h
  change EAsync.lift action w = _ at hl
  rw [hl] at h
  cases ha : action w with
  | ok a wa =>
    simp only [ha] at h
    exact .inr ⟨a, wa, rfl, h⟩
  | error e₀ wa =>
    simp only [ha] at h
    change ST.Out.mk (.pure (.error e₀)) wa = .mk pending w' at h
    cases h
    exact .inl ⟨e₀, rfl, rfl⟩

/-- The response continuation after dispatch returns a ready result that is a response; it never returns a failure
value, for a backend success and for a backend failure alike (`respond_success` says which response). Says nothing about
whether the conversion returns. -/
theorem respond_ne_error (result : Except IO.Error Http.Response)
    (ctx : Std.CancellationContext) (w w' : Void IO.RealWorld)
    (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any)))
    (h : (respond result ctx).toRawBaseIO w = .mk pending w') :
    (∃ response, pending = .pure (.ok response)) ∧ ∀ e, pending.get ≠ .error e := by
  cases result with
  | ok r => exact HttpResponse.toHttpResponse_any_ne_error r ctx w w' pending h
  | error e =>
    exact HttpResponse.text_any_ne_error Std.Http.Response.serviceUnavailable
      "backend unavailable" ctx w w' pending h

/-- The continuation after the bounded body read. Only a successfully read body reaches authentication and the backend
dispatch. -/
def afterBody
    (authenticate : Std.Http.Headers → IO Authz.Principal)
    (generate : IO Authz.Generated)
    (backend : Runtime.AuthenticatedRequest → IO Http.Response)
    (headers : Std.Http.Headers) (method : Std.Http.Method) (path query : String)
    (body : Except IO.Error String) :
    ContextAsync (Std.Http.Response Std.Http.Body.Any) := do
  match body with
  | .error _ => return ← Std.Http.Response.badRequest.text "request body unreadable"
  | .ok body =>
    let result ← immediateIO (dispatch authenticate generate backend headers { method, path, body, query, headers := Http.selectHeaders headers })
    respond result

/-- The continuation after a failed body read is equal to exactly the computation that builds the fixed 400/fixed body.
The authenticator, generator, backend, headers, method, path and exception value are not used by it. The behavior of the
body read itself and reachability of the continuation from its async bind are not included. -/
theorem afterBody_error
    (authenticate : Std.Http.Headers → IO Authz.Principal)
    (generate : IO Authz.Generated)
    (backend : Runtime.AuthenticatedRequest → IO Http.Response)
    (headers : Std.Http.Headers) (method : Std.Http.Method) (path query : String) (e : IO.Error) :
    afterBody authenticate generate backend headers method path query (.error e) =
      (do return ← Std.Http.Response.badRequest.text "request body unreadable") := rfl

/-- If the whole real computation after a successful body read returns an HTTP response, authentication of the same
request, determination of the server-generated values and the backend call run in order, and the actually returned HTTP
response is built from the state right after that. On backend success only its status code/body is used; on failure only
the fixed 503/fixed body. The return value is exactly the Any wrapping a Full made from the fixed Content-Type and the
same UTF-8 bytes, and no internally fetched rows or exception diagnostics are added while building the response.
PostgresRun.handleStaged_success can be applied to the successful-backend equation (for the production backend).
Reachability from before the body read, Full consumption, sending, and the semantics of the JWT
verifier/clock/randomness/external DB are not included. -/
theorem afterBody_ok_response
    (authenticate : Std.Http.Headers → IO Authz.Principal)
    (generate : IO Authz.Generated)
    (backend : Runtime.AuthenticatedRequest → IO Http.Response)
    (headers : Std.Http.Headers) (method : Std.Http.Method) (path query body : String)
    (ctx : Std.CancellationContext) (w w' : Void IO.RealWorld)
    (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any)))
    (value : Std.Http.Response Std.Http.Body.Any)
    (h : (afterBody authenticate generate backend headers method path query (.ok body) ctx).toRawBaseIO w =
      .mk pending w') (hv : pending.get = .ok value) :
    ∃ result wb principal wa,
      dispatch authenticate generate backend headers { method, path, body, query, headers := Http.selectHeaders headers } w = .ok result wb ∧
      (authenticate headers w = .ok principal wa ∨
        (principal = .anonymous ∧ ∃ e, authenticate headers w = .error e wa)) ∧
      (match result with
      | .ok response => ∃ generated wg, generate wa = .ok generated wg ∧
          backend { principal, generated, request := { method, path, body, query, headers := Http.selectHeaders headers } } wg = .ok response wb
      | .error e => generate wa = .error e wb ∨ ∃ generated wg, generate wa = .ok generated wg ∧
          backend { principal, generated, request := { method, path, body, query, headers := Http.selectHeaders headers } } wg = .error e wb) ∧
      let selected : Http.Response := match result with
        | .ok r => r
        | .error _ => ⟨.serviceUnavailable, "backend unavailable", []⟩
      value.line.status = selected.status ∧ ∃ full,
        (Std.Http.Body.Full.ofByteArray selected.body.toUTF8).toRawBaseIO wb =
          .mk (.pure (.ok full)) w' ∧
        value = (Http.responseBuilder selected).body
            (Std.Http.Body.Any.ofReplayableBody full) := by
  obtain ⟨result, wb, hd, hr⟩ := immediateIO_bind_success
    (dispatch authenticate generate backend headers { method, path, body, query, headers := Http.selectHeaders headers }) respond ctx w w' pending value h hv
  obtain ⟨principal, wa, ha, hb⟩ := dispatch_success _ _ _ _ _ _ _ _ hd
  have hs := respond_success result ctx wb w' pending value hr hv
  cases result <;> exact ⟨_, wb, principal, wa, hd, ha, hb, hs⟩

/-- The whole real continuation after the body read never ends with a failure value, whatever the body read returned
and whatever the authenticator, `generate` and the backend do: when it returns, its result is ready and is a response.
For a failed body read it is the fixed 400 (`afterBody_error`). For a read body, `dispatch` does not end with an
exception (`dispatch_ne_error`), so the continuation after it runs, and that continuation returns a response for a
backend success and for a backend failure alike (`respond_ne_error`). Hence `afterBody_ok_response` describes every
run of the continuation after a read body that returns: an exception of `generate` or of the backend reaches the client
only as the fixed 503. Says nothing about whether the authenticator, `generate`, the backend and the conversion
return. -/
theorem afterBody_ne_error
    (authenticate : Std.Http.Headers → IO Authz.Principal)
    (generate : IO Authz.Generated)
    (backend : Runtime.AuthenticatedRequest → IO Http.Response)
    (headers : Std.Http.Headers) (method : Std.Http.Method) (path query : String)
    (body : Except IO.Error String)
    (ctx : Std.CancellationContext) (w w' : Void IO.RealWorld)
    (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any)))
    (h : (afterBody authenticate generate backend headers method path query body ctx).toRawBaseIO w =
      .mk pending w') :
    (∃ response, pending = .pure (.ok response)) ∧ ∀ e, pending.get ≠ .error e := by
  cases body with
  | error e₀ =>
    exact HttpResponse.text_any_ne_error Std.Http.Response.badRequest
      "request body unreadable" ctx w w' pending h
  | ok body =>
    rcases immediateIO_bind_result
      (dispatch authenticate generate backend headers { method, path, body, query, headers := Http.selectHeaders headers })
      respond ctx w w' pending h with ⟨e, hd, _⟩ | ⟨result, wb, _, hr⟩
    · exact absurd hd (dispatch_ne_error _ _ _ _ _ _ _ _)
    · exact respond_ne_error result ctx wb w' pending hr

/-- The production bounded read, including the conversion from exception to value. Kept separate so that immediate
completion can be connected to the actual handler. -/
def readBody (body : Std.Http.Body.Stream) : ContextAsync (Except IO.Error String) := do
  try
    .ok <$> Std.Http.Body.Stream.readAll body (maximumSize := some Http.maxBodyBytes)
  catch e => pure (.error e)

/-- When the standard readAll with the same bound completes immediately, the real readBody leaves a successful body
unchanged, converts a read exception into a failure value carrying the same exception, and preserves the IO state right
after. The outer value is a success, so this exception never becomes a successful body that proceeds to
authentication/the backend. The internals of readAll itself, whether immediate completion holds, and continued execution
of the task representation are not proved. -/
theorem readBody_readAll_ready (body : Std.Http.Body.Stream) (ctx : Std.CancellationContext)
    (w wb : Void IO.RealWorld) (result : Except IO.Error String)
    (hr : ((Std.Http.Body.Stream.readAll body (maximumSize := some Http.maxBodyBytes) :
      ContextAsync String) ctx).toRawBaseIO w = .mk (.pure result) wb) :
    (readBody body ctx).toRawBaseIO w = .mk (.pure (.ok result)) wb := by
  change (EAsync.tryCatch (EAsync.map Except.ok
    ((Std.Http.Body.Stream.readAll body (maximumSize := some Http.maxBodyBytes) :
      ContextAsync String) ctx)) (fun e => EAsync.pure (.error e))).toRawBaseIO w = _
  simp only [EAsync.tryCatch, EAsync.map, BaseAsync.bind, BaseAsync.map,
    BaseAsync.mk, BaseAsync.toRawBaseIO]
  simp only [bind, instMonadBaseIO._aux_13, ST.bind, Functor.map,
    instMonadBaseIO._aux_1, Function.comp_apply, ST.pure, ST.bind]
  change ((body.readAll (some Http.maxBodyBytes) : ContextAsync String) ctx) w = _ at hr
  rw [hr]
  cases result <;> rfl

/-- The entry point into which the authenticator, the server-generated value generator and the backend are injected.
Production uses `handleVerified` (generator `Generated.fresh`, backend `PostgresRun.handleStaged` behind `noting`; the
backend's response follows a checked COMMIT, except the fixed 502 returned after the `Postgres.withTransaction`
call ended with the exception of an invalid external response, and the fixed 503 `applied sources changed` returned
after it ended with the gate's refusal, `dispatch_verified_read_safety`). Tests pass an
authenticator fixed to anonymous, fixed generated values, and an
in-process Store backend. -/
def handleAuthenticatedWith
    (authenticate : Std.Http.Headers → IO Authz.Principal) (generate : IO Authz.Generated)
    (backend : Runtime.AuthenticatedRequest → IO Http.Response)
    (req : Std.Http.Request Std.Http.Body.Stream) :
    ContextAsync (Std.Http.Response Std.Http.Body.Any) := do
  let method := req.line.method
  let path := Http.pathOf req.line.uri
  let query := Http.queryOf req.line.uri
  if method == .get && path == "/health" then
    return ← Std.Http.Response.ok.text "ok"
  let body ← readBody req.body
  afterBody authenticate generate backend req.line.headers method path query body

/-- The whole real handler for GET /health is equal to the computation that builds the fixed 200/ok. It does not depend
on the body, headers, authenticator, generator or backend, and performs no body read or DB work. The path here is the
result of the existing pathOf; decoding from raw HTTP and sending are not included. -/
theorem handleAuthenticatedWith_health
    (authenticate : Std.Http.Headers → IO Authz.Principal)
    (generate : IO Authz.Generated)
    (backend : Runtime.AuthenticatedRequest → IO Http.Response)
    (req : Std.Http.Request Std.Http.Body.Stream)
    (hm : req.line.method = .get) (hp : Http.pathOf req.line.uri = "/health") :
    handleAuthenticatedWith authenticate generate backend req =
      (do return ← Std.Http.Response.ok.text "ok") := by
  simp only [handleAuthenticatedWith, hm, hp]
  rfl

/-- If, for a non-health request, the actual bounded body read completes immediately, the real handler runs afterBody
with the same request and the read result from the IO state right after the read, and returns its returned task and
final IO state unchanged. This applies to both body success and failure. Immediate completion is a hypothesis of the
proof, not a new trusted assumption. Nothing is claimed about reads returned in task representation (even if already
completed), the partial definitions inside readAll, or transport. -/
theorem handleAuthenticatedWith_body_ready
    (authenticate : Std.Http.Headers → IO Authz.Principal)
    (generate : IO Authz.Generated)
    (backend : Runtime.AuthenticatedRequest → IO Http.Response)
    (req : Std.Http.Request Std.Http.Body.Stream)
    (hn : (req.line.method == .get && Http.pathOf req.line.uri == "/health") = false)
    (ctx : Std.CancellationContext) (w wb : Void IO.RealWorld)
    (body : Except IO.Error String)
    (hr : (readBody req.body ctx).toRawBaseIO w = .mk (.pure (.ok body)) wb) :
    (handleAuthenticatedWith authenticate generate backend req ctx).toRawBaseIO w =
      (afterBody authenticate generate backend req.line.headers req.line.method
        (Http.pathOf req.line.uri) (Http.queryOf req.line.uri) body ctx).toRawBaseIO wb := by
  simp only [handleAuthenticatedWith, hn, Bool.false_eq_true, ↓reduceIte]
  change (EAsync.bind (readBody req.body ctx) (fun body =>
    afterBody authenticate generate backend req.line.headers req.line.method
      (Http.pathOf req.line.uri) (Http.queryOf req.line.uri) body ctx)).toRawBaseIO w = _
  simp only [EAsync.bind, BaseAsync.bind, BaseAsync.mk, BaseAsync.toRawBaseIO]
  simp only [bind, instMonadBaseIO._aux_13, ST.bind]
  change readBody req.body ctx w = _ at hr
  rw [hr]
  rfl

/-- If the standard readAll for a non-health request completes immediately with the same 1 MiB bound, the real handler
reaches afterBody with that successful body or a failure value carrying the same exception. It preserves the IO state
right after the read and the continuation's returned task and final state, and can be connected to the existing
authentication/backend/response-building proofs on body success, or to building the fixed 400 on failure. Immediate
completion of the standard readAll is a hypothesis; reachability or transport for all requests is not guaranteed. -/
theorem handleAuthenticatedWith_readAll_ready
    (authenticate : Std.Http.Headers → IO Authz.Principal)
    (generate : IO Authz.Generated)
    (backend : Runtime.AuthenticatedRequest → IO Http.Response)
    (req : Std.Http.Request Std.Http.Body.Stream)
    (hn : (req.line.method == .get && Http.pathOf req.line.uri == "/health") = false)
    (ctx : Std.CancellationContext) (w wb : Void IO.RealWorld)
    (result : Except IO.Error String)
    (hr : ((Std.Http.Body.Stream.readAll req.body (maximumSize := some Http.maxBodyBytes) :
      ContextAsync String) ctx).toRawBaseIO w = .mk (.pure result) wb) :
    (handleAuthenticatedWith authenticate generate backend req ctx).toRawBaseIO w =
      (afterBody authenticate generate backend req.line.headers req.line.method
        (Http.pathOf req.line.uri) (Http.queryOf req.line.uri) result ctx).toRawBaseIO wb := by
  exact handleAuthenticatedWith_body_ready authenticate generate backend req hn ctx w wb result
    (readBody_readAll_ready req.body ctx w wb result hr)

/-- If, in the real non-health handler, the body read immediately returns a failure value, the whole is exactly the
computation that builds the fixed 400/fixed body from the IO state right after that. The authenticator/backend are not
called, and the read exception's diagnostics are not passed into the response. That the body read itself immediately
returns a failure value, and the behavior of the task representation, are not included. -/
theorem handleAuthenticatedWith_error_response
    (authenticate : Std.Http.Headers → IO Authz.Principal)
    (generate : IO Authz.Generated)
    (backend : Runtime.AuthenticatedRequest → IO Http.Response)
    (req : Std.Http.Request Std.Http.Body.Stream)
    (hn : (req.line.method == .get && Http.pathOf req.line.uri == "/health") = false)
    (ctx : Std.CancellationContext) (w wb : Void IO.RealWorld) (e : IO.Error)
    (hr : (readBody req.body ctx).toRawBaseIO w = .mk (.pure (.ok (.error e))) wb) :
    (handleAuthenticatedWith authenticate generate backend req ctx).toRawBaseIO w =
      (((do return ← Std.Http.Response.badRequest.text "request body unreadable") :
        ContextAsync (Std.Http.Response Std.Http.Body.Any)) ctx).toRawBaseIO wb := by
  exact handleAuthenticatedWith_body_ready authenticate generate backend req hn ctx w wb (.error e) hr

/-- The real handler with injected authenticator, generator and backend, for `GET /health`: when it returns, its result
is ready and is a response, never a failure value. -/
theorem handleAuthenticatedWith_health_ne_error
    (authenticate : Std.Http.Headers → IO Authz.Principal)
    (generate : IO Authz.Generated)
    (backend : Runtime.AuthenticatedRequest → IO Http.Response)
    (req : Std.Http.Request Std.Http.Body.Stream)
    (hm : req.line.method = .get) (hp : Http.pathOf req.line.uri = "/health")
    (ctx : Std.CancellationContext) (w w' : Void IO.RealWorld)
    (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any)))
    (h : (handleAuthenticatedWith authenticate generate backend req ctx).toRawBaseIO w = .mk pending w') :
    (∃ response, pending = .pure (.ok response)) ∧ ∀ e, pending.get ≠ .error e := by
  rw [handleAuthenticatedWith_health authenticate generate backend req hm hp] at h
  exact HttpResponse.text_any_ne_error Std.Http.Response.ok "ok" ctx w w' pending h

/-- The real handler with injected authenticator, generator and backend, for a non-health request whose standard readAll
with the same bound completed immediately (with a body or with an exception): when the handler returns, its result is
ready and is a response, never a failure value (`afterBody_ne_error` from the state right after the read). So under
that hypothesis the `_response` theorems, which assume a returned response, describe every run of the handler that
returns. Immediate completion of the read is a hypothesis; a read returned as a task is not covered. -/
theorem handleAuthenticatedWith_readAll_ne_error
    (authenticate : Std.Http.Headers → IO Authz.Principal)
    (generate : IO Authz.Generated)
    (backend : Runtime.AuthenticatedRequest → IO Http.Response)
    (req : Std.Http.Request Std.Http.Body.Stream)
    (hn : (req.line.method == .get && Http.pathOf req.line.uri == "/health") = false)
    (ctx : Std.CancellationContext) (w wb w' : Void IO.RealWorld)
    (result : Except IO.Error String)
    (hr : ((Std.Http.Body.Stream.readAll req.body (maximumSize := some Http.maxBodyBytes) :
      ContextAsync String) ctx).toRawBaseIO w = .mk (.pure result) wb)
    (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any)))
    (h : (handleAuthenticatedWith authenticate generate backend req ctx).toRawBaseIO w = .mk pending w') :
    (∃ response, pending = .pure (.ok response)) ∧ ∀ e, pending.get ≠ .error e := by
  rw [handleAuthenticatedWith_readAll_ready authenticate generate backend req hn ctx w wb result hr] at h
  exact afterBody_ne_error authenticate generate backend req.line.headers req.line.method
    (Http.pathOf req.line.uri) (Http.queryOf req.line.uri) result ctx wb w' pending h

/-- The real handler with injected authenticator, generator and backend, for any request, when the standard readAll of
the request's body with the same bound completes immediately from every IO state (with a body or with an exception):
when the handler returns, its result is ready and is a response, never a failure value
(`handleAuthenticatedWith_health_ne_error` and `handleAuthenticatedWith_readAll_ne_error`, by the two cases of the
route). The hypothesis about the read is not a property nyxis proves of the HTTP library. -/
theorem handleAuthenticatedWith_ne_error
    (authenticate : Std.Http.Headers → IO Authz.Principal)
    (generate : IO Authz.Generated)
    (backend : Runtime.AuthenticatedRequest → IO Http.Response)
    (req : Std.Http.Request Std.Http.Body.Stream) (ctx : Std.CancellationContext)
    (hread : ∀ w₀ : Void IO.RealWorld, ∃ result wb,
      ((Std.Http.Body.Stream.readAll req.body (maximumSize := some Http.maxBodyBytes) :
        ContextAsync String) ctx).toRawBaseIO w₀ = .mk (.pure result) wb)
    (w w' : Void IO.RealWorld)
    (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any)))
    (h : (handleAuthenticatedWith authenticate generate backend req ctx).toRawBaseIO w = .mk pending w') :
    (∃ response, pending = .pure (.ok response)) ∧ ∀ e, pending.get ≠ .error e := by
  cases hh : (req.line.method == .get && Http.pathOf req.line.uri == "/health") with
  | true =>
    simp only [handleAuthenticatedWith, hh, ↓reduceIte] at h
    exact HttpResponse.text_any_ne_error Std.Http.Response.ok "ok" ctx w w' pending h
  | false =>
    obtain ⟨result, wb, hr⟩ := hread w
    exact handleAuthenticatedWith_readAll_ne_error authenticate generate backend req hh ctx w wb w' result hr
      pending h

/-- The continuation after a receiving route's notification has been read and verified. A rejected notification gets a
fixed response (400 when only the notification ID is missing, 401 otherwise) built without the authenticator, the
generator, the backend, the headers or the body. An accepted notification goes to the same `afterBody` as every other
request, with an authenticator that ignores the headers and returns the route's principal (`route.principal`, of the
route's own entity type; the Authorization header,
a JWT, is not consulted on a receiving route), and with the backend for that notification ID (`backend eventId`; in
production `PostgresRun.handleReceived` for the route's service, which first issues the ID's
`INSERT … ON CONFLICT DO NOTHING` and answers a duplicate (`INSERT 0 0`) with a fixed response). -/
def afterVerdict (route : Receive.Route)
    (generate : IO Authz.Generated)
    (backend : String → Runtime.AuthenticatedRequest → IO Http.Response)
    (headers : Std.Http.Headers) (method : Std.Http.Method) (path query body : String) :
    Receive.Verdict → ContextAsync (Std.Http.Response Std.Http.Body.Any)
  | .rejected .missingEventId => do return ← Std.Http.Response.badRequest.text "notification rejected"
  | .rejected _ => do return ← Std.Http.Response.unauthorized.text "notification rejected"
  | .accepted eventId =>
    afterBody (fun _ => pure route.principal) generate (backend eventId) headers method path query (.ok body)

/-- A rejected notification (other than a missing notification ID) is exactly the computation that builds the fixed
401/fixed body: the generator, the backend, the headers and the body are not used. -/
theorem afterVerdict_rejected (route : Receive.Route) (generate : IO Authz.Generated)
    (backend : String → Runtime.AuthenticatedRequest → IO Http.Response)
    (headers : Std.Http.Headers) (method : Std.Http.Method) (path query body : String)
    (reason : Receive.Rejection) (h : reason ≠ .missingEventId) :
    afterVerdict route generate backend headers method path query body (.rejected reason) =
      (do return ← Std.Http.Response.unauthorized.text "notification rejected") := by
  cases reason <;> first | rfl | exact absurd rfl h

/-- A notification whose declared place holds no ID is exactly the computation that builds the fixed 400/fixed body. -/
theorem afterVerdict_missingEventId (route : Receive.Route) (generate : IO Authz.Generated)
    (backend : String → Runtime.AuthenticatedRequest → IO Http.Response)
    (headers : Std.Http.Headers) (method : Std.Http.Method) (path query body : String) :
    afterVerdict route generate backend headers method path query body (.rejected .missingEventId) =
      (do return ← Std.Http.Response.badRequest.text "notification rejected") := rfl

/-- An accepted notification is exactly `afterBody` with the same headers, method, path, query string and body, an
authenticator that returns the route's principal (`route.principal`) whatever the headers are, and the backend for
the verified
notification ID (so `afterBody_ok_response` applies with that principal and backend). -/
theorem afterVerdict_accepted (route : Receive.Route) (generate : IO Authz.Generated)
    (backend : String → Runtime.AuthenticatedRequest → IO Http.Response)
    (headers : Std.Http.Headers) (method : Std.Http.Method) (path query body eventId : String) :
    afterVerdict route generate backend headers method path query body (.accepted eventId) =
      afterBody (fun _ => pure route.principal) generate (backend eventId) headers method path query (.ok body) := rfl

/-- The continuation after the verdict never ends with a failure value, whatever the verdict, `generate` and the
backend: when it returns, its result is ready and is a response — one of the two fixed rejections, or `afterBody`'s
(`afterBody_ne_error`) for an accepted notification. -/
theorem afterVerdict_ne_error (route : Receive.Route) (generate : IO Authz.Generated)
    (backend : String → Runtime.AuthenticatedRequest → IO Http.Response)
    (headers : Std.Http.Headers) (method : Std.Http.Method) (path query body : String)
    (verdict : Receive.Verdict)
    (ctx : Std.CancellationContext) (w w' : Void IO.RealWorld)
    (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any)))
    (h : (afterVerdict route generate backend headers method path query body verdict ctx).toRawBaseIO w =
      .mk pending w') :
    (∃ response, pending = .pure (.ok response)) ∧ ∀ e, pending.get ≠ .error e := by
  cases verdict with
  | accepted eventId =>
    exact afterBody_ne_error (fun _ => pure route.principal) generate (backend eventId) headers method path query
      (.ok body) ctx w w' pending h
  | rejected reason =>
    cases reason <;> first
      | exact HttpResponse.text_any_ne_error Std.Http.Response.badRequest
          "notification rejected" ctx w w' pending h
      | exact HttpResponse.text_any_ne_error Std.Http.Response.unauthorized
          "notification rejected" ctx w w' pending h

/-- The dispatch that an accepted notification reaches (`afterVerdict_accepted`, then `afterBody`): if it terminates
normally with the backend's response (of any status), the principal is exactly the route's principal
`route.principal` whatever the headers are (the
Authorization header is not consulted), the server-generated values are determined by `generate` from the starting IO
state, the request's action name (`actionName`) is handed to the log line's `note` right after that (`noting`), and the
production backend `PostgresRun.handleReceived` for the route's service and the verified notification ID
terminates normally with the same response for that principal from the IO state right after. Hence (`PostgresRun.handleReceived_success`) the schema
check succeeds and either the transaction ran the gate and then issued the notification ID's insert and then either, on the answer
`INSERT 0 0`, answered a duplicate with the fixed 2xx without the handler, or, on `INSERT 0 1`, ran
the staged execution whose issued SQL is generated only from operations authorized for
the route's principal, whose recorded external effects are authorized for it, whose successful single-row read results
(`Outcome.ok (some row)`) are pointed to by authorized reads and which matches handleRequest (the pure model of the main
theorem, whose requests have an arbitrary principal) on the same initial state when the SELECTs of each stage read that
stage's snapshot of the whole state (SnapshotRequest); ending with COMMIT for a 2xx response and ROLLBACK otherwise — or the response is the fixed 502 for an
external response that did not match its
declared type — or the response is the fixed 503 `applied sources changed` after the transaction ended with an error equal to
`PostgresRun.changedError` (the value a refusing gate ends with). That the notification was really sent by the service rests on the signature check (`Receive.verify`)
and the secret, outside the theorem. -/
theorem dispatch_received_read_safety
    (gate : PostgresRun.Gate) (conninfo : String) (app : Runtime.App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config)
    (route : Receive.Route) (eventId : String) (generate : IO Authz.Generated) (note : Option String → IO Unit)
    (headers : Std.Http.Headers) (request : Http.Request)
    (w w' : Void IO.RealWorld) (response : Http.Response)
    (h : dispatch (fun _ => pure route.principal) generate
      (noting note app (PostgresRun.handleReceived gate conninfo app shape external route.name eventId)) headers request w =
        .ok (.ok response) w') :
    ∃ generated wg, generate w = .ok generated wg ∧
      let authenticated : Runtime.AuthenticatedRequest := { principal := route.principal, generated, request }
      ∃ wn, note (actionName app authenticated) wg = .ok () wn ∧
      PostgresRun.handleReceived gate conninfo app shape external route.name eventId authenticated wn = .ok response w' ∧
      PostgresShape.validateSchema shape app.schema = .ok () ∧
      ((∃ conn wc w₀ w₁ w₂ wt w₃ result wx,
        Postgres.connect conninfo wn = .ok conn wc ∧
        (Postgres.driver conn).status wc = .ok .idle w₀ ∧
        (Postgres.driver conn).command "BEGIN ISOLATION LEVEL SERIALIZABLE" w₀ = .ok "BEGIN" w₁ ∧
        (Postgres.driver conn).status w₁ = .ok .inTransaction w₂ ∧
        gate conn w₂ = .ok () wt ∧
        Postgres.exec conn (PostgresSql.recordReceived route.name eventId).sql
          (PostgresSql.recordReceived route.name eventId).parameters .commandOk wt = .ok result wx ∧
        (((PostgresWrite.reader result).tag wx = .ok "INSERT 0 0" w₃ ∧
          response = PostgresRun.alreadyReceivedResponse) ∨
         (∃ wr knowns commands externals exts,
          (PostgresWrite.reader result).tag wx = .ok "INSERT 0 1" wr ∧
          PostgresRun.StagedRequest app shape (PostgresRun.driver conn external) authenticated
            knowns commands externals exts response wr w₃ ∧
          (∀ i command, (i, command) ∈ commands →
            i.principal = route.principal ∧ Authz.Authorized app.schema app.policies i ∧
            PostgresShape.validateOperation shape i.store i.op = .ok () ∧
            PostgresSql.operation app.schema i.op = .ok command) ∧
          (∀ e ∈ externals, e.principal = route.principal ∧ e.generated = generated ∧
            Authz.ExternalAuthorized app.schema app.policies e) ∧
          (ReadSafety.replayRequest app authenticated
              (PostgresRun.requestStagedOutcomes app authenticated knowns exts) = some response ∧
            ∀ row, Outcome.ok (some row) ∈ PostgresRun.requestStagedOutcomes app authenticated knowns exts →
              ∃ i ∈ commands.map Prod.fst,
                i.principal = route.principal ∧ Authz.Authorized app.schema app.policies i ∧
                ∃ table key, i.op = .read table key ∧ i.store.find? table key = some row) ∧
          (∀ full : Db.Store, PostgresRun.SnapshotRequest app shape (PostgresRun.driver conn external) full
              authenticated knowns exts wr →
            response = (Runtime.handleRequest app full { authenticated with externals := exts }).result ∧
            (commands.map Prod.fst).map (fun i => (i.principal, i.generated, i.action, i.op))
              = (Runtime.handleRequest app full { authenticated with externals := exts }).issued.map
                  (fun i => (i.principal, i.generated, i.action, i.op)) ∧
            externals.map Authz.External.view
              = (Runtime.handleRequest app full { authenticated with externals := exts }).external.map
                  Authz.External.view))) ∧
        ((response.status.isSuccess = true ∧ ∃ w₄ w₅,
            (Postgres.driver conn).status w₃ = .ok .inTransaction w₄ ∧
            (Postgres.driver conn).command "COMMIT" w₄ = .ok "COMMIT" w₅ ∧
            (Postgres.driver conn).status w₅ = .ok .idle w') ∨
         (response.status.isSuccess = false ∧ ∃ w₄,
            (Postgres.driver conn).command "ROLLBACK" w₃ = .ok "ROLLBACK" w₄ ∧
            (Postgres.driver conn).status w₄ = .ok .idle w'))) ∨
       (response = PostgresRun.gatewayResponse ∧ ∃ e, CallSend.isInvalidResponse e = true ∧
        Postgres.withTransactionKeep conninfo (fun response : Http.Response => response.status.isSuccess)
          (PostgresRun.gated gate (PostgresRun.receivedBody app shape external route.name eventId authenticated)) wn = .error e w') ∨
       (response = PostgresRun.changedResponse ∧ ∃ e, PostgresRun.isChanged e = true ∧
        Postgres.withTransactionKeep conninfo (fun response : Http.Response => response.status.isSuccess)
          (PostgresRun.gated gate (PostgresRun.receivedBody app shape external route.name eventId authenticated)) wn = .error e w')) := by
  obtain ⟨principal, wa, ha, hb⟩ := dispatch_success _ _ _ _ _ _ _ _ h
  rcases ha with ha | ⟨_, e, he⟩
  · change EST.Out.ok route.principal w = EST.Out.ok principal wa at ha
    cases ha
    obtain ⟨generated, wg, hg, hnoting⟩ := hb
    obtain ⟨wn, hnote, hr⟩ := noting_success _ _ _ _ _ _ _ hnoting
    exact ⟨generated, wg, hg, wn, hnote, hr,
      PostgresRun.handleReceived_success gate conninfo app shape external route.name eventId _ wn w' response hr⟩
  · change EST.Out.ok route.principal w = EST.Out.error e wa at he
    cases he

/-- Receiving notifications from external services in front of the authenticated entry point `inner`. A request whose
path is not a declared receiving path goes to `inner` unchanged (`handleReceiving_other`). A request to a receiving path
never reaches `inner` (so its Authorization header is never verified as a JWT): its body is read with the same bound,
verified with the route's scheme and secret against the real clock (`Receive.verify`), and continued by `afterVerdict`
with the backend for the route's service (`received <service name>`; in production `PostgresRun.handleReceived`).
-/
def handleReceiving (receive : Receive.Config)
    (generate : IO Authz.Generated)
    (received : String → String → Runtime.AuthenticatedRequest → IO Http.Response)
    (inner : Std.Http.Request Std.Http.Body.Stream → ContextAsync (Std.Http.Response Std.Http.Body.Any))
    (req : Std.Http.Request Std.Http.Body.Stream) :
    ContextAsync (Std.Http.Response Std.Http.Body.Any) := do
  let path := Http.pathOf req.line.uri
  match receive.routeOf path with
  | none => inner req
  | some route =>
    let body ← readBody req.body
    match body with
    | .error _ => return ← Std.Http.Response.badRequest.text "request body unreadable"
    | .ok text =>
      let verdict ← immediateIO (Receive.verify route receive.tolerance req.line.method req.line.headers text)
      afterVerdict route generate (received route.name) req.line.headers req.line.method path (Http.queryOf req.line.uri)
        text verdict

/-- A request whose path is not a receiving path is handled exactly by `inner`. -/
theorem handleReceiving_other (receive : Receive.Config) (generate : IO Authz.Generated)
    (received : String → String → Runtime.AuthenticatedRequest → IO Http.Response)
    (inner : Std.Http.Request Std.Http.Body.Stream → ContextAsync (Std.Http.Response Std.Http.Body.Any))
    (req : Std.Http.Request Std.Http.Body.Stream) (h : receive.routeOf (Http.pathOf req.line.uri) = none) :
    handleReceiving receive generate received inner req = inner req := by
  simp only [handleReceiving, h]

/-- A request to a declared receiving path whose standard readAll with the same bound completed immediately (with a
body or with an exception): when the real `handleReceiving` returns, its result is ready and is a response, never a
failure value. A failed read is the fixed 400. For a read body, the signature check `Receive.verify` does not end with
an exception (`Receive.verify_ne_error`), so the continuation after the verdict runs from the state the check left, and
it returns a response (`afterVerdict_ne_error`). `inner` is not used. Immediate completion of the read is a hypothesis;
a read returned as a task is not covered, and nothing is said about whether the check, `generate` and the backend
return. -/
theorem handleReceiving_route_ne_error (receive : Receive.Config) (generate : IO Authz.Generated)
    (received : String → String → Runtime.AuthenticatedRequest → IO Http.Response)
    (inner : Std.Http.Request Std.Http.Body.Stream → ContextAsync (Std.Http.Response Std.Http.Body.Any))
    (req : Std.Http.Request Std.Http.Body.Stream) (route : Receive.Route)
    (hroute : receive.routeOf (Http.pathOf req.line.uri) = some route)
    (ctx : Std.CancellationContext) (w wb w' : Void IO.RealWorld)
    (result : Except IO.Error String)
    (hr : ((Std.Http.Body.Stream.readAll req.body (maximumSize := some Http.maxBodyBytes) :
      ContextAsync String) ctx).toRawBaseIO w = .mk (.pure result) wb)
    (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any)))
    (h : (handleReceiving receive generate received inner req ctx).toRawBaseIO w = .mk pending w') :
    (∃ response, pending = .pure (.ok response)) ∧ ∀ e, pending.get ≠ .error e := by
  have hb := readBody_readAll_ready req.body ctx w wb result hr
  simp only [handleReceiving, hroute] at h
  change (EAsync.bind (readBody req.body ctx) (fun body =>
    (match body with
      | .error _ => ((do return ← Std.Http.Response.badRequest.text "request body unreadable") :
          ContextAsync (Std.Http.Response Std.Http.Body.Any))
      | .ok text => (immediateIO (Receive.verify route receive.tolerance req.line.method req.line.headers text) >>=
          fun verdict => afterVerdict route generate (received route.name) req.line.headers req.line.method
            (Http.pathOf req.line.uri) (Http.queryOf req.line.uri) text verdict)) ctx)).toRawBaseIO w = _ at h
  simp only [EAsync.bind, BaseAsync.bind, BaseAsync.mk, BaseAsync.toRawBaseIO] at h
  simp only [bind, instMonadBaseIO._aux_13, ST.bind] at h
  change readBody req.body ctx w = _ at hb
  rw [hb] at h
  cases result with
  | error e₀ =>
    exact HttpResponse.text_any_ne_error Std.Http.Response.badRequest
      "request body unreadable" ctx wb w' pending h
  | ok text =>
    rcases immediateIO_bind_result
      (Receive.verify route receive.tolerance req.line.method req.line.headers text)
      (fun verdict => afterVerdict route generate (received route.name) req.line.headers req.line.method
        (Http.pathOf req.line.uri) (Http.queryOf req.line.uri) text verdict)
      ctx wb w' pending h with ⟨e, hv, _⟩ | ⟨verdict, wv, _, hrest⟩
    · exact absurd hv (Receive.verify_ne_error _ _ _ _ _ _ _ _)
    · exact afterVerdict_ne_error route generate (received route.name) req.line.headers req.line.method
        (Http.pathOf req.line.uri) (Http.queryOf req.line.uri) text verdict ctx wv w' pending hrest

/-- The real receiving front for any request, when the standard readAll of the request's body with the same bound
completes immediately from every IO state and `inner`, whenever it returns, returns a ready response: when
`handleReceiving` returns, its result is ready and is a response, never a failure value. A request outside the declared
receiving paths is `inner` (`handleReceiving_other`); a request to a receiving path is
`handleReceiving_route_ne_error`. -/
theorem handleReceiving_ne_error (receive : Receive.Config) (generate : IO Authz.Generated)
    (received : String → String → Runtime.AuthenticatedRequest → IO Http.Response)
    (inner : Std.Http.Request Std.Http.Body.Stream → ContextAsync (Std.Http.Response Std.Http.Body.Any))
    (req : Std.Http.Request Std.Http.Body.Stream) (ctx : Std.CancellationContext)
    (hread : ∀ w₀ : Void IO.RealWorld, ∃ result wb,
      ((Std.Http.Body.Stream.readAll req.body (maximumSize := some Http.maxBodyBytes) :
        ContextAsync String) ctx).toRawBaseIO w₀ = .mk (.pure result) wb)
    (hnext : ∀ (w₀ w₁ : Void IO.RealWorld)
      (p : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any))),
      (inner req ctx).toRawBaseIO w₀ = .mk p w₁ →
        (∃ response, p = .pure (.ok response)) ∧ ∀ e, p.get ≠ .error e)
    (w w' : Void IO.RealWorld)
    (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any)))
    (h : (handleReceiving receive generate received inner req ctx).toRawBaseIO w = .mk pending w') :
    (∃ response, pending = .pure (.ok response)) ∧ ∀ e, pending.get ≠ .error e := by
  cases hroute : receive.routeOf (Http.pathOf req.line.uri) with
  | none =>
    rw [handleReceiving_other receive generate received inner req hroute] at h
    exact hnext w w' pending h
  | some route =>
    obtain ⟨result, wb, hr⟩ := hread w
    exact handleReceiving_route_ne_error receive generate received inner req route hroute ctx w wb w' result hr
      pending h

/-! ### The responses carry no CORS header of their own

The same case analysis as the `_ne_error` theorems above, with a stronger conclusion: whenever one of these layers
returns, its result is a ready response that carries none of the five names the CORS decoration uses
(`Cors.ReturnsFresh`), because every response is a fixed text reply or the conversion of a handler's response
(`Cors.text_any_fresh`, `Cors.toHttpResponse_any_fresh`). The hypotheses are those of the `_ne_error` theorems. -/

/-- The response continuation after dispatch: whenever it returns, a ready response with none of the five names. -/
theorem respond_fresh (result : Except IO.Error Http.Response)
    (ctx : Std.CancellationContext) (w w' : Void IO.RealWorld)
    (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any)))
    (h : (respond result ctx).toRawBaseIO w = .mk pending w') :
    Cors.ReturnsFresh pending := by
  cases result with
  | ok r => exact Cors.toHttpResponse_any_fresh r ctx w w' pending h
  | error e => exact Cors.text_any_fresh .serviceUnavailable "backend unavailable" ctx w w' pending h

/-- The continuation after the bounded body read: whenever it returns, a ready response with none of the five
names. -/
theorem afterBody_fresh
    (authenticate : Std.Http.Headers → IO Authz.Principal)
    (generate : IO Authz.Generated)
    (backend : Runtime.AuthenticatedRequest → IO Http.Response)
    (headers : Std.Http.Headers) (method : Std.Http.Method) (path query : String)
    (body : Except IO.Error String)
    (ctx : Std.CancellationContext) (w w' : Void IO.RealWorld)
    (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any)))
    (h : (afterBody authenticate generate backend headers method path query body ctx).toRawBaseIO w =
      .mk pending w') :
    Cors.ReturnsFresh pending := by
  cases body with
  | error e₀ => exact Cors.text_any_fresh .badRequest "request body unreadable" ctx w w' pending h
  | ok body =>
    rcases immediateIO_bind_result
      (dispatch authenticate generate backend headers { method, path, body, query, headers := Http.selectHeaders headers })
      respond ctx w w' pending h with ⟨e, hd, _⟩ | ⟨result, wb, _, hr⟩
    · exact absurd hd (dispatch_ne_error _ _ _ _ _ _ _ _)
    · exact respond_fresh result ctx wb w' pending hr

/-- The real handler with injected authenticator, generator and backend, for any request, when the standard readAll of
the request's body with the same bound completes immediately from every IO state: whenever the handler returns, a ready
response with none of the five names. -/
theorem handleAuthenticatedWith_fresh
    (authenticate : Std.Http.Headers → IO Authz.Principal)
    (generate : IO Authz.Generated)
    (backend : Runtime.AuthenticatedRequest → IO Http.Response)
    (req : Std.Http.Request Std.Http.Body.Stream) (ctx : Std.CancellationContext)
    (hread : ∀ w₀ : Void IO.RealWorld, ∃ result wb,
      ((Std.Http.Body.Stream.readAll req.body (maximumSize := some Http.maxBodyBytes) :
        ContextAsync String) ctx).toRawBaseIO w₀ = .mk (.pure result) wb)
    (w w' : Void IO.RealWorld)
    (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any)))
    (h : (handleAuthenticatedWith authenticate generate backend req ctx).toRawBaseIO w = .mk pending w') :
    Cors.ReturnsFresh pending := by
  cases hh : (req.line.method == .get && Http.pathOf req.line.uri == "/health") with
  | true =>
    simp only [handleAuthenticatedWith, hh, ↓reduceIte] at h
    exact Cors.text_any_fresh .ok "ok" ctx w w' pending h
  | false =>
    obtain ⟨result, wb, hr⟩ := hread w
    rw [handleAuthenticatedWith_readAll_ready authenticate generate backend req hh ctx w wb result hr] at h
    exact afterBody_fresh authenticate generate backend req.line.headers req.line.method
      (Http.pathOf req.line.uri) (Http.queryOf req.line.uri) result ctx wb w' pending h

/-- The continuation after the verdict: whenever it returns, a ready response with none of the five names. -/
theorem afterVerdict_fresh (route : Receive.Route) (generate : IO Authz.Generated)
    (backend : String → Runtime.AuthenticatedRequest → IO Http.Response)
    (headers : Std.Http.Headers) (method : Std.Http.Method) (path query body : String)
    (verdict : Receive.Verdict)
    (ctx : Std.CancellationContext) (w w' : Void IO.RealWorld)
    (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any)))
    (h : (afterVerdict route generate backend headers method path query body verdict ctx).toRawBaseIO w =
      .mk pending w') :
    Cors.ReturnsFresh pending := by
  cases verdict with
  | accepted eventId =>
    exact afterBody_fresh (fun _ => pure route.principal) generate (backend eventId) headers method path query
      (.ok body) ctx w w' pending h
  | rejected reason =>
    cases reason <;> first
      | exact Cors.text_any_fresh .badRequest "notification rejected" ctx w w' pending h
      | exact Cors.text_any_fresh .unauthorized "notification rejected" ctx w w' pending h

/-- The real receiving front for any request, when the standard readAll of the request's body with the same bound
completes immediately from every IO state and `inner`, whenever it returns, returns a ready response with none of the
five names: whenever `handleReceiving` returns, a ready response with none of the five names. -/
theorem handleReceiving_fresh (receive : Receive.Config) (generate : IO Authz.Generated)
    (received : String → String → Runtime.AuthenticatedRequest → IO Http.Response)
    (inner : Std.Http.Request Std.Http.Body.Stream → ContextAsync (Std.Http.Response Std.Http.Body.Any))
    (req : Std.Http.Request Std.Http.Body.Stream) (ctx : Std.CancellationContext)
    (hread : ∀ w₀ : Void IO.RealWorld, ∃ result wb,
      ((Std.Http.Body.Stream.readAll req.body (maximumSize := some Http.maxBodyBytes) :
        ContextAsync String) ctx).toRawBaseIO w₀ = .mk (.pure result) wb)
    (hnext : ∀ (w₀ w₁ : Void IO.RealWorld)
      (p : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any))),
      (inner req ctx).toRawBaseIO w₀ = .mk p w₁ → Cors.ReturnsFresh p)
    (w w' : Void IO.RealWorld)
    (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any)))
    (h : (handleReceiving receive generate received inner req ctx).toRawBaseIO w = .mk pending w') :
    Cors.ReturnsFresh pending := by
  cases hroute : receive.routeOf (Http.pathOf req.line.uri) with
  | none =>
    rw [handleReceiving_other receive generate received inner req hroute] at h
    exact hnext w w' pending h
  | some route =>
    obtain ⟨result, wb, hr⟩ := hread w
    have hb := readBody_readAll_ready req.body ctx w wb result hr
    simp only [handleReceiving, hroute] at h
    change (EAsync.bind (readBody req.body ctx) (fun body =>
      (match body with
        | .error _ => ((do return ← Std.Http.Response.badRequest.text "request body unreadable") :
            ContextAsync (Std.Http.Response Std.Http.Body.Any))
        | .ok text => (immediateIO (Receive.verify route receive.tolerance req.line.method req.line.headers text) >>=
            fun verdict => afterVerdict route generate (received route.name) req.line.headers req.line.method
              (Http.pathOf req.line.uri) (Http.queryOf req.line.uri) text verdict)) ctx)).toRawBaseIO w = _ at h
    simp only [EAsync.bind, BaseAsync.bind, BaseAsync.mk, BaseAsync.toRawBaseIO] at h
    simp only [bind, instMonadBaseIO._aux_13, ST.bind] at h
    change readBody req.body ctx w = _ at hb
    rw [hb] at h
    cases result with
    | error e₀ => exact Cors.text_any_fresh .badRequest "request body unreadable" ctx wb w' pending h
    | ok text =>
      rcases immediateIO_bind_result
        (Receive.verify route receive.tolerance req.line.method req.line.headers text)
        (fun verdict => afterVerdict route generate (received route.name) req.line.headers req.line.method
          (Http.pathOf req.line.uri) (Http.queryOf req.line.uri) text verdict)
        ctx wb w' pending h with ⟨e, hv, _⟩ | ⟨verdict, wv, _, hrest⟩
      · exact absurd hv (Receive.verify_ne_error _ _ _ _ _ _ _ _)
      · exact afterVerdict_fresh route generate (received route.name) req.line.headers req.line.method
          (Http.pathOf req.line.uri) (Http.queryOf req.line.uri) text verdict ctx wv w' pending hrest

/-- The authenticated PostgreSQL entry point. The verifier returns only a verified subject; header extraction and
principal construction are done by HttpAuth. Server-generated values are determined per request by `Generated.fresh`
(real clock and randomness). The point lookups of decision materials and the COMMIT of authorized operations are exactly
PostgresRun's staged path (`handleStaged`); there is no in-process Store, no principal other than the
anonymous one or the verifier's subject for the request's bearer token (`dispatch_success` with
`HttpAuth.principalOf_success`; for a returned response, `dispatch_verified_read_safety`), no request-derived
generated values,
and no other DB backend. Before the backend runs, the request's action name (`actionName`) is handed to `note`
(`noting`; the real server passes the cell of the request's log line, `RequestLog.wrap`). -/
def handleVerified (gate : PostgresRun.Gate) (conninfo : String) (app : Runtime.App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config) (userType : Cedar.Spec.EntityType) (verify : String → IO (Option String))
    (note : Option String → IO Unit)
    (req : Std.Http.Request Std.Http.Body.Stream) :
    ContextAsync (Std.Http.Response Std.Http.Body.Any) :=
  handleAuthenticatedWith (HttpAuth.principalOf userType verify) Generated.fresh
    (noting note app (PostgresRun.handleStaged gate conninfo app shape external)) req

/-- If, in the real non-health handleVerified, the standard readAll with the same bound returns the body as an immediate
success and the whole returns an HTTP response, then from right after the body, authentication of the same
request/handing the request's action name to `note`/PostgresRun.handleStaged and response building run in consecutive
IO states. On backend success, the model/shape
consistency check succeeds; the new connection, BEGIN, the gate (which returns), the record of the staged execution (for each call: point lookups,
shape check, closure check, decision using only the fetched rows, pre-check of issuance, SQL execution in plan order and
matching) and COMMIT succeed in consecutive IO states; each SQL statement of an issued operation is generated from an
operation authorized for the same principal on the state that operation holds; the response can be reproduced by a
replayer that does not receive the Store, from only the request and each stage's result list; each successful single-row
read result (`Outcome.ok (some row)`) is a row that an authorized read points to among the rows fetched at that stage; and
if the SELECTs of each stage read that stage's snapshot of the whole state (SnapshotRequest), the response and the list of operations
corresponding to the SQL match handleRequest on the same initial state. A user principal matches the subject verified from the bearer token in the same
headers and the type from the core settings. The other forms of backend success are the fixed 502 that maps only the
failure where an external API call's response did not match its declared type, and the fixed 503 `applied sources
changed` (`PostgresRun.changedResponse`) that maps only a failure whose error is `PostgresRun.changedError` (the value a refusing gate ends with; that no other failure carries it is not a theorem); in those cases the
`Postgres.withTransaction` call of the same gated body ended with that exception. On any other backend failure only the fixed
503/fixed body `backend unavailable` is selected. In every case the
returned HTTP value is exactly the Any wrapping a Full built from the selected status code/UTF-8 body, and no internally
fetched rows used for the authorization decision or exception diagnostics are added while building the response. An
immediately successful body is a hypothesis. The internals of readAll/continuation of the task representation, Full
consumption/sending, and the semantics of the JWT verifier and the external DB are not included, and this alone does not
claim safety for all HTTP requests, nor that the theorem statement faithfully expresses the intended proposition. -/
theorem handleVerified_readAll_response
    (gate : PostgresRun.Gate) (conninfo : String) (app : Runtime.App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config)
    (userType : Cedar.Spec.EntityType) (verify : String → IO (Option String)) (note : Option String → IO Unit)
    (req : Std.Http.Request Std.Http.Body.Stream)
    (hn : (req.line.method == .get && Http.pathOf req.line.uri == "/health") = false)
    (ctx : Std.CancellationContext) (w wb w' : Void IO.RealWorld) (body : String)
    (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any)))
    (value : Std.Http.Response Std.Http.Body.Any)
    (hr : ((Std.Http.Body.Stream.readAll req.body (maximumSize := some Http.maxBodyBytes) :
      ContextAsync String) ctx).toRawBaseIO w = .mk (.pure (.ok body)) wb)
    (h : (handleVerified gate conninfo app shape external userType verify note req ctx).toRawBaseIO w =
      .mk pending w') (hv : pending.get = .ok value) :
    ∃ result wd,
      dispatch (HttpAuth.principalOf userType verify) Generated.fresh
        (noting note app (PostgresRun.handleStaged gate conninfo app shape external))
        req.line.headers { method := req.line.method, path := Http.pathOf req.line.uri, body, query := Http.queryOf req.line.uri, headers := Http.selectHeaders req.line.headers }
        wb = .ok result wd ∧
      (respond result ctx).toRawBaseIO wd = .mk pending w' ∧
      (∀ response, result = .ok response →
        ∃ principal wa,
          (HttpAuth.principalOf userType verify req.line.headers wb = .ok principal wa ∨
            (principal = .anonymous ∧ ∃ e,
              HttpAuth.principalOf userType verify req.line.headers wb = .error e wa)) ∧
          (principal = .anonymous ∨ ∃ uid token subject,
            principal = .user uid ∧ HttpAuth.bearer req.line.headers = some token ∧
            verify token wb = .ok (some subject) wa ∧ uid = ⟨userType, subject⟩ ∧
            subject.trimAscii.isEmpty = false ∧ subject.contains '\x00' = false ∧
            userType ≠ Authz.anonymousType) ∧
          ∃ generated wg, Generated.fresh wa = .ok generated wg ∧
          let request : Runtime.AuthenticatedRequest :=
            { principal, generated, request := { method := req.line.method, path := Http.pathOf req.line.uri, body, query := Http.queryOf req.line.uri, headers := Http.selectHeaders req.line.headers } }
          ∃ wn, note (actionName app request) wg = .ok () wn ∧
          PostgresRun.handleStaged gate conninfo app shape external request wn = .ok response wd ∧
          PostgresShape.validateSchema shape app.schema = .ok () ∧
          ((∃ conn wc w₀ w₁ w₂ wt w₃ w₄ w₅ knowns commands externals exts,
            Postgres.connect conninfo wn = .ok conn wc ∧
            (Postgres.driver conn).status wc = .ok .idle w₀ ∧
            (Postgres.driver conn).command "BEGIN ISOLATION LEVEL SERIALIZABLE" w₀ = .ok "BEGIN" w₁ ∧
            (Postgres.driver conn).status w₁ = .ok .inTransaction w₂ ∧
            gate conn w₂ = .ok () wt ∧
            PostgresRun.StagedRequest app shape (PostgresRun.driver conn external) request
              knowns commands externals exts response wt w₃ ∧
            (Postgres.driver conn).status w₃ = .ok .inTransaction w₄ ∧
            (Postgres.driver conn).command "COMMIT" w₄ = .ok "COMMIT" w₅ ∧
            (Postgres.driver conn).status w₅ = .ok .idle wd ∧
            (∀ i command, (i, command) ∈ commands →
              i.principal = principal ∧ Authz.Authorized app.schema app.policies i ∧
              PostgresShape.validateOperation shape i.store i.op = .ok () ∧
              PostgresSql.operation app.schema i.op = .ok command) ∧
            (∀ e ∈ externals, e.principal = principal ∧ e.generated = generated ∧
              Authz.ExternalAuthorized app.schema app.policies e) ∧
            (ReadSafety.replayRequest app request
                (PostgresRun.requestStagedOutcomes app request knowns exts) = some response ∧
              ∀ row, Outcome.ok (some row) ∈ PostgresRun.requestStagedOutcomes app request knowns exts →
                ∃ i ∈ commands.map Prod.fst,
                  i.principal = principal ∧ Authz.Authorized app.schema app.policies i ∧
                  ∃ table key, i.op = .read table key ∧ i.store.find? table key = some row) ∧
            (∀ full : Db.Store, PostgresRun.SnapshotRequest app shape (PostgresRun.driver conn external) full
                request knowns exts wt →
              response = (Runtime.handleRequest app full { request with externals := exts }).result ∧
              (commands.map Prod.fst).map (fun i => (i.principal, i.generated, i.action, i.op))
                = (Runtime.handleRequest app full { request with externals := exts }).issued.map
                    (fun i => (i.principal, i.generated, i.action, i.op)) ∧
              externals.map Authz.External.view
                = (Runtime.handleRequest app full { request with externals := exts }).external.map
                    Authz.External.view)) ∨
           (response = PostgresRun.gatewayResponse ∧ ∃ e, CallSend.isInvalidResponse e = true ∧
            Postgres.withTransaction conninfo (PostgresRun.gated gate (PostgresRun.stagedBody app shape external request)) wn
              = .error e wd) ∨
           (response = PostgresRun.changedResponse ∧ ∃ e, PostgresRun.isChanged e = true ∧
            Postgres.withTransaction conninfo (PostgresRun.gated gate (PostgresRun.stagedBody app shape external request)) wn
              = .error e wd))) ∧
      let selected : Http.Response := match result with
        | .ok r => r
        | .error _ => ⟨.serviceUnavailable, "backend unavailable", []⟩
      value.line.status = selected.status ∧ ∃ full,
        (Std.Http.Body.Full.ofByteArray selected.body.toUTF8).toRawBaseIO wd =
          .mk (.pure (.ok full)) w' ∧
        value = (Http.responseBuilder selected).body
            (Std.Http.Body.Any.ofReplayableBody full) := by
  have hc := handleAuthenticatedWith_readAll_ready
    (HttpAuth.principalOf userType verify) Generated.fresh
    (noting note app (PostgresRun.handleStaged gate conninfo app shape external))
    req hn ctx w wb (.ok body) hr
  change (handleAuthenticatedWith (HttpAuth.principalOf userType verify) Generated.fresh
    (noting note app (PostgresRun.handleStaged gate conninfo app shape external)) req ctx).toRawBaseIO w = _ at h
  rw [hc] at h
  obtain ⟨result, wd, hd, hs⟩ := immediateIO_bind_success
    (dispatch (HttpAuth.principalOf userType verify) Generated.fresh
      (noting note app (PostgresRun.handleStaged gate conninfo app shape external))
      req.line.headers { method := req.line.method, path := Http.pathOf req.line.uri, body, query := Http.queryOf req.line.uri, headers := Http.selectHeaders req.line.headers })
    respond ctx wb w' pending value h hv
  refine ⟨result, wd, hd, hs, ?_, ?_⟩
  · intro response he
    rw [he] at hd
    obtain ⟨principal, wa, ha, hu, generated, wg, hg, wn, hnote, hb, hvalid, hstaged⟩ :=
      dispatch_verified_read_safety gate conninfo app shape external userType verify Generated.fresh note req.line.headers
        { method := req.line.method, path := Http.pathOf req.line.uri, body, query := Http.queryOf req.line.uri, headers := Http.selectHeaders req.line.headers } wb wd response hd
    exact ⟨principal, wa, ha, hu, generated, wg, hg, wn, hnote, hb, hvalid, hstaged⟩
  · have responseShape := respond_success result ctx wd w' pending value hs hv
    cases result <;> exact responseShape

/-- If the real handleVerified for GET /health returns a response, its value is equal to the Any wrapping a Full built
in the same starting IO state from the UTF-8 bytes of the fixed 200/ok. The equation between the whole real entry point
and the fixed text construction is also kept; it does not call body reading, authentication or the backend, and adds no
request body, internally fetched rows or exception diagnostics to the response being built. Immediate completion of the
body read is not required. Full consumption, external Mutex behavior and sending are not included. -/
theorem handleVerified_health_response
    (gate : PostgresRun.Gate) (conninfo : String) (app : Runtime.App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config)
    (userType : Cedar.Spec.EntityType) (verify : String → IO (Option String)) (note : Option String → IO Unit)
    (req : Std.Http.Request Std.Http.Body.Stream)
    (hm : req.line.method = .get) (hp : Http.pathOf req.line.uri = "/health")
    (ctx : Std.CancellationContext) (w w' : Void IO.RealWorld)
    (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any)))
    (value : Std.Http.Response Std.Http.Body.Any)
    (h : (handleVerified gate conninfo app shape external userType verify note req ctx).toRawBaseIO w =
      .mk pending w') (hv : pending.get = .ok value) :
    (handleVerified gate conninfo app shape external userType verify note req ctx).toRawBaseIO w =
      (((do return ← Std.Http.Response.ok.text "ok") :
        ContextAsync (Std.Http.Response Std.Http.Body.Any)) ctx).toRawBaseIO w ∧
    value.line.status = .ok ∧ ∃ full,
      (Std.Http.Body.Full.ofByteArray "ok".toUTF8).toRawBaseIO w =
        .mk (.pure (.ok full)) w' ∧
      value = (Std.Http.Response.ok.header Std.Http.Header.Name.contentType
        (Std.Http.Header.Value.ofString! "text/plain; charset=utf-8")).body
          (Std.Http.Body.Any.ofReplayableBody full) := by
  have hc := handleAuthenticatedWith_health
    (HttpAuth.principalOf userType verify) Generated.fresh
    (noting note app (PostgresRun.handleStaged gate conninfo app shape external)) req hm hp
  change (handleVerified gate conninfo app shape external userType verify note req) = _ at hc
  have he := congrArg (fun action => (action ctx).toRawBaseIO w) hc
  refine ⟨he, ?_⟩
  rw [he] at h
  exact HttpResponse.text_any_success Std.Http.Response.ok "ok" ctx w w' pending value h hv

/-- If, in the real non-health handleVerified, the standard readAll with the same bound immediately returns an exception
and the whole returns a response, its value is equal to the Any wrapping a Full built, from the IO state right after the
read, only from the fixed 400 and the UTF-8 of "request body unreadable". The equation between the real entry point and
the fixed construction is also kept; authentication and the backend are not called, and the read exception is not passed
into the response. Immediate failure of the standard readAll is a hypothesis. Task continuation, read internals, Full
consumption and sending are not included. -/
theorem handleVerified_readAll_error_response
    (gate : PostgresRun.Gate) (conninfo : String) (app : Runtime.App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config)
    (userType : Cedar.Spec.EntityType) (verify : String → IO (Option String)) (note : Option String → IO Unit)
    (req : Std.Http.Request Std.Http.Body.Stream)
    (hn : (req.line.method == .get && Http.pathOf req.line.uri == "/health") = false)
    (ctx : Std.CancellationContext) (w wb w' : Void IO.RealWorld) (e : IO.Error)
    (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any)))
    (value : Std.Http.Response Std.Http.Body.Any)
    (hr : ((Std.Http.Body.Stream.readAll req.body (maximumSize := some Http.maxBodyBytes) :
      ContextAsync String) ctx).toRawBaseIO w = .mk (.pure (.error e)) wb)
    (h : (handleVerified gate conninfo app shape external userType verify note req ctx).toRawBaseIO w =
      .mk pending w') (hv : pending.get = .ok value) :
    (handleVerified gate conninfo app shape external userType verify note req ctx).toRawBaseIO w =
      (((do return ← Std.Http.Response.badRequest.text "request body unreadable") :
        ContextAsync (Std.Http.Response Std.Http.Body.Any)) ctx).toRawBaseIO wb ∧
    value.line.status = .badRequest ∧ ∃ full,
      (Std.Http.Body.Full.ofByteArray "request body unreadable".toUTF8).toRawBaseIO wb =
        .mk (.pure (.ok full)) w' ∧
      value = (Std.Http.Response.badRequest.header Std.Http.Header.Name.contentType
        (Std.Http.Header.Value.ofString! "text/plain; charset=utf-8")).body
          (Std.Http.Body.Any.ofReplayableBody full) := by
  have he := handleAuthenticatedWith_error_response
    (HttpAuth.principalOf userType verify) Generated.fresh
    (noting note app (PostgresRun.handleStaged gate conninfo app shape external))
    req hn ctx w wb e (readBody_readAll_ready req.body ctx w wb (.error e) hr)
  change (handleVerified gate conninfo app shape external userType verify note req ctx).toRawBaseIO w = _ at he
  refine ⟨he, ?_⟩
  rw [he] at h
  exact HttpResponse.text_any_success Std.Http.Response.badRequest
    "request body unreadable" ctx wb w' pending value h hv

/-- The real `handleVerified` for `GET /health`: when it returns, its result is ready and is a response, never a failure
value (so `handleVerified_health_response` describes every run that returns). -/
theorem handleVerified_health_ne_error
    (gate : PostgresRun.Gate) (conninfo : String) (app : Runtime.App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config)
    (userType : Cedar.Spec.EntityType) (verify : String → IO (Option String)) (note : Option String → IO Unit)
    (req : Std.Http.Request Std.Http.Body.Stream)
    (hm : req.line.method = .get) (hp : Http.pathOf req.line.uri = "/health")
    (ctx : Std.CancellationContext) (w w' : Void IO.RealWorld)
    (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any)))
    (h : (handleVerified gate conninfo app shape external userType verify note req ctx).toRawBaseIO w =
      .mk pending w') :
    (∃ response, pending = .pure (.ok response)) ∧ ∀ e, pending.get ≠ .error e :=
  handleAuthenticatedWith_health_ne_error (HttpAuth.principalOf userType verify) Generated.fresh
    (noting note app (PostgresRun.handleStaged gate conninfo app shape external)) req hm hp ctx w w' pending h

/-- The real non-health `handleVerified` whose standard readAll with the same bound completed immediately (with a body
or with an exception): when it returns, its result is ready and is a response, never a failure value. So the hypothesis
"the whole returns an HTTP response" of `handleVerified_readAll_response` and `handleVerified_readAll_error_response`
holds of every such run that returns: a failure of authentication is the anonymous principal, a failure of
`Generated.fresh`, of `note` or of `PostgresRun.handleStaged` (`noting_error`; what the failed backend did is
`PostgresRun.handleStaged_error`) is the fixed 503 `backend unavailable` (a `PostgresRun.handleStaged` whose transaction ended with
`PostgresRun.changedError` does not fail: it terminates normally with the fixed 503 `applied sources changed`), and a failed read is the fixed 400. Immediate completion of the read
is a hypothesis; a read returned as a task is not covered, and nothing is said about whether the verifier, the clock,
the random source and the backend return, nor about consuming and sending the response. -/
theorem handleVerified_readAll_ne_error
    (gate : PostgresRun.Gate) (conninfo : String) (app : Runtime.App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config)
    (userType : Cedar.Spec.EntityType) (verify : String → IO (Option String)) (note : Option String → IO Unit)
    (req : Std.Http.Request Std.Http.Body.Stream)
    (hn : (req.line.method == .get && Http.pathOf req.line.uri == "/health") = false)
    (ctx : Std.CancellationContext) (w wb w' : Void IO.RealWorld)
    (result : Except IO.Error String)
    (hr : ((Std.Http.Body.Stream.readAll req.body (maximumSize := some Http.maxBodyBytes) :
      ContextAsync String) ctx).toRawBaseIO w = .mk (.pure result) wb)
    (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any)))
    (h : (handleVerified gate conninfo app shape external userType verify note req ctx).toRawBaseIO w =
      .mk pending w') :
    (∃ response, pending = .pure (.ok response)) ∧ ∀ e, pending.get ≠ .error e :=
  handleAuthenticatedWith_readAll_ne_error (HttpAuth.principalOf userType verify) Generated.fresh
    (noting note app (PostgresRun.handleStaged gate conninfo app shape external)) req hn ctx w wb w' result hr pending h

/-- Combines CORS, receiving and JWT authentication for a supplied App and verifier. This lower-level composition
does not include the applied-sources guard or request logging; the production startup `ApprovedServer.serve`
composes those layers around the same receiving and JWT handlers directly.
Receiving uses the same generator as `handleVerified` and the staged backend `PostgresRun.handleReceived`, which
issues the notification ID's insert in the same transaction. Other paths go to JWT-authenticated `handleVerified`.
Both backends hand the request's action name to `note` first (`noting`; by default a `note` that drops it). Both
run their transactions with `PostgresRun.ungated`, as this composition has no guard. -/
def handleServed (conninfo : String) (app : Runtime.App) (shape : PostgresShape.Shape)
    (userType : Cedar.Spec.EntityType) (verify : String → IO (Option String)) (cors : Cors.Config)
    (external : ExternalSend.Config) (receive : Receive.Config) (note : Option String → IO Unit := fun _ => pure ()) :
    Std.Http.Request Std.Http.Body.Stream → ContextAsync (Std.Http.Response Std.Http.Body.Any) :=
  Cors.wrap cors (handleReceiving receive Generated.fresh
    (fun service eventId =>
      noting note app (PostgresRun.handleReceived PostgresRun.ungated conninfo app shape external service eventId))
    (handleVerified PostgresRun.ungated conninfo app shape external userType verify note))

/-- Starts the lower-level `handleServed` composition with a supplied App, verifier and receiving configuration.
The production entry point is `ApprovedServer.serve`, which binds the approved sources and JWT verifier and also
installs the applied-sources guard and request logging. -/
def serveVerifiedApp (port : UInt16) (conninfo : String) (app : Runtime.App)
    (shape : PostgresShape.Shape) (userType : Cedar.Spec.EntityType)
    (verify : String → IO (Option String)) (cors : Cors.Config := {})
    (external : ExternalSend.Config := {}) (receive : Receive.Config := {}) : IO Unit :=
  Http.serve port (Std.Http.Server.Handler.ofFn
    (handleServed conninfo app shape userType verify cors external receive))

/-- `noting_success` with its converse: a noting backend returns `response` at the state `w'` exactly when `note`
returned on the request's action name and `backend` then returned `response` on the same request, from the state `note`
left to `w'`. -/
theorem noting_ok_iff (note : Option String → IO Unit) (app : Runtime.App)
    (backend : Runtime.AuthenticatedRequest → IO Http.Response) (request : Runtime.AuthenticatedRequest)
    (w w' : Void IO.RealWorld) (response : Http.Response) :
    noting note app backend request w = .ok response w' ↔
      ∃ wn, note (actionName app request) w = .ok () wn ∧ backend request wn = .ok response w' := by
  refine ⟨noting_success note app backend request w w' response, ?_⟩
  rintro ⟨wn, hn, hb⟩
  unfold noting
  exact (IOTrace.bind_ok _ _ _ _ _).mpr ⟨(), wn, hn, hb⟩

/-- `noting_error` with its converse: a noting backend ends with the error `e` at the state `w'` exactly when either
`note` ended with `e` on the request's action name at `w'` (the backend not run), or `note` returned and `backend`
then failed with `e` on the same request, from the state `note` left to `w'`. -/
theorem noting_error_iff (note : Option String → IO Unit) (app : Runtime.App)
    (backend : Runtime.AuthenticatedRequest → IO Http.Response) (request : Runtime.AuthenticatedRequest)
    (w w' : Void IO.RealWorld) (e : IO.Error) :
    noting note app backend request w = .error e w' ↔
      note (actionName app request) w = .error e w' ∨
        ∃ wn, note (actionName app request) w = .ok () wn ∧ backend request wn = .error e w' := by
  refine ⟨noting_error note app backend request w w' e, ?_⟩
  rintro (hn | ⟨wn, hn, hb⟩)
  · unfold noting
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hn)
  · unfold noting
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨(), wn, hn, hb⟩)

/-- `dispatch_success` with its converse: the dispatch returns `result` at the state `w'` exactly when, for the
principal the authenticator returned on the same headers (anonymous when it threw) and the IO state it left, a success
response is the backend's result on that principal, the generated values `generate` returned from that state and the
same request, and a failure value is the exception of `generate`, or of that backend call after `generate` returned,
each with the IO states linked up to `w'`. With `dispatch_ne_error` this covers every result. The authenticator's
verification, the clock and randomness, and what the backend does are not included. -/
theorem dispatch_ok_iff
    (authenticate : Std.Http.Headers → IO Authz.Principal)
    (generate : IO Authz.Generated)
    (backend : Runtime.AuthenticatedRequest → IO Http.Response)
    (headers : Std.Http.Headers) (request : Http.Request)
    (w w' : Void IO.RealWorld) (result : Except IO.Error Http.Response) :
    dispatch authenticate generate backend headers request w = .ok result w' ↔
      ∃ principal wa,
        (authenticate headers w = .ok principal wa ∨
          (principal = .anonymous ∧ ∃ e, authenticate headers w = .error e wa)) ∧
        (match result with
        | .ok response => ∃ generated wg, generate wa = .ok generated wg ∧
            backend { principal, generated, request } wg = .ok response w'
        | .error e => generate wa = .error e w' ∨ ∃ generated wg, generate wa = .ok generated wg ∧
            backend { principal, generated, request } wg = .error e w') := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨principal, wa, hauth, hres⟩ :=
      dispatch_success authenticate generate backend headers request w w' result h
    refine ⟨principal, wa, hauth, ?_⟩
    cases result <;> exact hres
  rintro ⟨principal, wa, hauth, hres⟩
  unfold dispatch
  change EST.bind (EST.tryCatch (authenticate headers) (fun _ => EST.pure .anonymous))
    (fun principal => EST.tryCatch
      (EST.bind generate (fun generated =>
        EST.bind (backend { principal, generated, request }) (fun response => EST.pure (.ok response))))
      (fun e => EST.pure (.error e))) w = .ok result w'
  unfold EST.bind EST.tryCatch
  rcases hauth with ha | ⟨rfl, e₀, ha⟩
  · cases result with
    | ok response =>
      obtain ⟨generated, wg, hg, hb⟩ := hres
      simp only [ha, hg, hb, EST.pure]
    | error e =>
      rcases hres with hg | ⟨generated, wg, hg, hb⟩
      · simp only [ha, hg, EST.pure]
      · simp only [ha, hg, hb, EST.pure]
  · cases result with
    | ok response =>
      obtain ⟨generated, wg, hg, hb⟩ := hres
      simp only [ha, hg, hb, EST.pure]
    | error e =>
      rcases hres with hg | ⟨generated, wg, hg, hb⟩
      · simp only [ha, hg, EST.pure]
      · simp only [ha, hg, hb, EST.pure]

/-- `respond_success` and `respond_ne_error` with their converse: the response continuation after dispatch returns the
task `pending` at the state `w'` exactly when the Full body built from the UTF-8 bytes of the selected response's body
(the backend's response, or the fixed 503 with the fixed body for a backend failure) from the same starting state is
ready at `w'` and `pending` is the ready response with the line `Http.responseBuilder` builds for the selected response
and that Full wrapped with ofReplayableBody. The construction of the Full is named as an equation of the standard
library's function only; consuming and sending the body are not included. -/
theorem respond_iff (result : Except IO.Error Http.Response)
    (ctx : Std.CancellationContext) (w w' : Void IO.RealWorld)
    (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any))) :
    (respond result ctx).toRawBaseIO w = .mk pending w' ↔
      let selected : Http.Response := match result with
        | .ok r => r
        | .error _ => ⟨.serviceUnavailable, "backend unavailable", []⟩
      ∃ full, (Std.Http.Body.Full.ofByteArray selected.body.toUTF8).toRawBaseIO w = .mk (.pure (.ok full)) w' ∧
        pending = .pure (.ok ((Http.responseBuilder selected).body (Std.Http.Body.Any.ofReplayableBody full))) := by
  cases result with
  | ok r => exact HttpResponse.toHttpResponse_any_iff r ctx w w' pending
  | error e =>
    exact HttpResponse.text_any_iff Std.Http.Response.serviceUnavailable "backend unavailable" ctx w w' pending

/-- When the IO terminates normally, the composition of its immediate lift and a continuation is the continuation from
that value and the state right after (the other direction of `immediateIO_bind_result`'s second case). A lemma about
the lift of any `IO` action. -/
theorem immediateIO_bind_ok {α β : Type} (action : IO α) (next : α → ContextAsync β)
    (ctx : Std.CancellationContext) (w wa : Void IO.RealWorld) (a : α) (ha : action w = .ok a wa) :
    ((immediateIO action >>= next) ctx).toRawBaseIO w = (next a ctx).toRawBaseIO wa := by
  change (EAsync.bind (EAsync.lift action) (fun a => next a ctx)).toRawBaseIO w = _
  have hl : (EAsync.lift action).toRawBaseIO w = .mk (.pure (.ok a)) wa := by
    change (match action.toBaseIO w with
      | .mk a wa => ST.Out.mk (MaybeTask.pure a) wa) = _
    simp only [EIO.toBaseIO, ha]
  simp only [EAsync.bind, BaseAsync.bind, BaseAsync.mk, BaseAsync.toRawBaseIO]
  simp only [bind, instMonadBaseIO._aux_13, ST.bind]
  change EAsync.lift action w = _ at hl
  rw [hl]
  rfl

/-- `afterBody_ok_response` and `afterBody_ne_error` with their converse, one layer: the whole real continuation after a
read body returns the task `pending` at the state `w'` exactly when the dispatch of the same request returned a result
(`dispatch_ok_iff` says which) and the response continuation `respond` on that result, from the state the dispatch
left, returns `pending` at `w'` (`respond_iff` says which response). With `afterBody_error` and
`HttpResponse.text_any_iff` for a failed body read, this covers every result of `afterBody`. Reachability from before
the body read, and whether the authenticator, `generate`, the backend and the conversion return, are not included. -/
theorem afterBody_ok_iff
    (authenticate : Std.Http.Headers → IO Authz.Principal)
    (generate : IO Authz.Generated)
    (backend : Runtime.AuthenticatedRequest → IO Http.Response)
    (headers : Std.Http.Headers) (method : Std.Http.Method) (path query body : String)
    (ctx : Std.CancellationContext) (w w' : Void IO.RealWorld)
    (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any))) :
    (afterBody authenticate generate backend headers method path query (.ok body) ctx).toRawBaseIO w =
        .mk pending w' ↔
      ∃ result wb,
        dispatch authenticate generate backend headers
          { method, path, body, query, headers := Http.selectHeaders headers } w = .ok result wb ∧
        (respond result ctx).toRawBaseIO wb = .mk pending w' := by
  constructor
  · intro h
    rcases immediateIO_bind_result
      (dispatch authenticate generate backend headers
        { method, path, body, query, headers := Http.selectHeaders headers })
      respond ctx w w' pending h with ⟨e, hd, _⟩ | ⟨result, wb, hd, hr⟩
    · exact absurd hd (dispatch_ne_error _ _ _ _ _ _ _ _)
    · exact ⟨result, wb, hd, hr⟩
  · rintro ⟨result, wb, hd, hr⟩
    exact (immediateIO_bind_ok
      (dispatch authenticate generate backend headers
        { method, path, body, query, headers := Http.selectHeaders headers })
      respond ctx w wb result hd).trans hr

/-- A request to a declared receiving path whose standard readAll with the same bound completed immediately: the real
`handleReceiving` is, from the state the read left, the computation that builds the fixed 400 for a failed read, and
for a read body the immediate lift of the signature check `Receive.verify` (the route's scheme and secret, the
configured tolerance, the request's method and headers, the read text) followed by `afterVerdict` on its verdict.
`inner` is not used. Immediate completion of the read is a hypothesis; a read returned as a task is not covered. -/
theorem handleReceiving_route_readAll_ready (receive : Receive.Config) (generate : IO Authz.Generated)
    (received : String → String → Runtime.AuthenticatedRequest → IO Http.Response)
    (inner : Std.Http.Request Std.Http.Body.Stream → ContextAsync (Std.Http.Response Std.Http.Body.Any))
    (req : Std.Http.Request Std.Http.Body.Stream) (route : Receive.Route)
    (hroute : receive.routeOf (Http.pathOf req.line.uri) = some route)
    (ctx : Std.CancellationContext) (w wb : Void IO.RealWorld)
    (result : Except IO.Error String)
    (hr : ((Std.Http.Body.Stream.readAll req.body (maximumSize := some Http.maxBodyBytes) :
      ContextAsync String) ctx).toRawBaseIO w = .mk (.pure result) wb) :
    (handleReceiving receive generate received inner req ctx).toRawBaseIO w =
      ((match result with
        | .error _ => ((do return ← Std.Http.Response.badRequest.text "request body unreadable") :
            ContextAsync (Std.Http.Response Std.Http.Body.Any))
        | .ok text => (immediateIO (Receive.verify route receive.tolerance req.line.method req.line.headers text) >>=
            fun verdict => afterVerdict route generate (received route.name) req.line.headers req.line.method
              (Http.pathOf req.line.uri) (Http.queryOf req.line.uri) text verdict)) ctx).toRawBaseIO wb := by
  have hb := readBody_readAll_ready req.body ctx w wb result hr
  simp only [handleReceiving, hroute]
  change (EAsync.bind (readBody req.body ctx) (fun body =>
    (match body with
      | .error _ => ((do return ← Std.Http.Response.badRequest.text "request body unreadable") :
          ContextAsync (Std.Http.Response Std.Http.Body.Any))
      | .ok text => (immediateIO (Receive.verify route receive.tolerance req.line.method req.line.headers text) >>=
          fun verdict => afterVerdict route generate (received route.name) req.line.headers req.line.method
            (Http.pathOf req.line.uri) (Http.queryOf req.line.uri) text verdict)) ctx)).toRawBaseIO w = _
  simp only [EAsync.bind, BaseAsync.bind, BaseAsync.mk, BaseAsync.toRawBaseIO]
  simp only [bind, instMonadBaseIO._aux_13, ST.bind]
  change readBody req.body ctx w = _ at hb
  rw [hb]
  rfl

/-- `handleReceiving_route_ne_error` with the description of what is returned, in both directions: for a request to a
declared receiving path whose standard readAll with the same bound completed immediately, the real `handleReceiving`
returns the task `pending` at the state `w'` exactly when — for a failed read — the computation that builds the fixed
400 returns it from the state the read left (`HttpResponse.text_any_iff` says which response), or — for a read body —
the signature check `Receive.verify` returned a verdict from the state the read left (`Receive.verify_ok_iff` says
which) and the continuation `afterVerdict` on that verdict, from the state the check left, returns `pending` at `w'`
(`afterVerdict_rejected` / `afterVerdict_missingEventId` with `HttpResponse.text_any_iff` for the two rejections,
`afterVerdict_accepted` with `afterBody_ok_iff` for an accepted one, say which response). Immediate completion of the read is a hypothesis; a read returned as a task is not covered, and nothing is
said about whether the check, `generate` and the backend return. -/
theorem handleReceiving_route_iff (receive : Receive.Config) (generate : IO Authz.Generated)
    (received : String → String → Runtime.AuthenticatedRequest → IO Http.Response)
    (inner : Std.Http.Request Std.Http.Body.Stream → ContextAsync (Std.Http.Response Std.Http.Body.Any))
    (req : Std.Http.Request Std.Http.Body.Stream) (route : Receive.Route)
    (hroute : receive.routeOf (Http.pathOf req.line.uri) = some route)
    (ctx : Std.CancellationContext) (w wb w' : Void IO.RealWorld)
    (result : Except IO.Error String)
    (hr : ((Std.Http.Body.Stream.readAll req.body (maximumSize := some Http.maxBodyBytes) :
      ContextAsync String) ctx).toRawBaseIO w = .mk (.pure result) wb)
    (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any))) :
    (handleReceiving receive generate received inner req ctx).toRawBaseIO w = .mk pending w' ↔
      match result with
      | .error _ => (((do return ← Std.Http.Response.badRequest.text "request body unreadable") :
          ContextAsync (Std.Http.Response Std.Http.Body.Any)) ctx).toRawBaseIO wb = .mk pending w'
      | .ok text => ∃ verdict wv,
          Receive.verify route receive.tolerance req.line.method req.line.headers text wb = .ok verdict wv ∧
          (afterVerdict route generate (received route.name) req.line.headers req.line.method
            (Http.pathOf req.line.uri) (Http.queryOf req.line.uri) text verdict ctx).toRawBaseIO wv =
              .mk pending w' := by
  rw [handleReceiving_route_readAll_ready receive generate received inner req route hroute ctx w wb result hr]
  cases result with
  | error e₀ => exact Iff.rfl
  | ok text =>
    constructor
    · intro h
      rcases immediateIO_bind_result
        (Receive.verify route receive.tolerance req.line.method req.line.headers text)
        (fun verdict => afterVerdict route generate (received route.name) req.line.headers req.line.method
          (Http.pathOf req.line.uri) (Http.queryOf req.line.uri) text verdict)
        ctx wb w' pending h with ⟨e, hv, _⟩ | ⟨verdict, wv, hv, hrest⟩
      · exact absurd hv (Receive.verify_ne_error _ _ _ _ _ _ _ _)
      · exact ⟨verdict, wv, hv, hrest⟩
    · rintro ⟨verdict, wv, hv, hrest⟩
      exact (immediateIO_bind_ok
        (Receive.verify route receive.tolerance req.line.method req.line.headers text)
        (fun verdict => afterVerdict route generate (received route.name) req.line.headers req.line.method
          (Http.pathOf req.line.uri) (Http.queryOf req.line.uri) text verdict)
        ctx wb wv verdict hv).trans hrest

/-- `respond_changed_wire` as an equation of computations from one state: `respond (.ok changedResponse)` and the
computation `AppliedGuard.wrap` builds for the decision `changed` are the same from every state. -/
theorem respond_changed_eq (ctx : Std.CancellationContext) (w : Void IO.RealWorld) :
    (respond (.ok PostgresRun.changedResponse) ctx).toRawBaseIO w =
      (((do return ← Std.Http.Response.serviceUnavailable.text PostgresRun.changedBody) :
        ContextAsync (Std.Http.Response Std.Http.Body.Any)) ctx).toRawBaseIO w := by
  cases h : (((do return ← Std.Http.Response.serviceUnavailable.text PostgresRun.changedBody) :
    ContextAsync (Std.Http.Response Std.Http.Body.Any)) ctx).toRawBaseIO w with
  | mk pending w' => exact (respond_changed_wire ctx w w' pending).mpr h

/-- A request to the real `handleVerified` (not `GET /health`) whose standard readAll with the same bound completed
immediately with the body `body`, whose authentication returned `principal` (or threw, and the principal is anonymous),
whose `Generated.fresh` returned `generated`, whose `note` returned on the request's action name, and whose
`PostgresRun.handleStaged` with the gate `gate` then terminated normally with `PostgresRun.changedResponse` at `w'`
(`PostgresRun.handleStaged_gate_changed`; the gate's refusal) is, from the state the read left, exactly the computation
that builds the fixed 503 `PostgresRun.changedBody` from `w'`: the one `AppliedGuard.wrap` builds for the decision
`changed` (`respond_changed_wire`). Immediate completion of the read is a hypothesis; Full consumption and sending are
not included. -/
theorem handleVerified_readAll_changed
    (gate : PostgresRun.Gate) (conninfo : String) (app : Runtime.App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config)
    (userType : Cedar.Spec.EntityType) (verify : String → IO (Option String)) (note : Option String → IO Unit)
    (req : Std.Http.Request Std.Http.Body.Stream)
    (hn : (req.line.method == .get && Http.pathOf req.line.uri == "/health") = false)
    (ctx : Std.CancellationContext) (w wb : Void IO.RealWorld) (body : String)
    (hr : ((Std.Http.Body.Stream.readAll req.body (maximumSize := some Http.maxBodyBytes) :
      ContextAsync String) ctx).toRawBaseIO w = .mk (.pure (.ok body)) wb)
    (principal : Authz.Principal) (wa : Void IO.RealWorld)
    (hp : HttpAuth.principalOf userType verify req.line.headers wb = .ok principal wa ∨
      (principal = .anonymous ∧ ∃ e, HttpAuth.principalOf userType verify req.line.headers wb = .error e wa))
    (generated : Authz.Generated) (wg wn w' : Void IO.RealWorld)
    (hg : Generated.fresh wa = .ok generated wg)
    (authenticated : Runtime.AuthenticatedRequest)
    (hauth : authenticated = { principal, generated, request :=
      { method := req.line.method, path := Http.pathOf req.line.uri, body, query := Http.queryOf req.line.uri,
        headers := Http.selectHeaders req.line.headers } })
    (hnote : note (actionName app authenticated) wg = .ok () wn)
    (hs : PostgresRun.handleStaged gate conninfo app shape external authenticated wn =
      .ok PostgresRun.changedResponse w') :
    (handleVerified gate conninfo app shape external userType verify note req ctx).toRawBaseIO w =
      (((do return ← Std.Http.Response.serviceUnavailable.text PostgresRun.changedBody) :
        ContextAsync (Std.Http.Response Std.Http.Body.Any)) ctx).toRawBaseIO w' := by
  have hc := handleAuthenticatedWith_readAll_ready
    (HttpAuth.principalOf userType verify) Generated.fresh
    (noting note app (PostgresRun.handleStaged gate conninfo app shape external))
    req hn ctx w wb (.ok body) hr
  change (handleVerified gate conninfo app shape external userType verify note req ctx).toRawBaseIO w = _ at hc
  rw [hc]
  have hd : dispatch (HttpAuth.principalOf userType verify) Generated.fresh
      (noting note app (PostgresRun.handleStaged gate conninfo app shape external)) req.line.headers
      { method := req.line.method, path := Http.pathOf req.line.uri, body, query := Http.queryOf req.line.uri,
        headers := Http.selectHeaders req.line.headers } wb = .ok (.ok PostgresRun.changedResponse) w' := by
    refine (dispatch_ok_iff _ _ _ _ _ _ _ _).mpr ⟨principal, wa, hp, generated, wg, hg, ?_⟩
    subst hauth
    exact (noting_ok_iff _ _ _ _ _ _ _).mpr ⟨wn, hnote, hs⟩
  change ((immediateIO (dispatch (HttpAuth.principalOf userType verify) Generated.fresh
      (noting note app (PostgresRun.handleStaged gate conninfo app shape external)) req.line.headers
      { method := req.line.method, path := Http.pathOf req.line.uri, body, query := Http.queryOf req.line.uri,
        headers := Http.selectHeaders req.line.headers }) >>= respond) ctx).toRawBaseIO wb = _
  rw [immediateIO_bind_ok _ _ ctx wb w' _ hd]
  exact respond_changed_eq ctx w'

/-- The same for an accepted notification on a receiving route, through the real `handleReceiving`: the route's path
selects `route`, the standard readAll completed immediately with `text`, `Receive.verify` returned the verdict
`.accepted eventId`, `Generated.fresh` returned `generated`, `note` returned on the action name of the request (whose
principal is `route.principal`), and the backend `PostgresRun.handleReceived` with the gate `gate`, for the route's
service and `eventId`, behind `noting` as `ApprovedServer.serve` mounts it, terminated normally with
`PostgresRun.changedResponse` at `w'`. Then `handleReceiving` is, from the state the read left, exactly the computation
that builds the fixed 503 `PostgresRun.changedBody` from `w'` (that of `AppliedGuard.wrap` for `changed`). Immediate
completion of the read is a hypothesis; the verdict is a premise (`Receive.verify_ok_iff` says when it is returned). -/
theorem handleReceiving_changed (receive : Receive.Config)
    (gate : PostgresRun.Gate) (conninfo : String) (app : Runtime.App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config) (note : Option String → IO Unit)
    (inner : Std.Http.Request Std.Http.Body.Stream → ContextAsync (Std.Http.Response Std.Http.Body.Any))
    (req : Std.Http.Request Std.Http.Body.Stream) (route : Receive.Route)
    (hroute : receive.routeOf (Http.pathOf req.line.uri) = some route)
    (ctx : Std.CancellationContext) (w wb : Void IO.RealWorld) (text : String)
    (hr : ((Std.Http.Body.Stream.readAll req.body (maximumSize := some Http.maxBodyBytes) :
      ContextAsync String) ctx).toRawBaseIO w = .mk (.pure (.ok text)) wb)
    (eventId : String) (wv : Void IO.RealWorld)
    (hv : Receive.verify route receive.tolerance req.line.method req.line.headers text wb =
      .ok (.accepted eventId) wv)
    (generated : Authz.Generated) (wg wn w' : Void IO.RealWorld)
    (hg : Generated.fresh wv = .ok generated wg)
    (authenticated : Runtime.AuthenticatedRequest)
    (hauth : authenticated = { principal := route.principal, generated, request :=
      { method := req.line.method, path := Http.pathOf req.line.uri, body := text,
        query := Http.queryOf req.line.uri, headers := Http.selectHeaders req.line.headers } })
    (hnote : note (actionName app authenticated) wg = .ok () wn)
    (hs : PostgresRun.handleReceived gate conninfo app shape external route.name eventId authenticated wn =
      .ok PostgresRun.changedResponse w') :
    (handleReceiving receive Generated.fresh
      (fun service eventId => noting note app
        (PostgresRun.handleReceived gate conninfo app shape external service eventId))
      inner req ctx).toRawBaseIO w =
      (((do return ← Std.Http.Response.serviceUnavailable.text PostgresRun.changedBody) :
        ContextAsync (Std.Http.Response Std.Http.Body.Any)) ctx).toRawBaseIO w' := by
  rw [handleReceiving_route_readAll_ready receive Generated.fresh _ inner req route hroute ctx w wb (.ok text) hr]
  change ((immediateIO (Receive.verify route receive.tolerance req.line.method req.line.headers text) >>=
    fun verdict => afterVerdict route Generated.fresh _ req.line.headers req.line.method
      (Http.pathOf req.line.uri) (Http.queryOf req.line.uri) text verdict) ctx).toRawBaseIO wb = _
  rw [immediateIO_bind_ok _ _ ctx wb wv _ hv]
  change (afterBody (fun _ => pure route.principal) Generated.fresh _ req.line.headers req.line.method
    (Http.pathOf req.line.uri) (Http.queryOf req.line.uri) (.ok text) ctx).toRawBaseIO wv = _
  have hd : dispatch (fun _ => pure route.principal) Generated.fresh
      (noting note app (PostgresRun.handleReceived gate conninfo app shape external route.name eventId))
      req.line.headers
      { method := req.line.method, path := Http.pathOf req.line.uri, body := text,
        query := Http.queryOf req.line.uri, headers := Http.selectHeaders req.line.headers } wv =
      .ok (.ok PostgresRun.changedResponse) w' := by
    refine (dispatch_ok_iff _ _ _ _ _ _ _ _).mpr ⟨route.principal, wv, Or.inl rfl, generated, wg, hg, ?_⟩
    subst hauth
    exact (noting_ok_iff _ _ _ _ _ _ _).mpr ⟨wn, hnote, hs⟩
  unfold afterBody
  change ((immediateIO (dispatch (fun _ => pure route.principal) Generated.fresh
      (noting note app (PostgresRun.handleReceived gate conninfo app shape external route.name eventId))
      req.line.headers _) >>= respond) ctx).toRawBaseIO wv = _
  rw [immediateIO_bind_ok _ _ ctx wv w' _ hd]
  exact respond_changed_eq ctx w'

end Nyxis.Internal.PostgresHttp
