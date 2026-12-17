import Nyxis.Internal.PostgresRun
import Nyxis.Internal.Generated
import Nyxis.Internal.Log
import Nyxis.Internal.IOTrace

/-! Triggering scheduled jobs (Assumptions 2 and 3; core-only).

Runs the scheduled jobs the app declares (`Runtime.App.jobs`; `Job := Generated → Handler Unit`, the same type as a
handler, with no IO) inside the same process at a fixed interval (core setting), with the service principal
(`Authz.Principal.service`; its ID is the core setting `NYXIS_SERVICE_PRINCIPAL`, not a JWT) and fresh server-generated
values (`Generated.fresh`), through the same staged path as HTTP requests (`PostgresRun.handleStaged`;
`AuthenticatedRequest.job := some i` makes `App.handlerOf` select the job). The HTTP entry builds requests with
`job := none` (`PostgresHttp.dispatch` leaves the field at its default; `ApprovedServer.readAll_response` states the
request it hands on), and the service principal never becomes the principal of an HTTP request: on the authenticated
entry the principal is the anonymous one or a user of the configured user type, which is not `Service`
(`ApprovedServer.readAll_response`, for a request other than `GET /health` whose body read finished at once, whose dispatch returned a response
and whose HTTP response was built); on a receiving route it is
the route's own type (`Receive.Route.principal`; that an accepted notification is handled with it is
`PostgresHttp.afterVerdict_accepted` with `PostgresHttp.dispatch_received_read_safety`, not composed with what follows
into one statement about a request), which is not `Service` for a route loaded from the destinations of
a schema that `CedarSchema.parse` returned (`Receive.Config.load_unreserved_of_parse`; that the schema the server holds
is such a value is the build-time embedding, which no theorem states).

- At most one run of `PostgresRun.handleStaged` (its own transaction behind the gate given to `tick`, as for other requests) per job, per trigger,
  after one call of `Generated.fresh`; none when that call fails (`tick_result`). Failures (DB, or the equivalent of a 503 from external effects) are discarded and the job runs again
  on the next trigger. By the definitions (not a theorem), no diagnostic text is written (only the fixed classes `databaseUnreachable` /
  `databaseStatementFailed` that `Postgres.connect` / `exec` emit).
- If the approved schema does not declare the reserved type `Service` (if `Authz.serviceType` is not in the type
  environment), the jobs are not started (every request would simply be rejected by the decision's precondition check,
  so this fails at startup as a configuration error). An app that declares scheduled jobs but has no configuration also
  fails at startup (to avoid silently doing nothing).

Proved here: one trigger (`tick_result`, `tick_success`) never throws and runs each job index once, in order, each as
one call of `Generated.fresh` followed (when it returned) by one call of `PostgresRun.handleStaged` with the service
principal. The
repetition `loop` (defined by `partial_fixpoint`; it runs on its own thread) has its unfolding equation (`loop_eq`), one
iteration is the sleep of the configured interval and then one trigger (`loop_iteration`), and it never returns
normally (`loop_ne_ok`); that the runtime runs the thread is not proved. For the configuration: what `Config.parse`
accepts (`validId_chars`, `parsePrincipal_some`, `Config.parse_some`), what every `Config` satisfies (`Config.valid`, `Config.parse_millis`), what a normal
termination of `check` / `start` implies (`check_success`, `start_success`), and what a failed one is (`check_error`,
`start_error`).
-/
namespace Nyxis.Internal.Jobs

open Nyxis
open Nyxis.Runtime

/-- A service principal ID: printable ASCII, containing neither `"` nor `\` (1-128 characters). -/
def validId (s : String) : Bool :=
  s.length > 0 && s.length ≤ 128 && s.toList.all fun c => 33 ≤ c.toNat && c.toNat ≤ 126 && c != '"' && c != '\\'

/-- Scheduled-job configuration. Every value carries the proofs that the ID passed `validId` and that the interval is
    in 1 to 86400, so these hold for any `Config`, however it was built. -/
structure Config where
  /-- The service principal's ID (the `<id>` in `Service::"<id>"`). -/
  principal : String
  /-- The trigger interval (seconds; 1-86400). -/
  intervalSeconds : Nat
  principal_valid : validId principal = true
  interval_pos : 1 ≤ intervalSeconds
  interval_le : intervalSeconds ≤ 86400

/-- The value of `NYXIS_SERVICE_PRINCIPAL`: either of the form `Service::"<id>"` or the ID itself. -/
def parsePrincipal (s : String) : Option String :=
  let s := s.trimAscii.toString
  let id : String := if s.startsWith "Service::\"" && s.endsWith "\"" && s.length > "Service::\"\"".length
    then ((s.drop "Service::\"".length).dropEnd 1).toString else s
  if validId id then some id else none

/-- An ID that passed `validId` has 1 to 128 characters, each printable ASCII other than the space (code 33 to 126)
    and neither `"` nor `\`. In particular it contains no whitespace, control character or quote. -/
theorem validId_chars (s : String) (h : validId s = true) :
    0 < s.length ∧ s.length ≤ 128 ∧
      ∀ c ∈ s.toList, 33 ≤ c.toNat ∧ c.toNat ≤ 126 ∧ c ≠ '"' ∧ c ≠ '\\' := by
  simp only [validId, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨hp, hl⟩, hc⟩ := h
  refine ⟨hp, hl, fun c hm => ?_⟩
  obtain ⟨⟨⟨a, b⟩, c'⟩, d⟩ := hc c hm
  exact ⟨a, b, c', d⟩

/-- An ID the actual `parsePrincipal` returns passed `validId` (so `validId_chars` applies to it), and it is either the
    setting with the surrounding ASCII whitespace trimmed, or — only when that text starts with `Service::"` and ends
    with `"` — that text without the leading `Service::"` and the last character. Says nothing about which of the two
    it is when the text has that form, nor how `String.trimAscii`, `drop` and `dropEnd` read the text. -/
theorem parsePrincipal_some (s id : String) (h : parsePrincipal s = some id) :
    validId id = true ∧
      (id = s.trimAscii.toString ∨
        (s.trimAscii.toString.startsWith "Service::\"" = true ∧ s.trimAscii.toString.endsWith "\"" = true ∧
          id = ((s.trimAscii.toString.drop "Service::\"".length).dropEnd 1).toString)) := by
  unfold parsePrincipal at h
  simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨hv, hid⟩ := h
  refine ⟨hid ▸ hv, ?_⟩
  rw [← hid]
  split
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    exact .inr ⟨hc.1.1, hc.1.2, rfl⟩
  · exact .inl rfl

/-- Checks and builds the configuration (`NYXIS_SERVICE_PRINCIPAL` and `NYXIS_JOB_INTERVAL_SECONDS`). -/
def Config.parse (principal interval : String) : Option Config :=
  match hp : parsePrincipal principal with
  | none => none
  | some id =>
    match interval.trimAscii.toString.toNat? with
    | none => none
    | some n =>
      if h : 1 ≤ n ∧ n ≤ 86400 then some ⟨id, n, (parsePrincipal_some principal id hp).1, h.1, h.2⟩ else none

/-- A configuration the actual `Config.parse` returns has the ID `parsePrincipal` returned for the first setting, and an
    interval that is the number `String.toNat?` read from the trimmed second setting and lies in 1 to 86400. (That the
    ID passed `validId` and the interval is in 1 to 86400 holds for every `Config`: `Config.valid`.) -/
theorem Config.parse_some (principal interval : String) (c : Config)
    (h : Config.parse principal interval = some c) :
    parsePrincipal principal = some c.principal ∧
      interval.trimAscii.toString.toNat? = some c.intervalSeconds ∧
      1 ≤ c.intervalSeconds ∧ c.intervalSeconds ≤ 86400 := by
  unfold Config.parse at h
  split at h
  · cases h
  · rename_i id hp
    split at h
    · cases h
    · rename_i n hn
      split at h
      · rename_i hr
        cases h
        exact ⟨hp, hn, hr.1, hr.2⟩
      · cases h

/-- For every `Config`, whatever built it: the ID passed `validId` and the interval is in 1 to 86400. -/
theorem Config.valid (c : Config) :
    validId c.principal = true ∧ 1 ≤ c.intervalSeconds ∧ c.intervalSeconds ≤ 86400 :=
  ⟨c.principal_valid, c.interval_pos, c.interval_le⟩

/-- For every `Config`, whatever built it, the milliseconds `loop` passes to `IO.sleep` are the interval times 1000: the
    conversion to `UInt32` does not wrap (at most 86,400,000). -/
theorem Config.parse_millis (c : Config) :
    (c.intervalSeconds * 1000).toUInt32.toNat = c.intervalSeconds * 1000 := by
  have hu := c.interval_le
  simp only [Nat.toUInt32, UInt32.toNat_ofNat']
  omega

/-- The request summary for a scheduled-job trigger (a fixed value not used for routing). -/
def request : Http.Request := { method := .post, path := "", body := "" }

/-- One trigger: runs each scheduled job in turn through the staged path with fresh generated values and the service
    principal. Failures are discarded, and so is every response, including the fixed responses `handleStaged` turns two
    failures into (`PostgresRun.gatewayResponse`; `PostgresRun.changedResponse` for a run the gate refused, which
    therefore ends normally here and not with an error): `tick` itself writes no line for a run either way (by its definition, not a theorem; `Postgres.connect` / `exec`
    write their fixed classes and the gate may record `changed`). -/
def tick (gate : PostgresRun.Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape) (external : ExternalSend.Config)
    (config : Config) : IO Unit := do
  for i in [0:app.jobs.length] do
    try
      let generated ← Generated.fresh
      let _ ← PostgresRun.handleStaged gate conninfo app shape external
        { principal := .service config.principal, generated, request, job := some i }
    catch _ => pure ()

/-- What one job's turn inside `tick` did, between two consecutive IO states: either `Generated.fresh` failed and nothing
    else ran, or it returned `generated` and `PostgresRun.handleStaged` was then called once — with the configured
    service principal, that `generated`, the fixed `request` and `job := some i` — and returned or failed. -/
def Turn (gate : PostgresRun.Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape) (external : ExternalSend.Config)
    (config : Config) (i : Nat) (w w' : Void IO.RealWorld) : Prop :=
  (∃ e, Generated.fresh w = .error e w') ∨
  ∃ generated wm, Generated.fresh w = .ok generated wm ∧
    ((∃ response, PostgresRun.handleStaged gate conninfo app shape external
        { principal := .service config.principal, generated, request, job := some i } wm = .ok response w') ∨
     (∃ e, PostgresRun.handleStaged gate conninfo app shape external
        { principal := .service config.principal, generated, request, job := some i } wm = .error e w'))

/-- The turns of the listed jobs, in order; adjacent turns share the IO state. -/
inductive Turns (gate : PostgresRun.Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape) (external : ExternalSend.Config)
    (config : Config) : List Nat → Void IO.RealWorld → Void IO.RealWorld → Prop where
  | nil (w) : Turns gate conninfo app shape external config [] w w
  | cons {i is w wm w'} : Turn gate conninfo app shape external config i w wm →
      Turns gate conninfo app shape external config is wm w' → Turns gate conninfo app shape external config (i :: is) w w'

/-- The body of `tick`'s loop for job `i` (the same term as in `tick`; used only to state the proofs). -/
private def turn (gate : PostgresRun.Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape) (external : ExternalSend.Config)
    (config : Config) (i : Nat) (_ : PUnit) : IO (ForInStep PUnit) := do
  try
    let generated ← Generated.fresh
    let _ ← PostgresRun.handleStaged gate conninfo app shape external
      { principal := .service config.principal, generated, request, job := some i }
  catch _ => pure ()
  pure (ForInStep.yield ⟨⟩)

private theorem turn_result (gate : PostgresRun.Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config) (config : Config) (i : Nat) (u : PUnit) (w : Void IO.RealWorld) :
    ∃ w', turn gate conninfo app shape external config i u w = .ok (ForInStep.yield ⟨⟩) w' ∧
      Turn gate conninfo app shape external config i w w' := by
  unfold Turn
  cases hf : Generated.fresh w with
  | error e we =>
    refine ⟨we, ?_, .inl ⟨e, rfl⟩⟩
    change EST.bind (EST.tryCatch (EST.bind Generated.fresh _) _) _ w = _
    simp only [EST.bind, EST.tryCatch, hf]
    rfl
  | ok generated wm =>
    cases hs : PostgresRun.handleStaged gate conninfo app shape external
        { principal := .service config.principal, generated, request, job := some i } wm with
    | error e we =>
      refine ⟨we, ?_, .inr ⟨generated, wm, rfl, .inr ⟨e, hs⟩⟩⟩
      change EST.bind (EST.tryCatch (EST.bind Generated.fresh (fun g => EST.bind _ _)) _) _ w = _
      simp only [EST.bind, EST.tryCatch, hf, hs]
      rfl
    | ok response wr =>
      refine ⟨wr, ?_, .inr ⟨generated, wm, rfl, .inl ⟨response, hs⟩⟩⟩
      change EST.bind (EST.tryCatch (EST.bind Generated.fresh (fun g => EST.bind _ _)) _) _ w = _
      simp only [EST.bind, EST.tryCatch, hf, hs]
      rfl

private theorem turns_result (gate : PostgresRun.Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config) (config : Config) (is : List Nat) (w : Void IO.RealWorld) :
    ∃ w', forIn is PUnit.unit (turn gate conninfo app shape external config) w = .ok ⟨⟩ w' ∧
      Turns gate conninfo app shape external config is w w' := by
  induction is generalizing w with
  | nil => exact ⟨w, rfl, .nil _⟩
  | cons i is ih =>
    obtain ⟨wm, hm, ht⟩ := turn_result gate conninfo app shape external config i ⟨⟩ w
    obtain ⟨w', hr, hts⟩ := ih wm
    refine ⟨w', ?_, .cons ht hts⟩
    rw [List.forIn_cons]
    exact (IOTrace.bind_ok _ _ _ _ _).mpr ⟨_, wm, hm, hr⟩

/-- One trigger never fails, whatever the jobs do: from every IO state the actual `tick` completes, and what it did is
    one turn (`Turn`) for each index `0, 1, …, app.jobs.length - 1`, each once and in this order, with consecutive IO
    states. So a job whose run fails (`Generated.fresh` or `handleStaged` throwing) neither stops the later jobs of the
    same trigger nor makes `tick` throw. Says nothing about what a failed `handleStaged` did before failing, nor about
    `loop`. -/
theorem tick_result (gate : PostgresRun.Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape) (external : ExternalSend.Config)
    (config : Config) (w : Void IO.RealWorld) :
    ∃ w', tick gate conninfo app shape external config w = .ok () w' ∧
      Turns gate conninfo app shape external config (List.range app.jobs.length) w w' := by
  obtain ⟨w', hr, hts⟩ := turns_result gate conninfo app shape external config (List.range' 0 app.jobs.length) w
  refine ⟨w', ?_, by simpa [List.range_eq_range'] using hts⟩
  refine (IOTrace.bind_ok _ _ _ _ _).mpr ⟨⟨⟩, w', ?_, rfl⟩
  change forIn [0:app.jobs.length] PUnit.unit (turn gate conninfo app shape external config) w = _
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simpa [Std.Legacy.Range.size] using hr

/-- Every completion of the actual `tick` is the sequence of turns of `tick_result`: `tick` is a function of the IO
    state, so its end state is the one `tick_result` describes. -/
theorem tick_success (gate : PostgresRun.Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape) (external : ExternalSend.Config)
    (config : Config) (w w' : Void IO.RealWorld) (h : tick gate conninfo app shape external config w = .ok () w') :
    Turns gate conninfo app shape external config (List.range app.jobs.length) w w' := by
  obtain ⟨w'', hr, hts⟩ := tick_result gate conninfo app shape external config w
  rw [hr] at h
  cases h
  exact hts

/-- The actual `tick` never ends with an error (`tick_result` read as a statement about failures): no failure of a job,
    of `Generated.fresh` or of `PostgresRun.handleStaged` reaches `loop` through `tick`. -/
theorem tick_ne_error (gate : PostgresRun.Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape) (external : ExternalSend.Config)
    (config : Config) (w w' : Void IO.RealWorld) (e : IO.Error) :
    tick gate conninfo app shape external config w ≠ .error e w' := by
  obtain ⟨w'', hr, _⟩ := tick_result gate conninfo app shape external config w
  rw [hr]
  intro h
  cases h

/-- Repeats the trigger at a fixed interval. -/
def loop (gate : PostgresRun.Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape) (external : ExternalSend.Config)
    (config : Config) : IO Unit := do
  IO.sleep (config.intervalSeconds * 1000).toUInt32
  tick gate conninfo app shape external config
  loop gate conninfo app shape external config
partial_fixpoint

/-! ### The repetition: the unfolding of `loop` and one iteration

`loop` is defined by `partial_fixpoint` (the recursive call is in tail position in `IO`), so it has its unfolding
equation in the logic. The theorems below are about the actual `loop`. A run that never ends has no result to describe;
in the logic the value of such a run is an unspecified error. Not stated: how often `loop` iterates, what `IO.sleep`
does in the outside world, and that the runtime runs the task started by `start`. -/

/-- The unfolding of the actual `loop`: `IO.sleep` for the configured interval in milliseconds, then one `tick`, then
    `loop` again. Says nothing about how often `loop` iterates, nor that the runtime runs the task. -/
theorem loop_eq (gate : PostgresRun.Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape) (external : ExternalSend.Config)
    (config : Config) :
    loop gate conninfo app shape external config = (do
      IO.sleep (config.intervalSeconds * 1000).toUInt32
      tick gate conninfo app shape external config
      loop gate conninfo app shape external config) :=
  loop.eq_1 gate conninfo app shape external config

/-- One iteration of the actual `loop`, from every IO state `w`: the one call of `IO.sleep` with the configured
    interval in milliseconds (as a `UInt32`; `Config.parse_millis` says it does not wrap for any configuration)
    returns at some state `w₁` (`IO.sleep` is an action of `BaseIO` and has no error), the turns of one trigger
    (`tick`; `tick_ok_iff`) lead from `w₁` to some state `w₂`, and `loop` from `w` is `loop` from `w₂`. So the sleep
    comes before the trigger in every iteration, nothing else runs in between, and no failure of a job ends the
    repetition. Says nothing about how long `IO.sleep` takes, nor about how often `loop` iterates. -/
theorem loop_iteration (gate : PostgresRun.Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape) (external : ExternalSend.Config)
    (config : Config) (w : Void IO.RealWorld) :
    ∃ w₁ w₂, (IO.sleep (config.intervalSeconds * 1000).toUInt32 : IO Unit) w = .ok () w₁ ∧
      Turns gate conninfo app shape external config (List.range app.jobs.length) w₁ w₂ ∧
      loop gate conninfo app shape external config w = loop gate conninfo app shape external config w₂ := by
  have hs : ∃ w₁, (IO.sleep (config.intervalSeconds * 1000).toUInt32 : IO Unit) w = .ok () w₁ := by
    cases hx : (IO.sleep (config.intervalSeconds * 1000).toUInt32 : IO Unit) w with
    | ok u w₁ => exact ⟨w₁, rfl⟩
    | error e w₁ => exact absurd hx (IOTrace.baseIO_ne_error _ _ _ _)
  obtain ⟨w₁, hs⟩ := hs
  obtain ⟨w₂, ht, hts⟩ := tick_result gate conninfo app shape external config w₁
  refine ⟨w₁, w₂, hs, hts, ?_⟩
  have h := congrFun (loop_eq gate conninfo app shape external config) w
  rw [h, IOTrace.bind_of_ok hs, IOTrace.bind_of_ok ht]

open Lean.Order in
/-- The actual `loop` never returns normally: no run of it ends with a result. Proved by fixpoint induction on the
    definition (a normal return would be the normal return of the recursive call). Together with `loop_iteration`:
    the repetition is not ended by the sleep or by a trigger. Says nothing about a run that ends with an error; in the
    logic a run that never ends has an unspecified error as its value, so this is not a statement that `loop` runs
    forever in the outside world. -/
theorem loop_ne_ok (gate : PostgresRun.Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape) (external : ExternalSend.Config)
    (config : Config) (w w' : Void IO.RealWorld) :
    loop gate conninfo app shape external config w ≠ .ok () w' := by
  have key : ∀ w w', loop gate conninfo app shape external config w ≠ .ok () w' := by
    refine loop.fixpoint_induct gate conninfo app shape external config (fun f => ∀ w w', f w ≠ .ok () w') ?_ ?_
    · refine @admissible_pi_apply (Void IO.RealWorld) (fun s => FlatOrder (EST.bot (ε := IO.Error) (α := Unit) s))
        (fun _ => FlatOrder.instCCPO) (fun w x => ∀ w', x ≠ .ok () w') ?_
      intro w
      apply admissible_flatOrder
      intro w' hbot
      cases hbot
    · intro f ih w w' hf
      obtain ⟨_, w₁, _, hf⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hf
      obtain ⟨_, w₂, _, hf⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hf
      exact ih _ _ hf
  exact key w w'

/-- Consistency between the configuration and the approved schema: scheduled jobs require a configuration, and a
    configuration requires the approved schema to declare `entity Service;`. -/
def check (app : App) (config : Option Config) : IO Unit := do
  match config with
  | none =>
    unless app.jobs.isEmpty do
      Log.refuse (.required "NYXIS_SERVICE_PRINCIPAL")
  | some _ =>
    unless (app.schema.types.ets.find? Authz.serviceType).isSome do
      Log.refuse .serviceUndeclared

/-- Starts triggering the scheduled jobs on a separate thread (does nothing if there are no scheduled jobs). -/
def start (gate : PostgresRun.Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape) (external : ExternalSend.Config)
    (config : Option Config) : IO Unit := do
  check app config
  match config with
  | none => pure ()
  | some config =>
    if app.jobs.isEmpty then pure ()
    else
      let _ ← IO.asTask (loop gate conninfo app shape external config) .dedicated
      pure ()

/-- If the actual `check` terminates normally it changed nothing (the IO state is the same), and: without a
    configuration the app declares no scheduled jobs; with a configuration the approved schema declares the reserved
    type `Authz.serviceType`. Otherwise it fails with the fixed refusal (`Log.refuse_result`). -/
theorem check_success (app : App) (config : Option Config) (w w' : Void IO.RealWorld)
    (h : check app config w = .ok () w') :
    w' = w ∧ (config = none → app.jobs.isEmpty = true) ∧
      (config.isSome = true → (app.schema.types.ets.find? Authz.serviceType).isSome = true) := by
  unfold check at h
  cases config with
  | none =>
    dsimp only at h
    cases he : app.jobs.isEmpty with
    | true =>
      simp only [he] at h
      cases h
      exact ⟨rfl, fun _ => rfl, fun hs => (by cases hs)⟩
    | false =>
      obtain ⟨we, hr⟩ := Log.refuse_result (α := PUnit) (.required "NYXIS_SERVICE_PRINCIPAL") w
      simp only [he, Bool.false_eq_true, ↓reduceIte] at h
      rw [hr] at h
      cases h
  | some c =>
    dsimp only at h
    cases he : (app.schema.types.ets.find? Authz.serviceType).isSome with
    | true =>
      simp only [he] at h
      cases h
      exact ⟨rfl, fun hn => (by cases hn), fun _ => rfl⟩
    | false =>
      obtain ⟨we, hr⟩ := Log.refuse_result (α := PUnit) .serviceUndeclared w
      simp only [he, Bool.false_eq_true, ↓reduceIte] at h
      rw [hr] at h
      cases h

/-- If the actual `start` terminates normally, `check`'s two conditions hold, and either nothing ran (no configuration,
    or no scheduled jobs: the IO state is unchanged) or exactly one call of `IO.asTask` on the actual `loop` with the
    given configuration succeeded, starting from the initial IO state. Says nothing about what the started task does
    (that is `loop_iteration`), nor that the runtime runs it. -/
theorem start_success (gate : PostgresRun.Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config) (config : Option Config) (w w' : Void IO.RealWorld)
    (h : start gate conninfo app shape external config w = .ok () w') :
    (config = none → app.jobs.isEmpty = true ∧ w' = w) ∧
      ∀ c, config = some c → (app.schema.types.ets.find? Authz.serviceType).isSome = true ∧
        ((app.jobs.isEmpty = true ∧ w' = w) ∨
         (app.jobs.isEmpty = false ∧
           ∃ t, (IO.asTask (loop gate conninfo app shape external c) .dedicated : IO _) w = .ok t w')) := by
  unfold start at h
  obtain ⟨u, wm, hc, h2⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  clear h
  obtain ⟨hw, hn, hs⟩ := check_success app config w wm hc
  clear hc
  subst hw
  have h := h2
  clear h2
  cases config with
  | none =>
    dsimp only at h
    cases h
    exact ⟨fun _ => ⟨hn rfl, rfl⟩, fun c hc => (by cases hc)⟩
  | some c =>
    dsimp only at h
    refine ⟨fun hc => (by cases hc), fun c' hc' => ?_⟩
    cases hc'
    refine ⟨hs rfl, ?_⟩
    cases he : app.jobs.isEmpty with
    | true =>
      simp only [he, ↓reduceIte] at h
      cases h
      exact .inl ⟨rfl, rfl⟩
    | false =>
      simp only [he, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨t, wt, ht, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
      cases h
      exact .inr ⟨rfl, t, ht⟩

/-- If the actual `check` ends with an error, it is one of the two fixed refusals, and the only IO was the one write of
    that refusal's line (`Log.emit`). Without a configuration: the app declares scheduled jobs, and the refusal is
    `required` naming `NYXIS_SERVICE_PRINCIPAL`. With a configuration: the approved schema does not declare the reserved
    type `Authz.serviceType`, and the refusal is `serviceUndeclared`. The line names no value of the configuration. -/
theorem check_error (app : App) (config : Option Config) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : check app config w = .error e w') :
    (config = none ∧ app.jobs.isEmpty = false ∧
      e = IO.userError (Log.Event.refused (.required "NYXIS_SERVICE_PRINCIPAL")).line ∧
      Log.emit (.refused (.required "NYXIS_SERVICE_PRINCIPAL")) w = .ok () w') ∨
    (config.isSome = true ∧ (app.schema.types.ets.find? Authz.serviceType).isSome = false ∧
      e = IO.userError (Log.Event.refused .serviceUndeclared).line ∧
      Log.emit (.refused .serviceUndeclared) w = .ok () w') := by
  unfold check at h
  cases config with
  | none =>
    dsimp only at h
    cases he : app.jobs.isEmpty with
    | true =>
      simp only [he] at h
      cases h
    | false =>
      simp only [he, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨rfl, hemit⟩ := Log.refuse_error h
      exact .inl ⟨rfl, rfl, rfl, hemit⟩
  | some c =>
    dsimp only at h
    cases he : (app.schema.types.ets.find? Authz.serviceType).isSome with
    | true =>
      simp only [he] at h
      cases h
    | false =>
      simp only [he, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨rfl, hemit⟩ := Log.refuse_error h
      exact .inr ⟨rfl, rfl, rfl, hemit⟩

/-- If the actual `start` ends with an error, `check` refused, with exactly that error and end state (`check_error`:
    nothing was started). There is no other way: when `check` passes, the one call of `IO.asTask` on the actual `loop`
    is an action of `BaseIO` and does not end with an error (`IOTrace.baseIO_ne_error`). -/
theorem start_error (gate : PostgresRun.Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config) (config : Option Config) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : start gate conninfo app shape external config w = .error e w') :
    check app config w = .error e w' := by
  unfold start at h
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with hc | ⟨u, wm, hc, h2⟩
  · exact hc
  · clear h
    cases u
    cases config with
    | none =>
      dsimp only at h2
      cases h2
    | some c =>
      dsimp only at h2
      cases he : app.jobs.isEmpty with
      | true =>
        simp only [he, ↓reduceIte] at h2
        cases h2
      | false =>
        simp only [he, Bool.false_eq_true, ↓reduceIte] at h2
        rcases (IOTrace.bind_error _ _ _ _ _).mp h2 with ht | ⟨t, wt, _, hp⟩
        · exact absurd ht (IOTrace.baseIO_ne_error _ _ _ _)
        · cases hp

/-! ### The converses: when the actual functions return and when they fail -/

/-- `check_success` with its converse: the actual `check` returns at the state `w'` exactly when the state is
    unchanged and its two conditions hold (without a configuration the app declares no scheduled jobs; with one the
    approved schema declares the reserved type `Authz.serviceType`). -/
theorem check_ok_iff (app : App) (config : Option Config) (w w' : Void IO.RealWorld) :
    check app config w = .ok () w' ↔
      w' = w ∧ (config = none → app.jobs.isEmpty = true) ∧
        (config.isSome = true → (app.schema.types.ets.find? Authz.serviceType).isSome = true) := by
  refine ⟨check_success app config w w', ?_⟩
  rintro ⟨rfl, hn, hs⟩
  unfold check
  cases config with
  | none =>
    dsimp only
    simp only [hn rfl]
    rfl
  | some c =>
    dsimp only
    simp only [hs rfl]
    rfl

/-- `check_error` with its converse: the actual `check` ends with the error `e` at the state `w'` exactly in the two
    cases of `check_error` (the fixed refusal of the failed condition, and the one call of `Log.emit` for it
    returning at `w'`). -/
theorem check_error_iff (app : App) (config : Option Config) (w w' : Void IO.RealWorld) (e : IO.Error) :
    check app config w = .error e w' ↔
      (config = none ∧ app.jobs.isEmpty = false ∧
        e = IO.userError (Log.Event.refused (.required "NYXIS_SERVICE_PRINCIPAL")).line ∧
        Log.emit (.refused (.required "NYXIS_SERVICE_PRINCIPAL")) w = .ok () w') ∨
      (config.isSome = true ∧ (app.schema.types.ets.find? Authz.serviceType).isSome = false ∧
        e = IO.userError (Log.Event.refused .serviceUndeclared).line ∧
        Log.emit (.refused .serviceUndeclared) w = .ok () w') := by
  refine ⟨check_error app config w w' e, ?_⟩
  rintro (⟨rfl, he, rfl, hemit⟩ | ⟨hs, he, rfl, hemit⟩)
  · unfold check
    dsimp only
    simp only [he, Bool.false_eq_true, ↓reduceIte]
    exact (Log.refuse_error_iff _ _ _ _).mpr ⟨rfl, hemit⟩
  · cases config with
    | none => cases hs
    | some c =>
      unfold check
      dsimp only
      simp only [he, Bool.false_eq_true, ↓reduceIte]
      exact (Log.refuse_error_iff _ _ _ _).mpr ⟨rfl, hemit⟩

/-- `start_success` with its converse: the actual `start` returns at the state `w'` exactly when `check`'s two
    conditions hold and either nothing ran (no configuration, or no scheduled jobs: the state is unchanged) or the
    one call of `IO.asTask` on the actual `loop` returned at `w'` from the initial state. Says nothing about what the
    started task does (that is `loop_iteration`), nor that the runtime runs it. -/
theorem start_ok_iff (gate : PostgresRun.Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config) (config : Option Config) (w w' : Void IO.RealWorld) :
    start gate conninfo app shape external config w = .ok () w' ↔
      (config = none → app.jobs.isEmpty = true ∧ w' = w) ∧
        ∀ c, config = some c → (app.schema.types.ets.find? Authz.serviceType).isSome = true ∧
          ((app.jobs.isEmpty = true ∧ w' = w) ∨
           (app.jobs.isEmpty = false ∧
             ∃ t, (IO.asTask (loop gate conninfo app shape external c) .dedicated : IO _) w = .ok t w')) := by
  refine ⟨start_success gate conninfo app shape external config w w', ?_⟩
  rintro ⟨hnone, hsome⟩
  cases config with
  | none =>
    obtain ⟨he, rfl⟩ := hnone rfl
    have hc : check app none w' = .ok () w' :=
      (check_ok_iff app none w' w').mpr ⟨rfl, fun _ => he, fun hs => (by cases hs)⟩
    unfold start
    rw [IOTrace.bind_of_ok hc]
    rfl
  | some c =>
    obtain ⟨hs, hcase⟩ := hsome c rfl
    have hc : check app (some c) w = .ok () w :=
      (check_ok_iff app (some c) w w).mpr ⟨rfl, fun hn => (by cases hn), fun _ => hs⟩
    unfold start
    rw [IOTrace.bind_of_ok hc]
    dsimp only
    rcases hcase with ⟨he, rfl⟩ | ⟨he, t, ht⟩
    · simp only [he, ↓reduceIte]
      rfl
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      rw [IOTrace.bind_of_ok ht]
      rfl

/-- `start_error` with its converse: the actual `start` ends with an error exactly when `check` ends with that error
    at that state (`check_error_iff`). -/
theorem start_error_iff (gate : PostgresRun.Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config) (config : Option Config) (w w' : Void IO.RealWorld) (e : IO.Error) :
    start gate conninfo app shape external config w = .error e w' ↔ check app config w = .error e w' := by
  refine ⟨start_error gate conninfo app shape external config w w' e, fun hc => ?_⟩
  unfold start
  exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hc)

/-- One job's turn from one starting state ends in one state: `Turn` is made of the equation of `Generated.fresh`
    and, when it returned, of `PostgresRun.handleStaged`. -/
private theorem turn_unique {gate : PostgresRun.Gate} {conninfo : String} {app : App} {shape : PostgresShape.Shape}
    {external : ExternalSend.Config} {config : Config} {i : Nat} {w w₁ w₂ : Void IO.RealWorld}
    (h₁ : Turn gate conninfo app shape external config i w w₁) (h₂ : Turn gate conninfo app shape external config i w w₂) :
    w₁ = w₂ := by
  unfold Turn at h₁ h₂
  rcases h₁ with ⟨e, hf⟩ | ⟨g, wm, hf, (⟨r, hs⟩ | ⟨e, hs⟩)⟩ <;>
    rcases h₂ with ⟨e', hf'⟩ | ⟨g', wm', hf', (⟨r', hs'⟩ | ⟨e', hs'⟩)⟩ <;>
    (rw [hf] at hf'; cases hf'; try (first | rfl | (rw [hs] at hs'; cases hs' <;> rfl)))

/-- The turns of a list of jobs from one starting IO state end in one state: each `Turn` holds the equation of
    `Generated.fresh` and, when it returned, of `PostgresRun.handleStaged`, which are functions of the IO state. -/
theorem Turns.unique {gate : PostgresRun.Gate} {conninfo : String} {app : App} {shape : PostgresShape.Shape}
    {external : ExternalSend.Config} {config : Config} {is : List Nat} {w w₁ w₂ : Void IO.RealWorld}
    (h₁ : Turns gate conninfo app shape external config is w w₁)
    (h₂ : Turns gate conninfo app shape external config is w w₂) : w₁ = w₂ := by
  induction h₁ with
  | nil w => cases h₂; rfl
  | cons ht _ ih =>
    cases h₂ with
    | cons ht' hts' =>
      cases turn_unique ht ht'
      exact ih hts'

/-- `tick_success` with its converse: the actual `tick` returns at the state `w'` exactly when the turns of the job
    indices `0, 1, …, app.jobs.length - 1`, in this order, lead from `w` to `w'` (`tick_result` with `Turns.unique`).
    With `tick_ne_error` this covers every result. Says nothing about what a run did, nor about `loop`. -/
theorem tick_ok_iff (gate : PostgresRun.Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape) (external : ExternalSend.Config)
    (config : Config) (w w' : Void IO.RealWorld) :
    tick gate conninfo app shape external config w = .ok () w' ↔
      Turns gate conninfo app shape external config (List.range app.jobs.length) w w' := by
  refine ⟨tick_success gate conninfo app shape external config w w', fun h => ?_⟩
  obtain ⟨w'', hr, hts⟩ := tick_result gate conninfo app shape external config w
  cases Turns.unique h hts
  exact hr

end Nyxis.Internal.Jobs
