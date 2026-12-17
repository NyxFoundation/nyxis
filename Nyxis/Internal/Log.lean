import Nyxis.Internal.IOTrace

/-! The core's log (delivery remains outside the theorems). Every line is built from a fixed classification (`Event`): the values written
are fixed words, numbers and four kinds of text the callers pass (names of variables, a method's token, an action
name, a random ID); that none of them is a request's or a row's data, a credential, a secret, a connection string, a
path, a destination's response or a diagnostic of PostgreSQL, curl or the JWT library rests on those callers
(`scripts/check-logging.py`). Each event is handed
to the standard error as one text, in one call of `putStrLn` (`emit_ok_iff`); the text starts with `nyxis `
(`Event.line_prefix`). That text holds
no line feed and no carriage return exactly when the texts the event carries (`Event.texts`: names of variables, a
method, an ID, an action name) hold none (`Event.line_unbroken_iff`); the type of `Event` does not restrict them, so
this rests on the callers. -/
namespace Nyxis.Internal.Log

/-- The fixed classification answered by the readiness route `GET /health/ready` (`AppliedGuard.readiness`). -/
inductive Readiness where
  /-- The database answers and its latest applied sources are the server's own. -/
  | ok
  /-- No connection to the database opens, or the applied history cannot be read on an open one. -/
  | databaseUnreachable
  /-- The database's latest applied sources are not the server's own (or there is no applied history). -/
  | sourcesMismatch
  deriving Repr, DecidableEq, Inhabited

/-- The fixed words of a readiness class (the body of the readiness route and the word in the log). -/
def Readiness.label : Readiness → String
  | .ok => "ok"
  | .databaseUnreachable => "database unreachable"
  | .sourcesMismatch => "sources mismatch"

/-- Why an outbox row became `failed` (the internal loop, `Outbox.tick`). The same three categories as the row's
    `last_error` column (`status` / `attempts` / `config`). -/
inductive SendFailure where
  /-- The destination answered 4xx (retrying would not change it). -/
  | rejectedByDestination
  /-- 5xx, other status codes or transport failures until the maximum number of attempts. -/
  | attemptsExhausted
  /-- The destination is not configured, the URL is not HTTPS, or the row cannot be put in the declared format. -/
  | notConfigured
  deriving Repr, DecidableEq

def SendFailure.label : SendFailure → String
  | .rejectedByDestination => "rejected by destination"
  | .attemptsExhausted => "attempts exhausted"
  | .notConfigured => "not configured"

/-- Why a notification on a receiving route was rejected (`Receive.Rejection`, mapped by `Receive.Rejection.log`). -/
inductive ReceiveRejection where
  | method
  | missingSignature
  | stale
  | badSignature
  | missingEventId
  deriving Repr, DecidableEq

def ReceiveRejection.label : ReceiveRejection → String
  | .method => "method"
  | .missingSignature => "missing signature"
  | .stale => "stale"
  | .badSignature => "bad signature"
  | .missingEventId => "missing event id"

/-- Why startup was refused. A variable is named only by its name (a core setting `NYXIS_…`, or a variable that the
    approved sources name in `@external`), never by its value. -/
inductive Refusal where
  /-- A required setting is absent (for a receiving secret, absent or blank: `Receive.Config.load`; for
      `NYXIS_SERVICE_PRINCIPAL`, no service configuration was given while jobs are declared: `Jobs.check`). -/
  | required (name : String)
  /-- A setting is present but not in its accepted form or range. -/
  | invalid (name : String)
  /-- Settings that must be set together are set only in part. -/
  | incomplete (names : List String)
  /-- Two receiving services' secret variables hold the same value. -/
  | sharedSecret (first second : String)
  /-- The command-line arguments are not `[port]` with a port from 1 to 65535. -/
  | arguments
  /-- curl 8.4 or later is not available (JWKS fetching and external effects use it). -/
  | curl
  /-- The approved sources declare `async` calls, but no external API destination is configured. -/
  | asyncUnconfigured
  /-- A service principal is configured, but the approved schema does not declare `entity Service;`. -/
  | serviceUndeclared
  /-- The configured JWT user type is one of the receiving services' types. -/
  | userTypeReceiving
  /-- The database has no applied history (`_nyxis_applied`). -/
  | noAppliedHistory
  /-- The database's latest applied sources (recorded as `version`) are not the server's own. -/
  | sourcesMismatch (version : Nat)
  /-- The applied history cannot be read on an open connection. -/
  | historyUnreadable
  deriving Repr, DecidableEq

private def joinNames : List String → String
  | [] => ""
  | [a] => a
  | [a, b] => s!"{a} and {b}"
  | a :: rest => s!"{a}, {joinNames rest}"

def Refusal.label : Refusal → String
  | .required v => s!"{v} is required"
  | .invalid v => s!"{v} is invalid"
  | .incomplete vs => s!"{joinNames vs} must be set together"
  | .sharedSecret a b => s!"{a} and {b} hold the same value"
  | .arguments => "arguments are not [port]"
  | .curl => "curl 8.4 or later is required"
  | .asyncUnconfigured => "external api calls are not configured for the declared async calls"
  | .serviceUndeclared => "the approved schema does not declare entity Service"
  | .userTypeReceiving => "the JWT user type is a receiving service's type"
  | .noAppliedHistory => "the database has no applied sources"
  | .sourcesMismatch v => s!"the database's latest applied sources (version {v}) are not this server's sources"
  | .historyUnreadable => "the applied sources cannot be read"

/-- A log event. Only these can be written. -/
inductive Event where
  /-- The answer of one readiness probe. -/
  | ready (readiness : Readiness)
  /-- An outbox row became `failed`. -/
  | sendFailed (failure : SendFailure)
  /-- The HTTPS fetch of the JWKS failed (no connection, TLS, deadline, a status other than 200, an empty, oversized or
      non-UTF-8 body) for a request carrying a Bearer token; the token is treated as absent (anonymous). A fetched
      document whose keys are unusable is not this class. -/
  | jwksUnavailable
  /-- A notification on a receiving route was rejected by its verification (`Receive.verify`) before the handler and the
      authorization layer. A body that cannot be read is answered 400 before verification and is not this class. -/
  | receiveRejected (reason : ReceiveRejection)
  /-- The server listens on `port` (written once the listener is bound). -/
  | started (port : UInt16)
  /-- Startup was refused (the process then exits 1 without listening). -/
  | refused (reason : Refusal)
  /-- The process ended on an error outside these classes (its message is not written). -/
  | failed
  /-- One HTTP request answered by the server (`RequestLog.wrap`, outside every other layer): the method's standard token
      (`Std.Http.Method`, a closed set), the action field that `RequestLog.wrap` reads back from the request's cell
      (what `PostgresHttp.noting` hands to the cell is `PostgresHttp.actionName`: the name of the approved sources'
      action that the request's handler calls first, only a name declared in the approved schema and written as an
      identifier, and `none` when no handler is selected, the handler answers without calling an action or the name is
      not of that form; `none` is written `-`; what is and is not proved about the requests `ApprovedServer.Unnamed` lists is in
      the docstring of `RequestLog.wrap`), the status code of the response (`none` when no response was built and the error went to
      the HTTP library), the milliseconds until the response was built, and a random 16-hex-digit ID drawn for this line
      only (not nyxis's generated ID, which can become a row's key or a path segment). -/
  | request (method : String) (action : Option String) (status : Option UInt16) (milliseconds : Nat) (id : String)
  /-- No connection to the database opened (`Postgres.connect`: libpq did not reach `CONNECTION_OK`) for a request, the
      outbox or scheduled loops, initialization or migration. The connection string and libpq's message are not written.
      The readiness route and the per-request guard of the applied sources (`AppliedGuard`) open their connections
      without this line (the readiness route writes its own class; a request the guard passes on writes this line when
      its own connection fails). -/
  | databaseUnreachable
  /-- A statement failed on an open connection to the database (`Postgres.exec`: libpq failed, or the result was not the
      expected status — an SQL error, a serialization failure, a lost connection). The statement, its parameters and
      PostgreSQL's message are not written. Written by every statement, including the readiness route's and the
      per-request guard's reads of the applied history. -/
  | databaseStatementFailed
  deriving Repr, DecidableEq

/-- The line of an event (without the newline). -/
def Event.line : Event → String
  | .started port => s!"nyxis started: port {port}"
  | .refused r => s!"nyxis start refused: {r.label}"
  | .failed => "nyxis failed"
  | .ready r => s!"nyxis ready: {r.label}"
  | .sendFailed f => s!"nyxis outbox failed: {f.label}"
  | .jwksUnavailable => "nyxis jwks: unavailable"
  | .receiveRejected r => s!"nyxis receive rejected: {r.label}"
  | .request method action status ms id =>
    s!"nyxis request: {method} {action.getD "-"} {(status.map toString).getD "no response"} {ms}ms id {id}"
  | .databaseUnreachable => "nyxis database: unreachable"
  | .databaseStatementFailed => "nyxis database: statement failed"

/-- Writes the line of an event to the standard error. Never fails (a failed write is dropped). -/
def emit (event : Event) : IO Unit := do
  try
    let err ← IO.getStderr
    err.putStrLn event.line
    err.flush
  catch _ => pure ()

/-- The actual exception handler always returns success at some resulting IO state.
    This says nothing about delivery, termination of external primitives, or the state's contents. -/
theorem emit_success (event : Event) (w : Void IO.RealWorld) :
    ∃ we, emit event w = .ok () we := by
  unfold emit
  dsimp [tryCatch, tryCatchThe, MonadExceptOf.tryCatch, EST.tryCatch, instMonadExceptOfEIO._aux_3]
  split
  · rename_i a we h
    cases a
    exact ⟨we, rfl⟩
  · rename_i e we h
    exact ⟨we, rfl⟩

/-- Refuses startup: writes the refusal's line, then throws an error whose message is that same line (so that `main`
    wrapped in `run` ends with exit 1 without writing anything more, and callers that catch it see only the class). -/
def refuse (reason : Refusal) : IO α := do
  emit (.refused reason)
  throw (IO.userError (Event.refused reason).line)

/-- Refusal returns its fixed error even when writing the log fails. No log-success premise is needed. -/
theorem refuse_result (reason : Refusal) (w : Void IO.RealWorld) :
    ∃ we, (refuse reason : IO α) w =
      .error (IO.userError (Event.refused reason).line) we := by
  obtain ⟨we, he⟩ := emit_success (.refused reason) w
  refine ⟨we, ?_⟩
  simp only [refuse, bind, instMonadEIO._aux_13, EST.bind, he]
  rfl

/-- Every failure of the actual `refuse` is the fixed one: the error is the refusal's line, and the only IO before it is
    the one call of `emit` for that refusal, which returned at the state the failure reports. (`refuse` never returns
    normally: `refuse_result`.) Says nothing about whether the line was delivered. -/
theorem refuse_error {reason : Refusal} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : (refuse reason : IO α) w = .error e w') :
    e = IO.userError (Event.refused reason).line ∧ emit (.refused reason) w = .ok () w' := by
  obtain ⟨we, he⟩ := emit_success (.refused reason) w
  have hr : (refuse reason : IO α) w = .error (IO.userError (Event.refused reason).line) we := by
    simp only [refuse, bind, instMonadEIO._aux_13, EST.bind, he]
    rfl
  rw [hr] at h
  cases h
  exact ⟨rfl, he⟩

/-- The prefix of the error thrown by `refuse`. -/
def refusedPrefix : String := "nyxis start refused: "

/-- Runs a server's `main`. An error ends with exit code 1. If the error's text starts with `refusedPrefix` (as the
    error of `refuse` does; `refuse` has already handed its line to `emit`), nothing more is written; otherwise only
    `nyxis failed` is written, never the message, which may carry a value or a diagnostic (`run_ok_iff`). -/
def run (main : IO Unit) : IO UInt32 := do
  try
    main
    return 0
  catch e =>
    unless (toString e).startsWith refusedPrefix do emit .failed
    return 1

/-! ### The converses: when the actual functions return and when they fail -/

/-- `refuse_error` with its converse: the actual `refuse` ends with the error `e` at the state `w'` exactly when `e` is
    the refusal's fixed error and the one call of `emit` for that refusal returned at `w'`. So the fixed error and the
    equation of `emit` determine the failure. Says nothing about whether the line was delivered. -/
theorem refuse_error_iff (reason : Refusal) (w w' : Void IO.RealWorld) (e : IO.Error) :
    (refuse reason : IO α) w = .error e w' ↔
      e = IO.userError (Event.refused reason).line ∧ emit (.refused reason) w = .ok () w' := by
  refine ⟨refuse_error, ?_⟩
  rintro ⟨rfl, he⟩
  simp only [refuse, bind, instMonadEIO._aux_13, EST.bind, he]
  rfl

/-- A `main` that returned makes the actual `run` return 0 at the state `main` left. -/
private theorem run_of_ok {main : IO Unit} {w wm : Void IO.RealWorld} {u : Unit} (hm : main w = .ok u wm) :
    run main w = .ok 0 wm := by
  unfold run
  dsimp [bind, tryCatch, tryCatchThe, MonadExceptOf.tryCatch, instMonadExceptOfEIO._aux_3]
  simp only [instMonadEIO._aux_13, EST.bind, EST.tryCatch, hm]
  rfl

/-- A `main` that failed with an error whose text starts with `refusedPrefix` makes the actual `run` return 1 at the
    state `main` left, without a call of `emit`. -/
private theorem run_of_refusal {main : IO Unit} {w wm : Void IO.RealWorld} {e : IO.Error}
    (hm : main w = .error e wm) (hp : (toString e).startsWith refusedPrefix = true) :
    run main w = .ok 1 wm := by
  unfold run
  dsimp [bind, tryCatch, tryCatchThe, MonadExceptOf.tryCatch, instMonadExceptOfEIO._aux_3]
  simp only [instMonadEIO._aux_13, EST.bind, EST.tryCatch, hm, hp, ↓reduceIte]
  rfl

/-- A `main` that failed with any other error makes the actual `run` return 1 at the state the one call of
    `emit .failed` left. -/
private theorem run_of_failure {main : IO Unit} {w wm we : Void IO.RealWorld} {e : IO.Error}
    (hm : main w = .error e wm) (hp : (toString e).startsWith refusedPrefix = false)
    (he : emit .failed wm = .ok () we) :
    run main w = .ok 1 we := by
  unfold run
  dsimp [bind, tryCatch, tryCatchThe, MonadExceptOf.tryCatch, instMonadExceptOfEIO._aux_3]
  simp only [instMonadEIO._aux_13, EST.bind, EST.tryCatch, hm, hp, Bool.false_eq_true, ↓reduceIte, he]
  rfl

/-- What the actual `run` returns, as an equivalence over the equation of `main`. It returns 0 exactly when `main`
    returned, at the state `main` left. It returns 1 exactly when `main` ended with an error `e`: at the state `main`
    left when the text of `e` starts with `refusedPrefix` (the final state is that one), and otherwise at the state
    the one call of `emit .failed` left from there. No other exit code is returned. The test is on the text of the error
    (`toString e`), so an error that is not a refusal's but whose text starts with that prefix is treated as one.
    Says nothing about what `main` does, whether the line was delivered, or what the process does with the code. -/
theorem run_ok_iff (main : IO Unit) (w w' : Void IO.RealWorld) (code : UInt32) :
    run main w = .ok code w' ↔
      (code = 0 ∧ main w = .ok () w') ∨
      ∃ e wm, code = 1 ∧ main w = .error e wm ∧
        (((toString e).startsWith refusedPrefix = true ∧ w' = wm) ∨
          ((toString e).startsWith refusedPrefix = false ∧ emit .failed wm = .ok () w')) := by
  constructor
  · intro h
    cases hm : main w with
    | ok u wm =>
      rw [run_of_ok hm] at h
      cases h
      exact .inl ⟨rfl, rfl⟩
    | error e wm =>
      cases hp : (toString e).startsWith refusedPrefix with
      | true =>
        rw [run_of_refusal hm hp] at h
        cases h
        exact .inr ⟨e, _, rfl, rfl, .inl ⟨hp, rfl⟩⟩
      | false =>
        obtain ⟨we, he⟩ := emit_success .failed wm
        rw [run_of_failure hm hp he] at h
        cases h
        exact .inr ⟨e, wm, rfl, rfl, .inr ⟨hp, he⟩⟩
  · rintro (⟨rfl, hm⟩ | ⟨e, wm, rfl, hm, ⟨hp, rfl⟩ | ⟨hp, he⟩⟩)
    · exact run_of_ok hm
    · exact run_of_refusal hm hp
    · exact run_of_failure hm hp he

/-- The actual `run` never ends with an error: a failure of `main` is replaced by the exit code 1, and `emit` does not
    fail (`emit_success`). -/
theorem run_ne_error (main : IO Unit) (w w' : Void IO.RealWorld) (e : IO.Error) :
    run main w ≠ .error e w' := by
  intro h
  cases hm : main w with
  | ok u wm => rw [run_of_ok hm] at h; cases h
  | error e₀ wm =>
    cases hp : (toString e₀).startsWith refusedPrefix with
    | true => rw [run_of_refusal hm hp] at h; cases h
    | false =>
      obtain ⟨we, he⟩ := emit_success .failed wm
      rw [run_of_failure hm hp he] at h
      cases h

/-! ### What `emit` writes, and the text of a refusal's error -/

/-- `try x catch _ => pure ()` returns at `w'` exactly when `x` returned at `w'` or `x` ended with an error at `w'`. -/
private theorem tryCatch_unit_ok_iff (x : IO Unit) (w w' : Void IO.RealWorld) :
    (try x catch _ => pure ()) w = .ok () w' ↔ x w = .ok () w' ∨ ∃ e, x w = .error e w' := by
  change EST.tryCatch _ _ w = _ ↔ _
  unfold EST.tryCatch
  cases hx : x w with
  | ok a wm =>
    constructor
    · intro h; cases h; exact .inl rfl
    · rintro (h | ⟨e, h⟩)
      · cases h; rfl
      · cases h
  | error e wm =>
    constructor
    · intro h; cases h; exact .inr ⟨e, rfl⟩
    · rintro (h | ⟨e, h⟩)
      · cases h
      · cases h; rfl

/-- What the actual `emit` does, as an equivalence over the equations of the three calls inside it. It returns at the
    state `w'` exactly when `IO.getStderr` returned a stream `err`, and then one of: `err.putStrLn event.line` ended
    with an error at `w'` (nothing more is called); it returned and `err.flush` ended with an error at `w'`; it
    returned and `err.flush` returned at `w'`. So the only text `emit` hands to the stream is `event.line`, in one
    call of `putStrLn` (which adds the newline), and the stream is the one `IO.getStderr` returned. (That `emit`
    always returns is `emit_success`.) Says nothing about what the stream does with the text, or whether the line was
    delivered. -/
theorem emit_ok_iff (event : Event) (w w' : Void IO.RealWorld) :
    emit event w = .ok () w' ↔
      ∃ err w1, (IO.getStderr : IO IO.FS.Stream) w = .ok err w1 ∧
        ((∃ e, err.putStrLn event.line w1 = .error e w') ∨
         ∃ w2, err.putStrLn event.line w1 = .ok () w2 ∧
           ((∃ e, err.flush w2 = .error e w') ∨ err.flush w2 = .ok () w')) := by
  unfold emit
  rw [tryCatch_unit_ok_iff]
  simp only [IOTrace.bind_ok, IOTrace.bind_error]
  constructor
  · rintro (⟨err, w1, hg, ⟨⟩, w2, hp, hf⟩ | ⟨e, hg | ⟨err, w1, hg, hp | ⟨⟨⟩, w2, hp, hf⟩⟩⟩)
    · exact ⟨err, w1, hg, .inr ⟨w2, hp, .inr hf⟩⟩
    · exact absurd hg (IOTrace.baseIO_ne_error IO.getStderr _ _ _)
    · exact ⟨err, w1, hg, .inl ⟨e, hp⟩⟩
    · exact ⟨err, w1, hg, .inr ⟨w2, hp, .inl ⟨e, hf⟩⟩⟩
  · rintro ⟨err, w1, hg, ⟨e, hp⟩ | ⟨w2, hp, ⟨e, hf⟩ | hf⟩⟩
    · exact .inr ⟨e, .inr ⟨err, w1, hg, .inl hp⟩⟩
    · exact .inr ⟨e, .inr ⟨err, w1, hg, .inr ⟨(), w2, hp, hf⟩⟩⟩
    · exact .inl ⟨err, w1, hg, (), w2, hp, hf⟩

/-- The text of the error that `refuse` throws starts with `refusedPrefix`, for every refusal (whatever the names it
    carries). This is the test `run` applies to an error. -/
theorem Event.refused_line_prefix (reason : Refusal) :
    (toString (IO.userError (Event.refused reason).line)).startsWith refusedPrefix = true := by
  show ((Event.refused reason).line).startsWith refusedPrefix = true
  rw [String.startsWith_string_iff]
  exact ⟨reason.label.toList, (String.toList_append ..).symm⟩

/-- The fixed word every line of the log starts with. -/
def linePrefix : String := "nyxis "

private theorem startsWith_of_toList {s : String} (h : linePrefix.toList <+: s.toList) :
    s.startsWith linePrefix = true := by
  rw [String.startsWith_string_iff]
  exact h

private theorem startsWith_append {a : String} (b : String) (h : linePrefix.toList <+: a.toList) :
    (a ++ b).startsWith linePrefix = true := by
  apply startsWith_of_toList
  rw [String.toList_append]
  exact h.trans (List.prefix_append _ _)

/-- The line of every event starts with `linePrefix` (`nyxis `), with no premise: whatever the class and whatever the
    texts and numbers the event carries. Says nothing about the rest of the line, and nothing about lines other
    writers put on the standard error. -/
theorem Event.line_prefix (e : Event) : e.line.startsWith linePrefix = true := by
  cases e with
  | started port =>
    have he : (Event.started port).line = "nyxis started: port " ++ toString port.toNat := rfl
    rw [he]
    exact startsWith_append _ (by decide)
  | refused r =>
    have he : (Event.refused r).line = "nyxis start refused: " ++ r.label := rfl
    rw [he]
    exact startsWith_append _ (by decide)
  | ready r =>
    have he : (Event.ready r).line = "nyxis ready: " ++ r.label := rfl
    rw [he]
    exact startsWith_append _ (by decide)
  | sendFailed f =>
    have he : (Event.sendFailed f).line = "nyxis outbox failed: " ++ f.label := rfl
    rw [he]
    exact startsWith_append _ (by decide)
  | receiveRejected r =>
    have he : (Event.receiveRejected r).line = "nyxis receive rejected: " ++ r.label := rfl
    rw [he]
    exact startsWith_append _ (by decide)
  | request method action status ms id =>
    have he : (Event.request method action status ms id).line =
        "nyxis request: " ++ (method ++ " " ++ action.getD "-" ++ " " ++
          (status.map toString).getD "no response" ++ " " ++ toString ms ++ "ms id " ++ id) := by
      show _ = "nyxis request: " ++ _
      simp only [Event.line, String.append_assoc]
      rfl
    rw [he]
    exact startsWith_append _ (by decide)
  | failed | jwksUnavailable | databaseUnreachable | databaseStatementFailed =>
    exact startsWith_of_toList (by decide)

/-- The actual `run` around the actual `refuse`: it returns the code `code` at the state `w'` exactly when the code is 1
    and the one call of `emit` for that refusal returned at `w'`. So after a refusal `run` calls `emit` no second time
    (no `nyxis failed` line follows the refusal's line), and the exit code is 1. Says nothing about whether the line
    was delivered. -/
theorem run_refuse_ok_iff (reason : Refusal) (w w' : Void IO.RealWorld) (code : UInt32) :
    run (refuse reason) w = .ok code w' ↔ code = 1 ∧ emit (.refused reason) w = .ok () w' := by
  rw [run_ok_iff]
  constructor
  · rintro (⟨_, hm⟩ | ⟨e, wm, rfl, hm, ⟨hp, rfl⟩ | ⟨hp, he⟩⟩)
    · obtain ⟨we, hr⟩ := refuse_result (α := Unit) reason w
      rw [hr] at hm; cases hm
    · exact ⟨rfl, (refuse_error hm).2⟩
    · obtain ⟨rfl, _⟩ := refuse_error hm
      rw [Event.refused_line_prefix] at hp; cases hp
  · rintro ⟨rfl, he⟩
    exact .inr ⟨_, w', rfl, (refuse_error_iff reason w w' _).mpr ⟨rfl, he⟩,
      .inl ⟨Event.refused_line_prefix reason, rfl⟩⟩

/-! ### One line: when the line of an event holds no line break

The type of `Event` does not restrict the texts an event carries (`Event.texts`), so the line of an arbitrary event can
hold a line break. `Event.line_unbroken_iff` says exactly when it does not: when none of those texts does. Everything
else in a line (the fixed words, the labels of the fixed classes and the decimal numbers) holds none. -/

/-- No character of the text is a line feed or a carriage return. -/
def Unbroken (s : String) : Prop := ∀ c ∈ s.toList, c ≠ '\n' ∧ c ≠ '\r'

instance (s : String) : Decidable (Unbroken s) := by
  unfold Unbroken
  infer_instance

/-- The names of variables a refusal carries: the only texts in a refusal's label that its type does not fix. -/
def Refusal.names : Refusal → List String
  | .required v => [v]
  | .invalid v => [v]
  | .incomplete vs => vs
  | .sharedSecret a b => [a, b]
  | _ => []

/-- The texts an event carries that its type does not fix: the names of variables of a refusal, and the method, the ID
    and (when present) the action name of a request line. Every other event carries none. -/
def Event.texts : Event → List String
  | .refused r => r.names
  | .request method action _ _ id => method :: id :: action.toList
  | _ => []

private theorem unbroken_append (a b : String) : Unbroken (a ++ b) ↔ Unbroken a ∧ Unbroken b := by
  simp only [Unbroken, String.toList_append, List.mem_append]
  exact ⟨fun h => ⟨fun c hc => h c (.inl hc), fun c hc => h c (.inr hc)⟩,
    fun h c hc => hc.elim (h.1 c) (h.2 c)⟩

private theorem unbroken_nat (n : Nat) : Unbroken (toString n) := by
  intro c hc
  have e : (toString n).toList = Nat.toDigits 10 n := Nat.toList_repr
  rw [e] at hc
  have hd : c.isDigit = true := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  constructor <;> (rintro rfl; revert hd; decide)

private theorem unbroken_joinNames : ∀ l : List String, Unbroken (joinNames l) ↔ ∀ t ∈ l, Unbroken t
  | [] => by
    simp only [joinNames, List.not_mem_nil, false_imp_iff, implies_true, iff_true]
    decide
  | [a] => by simp only [joinNames, List.mem_singleton, forall_eq]
  | [a, b] => by
    have hl : Unbroken " and " := by decide
    have he : joinNames [a, b] = a ++ " and " ++ b := rfl
    rw [he, unbroken_append, unbroken_append]
    simp only [hl, and_true, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  | a :: b :: c :: rest => by
    have hl : Unbroken ", " := by decide
    have he : joinNames (a :: b :: c :: rest) = a ++ ", " ++ joinNames (b :: c :: rest) := rfl
    rw [he, unbroken_append, unbroken_append, unbroken_joinNames (b :: c :: rest)]
    simp only [hl, and_true, List.forall_mem_cons]

private theorem Refusal.label_unbroken_iff (r : Refusal) : Unbroken r.label ↔ ∀ t ∈ r.names, Unbroken t := by
  cases r with
  | required v =>
    have hl : Unbroken " is required" := by decide
    have he : (Refusal.required v).label = v ++ " is required" := rfl
    rw [he, unbroken_append]
    simp only [hl, and_true, Refusal.names, List.mem_singleton, forall_eq]
  | invalid v =>
    have hl : Unbroken " is invalid" := by decide
    have he : (Refusal.invalid v).label = v ++ " is invalid" := rfl
    rw [he, unbroken_append]
    simp only [hl, and_true, Refusal.names, List.mem_singleton, forall_eq]
  | incomplete vs =>
    have hl : Unbroken " must be set together" := by decide
    have he : (Refusal.incomplete vs).label = joinNames vs ++ " must be set together" := rfl
    rw [he, unbroken_append, unbroken_joinNames]
    simp only [hl, and_true, Refusal.names]
  | sharedSecret a b =>
    have h1 : Unbroken " and " := by decide
    have h2 : Unbroken " hold the same value" := by decide
    have he : (Refusal.sharedSecret a b).label = a ++ " and " ++ b ++ " hold the same value" := rfl
    rw [he, unbroken_append, unbroken_append, unbroken_append]
    simp only [h1, h2, and_true, Refusal.names, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
  | sourcesMismatch v =>
    have h1 : Unbroken "the database's latest applied sources (version " := by decide
    have h2 : Unbroken ") are not this server's sources" := by decide
    have he : (Refusal.sourcesMismatch v).label =
        "the database's latest applied sources (version " ++ toString v ++ ") are not this server's sources" := rfl
    rw [he, unbroken_append, unbroken_append]
    simp only [h1, h2, unbroken_nat, and_self, Refusal.names, List.not_mem_nil, false_imp_iff, implies_true]
  | arguments | curl | asyncUnconfigured | serviceUndeclared | userTypeReceiving | noAppliedHistory
    | historyUnreadable =>
    simp only [Refusal.names, List.not_mem_nil, false_imp_iff, implies_true, iff_true]
    decide

/-- Which lines of events hold no line feed and no carriage return (`Unbroken`; other characters that some
    readers treat as line breaks are not excluded), with no premise: `Event.line` holds no line feed and no carriage
    return
    exactly when none of the texts the event carries (`Event.texts`) holds one. So the lines of the events that carry
    no text (every class other than a refusal naming variables and a request line) never hold a line break, and for
    those two the question is only about the names, the method, the ID and the action name the caller passed.
    Says nothing about which texts the callers pass (`RequestLog` states it for the method and the ID it builds). -/
theorem Event.line_unbroken_iff (e : Event) : Unbroken e.line ↔ ∀ t ∈ e.texts, Unbroken t := by
  cases e with
  | started port =>
    have h1 : Unbroken "nyxis started: port " := by decide
    have he : (Event.started port).line = "nyxis started: port " ++ toString port.toNat := rfl
    rw [he, unbroken_append]
    simp only [h1, unbroken_nat, and_self, Event.texts, List.not_mem_nil, false_imp_iff, implies_true]
  | refused r =>
    have h1 : Unbroken "nyxis start refused: " := by decide
    have he : (Event.refused r).line = "nyxis start refused: " ++ r.label := rfl
    rw [he, unbroken_append, Refusal.label_unbroken_iff]
    simp only [h1, true_and, Event.texts]
  | request method action status ms id =>
    have h1 : Unbroken "nyxis request: " := by decide
    have h2 : Unbroken " " := by decide
    have h3 : Unbroken "ms id " := by decide
    have ha : Unbroken (action.getD "-") ↔ ∀ t ∈ action.toList, Unbroken t := by
      cases action with
      | none =>
        simp only [Option.getD_none, Option.toList_none, List.not_mem_nil, false_imp_iff, implies_true, iff_true]
        decide
      | some n => simp only [Option.getD_some, Option.toList_some, List.mem_singleton, forall_eq]
    have hs : Unbroken ((status.map toString).getD "no response") := by
      cases status with
      | none => decide
      | some s => exact unbroken_nat s.toNat
    have he : (Event.request method action status ms id).line =
        "nyxis request: " ++ method ++ " " ++ action.getD "-" ++ " " ++
          (status.map toString).getD "no response" ++ " " ++ toString ms ++ "ms id " ++ id := rfl
    rw [he]
    simp only [unbroken_append, h1, h2, h3, ha, hs, unbroken_nat, true_and, and_true, Event.texts,
      List.forall_mem_cons]
    exact ⟨fun ⟨⟨hm, hact⟩, hid⟩ => ⟨hm, hid, hact⟩, fun ⟨hm, hid, hact⟩ => ⟨⟨hm, hact⟩, hid⟩⟩
  | ready r =>
    simp only [Event.texts, List.not_mem_nil, false_imp_iff, implies_true, iff_true]
    cases r <;> decide
  | sendFailed f =>
    simp only [Event.texts, List.not_mem_nil, false_imp_iff, implies_true, iff_true]
    cases f <;> decide
  | receiveRejected r =>
    simp only [Event.texts, List.not_mem_nil, false_imp_iff, implies_true, iff_true]
    cases r <;> decide
  | failed | jwksUnavailable | databaseUnreachable | databaseStatementFailed =>
    simp only [Event.texts, List.not_mem_nil, false_imp_iff, implies_true, iff_true]
    decide

end Nyxis.Internal.Log
