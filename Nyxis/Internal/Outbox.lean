import Nyxis.Internal.Postgres
import Nyxis.Internal.PostgresSql
import Nyxis.Internal.PostgresResult
import Nyxis.Internal.CallSend
import Nyxis.Internal.Log

/-! Outbox — writing `async` external API calls and sending them from the internal loop (Assumptions 1 and 2; core-only).
Proved here: the parameters of the INSERT (`enqueue_success`), the retry transitions (`settle_*`) and one iteration of
the internal loop (`step_success`), the send of one row (`deliver_success`) and the reading of the taken-out row
(`readDue_success`), each with its failing side (`enqueue_error`, `step_error`, `deliver_error`, `readDue_error`), and
the repetition for the runs of `tick` that return (`tick_ok_iff_rounds`) with the unfolding of `loop` (`loop_eq`).

The connection layer (`external` of `PostgresRun.driver`) writes one row to the reserved table `_nyxis_outbox`
(`enqueue`), in the same transaction as the request, for each `async` call that the authorization layer permitted and
recorded (`Authz.Payload.call … .async`; the destination, method, resolved URL, and body are decided by nyxis from the
approved schema's declaration, the target row, and the proposed values that passed the decision; item (8) of the main
theorem). If the request's transaction fails before its COMMIT is sent, this row does not remain either (PostgreSQL's
atomicity; a failure reported once COMMIT was sent, `Postgres.ControlFailed`, may leave the row committed). Nothing is
sent at this point.

After the COMMIT, nyxis's own internal loop (`loop`; separate from the scheduled jobs' service principal `Jobs`, and it
makes no decisions — the permit happens once, at write time) takes out due `pending` rows one at a time in a READ
COMMITTED transaction with `FOR UPDATE SKIP LOCKED` (even with multiple instances on the same DB, no two take out
the same
row at the same time; PostgreSQL's row locks, not a theorem), sends only that row's content under the same transport
policy as `sync` (approved curl, HTTPS only, authentication
headers from the core settings per destination), updates the state in the same transaction, and COMMITs. 2xx becomes
`sent` and 4xx immediately becomes `failed` (retrying would not change it); 5xx, other status codes, and transport
failures increment `attempts` and retry with exponential backoff (`base × 2^min(attempts, 20)` seconds for the new
count), becoming `failed` once the count reaches the maximum number of attempts. nyxis does not delete `failed` rows (the operator inspects them with SQL;
D8). Response bodies are discarded unread (the body limit `NYXIS_CALL_MAX_RESPONSE_BYTES` applies to `sync` only).

A row whose state update fails after sending, or whose transaction ends before COMMIT is sent (the process crashed),
is expected to stay `pending` and be resent later (PostgreSQL's rollback and a later run of the loop, not a theorem:
the theorems state one ROLLBACK attempt whose failure is discarded); when the
failure arises once COMMIT was sent (`Postgres.ControlFailed`, the COMMIT case of `StepFailure`) the settled state
may have been committed
(a row may be sent more than once; that the same content may arrive more than once is in "what the theorem does not
state" of
Assumption 2). The interval, maximum number of attempts, and backoff base are the core settings
`NYXIS_OUTBOX_INTERVAL_SECONDS` / `NYXIS_OUTBOX_MAX_ATTEMPTS` / `NYXIS_OUTBOX_BACKOFF_BASE_SECONDS`
(`docs/external-calls.md` §5). Keys (`NYXIS_EXT_<name>`) are never put in rows, responses, or exceptions. -/
namespace Nyxis.Internal.Outbox

open Nyxis Nyxis.Db

/-- Internal loop configuration (the defaults of `docs/external-calls.md` §5). Every value carries the proofs of the
    bounds `Config.load` enforces (each setting at least 1; interval and backoff base at most 86400 seconds, at most 1000
    attempts), so
    `Config.valid` holds for any `Config`, however it was built. The default values come with their proofs. -/
structure Config where
  /-- The interval (seconds) at which to look for `pending` rows. -/
  intervalSeconds : Nat := 5
  /-- The maximum number of attempts. A row whose attempt count, counting this attempt, reaches it becomes `failed`
      unless this attempt was answered with 2xx (`settle_failed_iff`). -/
  maxAttempts : Nat := 8
  /-- The backoff base (seconds). After the `attempts`-th failure, if the row stays `pending`, it is due again
      `base × 2^min(attempts, 20)` seconds later (`settle_pending_delay`). -/
  backoffBaseSeconds : Nat := 10
  interval_pos : 1 ≤ intervalSeconds := by decide
  interval_le : intervalSeconds ≤ 86400 := by decide
  attempts_pos : 1 ≤ maxAttempts := by decide
  attempts_le : maxAttempts ≤ 1000 := by decide
  backoff_pos : 1 ≤ backoffBaseSeconds := by decide
  backoff_le : backoffBaseSeconds ≤ 86400 := by decide
  deriving Repr, DecidableEq

/-- The default settings: 5 seconds, 8 attempts, a backoff base of 10 seconds. -/
def Config.default : Config := {}

/-- For every `Config`, whatever built it, each of the three settings is positive and within the bound `Config.load`
    enforces. -/
theorem Config.valid (c : Config) :
    (1 ≤ c.intervalSeconds ∧ c.intervalSeconds ≤ 86400) ∧ (1 ≤ c.maxAttempts ∧ c.maxAttempts ≤ 1000) ∧
      (1 ≤ c.backoffBaseSeconds ∧ c.backoffBaseSeconds ≤ 86400) :=
  ⟨⟨c.interval_pos, c.interval_le⟩, ⟨c.attempts_pos, c.attempts_le⟩, ⟨c.backoff_pos, c.backoff_le⟩⟩

/-- Builds from the core settings (missing items take the defaults; 0, non-numeric values or values above the bounds make
    `load` fail with the fixed refusal `invalid`: `Config.load_error_iff` with `CallSend.natEnv_error_iff`). -/
def Config.load : IO Config := do
  let intervalSeconds ← CallSend.natEnv "NYXIS_OUTBOX_INTERVAL_SECONDS" 5
  if hi : 1 ≤ intervalSeconds ∧ intervalSeconds ≤ 86400 then
    let maxAttempts ← CallSend.natEnv "NYXIS_OUTBOX_MAX_ATTEMPTS" 8
    if hm : 1 ≤ maxAttempts ∧ maxAttempts ≤ 1000 then
      let backoffBaseSeconds ← CallSend.natEnv "NYXIS_OUTBOX_BACKOFF_BASE_SECONDS" 10
      if hb : 1 ≤ backoffBaseSeconds ∧ backoffBaseSeconds ≤ 86400 then
        return { intervalSeconds, maxAttempts, backoffBaseSeconds
                 interval_pos := hi.1, interval_le := hi.2, attempts_pos := hm.1
                 attempts_le := hm.2, backoff_pos := hb.1, backoff_le := hb.2 }
      else Log.refuse (.invalid "NYXIS_OUTBOX_BACKOFF_BASE_SECONDS")
    else Log.refuse (.invalid "NYXIS_OUTBOX_MAX_ATTEMPTS")
  else Log.refuse (.invalid "NYXIS_OUTBOX_INTERVAL_SECONDS")

/-- Whether the approved schema declares an `async` call (without one, the internal loop is not needed). -/
def declaresAsync (schema : Authz.Schema) : Bool :=
  schema.actions.any fun d =>
    match d.effect.kind with
    | .call _ _ _ _ _ .async => true
    | _ => false

/-- How the recorded principal is displayed (an audit column; not used to decide sending). -/
def principalText : Authz.Principal → String
  | .anonymous => "Anonymous::\"anonymous\""
  | .user uid => uid.ty.id ++ "::\"" ++ uid.eid ++ "\""

/-! ## Writing (in the request's transaction) -/

/-- The INSERT of one row. The primary key is the request's unique ID plus the number of this call within that request
    (the number of rows of the same request written earlier in the same transaction; one request may make several
    `async` calls). Rows of the same request are counted over the primary key range `[<ID>-, <ID>.)` (under the primary
    key's `COLLATE "C"`, the character after `-` is `.`), so the lookup uses the primary key index, and the per-request
    cost and the SERIALIZABLE predicate locks do not depend on the whole table (the number of sent and failed rows) (the
    same policy as point lookups of decision materials). Calls without a body (`GET` / `DELETE`) have a NULL `body`. -/
def insertSql : String :=
  "INSERT INTO " ++ PostgresSql.outboxName ++
  " (\"_nyxis_id\", \"principal\", \"action\", \"target\", \"destination\", \"method\", \"url\", \"body\", \"state\", " ++
  "\"attempts\", \"next_at\", \"created_at\") VALUES ($1::text || '-' || (SELECT count(*) FROM " ++ PostgresSql.outboxName ++
  " WHERE \"_nyxis_id\" >= $1::text || '-' AND \"_nyxis_id\" < $1::text || '.'), $2, $3, $4, $5, $6, $7, " ++
  "NULLIF($8, '')::jsonb, 'pending', 0, now(), now())"

/-- Writes the authorization layer's record (an `async` call) to the outbox on the same connection (the request's
    transaction). Nothing other than the record's content (request values, handler values, keys) is written. -/
def enqueue (conn : LeanPq.Handle) (e : Authz.External) : IO Unit := do
  let .call destination method url body? .async := e.payload
    | throw (IO.userError "outbox: the record is not an async call")
  let _ ← Postgres.exec conn insertSql
    #[e.generated.id, principalText e.principal, e.action.eid, e.table.id ++ "/" ++ e.key, destination, method.name, url,
      (body?.map CallSend.body).getD ""] .commandOk

/-- What a normal termination of the actual `enqueue` establishes: the record is an `async` call, and exactly one
    statement was executed on the given connection, from the same IO state to the same final state — the fixed
    `insertSql` with the eight parameters being the record's generated request ID, the displayed principal, the action,
    `<table>/<key>`, and the destination, method name, URL and body (empty for no body) of the record's payload. No
    request field, handler value or key other than the record's content is a parameter. Normal termination is the only
    premise. Not included: what PostgreSQL does with the statement (the row it writes, the count in the primary key,
    atomicity with the request's transaction). -/
theorem enqueue_success (conn : LeanPq.Handle) (e : Authz.External) (w w' : Void IO.RealWorld)
    (h : enqueue conn e w = .ok () w') :
    ∃ destination method url body?,
      e.payload = .call destination method url body? .async ∧
      ∃ result, Postgres.exec conn insertSql
        #[e.generated.id, principalText e.principal, e.action.eid, e.table.id ++ "/" ++ e.key, destination,
          method.name, url, (body?.map CallSend.body).getD ""] .commandOk w = .ok result w' := by
  unfold enqueue at h
  rcases hp : e.payload with o | o | ⟨r, s, b⟩ | ⟨destination, method, url, body?, mode⟩
  · simp only [hp] at h; cases h
  · simp only [hp] at h; cases h
  · simp only [hp] at h; cases h
  · cases mode with
    | sync timeout response => simp only [hp] at h; cases h
    | async =>
      simp only [hp] at h
      obtain ⟨result, wm, hexec, hrest⟩ := (IOTrace.bind_ok _ _ w w' _).mp h
      change EST.Out.ok () wm = _ at hrest
      cases hrest
      exact ⟨destination, method, url, body?, rfl, result, hexec⟩

/-- What a failed `enqueue` did: either the record is not an `async` call — the fixed error, the IO state unchanged,
    no statement executed — or it is one and the single statement of `enqueue_success` (the fixed `insertSql` with the
    same eight parameters, on the given connection, from the same IO state) ended with that error in that final state.
    No other statement was executed. The premise is only that `enqueue` ended with an error. Not included: what
    PostgreSQL did with the statement before reporting the error (what a failed `Postgres.exec` did on the connection
    is `Postgres.exec_error`). -/
theorem enqueue_error (conn : LeanPq.Handle) (e : Authz.External) (err : IO.Error) (w w' : Void IO.RealWorld)
    (h : enqueue conn e w = .error err w') :
    ((∀ destination method url body?, e.payload ≠ .call destination method url body? .async) ∧
      err = IO.userError "outbox: the record is not an async call" ∧ w' = w) ∨
    ∃ destination method url body?,
      e.payload = .call destination method url body? .async ∧
      Postgres.exec conn insertSql
        #[e.generated.id, principalText e.principal, e.action.eid, e.table.id ++ "/" ++ e.key, destination,
          method.name, url, (body?.map CallSend.body).getD ""] .commandOk w = .error err w' := by
  unfold enqueue at h
  rcases hp : e.payload with o | o | ⟨r, s, b⟩ | ⟨destination, method, url, body?, mode⟩
  · simp only [hp] at h
    obtain ⟨rfl, rfl⟩ := IOTrace.throw_error h
    exact .inl ⟨(fun _ _ _ _ hne => by cases hne), rfl, rfl⟩
  · simp only [hp] at h
    obtain ⟨rfl, rfl⟩ := IOTrace.throw_error h
    exact .inl ⟨(fun _ _ _ _ hne => by cases hne), rfl, rfl⟩
  · simp only [hp] at h
    obtain ⟨rfl, rfl⟩ := IOTrace.throw_error h
    exact .inl ⟨(fun _ _ _ _ hne => by cases hne), rfl, rfl⟩
  · cases mode with
    | sync timeout response =>
      simp only [hp] at h
      obtain ⟨rfl, rfl⟩ := IOTrace.throw_error h
      exact .inl ⟨(fun _ _ _ _ hne => by cases hne), rfl, rfl⟩
    | async =>
      simp only [hp] at h
      rcases (IOTrace.bind_error _ _ _ _ _).mp h with hexec | ⟨result, wm, hexec, hrest⟩
      · exact .inr ⟨destination, method, url, body?, rfl, hexec⟩
      · change EST.Out.ok _ _ = EST.Out.error _ _ at hrest
        cases hrest

/-! ## Internal loop -/

/-- One taken-out row (only the columns needed for sending). -/
structure Due where
  id : String
  destination : String
  method : CallMethod
  url : String
  body? : Option String
  attempts : Nat

private def invalid : IO α := throw (IO.userError "outbox row is invalid")

def methodOf? : String → Option CallMethod
  | "GET" => some .get
  | "POST" => some .post
  | "PUT" => some .put
  | "PATCH" => some .patch
  | "DELETE" => some .delete
  | _ => none

/-- Takes out one due `pending` row, skipping rows that other instances are taking out (row lock). -/
def selectDueSql : String :=
  "SELECT \"_nyxis_id\", \"destination\", \"method\", \"url\", \"body\"::text, \"attempts\"::text FROM " ++
  PostgresSql.outboxName ++ " WHERE \"state\" = 'pending' AND \"next_at\" <= now() ORDER BY \"next_at\" LIMIT 1 " ++
  "FOR UPDATE SKIP LOCKED"

/-- Reads the result of the take-out (`none` for 0 rows). -/
def readDue (r : PostgresResult.Reader) : IO (Option Due) := do
  unless (← r.status) == .tuplesOk do invalid
  let rows ← r.rowCount
  unless (← r.columnCount) == 6 do invalid
  if rows == 0 then return none
  unless rows == 1 do invalid
  let text (c : Int) : IO String := do
    unless (← r.isNull 0 c) == 0 do invalid
    r.value 0 c
  let id ← text 0
  let destination ← text 1
  let some method := methodOf? (← text 2) | invalid
  let url ← text 3
  let body? ← if (← r.isNull 0 4) == 1 then pure none else some <$> r.value 0 4
  let some attempts := (← text 5).toNat? | invalid
  return some { id, destination, method, url, body?, attempts }

/-- The stored method text is read back as the method it names: `methodOf?` returns `m` exactly for `m.name`, the text
    `enqueue` writes. So no other text is read as a method, and no method is read as another. -/
theorem methodOf?_eq_some_iff (s : String) (m : CallMethod) : methodOf? s = some m ↔ s = m.name := by
  constructor
  · intro h
    unfold methodOf? at h
    split at h <;> cases h <;> rfl
  · rintro rfl
    cases m <;> rfl

private theorem invalid_bind {ε β : Type} {f : ε → IO β} {w w' : Void IO.RealWorld} {b : β}
    (h : ((invalid : IO ε) >>= f) w = .ok b w') : False :=
  IOTrace.throw_bind h

private theorem invalid_ok {β : Type} {w w' : Void IO.RealWorld} {b : β}
    (h : (invalid : IO β) w = .ok b w') : False := by
  cases h

/-- One non-null cell of row 0, as `readDue` reads it. -/
private def cell (r : PostgresResult.Reader) (c : Int) : IO String := do
  unless (← r.isNull 0 c) == 0 do invalid
  r.value 0 c

private theorem cell_ok (r : PostgresResult.Reader) (c : Int) (s : String) (w w' : Void IO.RealWorld)
    (h : cell r c w = .ok s w') : ∃ wm, r.isNull 0 c w = .ok 0 wm ∧ r.value 0 c wm = .ok s w' := by
  unfold cell at h
  obtain ⟨n, wm, hn, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  by_cases h0 : n == 0
  · simp only [h0, ite_true] at h
    have : n = 0 := by simpa using h0
    subst this
    exact ⟨wm, hn, h⟩
  · simp only [h0, Bool.false_eq_true, ite_false] at h
    exact (invalid_bind h).elim

/-- What a normal termination of the actual `readDue` establishes, in consecutive IO states: the reader reported
    `tuplesOk`, a row count and exactly 6 columns; then either the count is 0, the result is `none` and nothing else was
    read, or the count is 1 and the result is one row `due` whose fields are what the reader returned for row 0 —
    columns 0, 1 and 3 non-null with the values `due.id`, `due.destination` and `due.url`; column 2 non-null with the
    value `due.method.name` (the text `enqueue` writes for that method, so the method is not read as another one);
    column 4 either reported null (`1`), in which case there is no body and its value is not read, or not, in which
    case the body is the value read; column 5 non-null with a text whose `String.toNat?` is `due.attempts`. Nothing is
    read between these calls, each cell is read once, and no field comes from anywhere but the reader. Normal
    termination is the only premise. Not included: that the reader's answers are the row PostgreSQL stored (the reader
    is the FFI over the result of `selectDueSql`), and what `String.toNat?` accepts as a decimal numeral (standard
    library). -/
theorem readDue_success (r : PostgresResult.Reader) (d : Option Due) (w w' : Void IO.RealWorld)
    (h : readDue r w = .ok d w') :
    ∃ rows w₁ w₂ w₃,
      r.status w = .ok .tuplesOk w₁ ∧ r.rowCount w₁ = .ok rows w₂ ∧ r.columnCount w₂ = .ok 6 w₃ ∧
      ((rows = 0 ∧ d = none ∧ w' = w₃) ∨
       (rows = 1 ∧ ∃ due attempts n a₀ a₁ b₁ a₂ b₂ a₃ b₃ a₄ a₅ b₅ c₅,
          d = some due ∧
          r.isNull 0 0 w₃ = .ok 0 a₀ ∧ r.value 0 0 a₀ = .ok due.id a₁ ∧
          r.isNull 0 1 a₁ = .ok 0 b₁ ∧ r.value 0 1 b₁ = .ok due.destination a₂ ∧
          r.isNull 0 2 a₂ = .ok 0 b₂ ∧ r.value 0 2 b₂ = .ok due.method.name a₃ ∧
          r.isNull 0 3 a₃ = .ok 0 b₃ ∧ r.value 0 3 b₃ = .ok due.url a₄ ∧
          r.isNull 0 4 a₄ = .ok n a₅ ∧
          ((n = 1 ∧ due.body? = none ∧ b₅ = a₅) ∨
           (n ≠ 1 ∧ ∃ body, r.value 0 4 a₅ = .ok body b₅ ∧ due.body? = some body)) ∧
          r.isNull 0 5 b₅ = .ok 0 c₅ ∧ r.value 0 5 c₅ = .ok attempts w' ∧
          attempts.toNat? = some due.attempts)) := by
  unfold readDue at h
  obtain ⟨status, w₁, hs, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  by_cases hst : status == .tuplesOk
  case neg =>
    simp only [hst, Bool.false_eq_true, ite_false] at h
    exact (invalid_bind h).elim
  simp only [hst, ite_true] at h
  have hst' : status = .tuplesOk := by cases status <;> first | rfl | cases hst
  subst hst'
  obtain ⟨rows, w₂, hr, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  obtain ⟨columns, w₃, hc, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  by_cases hcol : columns == 6
  case neg =>
    simp only [hcol, Bool.false_eq_true, ite_false] at h
    exact (invalid_bind h).elim
  simp only [hcol, ite_true] at h
  have hcol' : columns = 6 := by simpa using hcol
  subst hcol'
  refine ⟨rows, w₁, w₂, w₃, hs, hr, hc, ?_⟩
  by_cases hz : rows == 0
  · simp only [hz, ite_true] at h
    cases h
    exact Or.inl ⟨by simpa using hz, rfl, rfl⟩
  simp only [hz, Bool.false_eq_true, ite_false] at h
  by_cases ho : rows == 1
  case neg =>
    simp only [ho, Bool.false_eq_true, ite_false] at h
    exact (invalid_bind h).elim
  simp only [ho, ite_true] at h
  refine Or.inr ⟨by simpa using ho, ?_⟩
  obtain ⟨id, a₁, hid, h⟩ := (IOTrace.bind_ok (cell r 0) _ _ _ _).mp h
  obtain ⟨destination, a₂, hdest, h⟩ := (IOTrace.bind_ok (cell r 1) _ _ _ _).mp h
  obtain ⟨methodText, a₃, hmt, h⟩ := (IOTrace.bind_ok (cell r 2) _ _ _ _).mp h
  cases hm : methodOf? methodText with
  | none =>
    simp only [hm] at h
    exact (invalid_ok h).elim
  | some method =>
    simp only [hm] at h
    obtain ⟨url, a₄, hurl, h⟩ := (IOTrace.bind_ok (cell r 3) _ _ _ _).mp h
    obtain ⟨n, a₅, hnull, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
    have hname := (methodOf?_eq_some_iff _ _).mp hm
    subst hname
    obtain ⟨a₀, hi0, hv0⟩ := cell_ok _ _ _ _ _ hid
    obtain ⟨b₁, hi1, hv1⟩ := cell_ok _ _ _ _ _ hdest
    obtain ⟨b₂, hi2, hv2⟩ := cell_ok _ _ _ _ _ hmt
    obtain ⟨b₃, hi3, hv3⟩ := cell_ok _ _ _ _ _ hurl
    have tail : ∀ (body? : Option String) (b₅ : Void IO.RealWorld),
        (cell r 5 >>= fun text =>
          match text.toNat? with
          | some attempts => pure (some { id, destination, method, url, body?, attempts : Due })
          | _ => invalid) b₅ = .ok d w' →
        ∃ attempts c₅ due, d = some due ∧ due.id = id ∧ due.destination = destination ∧ due.method = method ∧
          due.url = url ∧ due.body? = body? ∧
          r.isNull 0 5 b₅ = .ok 0 c₅ ∧ r.value 0 5 c₅ = .ok attempts w' ∧ attempts.toNat? = some due.attempts := by
      intro body? b₅ ht
      obtain ⟨attempts, wt, hat, ht⟩ := (IOTrace.bind_ok _ _ _ _ _).mp ht
      obtain ⟨c₅, hi5, hv5⟩ := cell_ok _ _ _ _ _ hat
      cases hn : attempts.toNat? with
      | none =>
        simp only [hn] at ht
        exact (invalid_ok ht).elim
      | some k =>
        simp only [hn] at ht
        cases ht
        exact ⟨attempts, c₅, _, rfl, rfl, rfl, rfl, rfl, rfl, hi5, hv5, hn⟩
    by_cases hb : n == 1
    · simp only [hb, ite_true] at h
      obtain ⟨attempts, c₅, due, rfl, rfl, rfl, rfl, rfl, hbody, hi5, hv5, hn⟩ := tail none a₅ h
      exact ⟨due, attempts, n, a₀, a₁, b₁, a₂, b₂, a₃, b₃, a₄, a₅, a₅, c₅, rfl, hi0, hv0, hi1, hv1, hi2, hv2, hi3, hv3,
        hnull, Or.inl ⟨by simpa using hb, hbody, rfl⟩, hi5, hv5, hn⟩
    · simp only [hb, Bool.false_eq_true, ite_false] at h
      obtain ⟨body?, b₅, hbv, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
      obtain ⟨body, wb, hval, hbv⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hbv
      cases hbv
      obtain ⟨attempts, c₅, due, rfl, rfl, rfl, rfl, rfl, hbody, hi5, hv5, hn⟩ := tail (some body) _ h
      exact ⟨due, attempts, n, a₀, a₁, b₁, a₂, b₂, a₃, b₃, a₄, a₅, _, c₅, rfl, hi0, hv0, hi1, hv1, hi2, hv2, hi3, hv3,
        hnull, Or.inr ⟨by simpa using hb, body, hval, hbody⟩, hi5, hv5, hn⟩

/-! ### What a failed read of the taken-out row did -/

private theorem invalid_error {β : Type} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : (invalid : IO β) w = .error e w') : e = IO.userError "outbox row is invalid" ∧ w' = w :=
  IOTrace.throw_error h

private theorem invalid_bind_error {ε β : Type} {f : ε → IO β} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : ((invalid : IO ε) >>= f) w = .error e w') : e = IO.userError "outbox row is invalid" ∧ w' = w :=
  IOTrace.throw_bind_error h

/-- One non-null cell of row 0 was read, from the state `w` to the state `w'`: the reader reported column `c` not
    null (`0`) and then returned the value `s`. -/
def CellRead (r : PostgresResult.Reader) (c : Int) (s : String) (w w' : Void IO.RealWorld) : Prop :=
  ∃ wm, r.isNull 0 c w = .ok 0 wm ∧ r.value 0 c wm = .ok s w'

/-- The read of one cell of row 0 that must not be null did not complete, from the state `w` to the state `w'` with
    the error `e`: asking whether column `c` is null failed; or the answer was not `0` and the cell was refused with
    the fixed error, its value not read; or the answer was `0` and reading the value failed. -/
def CellFailed (r : PostgresResult.Reader) (c : Int) (w : Void IO.RealWorld) (e : IO.Error)
    (w' : Void IO.RealWorld) : Prop :=
  r.isNull 0 c w = .error e w' ∨
  (∃ n, r.isNull 0 c w = .ok n w' ∧ n ≠ 0 ∧ e = IO.userError "outbox row is invalid") ∨
  ∃ wm, r.isNull 0 c w = .ok 0 wm ∧ r.value 0 c wm = .error e w'

private theorem cell_error (r : PostgresResult.Reader) (c : Int) (e : IO.Error) (w w' : Void IO.RealWorld)
    (h : cell r c w = .error e w') : CellFailed r c w e w' := by
  unfold cell at h
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with hn | ⟨n, wm, hn, h⟩
  · exact .inl hn
  by_cases h0 : n == 0
  · simp only [h0, ite_true] at h
    have : n = 0 := by simpa using h0
    subst this
    exact .inr (.inr ⟨wm, hn, h⟩)
  · simp only [h0, Bool.false_eq_true, ite_false] at h
    obtain ⟨rfl, rfl⟩ := invalid_bind_error h
    exact .inr (.inl ⟨n, hn, by simpa using h0, rfl⟩)

/-- Where the read of the single taken-out row stopped, from the state `w` (after the row and column counts) to the
    state `w'` with the error `e`. The cells are read in the order 0 (ID), 1 (destination), 2 (method), 3 (URL),
    4 (body), 5 (attempt count); each alternative says that the cells before it were read (`CellRead`) and that the
    read stopped at one place: a cell that must not be null did not complete (`CellFailed`); the text of column 2 is
    not the name of a method (fixed error); asking whether column 4 is null failed, or it is not null and reading its
    value failed; or the text of column 5 is not a decimal numeral for `String.toNat?` (fixed error). Nothing was read
    after the place it stopped. -/
def RowRefused (r : PostgresResult.Reader) (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop :=
  CellFailed r 0 w e w' ∨ ∃ id a₁, CellRead r 0 id w a₁ ∧
  (CellFailed r 1 a₁ e w' ∨ ∃ destination a₂, CellRead r 1 destination a₁ a₂ ∧
  (CellFailed r 2 a₂ e w' ∨ ∃ methodText a₃, CellRead r 2 methodText a₂ a₃ ∧
  ((methodOf? methodText = none ∧ e = IO.userError "outbox row is invalid" ∧ w' = a₃) ∨
   ∃ method, methodOf? methodText = some method ∧
  (CellFailed r 3 a₃ e w' ∨ ∃ url a₄, CellRead r 3 url a₃ a₄ ∧
  (r.isNull 0 4 a₄ = .error e w' ∨ ∃ n a₅, r.isNull 0 4 a₄ = .ok n a₅ ∧
  ((n ≠ 1 ∧ r.value 0 4 a₅ = .error e w') ∨
   ∃ b₅, ((n = 1 ∧ b₅ = a₅) ∨ (n ≠ 1 ∧ ∃ body, r.value 0 4 a₅ = .ok body b₅)) ∧
  (CellFailed r 5 b₅ e w' ∨
   ∃ text, CellRead r 5 text b₅ w' ∧ text.toNat? = none ∧ e = IO.userError "outbox row is invalid")))))))

/-- Where a read of the take-out's result stopped, from the state `w` to the state `w'` with the error `e`: reading
    the status failed; or the status is not `tuplesOk` (fixed error); or reading the row count failed; or reading the
    column count failed; or there are not exactly 6 columns (fixed error); or there are 6 columns and the row count is
    neither 0 nor 1 (fixed error); or there are 6 columns and one row and the read of that row stopped (`RowRefused`).
    In each case the calls before the place it stopped completed, in this order and in consecutive IO states. -/
def DueRefused (r : PostgresResult.Reader) (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop :=
  r.status w = .error e w' ∨ ∃ status w₁, r.status w = .ok status w₁ ∧
  ((status ≠ .tuplesOk ∧ e = IO.userError "outbox row is invalid" ∧ w' = w₁) ∨
   (status = .tuplesOk ∧ (r.rowCount w₁ = .error e w' ∨ ∃ rows w₂, r.rowCount w₁ = .ok rows w₂ ∧
   (r.columnCount w₂ = .error e w' ∨ ∃ columns w₃, r.columnCount w₂ = .ok columns w₃ ∧
   ((columns ≠ 6 ∧ e = IO.userError "outbox row is invalid" ∧ w' = w₃) ∨
    (columns = 6 ∧ rows ≠ 0 ∧
     ((rows ≠ 1 ∧ e = IO.userError "outbox row is invalid" ∧ w' = w₃) ∨ (rows = 1 ∧ RowRefused r w₃ e w'))))))))

/-- What a failed `readDue` did (the converse of `readDue_success`): it stopped at one place, a `DueRefused`.
    So the only IO of a failed read is the reader's calls of `readDue_success`, in the same order, up to the one that
    failed or whose answer was refused; the error is either that of the reader's call that failed or the fixed
    `outbox row is invalid`, which carries nothing of the row; and with the status `tuplesOk`, 6 columns and 0 rows
    `readDue` does not fail. The premise is
    only that `readDue` ended with an error. Not included: why the reader failed or answered so (the reader is the FFI
    over the result of `selectDueSql`; only nyxis writes the rows, but that the stored row is readable is not stated
    here). -/
theorem readDue_error (r : PostgresResult.Reader) (e : IO.Error) (w w' : Void IO.RealWorld)
    (h : readDue r w = .error e w') : DueRefused r w e w' := by
  unfold readDue at h
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with hs | ⟨status, w₁, hs, h⟩
  · exact .inl hs
  refine .inr ⟨status, w₁, hs, ?_⟩
  by_cases hst : status == .tuplesOk
  case neg =>
    simp only [hst, Bool.false_eq_true, ite_false] at h
    obtain ⟨rfl, rfl⟩ := invalid_bind_error h
    exact .inl ⟨fun heq => hst (by rw [heq]; rfl), rfl, rfl⟩
  simp only [hst, ite_true] at h
  have hst' : status = .tuplesOk := by cases status <;> first | rfl | cases hst
  refine .inr ⟨hst', ?_⟩
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with hr | ⟨rows, w₂, hr, h⟩
  · exact .inl hr
  refine .inr ⟨rows, w₂, hr, ?_⟩
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with hc | ⟨columns, w₃, hc, h⟩
  · exact .inl hc
  refine .inr ⟨columns, w₃, hc, ?_⟩
  by_cases hcol : columns == 6
  case neg =>
    simp only [hcol, Bool.false_eq_true, ite_false] at h
    obtain ⟨rfl, rfl⟩ := invalid_bind_error h
    exact .inl ⟨by simpa using hcol, rfl, rfl⟩
  simp only [hcol, ite_true] at h
  refine .inr ⟨by simpa using hcol, ?_⟩
  by_cases hz : rows == 0
  · simp only [hz, ite_true] at h
    cases h
  simp only [hz, Bool.false_eq_true, ite_false] at h
  refine ⟨by simpa using hz, ?_⟩
  by_cases ho : rows == 1
  case neg =>
    simp only [ho, Bool.false_eq_true, ite_false] at h
    obtain ⟨rfl, rfl⟩ := invalid_bind_error h
    exact .inl ⟨by simpa using ho, rfl, rfl⟩
  simp only [ho, ite_true] at h
  refine .inr ⟨by simpa using ho, ?_⟩
  rcases (IOTrace.bind_error (cell r 0) _ _ _ _).mp h with hid | ⟨id, a₁, hid, h⟩
  · exact .inl (cell_error _ _ _ _ _ hid)
  refine .inr ⟨id, a₁, cell_ok _ _ _ _ _ hid, ?_⟩
  rcases (IOTrace.bind_error (cell r 1) _ _ _ _).mp h with hdest | ⟨destination, a₂, hdest, h⟩
  · exact .inl (cell_error _ _ _ _ _ hdest)
  refine .inr ⟨destination, a₂, cell_ok _ _ _ _ _ hdest, ?_⟩
  rcases (IOTrace.bind_error (cell r 2) _ _ _ _).mp h with hmt | ⟨methodText, a₃, hmt, h⟩
  · exact .inl (cell_error _ _ _ _ _ hmt)
  refine .inr ⟨methodText, a₃, cell_ok _ _ _ _ _ hmt, ?_⟩
  cases hm : methodOf? methodText with
  | none =>
    simp only [hm] at h
    obtain ⟨rfl, rfl⟩ := invalid_error h
    exact .inl ⟨rfl, rfl, rfl⟩
  | some method =>
    simp only [hm] at h
    refine .inr ⟨method, rfl, ?_⟩
    rcases (IOTrace.bind_error (cell r 3) _ _ _ _).mp h with hurl | ⟨url, a₄, hurl, h⟩
    · exact .inl (cell_error _ _ _ _ _ hurl)
    refine .inr ⟨url, a₄, cell_ok _ _ _ _ _ hurl, ?_⟩
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with hnull | ⟨n, a₅, hnull, h⟩
    · exact .inl hnull
    refine .inr ⟨n, a₅, hnull, ?_⟩
    have tail : ∀ (body? : Option String) (b₅ : Void IO.RealWorld),
        (cell r 5 >>= fun text =>
          match text.toNat? with
          | some attempts => pure (some { id, destination, method, url, body?, attempts : Due })
          | _ => invalid) b₅ = .error e w' →
        CellFailed r 5 b₅ e w' ∨
          ∃ text, CellRead r 5 text b₅ w' ∧ text.toNat? = none ∧ e = IO.userError "outbox row is invalid" := by
      intro body? b₅ ht
      rcases (IOTrace.bind_error _ _ _ _ _).mp ht with hat | ⟨attempts, wt, hat, ht⟩
      · exact .inl (cell_error _ _ _ _ _ hat)
      cases hn : attempts.toNat? with
      | none =>
        simp only [hn] at ht
        obtain ⟨he, hw⟩ := invalid_error ht
        subst hw
        exact .inr ⟨attempts, cell_ok _ _ _ _ _ hat, hn, he⟩
      | some k =>
        simp only [hn] at ht
        cases ht
    by_cases hb : n == 1
    · simp only [hb, ite_true] at h
      exact .inr ⟨a₅, .inl ⟨by simpa using hb, rfl⟩, tail none a₅ h⟩
    · simp only [hb, Bool.false_eq_true, ite_false] at h
      rcases (IOTrace.bind_error _ _ _ _ _).mp h with hbv | ⟨body?, b₅, hbv, h⟩
      · rcases (IOTrace.bind_error _ _ _ _ _).mp hbv with hval | ⟨body, wb, hval, hbv⟩
        · exact .inl ⟨by simpa using hb, hval⟩
        · cases hbv
      · obtain ⟨body, wb, hval, hbv⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hbv
        cases hbv
        exact .inr ⟨_, .inr ⟨by simpa using hb, body, hval⟩, tail (some body) _ h⟩

/-- The result of one send. -/
inductive Delivered where
  /-- The response's status code. -/
  | status (code : Nat)
  /-- A transport failure (connection, TLS, deadline, interrupted reception). Retried. -/
  | transport
  /-- The destination is not configured, the URL is not HTTPS, or the row's body or key cannot be put in the declared
      format. Retrying would not change it. -/
  | config

/-- Sends only the row's content (the body is the stored JSON, sent in the destination's declared format; the
    authentication header comes from the core settings). A destination that declares an idempotency header receives it
    with the row's primary key (`<the request's unique ID>-<which async call of that request>`) as the value, so every
    retry of the same row carries the same key and no two rows share one (PostgreSQL's primary key). The response body is discarded unread, so
    once the response has been received and a status code returned, the size and encoding of the body do not change the
    transition (a received 2xx or 4xx is not mistaken for a transport failure and resent; this rests on curl's exit code). A body whose reception
    exceeds the deadline or is cut short is still a transport failure. -/
def deliver (calls : CallSend.Config) (due : Due) : IO Delivered := do
  let some auth := calls.auth.lookup due.destination | return .config
  unless isHttpsUrl due.url do return .config
  let content? ← match due.body? with
    | none => pure none
    | some json =>
      match CallSend.encodeBody (calls.bodyOf due.destination) json with
      | some content => pure (some content)
      | none => return .config
  let idempotency ← match calls.idempotencyOf due.destination with
    | none => pure []
    | some name =>
      if CallSend.validKey due.id then pure [CallSend.idempotencyLine name due.id] else return .config
  let (code, output) ← CurlStdin.run
    (CallSend.arguments calls.connectTimeout calls.maxTime calls.maxResponseBytes (discardBody := true))
    (CallSend.configTextWith due.url due.method content? (auth.toList ++ idempotency))
  unless code == 0 do return .transport
  let some (status, _) := CallSend.splitOutput output | return .transport
  return .status status

/-- If the actual `deliver` completes successfully, then either it returned `config` with the IO state unchanged
    (nothing was started), or: the destination has a configured authentication entry, the row's URL passed
    `Db.isHttpsUrl`, the content is absent exactly when the row has no body and otherwise is `CallSend.encodeBody` of
    the stored body in the destination's declared format, the idempotency line is absent when the destination declares
    no header and otherwise is `CallSend.idempotencyLine` of the declared name and the row's ID (which passed
    `CallSend.validKey`), `CurlStdin.run` completed once, between the same IO states as `deliver`, with the fixed
    arguments and `CallSend.configTextWith` of the row's URL and method, that content and those header lines, and the
    result is `status` of the code `CallSend.splitOutput` read when curl exited with 0, and `transport` otherwise. So
    `config` is returned only without starting curl. The premise is only the successful completion of `deliver`. Not
    stated: what curl sends for the configuration text and that its output is the destination's response. -/
theorem deliver_success (calls : CallSend.Config) (due : Due) (w w' : Void IO.RealWorld) (r : Delivered)
    (h : deliver calls due w = .ok r w') :
    (r = .config ∧ w' = w) ∨
    ∃ auth content? idempotency code output,
      calls.auth.lookup due.destination = some auth ∧ Db.isHttpsUrl due.url = true ∧
      ((due.body? = none ∧ content? = none) ∨ ∃ json content, due.body? = some json ∧
        CallSend.encodeBody (calls.bodyOf due.destination) json = some content ∧ content? = some content) ∧
      ((calls.idempotencyOf due.destination = none ∧ idempotency = []) ∨
        ∃ name, calls.idempotencyOf due.destination = some name ∧ CallSend.validKey due.id = true ∧
          idempotency = [CallSend.idempotencyLine name due.id]) ∧
      CurlStdin.run
        (CallSend.arguments calls.connectTimeout calls.maxTime calls.maxResponseBytes (discardBody := true))
        (CallSend.configTextWith due.url due.method content? (auth.toList ++ idempotency)) w = .ok (code, output) w' ∧
      ((r = .transport ∧ (code ≠ 0 ∨ CallSend.splitOutput output = none)) ∨
        ∃ status rest, code = 0 ∧ CallSend.splitOutput output = some (status, rest) ∧ r = .status status) := by
  have config : ∀ {w w' : Void IO.RealWorld}, (pure Delivered.config : IO Delivered) w = .ok r w' →
      r = .config ∧ w' = w := by
    intro w w' h; cases h; exact ⟨rfl, rfl⟩
  have send : ∀ (auth : Option String) (content? : Option (String × String)) (idempotency : List String),
      ((CurlStdin.run (CallSend.arguments calls.connectTimeout calls.maxTime calls.maxResponseBytes true)
          (CallSend.configTextWith due.url due.method content? (auth.toList ++ idempotency)) >>= fun __x =>
        match __x with
        | (code, output) =>
          if (code == 0) = true then
            match CallSend.splitOutput output with
            | some (status, _) => pure (Delivered.status status)
            | _ => pure Delivered.transport
          else pure Delivered.transport) : IO Delivered) w = .ok r w' →
      ∃ code output,
        CurlStdin.run (CallSend.arguments calls.connectTimeout calls.maxTime calls.maxResponseBytes true)
          (CallSend.configTextWith due.url due.method content? (auth.toList ++ idempotency)) w = .ok (code, output) w' ∧
        ((r = .transport ∧ (code ≠ 0 ∨ CallSend.splitOutput output = none)) ∨
          ∃ status rest, code = 0 ∧ CallSend.splitOutput output = some (status, rest) ∧ r = .status status) := by
    intro auth content? idempotency h
    obtain ⟨⟨code, output⟩, wm, hrun, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
    dsimp only at h
    by_cases hc : code = 0
    · subst hc
      simp only [beq_self_eq_true, ↓reduceIte] at h
      rcases hs : CallSend.splitOutput output with _ | ⟨status, rest⟩
      · simp only [hs] at h; cases h
        exact ⟨_, _, hrun, .inl ⟨rfl, .inr hs⟩⟩
      · simp only [hs] at h; cases h
        exact ⟨_, _, hrun, .inr ⟨status, rest, rfl, hs, rfl⟩⟩
    · have : (code == 0) = false := by simpa using hc
      simp only [this] at h
      cases h
      exact ⟨_, _, hrun, .inl ⟨rfl, .inl hc⟩⟩
  unfold deliver at h
  rcases ha : List.lookup due.destination calls.auth with _ | auth
  · simp only [ha] at h; exact .inl (config h)
  simp only [ha] at h
  split at h
  case isFalse => exact .inl (config h)
  case isTrue hurl =>
  try dsimp only at h
  rcases hb : due.body? with _ | json
  · simp only [hb] at h
    rcases hi : calls.idempotencyOf due.destination with _ | name
    · simp only [hi] at h
      obtain ⟨code, output, hrun, hr⟩ := send auth none [] h
      exact .inr ⟨auth, none, [], code, output, rfl, hurl, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩, hrun, hr⟩
    · simp only [hi] at h
      split at h
      case isFalse => exact .inl (config h)
      case isTrue hk =>
      obtain ⟨code, output, hrun, hr⟩ := send auth none [CallSend.idempotencyLine name due.id] h
      exact .inr ⟨auth, none, _, code, output, rfl, hurl, .inl ⟨rfl, rfl⟩, .inr ⟨name, rfl, hk, rfl⟩, hrun, hr⟩
  · simp only [hb] at h
    rcases he : CallSend.encodeBody (calls.bodyOf due.destination) json with _ | content
    · simp only [he] at h; exact .inl (config h)
    simp only [he] at h
    rcases hi : calls.idempotencyOf due.destination with _ | name
    · simp only [hi] at h
      obtain ⟨code, output, hrun, hr⟩ := send auth (some content) [] h
      exact .inr ⟨auth, _, [], code, output, rfl, hurl, .inr ⟨json, content, rfl, he, rfl⟩, .inl ⟨rfl, rfl⟩, hrun, hr⟩
    · simp only [hi] at h
      split at h
      case isFalse => exact .inl (config h)
      case isTrue hk =>
      obtain ⟨code, output, hrun, hr⟩ := send auth (some content) [CallSend.idempotencyLine name due.id] h
      exact .inr ⟨auth, _, _, code, output, rfl, hurl, .inr ⟨json, content, rfl, he, rfl⟩,
        .inr ⟨name, rfl, hk, rfl⟩, hrun, hr⟩

/-- What a failed `deliver` did (the converse of `deliver_success`): the destination has a configured authentication
    entry, the row's URL passed `Db.isHttpsUrl`, the content and the idempotency line are built exactly as in a
    successful run, and the one run of `CurlStdin.run`, between the same IO states as `deliver`, with the fixed
    arguments and that configuration text, itself ended with that error. So `deliver` fails only when starting or
    running curl fails; every check before curl ends in the value `config`, and a curl that returned (any exit code,
    any output) ends in `transport` or `status`, never in an error. `CurlStdin.run` is called exactly once, and nothing
    is done after its failure. The premise is only that `deliver` ended with an error. Not stated: what curl had sent before
    it failed and what the destination did with it (the row may have been received even though `deliver` failed), and
    what the error of `CurlStdin.run` is. -/
theorem deliver_error (calls : CallSend.Config) (due : Due) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : deliver calls due w = .error e w') :
    ∃ auth content? idempotency,
      calls.auth.lookup due.destination = some auth ∧ Db.isHttpsUrl due.url = true ∧
      ((due.body? = none ∧ content? = none) ∨ ∃ json content, due.body? = some json ∧
        CallSend.encodeBody (calls.bodyOf due.destination) json = some content ∧ content? = some content) ∧
      ((calls.idempotencyOf due.destination = none ∧ idempotency = []) ∨
        ∃ name, calls.idempotencyOf due.destination = some name ∧ CallSend.validKey due.id = true ∧
          idempotency = [CallSend.idempotencyLine name due.id]) ∧
      CurlStdin.run
        (CallSend.arguments calls.connectTimeout calls.maxTime calls.maxResponseBytes (discardBody := true))
        (CallSend.configTextWith due.url due.method content? (auth.toList ++ idempotency)) w = .error e w' := by
  have config : ∀ {w w' : Void IO.RealWorld}, (pure Delivered.config : IO Delivered) w = .error e w' → False := by
    intro w w' h; cases h
  have send : ∀ (auth : Option String) (content? : Option (String × String)) (idempotency : List String),
      ((CurlStdin.run (CallSend.arguments calls.connectTimeout calls.maxTime calls.maxResponseBytes true)
          (CallSend.configTextWith due.url due.method content? (auth.toList ++ idempotency)) >>= fun __x =>
        match __x with
        | (code, output) =>
          if (code == 0) = true then
            match CallSend.splitOutput output with
            | some (status, _) => pure (Delivered.status status)
            | _ => pure Delivered.transport
          else pure Delivered.transport) : IO Delivered) w = .error e w' →
      CurlStdin.run (CallSend.arguments calls.connectTimeout calls.maxTime calls.maxResponseBytes true)
        (CallSend.configTextWith due.url due.method content? (auth.toList ++ idempotency)) w = .error e w' := by
    intro auth content? idempotency h
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with hrun | ⟨⟨code, output⟩, wm, hrun, h⟩
    · exact hrun
    dsimp only at h
    by_cases hc : code = 0
    · subst hc
      simp only [beq_self_eq_true, ↓reduceIte] at h
      rcases hs : CallSend.splitOutput output with _ | ⟨status, rest⟩
      · simp only [hs] at h; cases h
      · simp only [hs] at h; cases h
    · have : (code == 0) = false := by simpa using hc
      simp only [this] at h
      cases h
  unfold deliver at h
  rcases ha : List.lookup due.destination calls.auth with _ | auth
  · simp only [ha] at h; exact (config h).elim
  simp only [ha] at h
  split at h
  case isFalse => exact (config h).elim
  case isTrue hurl =>
  try dsimp only at h
  rcases hb : due.body? with _ | json
  · simp only [hb] at h
    rcases hi : calls.idempotencyOf due.destination with _ | name
    · simp only [hi] at h
      exact ⟨auth, none, [], rfl, hurl, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩, send auth none [] h⟩
    · simp only [hi] at h
      split at h
      case isFalse => exact (config h).elim
      case isTrue hk =>
      exact ⟨auth, none, _, rfl, hurl, .inl ⟨rfl, rfl⟩, .inr ⟨name, rfl, hk, rfl⟩,
        send auth none [CallSend.idempotencyLine name due.id] h⟩
  · simp only [hb] at h
    rcases he : CallSend.encodeBody (calls.bodyOf due.destination) json with _ | content
    · simp only [he] at h; exact (config h).elim
    simp only [he] at h
    rcases hi : calls.idempotencyOf due.destination with _ | name
    · simp only [hi] at h
      exact ⟨auth, _, [], rfl, hurl, .inr ⟨json, content, rfl, he, rfl⟩, .inl ⟨rfl, rfl⟩,
        send auth (some content) [] h⟩
    · simp only [hi] at h
      split at h
      case isFalse => exact (config h).elim
      case isTrue hk =>
      exact ⟨auth, _, _, rfl, hurl, .inr ⟨json, content, rfl, he, rfl⟩, .inr ⟨name, rfl, hk, rfl⟩,
        send auth (some content) [CallSend.idempotencyLine name due.id] h⟩

/-- The row's state after sending. `lastError` is only a category, not a diagnostic (`status` / `transport` / `config` /
    `attempts`; by the definition of `settle`, not by a theorem). -/
structure Settled where
  state : String
  attempts : Nat
  delaySeconds : Nat
  lastStatus : Option Nat
  lastError : Option String
  deriving Repr, DecidableEq

private def retry (config : Config) (attempts : Nat) (status : Option Nat) (error : String) : Settled :=
  if attempts ≥ config.maxAttempts then ⟨"failed", attempts, 0, status, some "attempts"⟩
  else ⟨"pending", attempts, config.backoffBaseSeconds * 2 ^ (min attempts 20), status, some error⟩

/-- Transitions (`docs/external-calls.md` §4.2): 2xx → `sent`, 4xx → `failed`, other status codes and transport failures
    → increment the attempt count and back off exponentially as `pending` (`failed` at the maximum number of attempts),
    configuration problems → `failed`. -/
def settle (config : Config) (attempts : Nat) : Delivered → Settled
  | .status code =>
    if 200 ≤ code && code < 300 then ⟨"sent", attempts + 1, 0, some code, none⟩
    else if 400 ≤ code && code < 500 then ⟨"failed", attempts + 1, 0, some code, some "status"⟩
    else retry config (attempts + 1) (some code) "status"
  | .transport => retry config (attempts + 1) none "transport"
  | .config => ⟨"failed", attempts + 1, 0, none, some "config"⟩

/-- Every transition counts the attempt: the settled row's `attempts` is the taken-out row's plus one. -/
theorem settle_attempts (config : Config) (attempts : Nat) (delivered : Delivered) :
    (settle config attempts delivered).attempts = attempts + 1 := by
  cases delivered with
  | status code =>
    by_cases h2 : 200 ≤ code ∧ code < 300
    · simp [settle, h2]
    · by_cases h4 : 400 ≤ code ∧ code < 500
      · simp [settle, h2, h4]
      · by_cases hm : config.maxAttempts ≤ attempts + 1 <;> simp [settle, retry, h2, h4, hm]
  | transport => by_cases hm : config.maxAttempts ≤ attempts + 1 <;> simp [settle, retry, hm]
  | config => simp [settle]

/-- The settled state is one of the three states of the reserved table. -/
theorem settle_state (config : Config) (attempts : Nat) (delivered : Delivered) :
    (settle config attempts delivered).state = "sent" ∨ (settle config attempts delivered).state = "failed" ∨
      (settle config attempts delivered).state = "pending" := by
  cases delivered with
  | status code =>
    by_cases h2 : 200 ≤ code ∧ code < 300
    · simp [settle, h2]
    · by_cases h4 : 400 ≤ code ∧ code < 500
      · simp [settle, h2, h4]
      · by_cases hm : config.maxAttempts ≤ attempts + 1 <;> simp [settle, retry, h2, h4, hm]
  | transport => by_cases hm : config.maxAttempts ≤ attempts + 1 <;> simp [settle, retry, hm]
  | config => simp [settle]

/-- A row becomes `sent` exactly when a response was received with a 2xx status code. -/
theorem settle_sent_iff (config : Config) (attempts : Nat) (delivered : Delivered) :
    (settle config attempts delivered).state = "sent" ↔ ∃ code, delivered = .status code ∧ 200 ≤ code ∧ code < 300 := by
  cases delivered with
  | status code =>
    by_cases h2 : 200 ≤ code ∧ code < 300
    · simp [settle, h2]
    · by_cases h4 : 400 ≤ code ∧ code < 500
      · simp [settle, h2, h4]
      · by_cases hm : config.maxAttempts ≤ attempts + 1 <;> simp [settle, retry, h2, h4, hm]
  | transport => by_cases hm : config.maxAttempts ≤ attempts + 1 <;> simp [settle, retry, hm]
  | config => simp [settle]

/-- A row stays `pending` (to be retried) exactly when the send was neither a configuration problem nor answered with
    2xx or 4xx, and the attempt count including this one is still below the maximum. -/
theorem settle_pending_iff (config : Config) (attempts : Nat) (delivered : Delivered) :
    (settle config attempts delivered).state = "pending" ↔
      delivered ≠ .config ∧
      (∀ code, delivered = .status code → ¬ (200 ≤ code ∧ code < 300) ∧ ¬ (400 ≤ code ∧ code < 500)) ∧
      attempts + 1 < config.maxAttempts := by
  cases delivered with
  | status code =>
    by_cases h2 : 200 ≤ code ∧ code < 300
    · simp [settle, h2]
      all_goals (intros; omega)
    · by_cases h4 : 400 ≤ code ∧ code < 500
      · simp [settle, h2, h4]
        all_goals (intros; omega)
      · by_cases hm : config.maxAttempts ≤ attempts + 1
        · simp [settle, retry, h2, h4, hm]
        · simp [settle, retry, h2, h4, hm]
          all_goals (intros; omega)
  | transport =>
    by_cases hm : config.maxAttempts ≤ attempts + 1
    · simp [settle, retry, hm]
    · simp [settle, retry, hm]
      all_goals (intros; omega)
  | config => simp [settle]

/-- A row becomes `failed` in exactly three ways: a configuration problem, a 4xx response, or — for any other outcome
    that is not a 2xx response — reaching the maximum number of attempts with this one. -/
theorem settle_failed_iff (config : Config) (attempts : Nat) (delivered : Delivered) :
    (settle config attempts delivered).state = "failed" ↔
      delivered = .config ∨ (∃ code, delivered = .status code ∧ 400 ≤ code ∧ code < 500) ∨
      ((∀ code, delivered = .status code → ¬ (200 ≤ code ∧ code < 300)) ∧ config.maxAttempts ≤ attempts + 1) := by
  rcases settle_state config attempts delivered with hs | hf | hp
  · have hne : ¬ (settle config attempts delivered).state = "failed" := by rw [hs]; decide
    obtain ⟨code, rfl, h2⟩ := (settle_sent_iff config attempts delivered).mp hs
    constructor
    · intro h; exact absurd h hne
    · rintro (h | ⟨c, hc, h4⟩ | ⟨hall, _⟩)
      · cases h
      · cases hc; omega
      · exact absurd h2 (hall code rfl)
  · refine ⟨fun _ => ?_, fun _ => hf⟩
    have hns : ¬ (settle config attempts delivered).state = "sent" := by rw [hf]; decide
    have hnp : ¬ (settle config attempts delivered).state = "pending" := by rw [hf]; decide
    rw [settle_sent_iff] at hns
    rw [settle_pending_iff] at hnp
    cases delivered with
    | config => exact .inl rfl
    | transport =>
      refine .inr (.inr ⟨(fun c hc => by cases hc), ?_⟩)
      apply Nat.le_of_not_lt
      intro hlt
      exact hnp ⟨(by intro h; cases h), (fun c hc => by cases hc), hlt⟩
    | status code =>
      by_cases h4 : 400 ≤ code ∧ code < 500
      · exact .inr (.inl ⟨code, rfl, h4⟩)
      · have h2 : ¬ (200 ≤ code ∧ code < 300) := fun h => hns ⟨code, rfl, h⟩
        refine .inr (.inr ⟨(fun c hc => by cases hc; exact h2), ?_⟩)
        apply Nat.le_of_not_lt
        intro hlt
        exact hnp ⟨(by intro h; cases h), (fun c hc => by cases hc; exact ⟨h2, h4⟩), hlt⟩
  · have hne : ¬ (settle config attempts delivered).state = "failed" := by rw [hp]; decide
    obtain ⟨hnc, hall, hlt⟩ := (settle_pending_iff config attempts delivered).mp hp
    constructor
    · intro h; exact absurd h hne
    · rintro (h | ⟨c, hc, h4⟩ | ⟨_, hle⟩)
      · exact absurd h hnc
      · exact absurd h4 (hall c hc).2
      · omega

/-- The delay of a row that stays `pending` is the exponential backoff of the new attempt count. -/
theorem settle_pending_delay (config : Config) (attempts : Nat) (delivered : Delivered)
    (h : (settle config attempts delivered).state = "pending") :
    (settle config attempts delivered).delaySeconds = config.backoffBaseSeconds * 2 ^ (min (attempts + 1) 20) := by
  cases delivered with
  | status code =>
    by_cases h2 : 200 ≤ code ∧ code < 300
    · simp [settle, h2] at h
    · by_cases h4 : 400 ≤ code ∧ code < 500
      · simp [settle, h2, h4] at h
      · by_cases hm : config.maxAttempts ≤ attempts + 1
        · simp [settle, retry, h2, h4, hm] at h
        · simp [settle, retry, h2, h4, hm]
  | transport =>
    by_cases hm : config.maxAttempts ≤ attempts + 1
    · simp [settle, retry, hm] at h
    · simp [settle, retry, hm]
  | config => simp [settle] at h

def updateSql : String :=
  "UPDATE " ++ PostgresSql.outboxName ++ " SET \"state\" = $2, \"attempts\" = $3::integer, " ++
  "\"next_at\" = now() + ($4::text || ' seconds')::interval, \"last_status\" = NULLIF($5, '')::integer, " ++
  "\"last_error\" = NULLIF($6, ''), \"sent_at\" = CASE WHEN $2 = 'sent' THEN now() ELSE \"sent_at\" END " ++
  "WHERE \"_nyxis_id\" = $1"

/-- Processes one row: takes it out (with a lock) in a transaction on a new connection, sends it, updates the state, and
    COMMITs. Returns `none` if there is no due row, otherwise the row's new state. After a failure (DB, exceptions)
    the row is expected to stay `pending` (PostgreSQL discards an uncommitted transaction; not a theorem: the
    theorems state one ROLLBACK attempt whose failure is discarded), unless the failure arose once `COMMIT` was sent
    (the `COMMIT` case of `StepFailure`), when the new state may have been committed.
    The isolation level is lowered to READ COMMITTED (the default of `Postgres.withTransaction` is
    SERIALIZABLE, the same as requests): in a `SKIP LOCKED` queue where multiple instances read the same predicate (due
    `pending` rows) and update different rows, SERIALIZABLE would roll back the COMMIT after sending with a
    serialization failure and resend the same row. Row locks and `SKIP LOCKED` prevent double take-out. -/
def step (conninfo : String) (calls : CallSend.Config) (config : Config) : IO (Option Settled) :=
  Postgres.withTransaction conninfo fun conn => do
    let _ ← Postgres.exec conn "SET TRANSACTION ISOLATION LEVEL READ COMMITTED" #[] .commandOk
    let result ← Postgres.exec conn selectDueSql #[] .tuplesOk
    let some due ← readDue (PostgresResult.reader result) | return none
    let settled := settle config due.attempts (← deliver calls due)
    let _ ← Postgres.exec conn updateSql
      #[due.id, settled.state, toString settled.attempts, toString settled.delaySeconds,
        (settled.lastStatus.map toString).getD "", settled.lastError.getD ""] .commandOk
    return some settled

/-- What a normal termination of one actual `step` establishes, in consecutive IO states: a new connection, the idle
    check, BEGIN and the in-transaction check; then, on that connection, the fixed `SET TRANSACTION ISOLATION LEVEL READ
    COMMITTED` and the fixed take-out `selectDueSql` (no parameters); then either `readDue` found no row and the result
    is `none` with nothing sent and nothing written, or it returned one row `due`, the actual `deliver` ran with the
    core's call configuration and exactly that row, and exactly one more statement ran on the same connection — the
    fixed `updateSql` whose six parameters are the row's ID and the fields of `settle config due.attempts delivered`
    (state, attempt count, delay, last status or empty, last error category or empty) — and the result is that same
    settled value; then the health check, COMMIT and the idle check. So what is written back is a function of the
    taken-out row's attempt count and the outcome of sending that row only (`settle_*` give the transition table).
    Normal termination is the only premise. Not included: what PostgreSQL does with the statements (which row
    `FOR UPDATE SKIP LOCKED` returns, the row locks, the effect of the UPDATE and COMMIT), that the reader's values are
    the stored row (`readDue` over the FFI reader), what `deliver` passes to curl and what the destination does, and
    the loops `tick` / `loop`. -/
theorem step_success (conninfo : String) (calls : CallSend.Config) (config : Config)
    (w w' : Void IO.RealWorld) (r : Option Settled)
    (h : step conninfo calls config w = .ok r w') :
    ∃ conn wc w₀ w₁ w₂ w₃ w₄ w₅ ws wq isolation result,
      Postgres.connect conninfo w = .ok conn wc ∧
      (Postgres.driver conn).status wc = .ok .idle w₀ ∧
      (Postgres.driver conn).command "BEGIN ISOLATION LEVEL SERIALIZABLE" w₀ = .ok "BEGIN" w₁ ∧
      (Postgres.driver conn).status w₁ = .ok .inTransaction w₂ ∧
      Postgres.exec conn "SET TRANSACTION ISOLATION LEVEL READ COMMITTED" #[] .commandOk w₂ = .ok isolation ws ∧
      Postgres.exec conn selectDueSql #[] .tuplesOk ws = .ok result wq ∧
      ((readDue (PostgresResult.reader result) wq = .ok none w₃ ∧ r = none) ∨
       (∃ due wr delivered wd updated,
          readDue (PostgresResult.reader result) wq = .ok (some due) wr ∧
          deliver calls due wr = .ok delivered wd ∧
          Postgres.exec conn updateSql
            #[due.id, (settle config due.attempts delivered).state,
              toString (settle config due.attempts delivered).attempts,
              toString (settle config due.attempts delivered).delaySeconds,
              ((settle config due.attempts delivered).lastStatus.map toString).getD "",
              (settle config due.attempts delivered).lastError.getD ""] .commandOk wd = .ok updated w₃ ∧
          r = some (settle config due.attempts delivered))) ∧
      (Postgres.driver conn).status w₃ = .ok .inTransaction w₄ ∧
      (Postgres.driver conn).command "COMMIT" w₄ = .ok "COMMIT" w₅ ∧
      (Postgres.driver conn).status w₅ = .ok .idle w' := by
  unfold step at h
  obtain ⟨conn, wc, hc, ht⟩ := Postgres.withTransaction_success conninfo _ w w' r h
  obtain ⟨w₀, w₁, w₂, w₃, w₄, w₅, hi, hb, hs, hbody, hh, hm, he⟩ := Postgres.transaction_success _ _ wc w' r ht
  obtain ⟨isolation, ws, hiso, hbody⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hbody
  obtain ⟨result, wq, hsel, hbody⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hbody
  obtain ⟨due?, wr, hread, hbody⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hbody
  refine ⟨conn, wc, w₀, w₁, w₂, w₃, w₄, w₅, ws, wq, isolation, result, hc, hi, hb, hs, hiso, hsel, ?_, hh, hm, he⟩
  cases due? with
  | none =>
    change EST.Out.ok none wr = EST.Out.ok r w₃ at hbody
    cases hbody
    exact Or.inl ⟨hread, rfl⟩
  | some due =>
    obtain ⟨delivered, wd, hdel, hbody⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hbody
    obtain ⟨updated, wu, hupd, hbody⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hbody
    change EST.Out.ok _ wu = EST.Out.ok r w₃ at hbody
    cases hbody
    exact Or.inr ⟨due, wr, delivered, wd, updated, hread, hdel, hupd, rfl⟩

/-! ### What a failed iteration did

For the actual `step`, backward: what the Lean control flow did when the call ended with an error. Nothing is said
about what PostgreSQL did with the statements or with the ROLLBACK, nor about what the destination received. -/

/-- The body of `step`'s transaction, written out so that it can be named (`step_body` checks that it is the body). -/
private def stepBody (calls : CallSend.Config) (config : Config) (conn : LeanPq.Handle) : IO (Option Settled) := do
  let _ ← Postgres.exec conn "SET TRANSACTION ISOLATION LEVEL READ COMMITTED" #[] .commandOk
  let result ← Postgres.exec conn selectDueSql #[] .tuplesOk
  let some due ← readDue (PostgresResult.reader result) | return none
  let settled := settle config due.attempts (← deliver calls due)
  let _ ← Postgres.exec conn updateSql
    #[due.id, settled.state, toString settled.attempts, toString settled.delaySeconds,
      (settled.lastStatus.map toString).getD "", settled.lastError.getD ""] .commandOk
  return some settled

private theorem step_body (conninfo : String) (calls : CallSend.Config) (config : Config) :
    step conninfo calls config = Postgres.withTransaction conninfo (stepBody calls config) := rfl

/-- The body of one iteration's transaction ran to its end on `conn`, from the state `w` to the state `w'`, with the
    result `r`: the middle part of `step_success`. The fixed `SET TRANSACTION ISOLATION LEVEL READ COMMITTED` and the
    fixed take-out were issued; then either no row was read and `r = none`, or one row was read, the actual `deliver`
    returned for exactly that row, and the one UPDATE with the fields of `settle` for that row was issued, `r` being
    that settled value. -/
def StepRan (conn : LeanPq.Handle) (calls : CallSend.Config) (config : Config) (r : Option Settled)
    (w w' : Void IO.RealWorld) : Prop :=
  ∃ ws wq isolation result,
    Postgres.exec conn "SET TRANSACTION ISOLATION LEVEL READ COMMITTED" #[] .commandOk w = .ok isolation ws ∧
    Postgres.exec conn selectDueSql #[] .tuplesOk ws = .ok result wq ∧
    ((readDue (PostgresResult.reader result) wq = .ok none w' ∧ r = none) ∨
     (∃ due wr delivered wd updated,
        readDue (PostgresResult.reader result) wq = .ok (some due) wr ∧
        deliver calls due wr = .ok delivered wd ∧
        Postgres.exec conn updateSql
          #[due.id, (settle config due.attempts delivered).state,
            toString (settle config due.attempts delivered).attempts,
            toString (settle config due.attempts delivered).delaySeconds,
            ((settle config due.attempts delivered).lastStatus.map toString).getD "",
            (settle config due.attempts delivered).lastError.getD ""] .commandOk wd = .ok updated w' ∧
        r = some (settle config due.attempts delivered)))

/-- Where the body of one iteration's transaction stopped on `conn`, from the state `w` to the state `w'` with the
    error `e`: the fixed `SET TRANSACTION ISOLATION LEVEL READ COMMITTED` failed; or it was answered and the fixed
    take-out `selectDueSql` failed; or that was answered and the read of its result failed (where: `readDue_error`);
    or one row `due` was read and the actual `deliver` for exactly that row failed (`deliver_error`: the run of curl
    itself failed); or `deliver` returned `delivered` and the one UPDATE with the fields of
    `settle config due.attempts delivered` failed. In the first three cases `deliver` was not called, so nothing was
    sent; in the last case `deliver` had already returned, so unless `delivered` is `config` curl had already been run
    for that row (`deliver_success`). In each case `e` is the error of the step that failed and no later step was
    started. -/
def StepStopped (conn : LeanPq.Handle) (calls : CallSend.Config) (config : Config)
    (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop :=
  Postgres.exec conn "SET TRANSACTION ISOLATION LEVEL READ COMMITTED" #[] .commandOk w = .error e w' ∨
  ∃ isolation ws,
    Postgres.exec conn "SET TRANSACTION ISOLATION LEVEL READ COMMITTED" #[] .commandOk w = .ok isolation ws ∧
  (Postgres.exec conn selectDueSql #[] .tuplesOk ws = .error e w' ∨
  ∃ result wq, Postgres.exec conn selectDueSql #[] .tuplesOk ws = .ok result wq ∧
  (readDue (PostgresResult.reader result) wq = .error e w' ∨
  ∃ due wr, readDue (PostgresResult.reader result) wq = .ok (some due) wr ∧
  (deliver calls due wr = .error e w' ∨
  ∃ delivered wd, deliver calls due wr = .ok delivered wd ∧
    Postgres.exec conn updateSql
      #[due.id, (settle config due.attempts delivered).state,
        toString (settle config due.attempts delivered).attempts,
        toString (settle config due.attempts delivered).delaySeconds,
        ((settle config due.attempts delivered).lastStatus.map toString).getD "",
        (settle config due.attempts delivered).lastError.getD ""] .commandOk wd = .error e w')))

/-- Where one iteration's transaction failed on `conn`, from the state `w₀` after its idle check to the state `wf`
    with the error `e`: at the checked `BEGIN`; or after it, in the body (`StepStopped`); or the body ran to its end
    (`StepRan` — so if a row was taken out, `deliver` returned for it and its UPDATE was issued) and then reading the
    status failed, or the status was not `inTransaction` (fixed error, `COMMIT` not issued), or the checked `COMMIT`
    did not complete. -/
def StepFailure (conn : LeanPq.Handle) (calls : CallSend.Config) (config : Config)
    (w₀ : Void IO.RealWorld) (e : IO.Error) (wf : Void IO.RealWorld) : Prop :=
  Postgres.ControlFailed (Postgres.driver conn) "BEGIN ISOLATION LEVEL SERIALIZABLE" "BEGIN" .inTransaction w₀ e wf ∨
  ∃ w₁ w₂,
    (Postgres.driver conn).command "BEGIN ISOLATION LEVEL SERIALIZABLE" w₀ = .ok "BEGIN" w₁ ∧
    (Postgres.driver conn).status w₁ = .ok .inTransaction w₂ ∧
    (StepStopped conn calls config w₂ e wf ∨
     ∃ r w₃, StepRan conn calls config r w₂ w₃ ∧
       ((Postgres.driver conn).status w₃ = .error e wf ∨
        (∃ actual, (Postgres.driver conn).status w₃ = .ok actual wf ∧ actual ≠ .inTransaction ∧
          e = IO.userError "PostgreSQL transaction is not healthy") ∨
        ∃ w₄, (Postgres.driver conn).status w₃ = .ok .inTransaction w₄ ∧
          Postgres.ControlFailed (Postgres.driver conn) "COMMIT" "COMMIT" .idle w₄ e wf))

private theorem stepBody_success {calls : CallSend.Config} {config : Config} {conn : LeanPq.Handle}
    {w w' : Void IO.RealWorld} {r : Option Settled}
    (h : stepBody calls config conn w = .ok r w') : StepRan conn calls config r w w' := by
  unfold stepBody at h
  obtain ⟨isolation, ws, hiso, hbody⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  obtain ⟨result, wq, hsel, hbody⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hbody
  obtain ⟨due?, wr, hread, hbody⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hbody
  refine ⟨ws, wq, isolation, result, hiso, hsel, ?_⟩
  cases due? with
  | none =>
    change EST.Out.ok none wr = EST.Out.ok r w' at hbody
    cases hbody
    exact Or.inl ⟨hread, rfl⟩
  | some due =>
    obtain ⟨delivered, wd, hdel, hbody⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hbody
    obtain ⟨updated, wu, hupd, hbody⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hbody
    change EST.Out.ok _ wu = EST.Out.ok r w' at hbody
    cases hbody
    exact Or.inr ⟨due, wr, delivered, wd, updated, hread, hdel, hupd, rfl⟩

private theorem stepBody_error {calls : CallSend.Config} {config : Config} {conn : LeanPq.Handle}
    {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : stepBody calls config conn w = .error e w') : StepStopped conn calls config w e w' := by
  unfold stepBody at h
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with hiso | ⟨isolation, ws, hiso, h⟩
  · exact .inl hiso
  refine .inr ⟨isolation, ws, hiso, ?_⟩
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with hsel | ⟨result, wq, hsel, h⟩
  · exact .inl hsel
  refine .inr ⟨result, wq, hsel, ?_⟩
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with hread | ⟨due?, wr, hread, h⟩
  · exact .inl hread
  cases due? with
  | none =>
    change EST.Out.ok _ _ = EST.Out.error _ _ at h
    cases h
  | some due =>
    refine .inr ⟨due, wr, hread, ?_⟩
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with hdel | ⟨delivered, wd, hdel, h⟩
    · exact .inl hdel
    refine .inr ⟨delivered, wd, hdel, ?_⟩
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with hupd | ⟨updated, wu, hupd, h⟩
    · exact hupd
    · change EST.Out.ok _ _ = EST.Out.error _ _ at h
      cases h

/-- What a failed `step` did (the converse of `step_success`): the new connection did not open (no statement, nothing
    sent); or it opened and reading its status failed, or it was not idle (fixed error; nothing else was done); or the
    idle check passed, the transaction failed at one of the places of `StepFailure` with exactly the reported error,
    and from the state that failure left one `ROLLBACK` was attempted (`Postgres.RollbackAttempt`) as the last IO of
    the call. So in a failed iteration `deliver` was called at most once, for the one row read from the take-out, and
    it is called only after the take-out and the read of its row completed; no statement other than the fixed `SET`,
    the fixed take-out and the one `updateSql` of that row was issued inside the transaction; and whenever the failure
    came after `deliver` returned — the UPDATE, the health check or the COMMIT failed — curl had already been run for
    that row (unless `deliver` returned `config`) while the iteration ended with a ROLLBACK attempt and an error (in
    the `COMMIT` case possibly after `COMMIT` was answered: `Postgres.ControlFailed`). The premise is only that
    `step` ended with an error. Not included: what PostgreSQL did with the statements and the ROLLBACK (that the row
    stays `pending` and is sent again by a later iteration — the reason an idempotency key is needed at the
    destination), what the destination received, and the loops `tick` / `loop` that discard the error. -/
theorem step_error (conninfo : String) (calls : CallSend.Config) (config : Config)
    (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : step conninfo calls config w = .error e w') :
    Postgres.connect conninfo w = .error e w' ∨
    ∃ conn wc, Postgres.connect conninfo w = .ok conn wc ∧
      ((Postgres.driver conn).status wc = .error e w' ∨
        (∃ actual, (Postgres.driver conn).status wc = .ok actual w' ∧ actual ≠ .idle ∧
          e = IO.userError "PostgreSQL transaction requires idle connection") ∨
        ∃ w₀ wf, (Postgres.driver conn).status wc = .ok .idle w₀ ∧
          StepFailure conn calls config w₀ e wf ∧
          Postgres.RollbackAttempt (Postgres.driver conn) wf w') := by
  rw [step_body conninfo calls config] at h
  rcases Postgres.withTransaction_error _ _ _ _ _ h with hconn | ⟨conn, wc, hconn, h⟩
  · exact .inl hconn
  refine .inr ⟨conn, wc, hconn, ?_⟩
  rcases Postgres.transaction_error _ _ _ _ _ h with hs | hs | ⟨w₀, wf, hidle, hfail, hroll⟩
  · exact .inl hs
  · exact .inr (.inl hs)
  refine .inr (.inr ⟨w₀, wf, hidle, ?_, hroll⟩)
  cases hfail with
  | «begin» hb => exact .inl hb
  | body hb ht hv => exact .inr ⟨_, _, hb, ht, .inl (stepBody_error hv)⟩
  | health hb ht hv hh => exact .inr ⟨_, _, hb, ht, .inr ⟨_, _, stepBody_success hv, .inl hh⟩⟩
  | unhealthy hb ht hv hh hne =>
    exact .inr ⟨_, _, hb, ht, .inr ⟨_, _, stepBody_success hv, .inr (.inl ⟨_, hh, hne, rfl⟩)⟩⟩
  | commit hb ht hv hh hcommit =>
    exact .inr ⟨_, _, hb, ht, .inr ⟨_, _, stepBody_success hv, .inr (.inr ⟨_, hh, hcommit⟩)⟩⟩

/-- The log class of a settled row that became `failed` (`none` for every other state). -/
def Settled.failure? (settled : Settled) : Option Log.SendFailure :=
  if settled.state != "failed" then none
  else match settled.lastError with
    | some "status" => some .rejectedByDestination
    | some "attempts" => some .attemptsExhausted
    | some "config" => some .notConfigured
    | _ => some .notConfigured  -- `settle` writes no other category

/-- No class is logged exactly for a row whose state is not `failed`. -/
theorem Settled.failure?_eq_none_iff (settled : Settled) : settled.failure? = none ↔ settled.state ≠ "failed" := by
  unfold Settled.failure?
  by_cases hs : settled.state = "failed"
  · simp only [hs, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, iff_false]
    split <;> simp
  · simp [hs]

/-- The class of the row `settle` returns is `rejectedByDestination` exactly when the destination answered 4xx. -/
theorem settle_failure_rejected_iff (config : Config) (attempts : Nat) (delivered : Delivered) :
    (settle config attempts delivered).failure? = some .rejectedByDestination ↔
      ∃ code, delivered = .status code ∧ 400 ≤ code ∧ code < 500 := by
  cases delivered with
  | status code =>
    by_cases h2 : 200 ≤ code ∧ code < 300
    · simp [Settled.failure?, settle, h2]
      intros; omega
    · by_cases h4 : 400 ≤ code ∧ code < 500
      · simp [Settled.failure?, settle, h2, h4]
      · by_cases hm : config.maxAttempts ≤ attempts + 1 <;> simp [Settled.failure?, settle, retry, h2, h4, hm]
  | transport => by_cases hm : config.maxAttempts ≤ attempts + 1 <;> simp [Settled.failure?, settle, retry, hm]
  | config => simp [Settled.failure?, settle]

/-- The class of the row `settle` returns is `attemptsExhausted` exactly when the send was not a configuration problem,
    was not answered with 2xx or 4xx, and the attempt count including this one reached the maximum. -/
theorem settle_failure_exhausted_iff (config : Config) (attempts : Nat) (delivered : Delivered) :
    (settle config attempts delivered).failure? = some .attemptsExhausted ↔
      delivered ≠ .config ∧
      (∀ code, delivered = .status code → ¬ (200 ≤ code ∧ code < 300) ∧ ¬ (400 ≤ code ∧ code < 500)) ∧
      config.maxAttempts ≤ attempts + 1 := by
  cases delivered with
  | status code =>
    by_cases h2 : 200 ≤ code ∧ code < 300
    · simp [Settled.failure?, settle, h2]
      intros; omega
    · by_cases h4 : 400 ≤ code ∧ code < 500
      · simp [Settled.failure?, settle, h2, h4]
        intros; omega
      · by_cases hm : config.maxAttempts ≤ attempts + 1
        · simp [Settled.failure?, settle, retry, h2, h4, hm]
          omega
        · simp [Settled.failure?, settle, retry, h2, h4, hm]
  | transport => by_cases hm : config.maxAttempts ≤ attempts + 1 <;> simp [Settled.failure?, settle, retry, hm]
  | config => simp [Settled.failure?, settle]

/-- The class of the row `settle` returns is `notConfigured` exactly for a configuration problem: the last branch of
    `Settled.failure?` (a `failed` row with another category) is not taken for a row `settle` returns. -/
theorem settle_failure_config_iff (config : Config) (attempts : Nat) (delivered : Delivered) :
    (settle config attempts delivered).failure? = some .notConfigured ↔ delivered = .config := by
  cases delivered with
  | status code =>
    by_cases h2 : 200 ≤ code ∧ code < 300
    · simp [Settled.failure?, settle, h2]
    · by_cases h4 : 400 ≤ code ∧ code < 500
      · simp [Settled.failure?, settle, h2, h4]
      · by_cases hm : config.maxAttempts ≤ attempts + 1 <;> simp [Settled.failure?, settle, retry, h2, h4, hm]
  | transport => by_cases hm : config.maxAttempts ≤ attempts + 1 <;> simp [Settled.failure?, settle, retry, hm]
  | config => simp [Settled.failure?, settle]

/-- Processes due rows one at a time until none remain. Returns the number of rows processed. Stops at the first failure
    (they are looked at again on the next round; a row that became `failed` writes its class to the log
    (`Log.Event.sendFailed`) after its COMMIT; only nyxis writes the rows (that a taken-out row is always readable is not proved), but
    if DB updates keep failing, that row stays at the head and the queue does not advance (PostgreSQL's rollback;
    not a theorem) — the operator inspects it
    with SQL; by the definitions (not a theorem), no diagnostic text is written, only fixed classes (`sendFailed` above, and those that
    `Postgres.connect` / `exec` emit)). -/
def tick (conninfo : String) (calls : CallSend.Config) (config : Config) (processed : Nat := 0) : IO Nat := do
  match ← (step conninfo calls config).toBaseIO with
  | .ok (some settled) =>
    if let some failure := settled.failure? then Log.emit (.sendFailed failure)
    tick conninfo calls config (processed + 1)
  | .ok none => pure processed
  | .error _ => pure processed
partial_fixpoint

/-- Repeats `tick` at a fixed interval. -/
def loop (conninfo : String) (calls : CallSend.Config) (config : Config) : IO Unit := do
  let _ ← tick conninfo calls config
  IO.sleep (config.intervalSeconds * 1000).toUInt32
  loop conninfo calls config
partial_fixpoint

/-! ### The repetition: what a completed `tick` did, and the unfolding of `loop`

`tick` and `loop` are defined by `partial_fixpoint` (the recursive call is in tail position in `IO`), so each has its
unfolding equation in the logic. The theorems below are about the actual `tick` and `loop`. They describe the runs of
`tick` that return: a run that never ends has no result to describe, and in the logic the value of such a run is an
unspecified error. `tick_error` says that this unspecified value is the only error `tick` has: no branch of `tick`
passes on an
error of `step` or of the log (in the proof; the statement fixes the value, not its origin). Not stated: that
`tick` returns. -/

/-- What `tick` did between a processed row and the next iteration: for a row that became `failed`, the one call of
    `Log.emit` with the send-failure event of its class returned; for every other row, nothing (the IO state is
    unchanged). -/
def Reported (settled : Settled) (w w' : Void IO.RealWorld) : Prop :=
  match settled.failure? with
  | some failure => Log.emit (.sendFailed failure) w = .ok () w'
  | none => w' = w

/-- The iterations of one `tick`, from the count `processed` at the IO state `w` to the returned count at `w'`:
    calls of the actual `step` at consecutive IO states, each returning a processed row (followed by `Reported` for
    that row, and counted), until the first `step` that returns `none` (`drained`) or fails (`failed`), which ends the
    sequence without being counted. -/
inductive Rounds (conninfo : String) (calls : CallSend.Config) (config : Config) :
    Nat → Void IO.RealWorld → Nat → Void IO.RealWorld → Prop where
  | drained {processed : Nat} {w w' : Void IO.RealWorld} :
      step conninfo calls config w = .ok none w' → Rounds conninfo calls config processed w processed w'
  | failed {processed : Nat} {w w' : Void IO.RealWorld} {e : IO.Error} :
      step conninfo calls config w = .error e w' → Rounds conninfo calls config processed w processed w'
  | row {processed n : Nat} {w w₁ w₂ w' : Void IO.RealWorld} {settled : Settled} :
      step conninfo calls config w = .ok (some settled) w₁ → Reported settled w₁ w₂ →
      Rounds conninfo calls config (processed + 1) w₂ n w' → Rounds conninfo calls config processed w n w'

/-- The body of `tick` with the recursive call as a parameter (the same term as in `tick`; used only to state the
    proofs). -/
private def tickBody (conninfo : String) (calls : CallSend.Config) (config : Config) (next : Nat → IO Nat)
    (processed : Nat) : IO Nat := do
  match ← (step conninfo calls config).toBaseIO with
  | .ok (some settled) =>
    if let some failure := settled.failure? then Log.emit (.sendFailed failure)
    next (processed + 1)
  | .ok none => pure processed
  | .error _ => pure processed

private theorem tickBody_ok_iff (conninfo : String) (calls : CallSend.Config) (config : Config) (next : Nat → IO Nat)
    (processed n : Nat) (w w' : Void IO.RealWorld) :
    tickBody conninfo calls config next processed w = .ok n w' ↔
      (step conninfo calls config w = .ok none w' ∧ n = processed) ∨
      (∃ e, step conninfo calls config w = .error e w' ∧ n = processed) ∨
      (∃ settled w₁ w₂, step conninfo calls config w = .ok (some settled) w₁ ∧ Reported settled w₁ w₂ ∧
        next (processed + 1) w₂ = .ok n w') := by
  have hb : tickBody conninfo calls config next processed w =
      (match step conninfo calls config w with
        | .ok (some settled) w₁ =>
          (match settled.failure? with
            | some failure =>
              (match Log.emit (.sendFailed failure) w₁ with
                | .ok _ w₂ => next (processed + 1) w₂
                | .error e w₂ => .error e w₂)
            | none => next (processed + 1) w₁)
        | .ok none w₁ => .ok processed w₁
        | .error _ w₁ => .ok processed w₁) := by
    unfold tickBody
    simp only [bind, instMonadEIO._aux_13, EST.bind]
    dsimp [liftM, monadLift, MonadLift.monadLift, BaseIO.toEIO, EIO.toBaseIO]
    cases hs : step conninfo calls config w with
    | ok r w₁ =>
      cases r with
      | none => rfl
      | some settled =>
        cases hf : settled.failure? with
        | none => simp only [hf]
        | some failure => simp only [hf, EST.bind]; cases Log.emit (.sendFailed failure) w₁ <;> rfl
    | error e w₁ => rfl
  rw [hb]
  cases hs : step conninfo calls config w with
  | ok r w₁ =>
    cases r with
    | none =>
      dsimp only
      constructor
      · intro h; cases h; exact .inl ⟨rfl, rfl⟩
      · rintro (⟨h, rfl⟩ | ⟨e, h, _⟩ | ⟨s, a, b, h, _⟩)
        · cases h; rfl
        · cases h
        · cases h
    | some settled =>
      dsimp only
      constructor
      · intro h
        refine .inr (.inr ⟨settled, w₁, ?_⟩)
        cases hf : settled.failure? with
        | none =>
          simp only [hf] at h
          exact ⟨w₁, rfl, by simp only [Reported, hf], h⟩
        | some failure =>
          simp only [hf] at h
          obtain ⟨we, he⟩ := Log.emit_success (.sendFailed failure) w₁
          simp only [he] at h
          exact ⟨we, rfl, by simp only [Reported, hf]; exact he, h⟩
      · rintro (⟨h, _⟩ | ⟨e, h, _⟩ | ⟨s, a, b, hk, hr, hn⟩)
        · cases h
        · cases h
        · cases hk
          cases hf : settled.failure? with
          | none =>
            simp only [Reported, hf] at hr
            subst hr
            simpa only [hf] using hn
          | some failure =>
            simp only [Reported, hf] at hr
            simp only [hr]
            exact hn
  | error e w₁ =>
    dsimp only
    constructor
    · intro h; cases h; exact .inr (.inl ⟨e, rfl, rfl⟩)
    · rintro (⟨h, _⟩ | ⟨e', h, rfl⟩ | ⟨s, a, b, h, _⟩)
      · cases h
      · cases h; rfl
      · cases h

private theorem tick_body (conninfo : String) (calls : CallSend.Config) (config : Config) (processed : Nat) :
    tick conninfo calls config processed =
      tickBody conninfo calls config (fun n => tick conninfo calls config n) processed := by
  rw [tick.eq_1]; rfl

/-- One iteration of the actual `tick`, as an equivalence: `tick` returns the count `n` at the IO state `w'` exactly
    when the actual `step` returned `none` at `w'` or failed leaving `w'` (and `n` is the count so far: the error is
    discarded), or `step` returned a processed row, `Reported` holds for that row, and the actual `tick` with the
    count increased by one returns `n` at `w'` from there. -/
theorem tick_ok_iff (conninfo : String) (calls : CallSend.Config) (config : Config) (processed n : Nat)
    (w w' : Void IO.RealWorld) :
    tick conninfo calls config processed w = .ok n w' ↔
      (step conninfo calls config w = .ok none w' ∧ n = processed) ∨
      (∃ e, step conninfo calls config w = .error e w' ∧ n = processed) ∨
      (∃ settled w₁ w₂, step conninfo calls config w = .ok (some settled) w₁ ∧ Reported settled w₁ w₂ ∧
        tick conninfo calls config (processed + 1) w₂ = .ok n w') := by
  rw [tick_body, tickBody_ok_iff]

/-- Every sequence of iterations (`Rounds`) is a completion of the actual `tick` with that count at that state. -/
theorem tick_of_rounds {conninfo : String} {calls : CallSend.Config} {config : Config} {processed n : Nat}
    {w w' : Void IO.RealWorld} (h : Rounds conninfo calls config processed w n w') :
    tick conninfo calls config processed w = .ok n w' := by
  induction h with
  | drained hs => rw [tick_ok_iff]; exact .inl ⟨hs, rfl⟩
  | failed hs => rw [tick_ok_iff]; exact .inr (.inl ⟨_, hs, rfl⟩)
  | row hs hr _ ih => rw [tick_ok_iff]; exact .inr (.inr ⟨_, _, _, hs, hr, ih⟩)

open Lean.Order in
/-- Every completion of the actual `tick` is a finite sequence of iterations (`Rounds`): it repeated `step` until the
    first `none` or failure, emitted the send-failure event after each row that became `failed` and after no other,
    and did nothing else. Proved by fixpoint induction on the definition of `tick`. -/
theorem tick_success (conninfo : String) (calls : CallSend.Config) (config : Config) (processed n : Nat)
    (w w' : Void IO.RealWorld) (h : tick conninfo calls config processed w = .ok n w') :
    Rounds conninfo calls config processed w n w' := by
  have key : ∀ processed w n w', tick conninfo calls config processed w = .ok n w' →
      Rounds conninfo calls config processed w n w' := by
    refine tick.fixpoint_induct conninfo calls config
      (fun f => ∀ processed w n w', f processed w = .ok n w' → Rounds conninfo calls config processed w n w') ?_ ?_
    · refine admissible_pi_apply (fun processed (x : IO Nat) => ∀ w n w', x w = .ok n w' →
        Rounds conninfo calls config processed w n w') ?_
      intro processed
      refine @admissible_pi_apply (Void IO.RealWorld) (fun s => FlatOrder (EST.bot (ε := IO.Error) (α := Nat) s))
        (fun _ => FlatOrder.instCCPO)
        (fun w x => ∀ n w', x = .ok n w' → Rounds conninfo calls config processed w n w') ?_
      intro w
      apply admissible_flatOrder
      intro n w' hbot
      cases hbot
    · intro f ih processed w n w' hf
      have hf' : tickBody conninfo calls config f processed w = .ok n w' := hf
      rw [tickBody_ok_iff] at hf'
      rcases hf' with ⟨hs, rfl⟩ | ⟨e, hs, rfl⟩ | ⟨settled, w₁, w₂, hs, hr, hn⟩
      · exact .drained hs
      · exact .failed hs
      · exact .row hs hr (ih _ _ _ _ hn)
  exact key _ _ _ _ h

/-- `tick_success` with its converse: the actual `tick` returns the count `n` at `w'` exactly when a sequence of
    iterations leads from the starting count and state to them. -/
theorem tick_ok_iff_rounds (conninfo : String) (calls : CallSend.Config) (config : Config) (processed n : Nat)
    (w w' : Void IO.RealWorld) :
    tick conninfo calls config processed w = .ok n w' ↔ Rounds conninfo calls config processed w n w' :=
  ⟨tick_success conninfo calls config processed n w w', tick_of_rounds⟩

open Lean.Order in
/-- The only error the actual `tick` ends with is the unspecified value the logic gives to a run that never ends
    (`EST.bot`: an error and a state both picked by choice; it is written applied to the starting state `w` but is the
    same value from every state). The proof is by fixpoint induction on the definition of `tick`: no branch passes on
    an error of `step` (it is discarded and ends the run normally) or of `Log.emit` (it has none). The statement fixes
    the value and not its origin: it does not say that the chosen error differs from every error `step` could return.
    Says nothing about whether such a run exists, nor that `tick` returns; it does not say `tick … ≠ .error e w'`. -/
theorem tick_error (conninfo : String) (calls : CallSend.Config) (config : Config) (processed : Nat)
    (w w' : Void IO.RealWorld) (e : IO.Error) (h : tick conninfo calls config processed w = .error e w') :
    EST.Out.error e w' = EST.bot (ε := IO.Error) (α := Nat) w := by
  have key : ∀ processed (w : Void IO.RealWorld) e w', tick conninfo calls config processed w = .error e w' →
      EST.Out.error e w' = EST.bot (ε := IO.Error) (α := Nat) w := by
    refine tick.fixpoint_induct conninfo calls config
      (fun f => ∀ processed w e w', f processed w = .error e w' →
        EST.Out.error e w' = EST.bot (ε := IO.Error) (α := Nat) w) ?_ ?_
    · refine admissible_pi_apply (fun processed (x : IO Nat) => ∀ w e w', x w = .error e w' →
          EST.Out.error e w' = EST.bot (ε := IO.Error) (α := Nat) w) ?_
      intro processed
      refine @admissible_pi_apply (Void IO.RealWorld) (fun s => FlatOrder (EST.bot (ε := IO.Error) (α := Nat) s))
        (fun _ => FlatOrder.instCCPO)
        (fun w x => ∀ e w', x = .error e w' → EST.Out.error e w' = EST.bot (ε := IO.Error) (α := Nat) w) ?_
      intro w
      apply admissible_flatOrder
      intro e w' hbot
      exact hbot.symm
    · intro f ih processed w e w' hf
      simp only [bind, instMonadEIO._aux_13, EST.bind] at hf
      dsimp [liftM, monadLift, MonadLift.monadLift, BaseIO.toEIO, EIO.toBaseIO] at hf
      cases hs : step conninfo calls config w with
      | ok r w₁ =>
        rw [hs] at hf
        cases r with
        | none => cases hf
        | some settled =>
          dsimp only at hf
          cases hfl : settled.failure? with
          | none =>
            simp only [hfl] at hf
            have := ih _ _ _ _ hf
            rw [this]; rfl
          | some failure =>
            simp only [hfl] at hf
            obtain ⟨we, he⟩ := Log.emit_success (.sendFailed failure) w₁
            simp only [EST.bind, he] at hf
            have := ih _ _ _ _ hf
            rw [this]; rfl
      | error e₀ w₁ => rw [hs] at hf; cases hf
  exact key _ _ _ _ h

/-- The count a sequence of iterations ends with is at least the count it started from (each processed row adds
    one). -/
theorem Rounds.le {conninfo : String} {calls : CallSend.Config} {config : Config} {processed n : Nat}
    {w w' : Void IO.RealWorld} (h : Rounds conninfo calls config processed w n w') : processed ≤ n := by
  induction h with
  | drained _ => exact Nat.le_refl _
  | failed _ => exact Nat.le_refl _
  | row _ _ _ ih => omega

/-- The unfolding of the actual `loop`: one `tick` from the count 0 (its result is discarded), then `IO.sleep` of
    `(config.intervalSeconds * 1000).toUInt32` milliseconds (the configured interval, without wrapping, for any
    `Config`: `Config.load_millis`), then
    `loop` again. Not stated separately: that an error of `tick` or of
    `IO.sleep` ends `loop` (it follows from this equation). Says nothing about how often `loop` iterates, nor that the
    runtime runs the task. -/
theorem loop_eq (conninfo : String) (calls : CallSend.Config) (config : Config) :
    loop conninfo calls config = (do
      let _ ← tick conninfo calls config
      IO.sleep (config.intervalSeconds * 1000).toUInt32
      loop conninfo calls config) :=
  loop.eq_1 conninfo calls config

open Lean.Order in
/-- The actual `loop` never returns normally: no run of it ends with a result. Proved by fixpoint induction on the
    definition (a normal return would be the normal return of the recursive call). So the repetition is not ended by
    a `tick` or by the sleep returning. Says nothing about a run that ends with an error; in the logic a run that
    never ends has an unspecified error as its value, so this is not a statement that `loop` runs forever in the
    outside world. -/
theorem loop_ne_ok (conninfo : String) (calls : CallSend.Config) (config : Config) (w w' : Void IO.RealWorld) :
    loop conninfo calls config w ≠ .ok () w' := by
  have key : ∀ w w', loop conninfo calls config w ≠ .ok () w' := by
    refine loop.fixpoint_induct conninfo calls config (fun f => ∀ w w', f w ≠ .ok () w') ?_ ?_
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

/-- If the approved schema declares an `async` call, the external API call configuration (per-destination keys) is
    required (to avoid silently doing nothing). -/
def check (schema : Authz.Schema) (calls : Option CallSend.Config) : IO Unit := do
  if declaresAsync schema && calls.isNone then
    Log.refuse .asyncUnconfigured

/-- Starts the internal loop on a separate thread (does nothing if the approved schema has no `async` call). -/
def start (conninfo : String) (schema : Authz.Schema) (calls : Option CallSend.Config) (config : Config) : IO Unit := do
  check schema calls
  match calls with
  | none => pure ()
  | some calls =>
    if declaresAsync schema then
      let _ ← IO.asTask (loop conninfo calls config) .dedicated
      pure ()

/-! ### Startup: the loop's settings, the check against the approved schema, and starting the loop

The theorems below are about the actual `Config.load`, `check` and `start`. They say nothing about what the started
task does (that is `loop_eq` and `tick_ok_iff_rounds`), nor that the runtime runs it. -/

private theorem dguard_ok {β : Type} {c : Prop} [Decidable c] {reason : Log.Refusal} {k : c → IO β}
    {w w' : Void IO.RealWorld} {b : β}
    (h : (if hc : c then k hc else Log.refuse reason) w = .ok b w') : ∃ hc : c, k hc w = .ok b w' := by
  split at h
  · rename_i hc
    exact ⟨hc, h⟩
  · obtain ⟨we, he⟩ := Log.refuse_result (α := β) reason w
    rw [he] at h
    cases h

private theorem dguard_error {β : Type} {c : Prop} [Decidable c] {reason : Log.Refusal} {k : c → IO β}
    {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : (if hc : c then k hc else Log.refuse reason) w = .error e w') :
    (∃ hc : c, k hc w = .error e w') ∨
      (¬ c ∧ e = IO.userError (Log.Event.refused reason).line ∧ Log.emit (.refused reason) w = .ok () w') := by
  split at h
  · rename_i hc
    exact .inl ⟨hc, h⟩
  · rename_i hc
    obtain ⟨rfl, hemit⟩ := Log.refuse_error h
    exact .inr ⟨hc, rfl, hemit⟩

/-- A guard whose condition holds is its continuation. -/
private theorem dguard_pass {β : Type} {c : Prop} [Decidable c] {reason : Log.Refusal} {k : c → IO β}
    {w : Void IO.RealWorld} (hc : c) : (if hc : c then k hc else Log.refuse reason) w = k hc w := by
  split
  · rfl
  · contradiction

/-- A guard whose condition does not hold ends with the fixed refusal at the state the one call of `Log.emit` left. -/
private theorem dguard_refused {β : Type} {c : Prop} [Decidable c] {reason : Log.Refusal} {k : c → IO β}
    {w w' : Void IO.RealWorld} (hc : ¬ c) (hemit : Log.emit (.refused reason) w = .ok () w') :
    (if hc : c then k hc else Log.refuse reason) w =
      .error (IO.userError (Log.Event.refused reason).line) w' := by
  split
  · contradiction
  · exact (Log.refuse_error_iff _ _ _ _).mpr ⟨rfl, hemit⟩

/-- A successful read of a setting whose default is positive is positive (`CallSend.natEnv_success`). -/
private theorem lt_of_not_range {n b : Nat} (hp : 0 < n) (hc : ¬ (1 ≤ n ∧ n ≤ b)) : b < n := by omega

private theorem natEnv_pos {env : String} {default n : Nat} {w w' : Void IO.RealWorld} (hd : 0 < default)
    (h : CallSend.natEnv env default w = .ok n w') : 0 < n := by
  rcases CallSend.natEnv_success env default w w' n h with ⟨_, rfl⟩ | ⟨_, _, _, hn⟩
  · exact hd
  · exact hn

/-- One setting of the internal loop was read: the actual `CallSend.natEnv` on the variable `env` with the default
    `default` returned `n` between the two IO states (so `CallSend.natEnv_success` applies), and `n` is at most
    `bound`. -/
def LimitRead (env : String) (default bound n : Nat) (w w' : Void IO.RealWorld) : Prop :=
  CallSend.natEnv env default w = .ok n w' ∧ n ≤ bound

/-- Why reading one setting of the internal loop ended with the error `e` at the IO state `w'`: the actual
    `CallSend.natEnv` ended with that error there (so `CallSend.natEnv_error` applies: the text does not read as a
    positive number); or it returned a number above `bound`, the error is the fixed refusal `invalid` naming the
    variable, and the only IO after the read is the one write of that line (`Log.emit`). -/
def LimitFailed (env : String) (default bound : Nat) (w : Void IO.RealWorld) (e : IO.Error)
    (w' : Void IO.RealWorld) : Prop :=
  CallSend.natEnv env default w = .error e w' ∨
    ∃ n wm, CallSend.natEnv env default w = .ok n wm ∧ bound < n ∧
      e = IO.userError (Log.Event.refused (.invalid env)).line ∧
      Log.emit (.refused (.invalid env)) wm = .ok () w'

/-- If the actual `Config.load` terminates normally, the three settings are the results of three successful runs of the
    actual `CallSend.natEnv` on the three fixed variable names with the defaults 5, 8 and 10, in consecutive IO states
    starting from the initial one and ending at the final one, and each is within its bound (86400, 1000, 86400).
    Nothing else was done. Says nothing about what the environment holds. -/
theorem Config.load_success (config : Config) (w w' : Void IO.RealWorld) (h : Config.load w = .ok config w') :
    ∃ w1 w2, LimitRead "NYXIS_OUTBOX_INTERVAL_SECONDS" 5 86400 config.intervalSeconds w w1 ∧
      LimitRead "NYXIS_OUTBOX_MAX_ATTEMPTS" 8 1000 config.maxAttempts w1 w2 ∧
      LimitRead "NYXIS_OUTBOX_BACKOFF_BASE_SECONDS" 10 86400 config.backoffBaseSeconds w2 w' := by
  unfold Config.load at h
  obtain ⟨i, w1, hi, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  obtain ⟨hci, h⟩ := dguard_ok h
  obtain ⟨m, w2, hm, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  obtain ⟨hcm, h⟩ := dguard_ok h
  obtain ⟨b, w3, hb, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  obtain ⟨hcb, h⟩ := dguard_ok h
  cases h
  exact ⟨_, _, ⟨hi, hci.2⟩, ⟨hm, hcm.2⟩, ⟨hb, hcb.2⟩⟩

/-- For every `Config`, whatever built it, the milliseconds `loop` passes to `IO.sleep` are the interval times 1000:
    the conversion to `UInt32` does not wrap (the bound used is the interval's 86400 carried by the `Config`:
    `Config.valid`). -/
theorem Config.load_millis (config : Config) :
    (config.intervalSeconds * 1000).toUInt32.toNat = config.intervalSeconds * 1000 := by
  have hc := config.interval_le
  simp only [Nat.toUInt32, UInt32.toNat_ofNat']
  omega

/-- If the actual `Config.load` ends with an error, it stopped at one of the three settings (`LimitFailed`):
    at the interval; or at the maximum number of attempts after the interval was read (`LimitRead`); or at the backoff
    base after both were read. The settings before it were read in consecutive IO states starting from the initial one,
    no variable after it was read, and the error and the final state are those of that one failure. -/
theorem Config.load_error (w w' : Void IO.RealWorld) (e : IO.Error) (h : Config.load w = .error e w') :
    LimitFailed "NYXIS_OUTBOX_INTERVAL_SECONDS" 5 86400 w e w' ∨
    (∃ i w1, LimitRead "NYXIS_OUTBOX_INTERVAL_SECONDS" 5 86400 i w w1 ∧
      LimitFailed "NYXIS_OUTBOX_MAX_ATTEMPTS" 8 1000 w1 e w') ∨
    ∃ i m w1 w2, LimitRead "NYXIS_OUTBOX_INTERVAL_SECONDS" 5 86400 i w w1 ∧
      LimitRead "NYXIS_OUTBOX_MAX_ATTEMPTS" 8 1000 m w1 w2 ∧
      LimitFailed "NYXIS_OUTBOX_BACKOFF_BASE_SECONDS" 10 86400 w2 e w' := by
  unfold Config.load at h
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with hi | ⟨i, w1, hi, h⟩
  · exact .inl (.inl hi)
  rcases dguard_error h with ⟨hci, h⟩ | ⟨hc, he, hemit⟩
  rotate_left
  · exact .inl (.inr ⟨i, w1, hi, lt_of_not_range (natEnv_pos (by decide) hi) hc, he, hemit⟩)
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with hm | ⟨m, w2, hm, h⟩
  · exact .inr (.inl ⟨i, w1, ⟨hi, hci.2⟩, .inl hm⟩)
  rcases dguard_error h with ⟨hcm, h⟩ | ⟨hc, he, hemit⟩
  rotate_left
  · exact .inr (.inl ⟨i, w1, ⟨hi, hci.2⟩, .inr ⟨m, w2, hm, lt_of_not_range (natEnv_pos (by decide) hm) hc, he, hemit⟩⟩)
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with hb | ⟨b, w3, hb, h⟩
  · exact .inr (.inr ⟨i, m, w1, w2, ⟨hi, hci.2⟩, ⟨hm, hcm.2⟩, .inl hb⟩)
  rcases dguard_error h with ⟨_, h⟩ | ⟨hc, he, hemit⟩
  · cases h
  · exact .inr (.inr ⟨i, m, w1, w2, ⟨hi, hci.2⟩, ⟨hm, hcm.2⟩, .inr ⟨b, w3, hb, lt_of_not_range (natEnv_pos (by decide) hb) hc, he, hemit⟩⟩)

/-- If the actual `check` terminates normally it changed nothing (the IO state is the same), and if the approved schema
    declares an `async` call, the external API call configuration is present. Otherwise it fails with the fixed refusal
    (`check_error`). -/
theorem check_success (schema : Authz.Schema) (calls : Option CallSend.Config) (w w' : Void IO.RealWorld)
    (h : check schema calls w = .ok () w') :
    w' = w ∧ (declaresAsync schema = true → calls.isSome = true) := by
  unfold check at h
  split at h
  · obtain ⟨we, he⟩ := Log.refuse_result (α := PUnit) .asyncUnconfigured w
    rw [he] at h
    cases h
  · rename_i hc
    cases h
    refine ⟨rfl, fun hd => ?_⟩
    cases calls with
    | some c => rfl
    | none => exact absurd (by simp [hd]) hc

/-- If the actual `check` ends with an error, the approved schema declares an `async` call, there is no external API
    call configuration, the error is the fixed refusal `asyncUnconfigured`, and the only IO was the one write of that
    refusal's line (`Log.emit`). The line names no value of the configuration. -/
theorem check_error (schema : Authz.Schema) (calls : Option CallSend.Config) (w w' : Void IO.RealWorld)
    (e : IO.Error) (h : check schema calls w = .error e w') :
    declaresAsync schema = true ∧ calls = none ∧
      e = IO.userError (Log.Event.refused .asyncUnconfigured).line ∧
      Log.emit (.refused .asyncUnconfigured) w = .ok () w' := by
  unfold check at h
  split at h
  · rename_i hc
    obtain ⟨rfl, hemit⟩ := Log.refuse_error h
    simp only [Bool.and_eq_true] at hc
    refine ⟨hc.1, ?_, rfl, hemit⟩
    cases calls with
    | none => rfl
    | some c => exact absurd hc.2 (by simp)
  · cases h

/-- If the actual `start` terminates normally, then either nothing ran (the IO state is unchanged) and the approved
    schema declares no `async` call, or the approved schema declares one, the external API call configuration is
    present, and exactly one call of `IO.asTask` on the actual `loop` with that configuration and the given settings
    succeeded, starting from the initial IO state. Without a configuration the schema declares no `async` call. Says
    nothing about what the started task does (that is `loop_eq`), nor that the runtime runs it. -/
theorem start_success (conninfo : String) (schema : Authz.Schema) (calls : Option CallSend.Config) (config : Config)
    (w w' : Void IO.RealWorld) (h : start conninfo schema calls config w = .ok () w') :
    (calls = none → declaresAsync schema = false ∧ w' = w) ∧
      ∀ c, calls = some c → (declaresAsync schema = false ∧ w' = w) ∨
        (declaresAsync schema = true ∧
          ∃ t, (IO.asTask (loop conninfo c config) .dedicated : IO _) w = .ok t w') := by
  unfold start at h
  obtain ⟨u, wm, hc, h2⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  clear h
  obtain ⟨hw, hs⟩ := check_success schema calls w wm hc
  clear hc
  subst hw
  cases calls with
  | none =>
    dsimp only at h2
    cases h2
    refine ⟨fun _ => ⟨?_, rfl⟩, fun c hc => (by cases hc)⟩
    cases hd : declaresAsync schema with
    | false => rfl
    | true => exact absurd (hs hd) (by simp)
  | some c =>
    dsimp only at h2
    refine ⟨fun hc => (by cases hc), fun c' hc' => ?_⟩
    cases hc'
    cases hd : declaresAsync schema with
    | false =>
      simp only [hd, Bool.false_eq_true, ↓reduceIte] at h2
      cases h2
      exact .inl ⟨rfl, rfl⟩
    | true =>
      simp only [hd, ↓reduceIte] at h2
      obtain ⟨t, wt, ht, h2⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h2
      cases h2
      exact .inr ⟨rfl, t, ht⟩

/-- If the actual `start` ends with an error, `check` refused, with exactly that error and end state (`check_error`:
    nothing was started). There is no other way: when `check` passes, the one call of `IO.asTask` on the actual `loop`
    is an action of `BaseIO` and does not end with an error (`IOTrace.baseIO_ne_error`). -/
theorem start_error (conninfo : String) (schema : Authz.Schema) (calls : Option CallSend.Config) (config : Config)
    (w w' : Void IO.RealWorld) (e : IO.Error) (h : start conninfo schema calls config w = .error e w') :
    check schema calls w = .error e w' := by
  unfold start at h
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with hc | ⟨u, wm, _, h2⟩
  · exact hc
  · clear h
    cases calls with
    | none =>
      dsimp only at h2
      cases h2
    | some c =>
      dsimp only at h2
      cases hd : declaresAsync schema with
      | false =>
        simp only [hd, Bool.false_eq_true, ↓reduceIte] at h2
        cases h2
      | true =>
        simp only [hd, ↓reduceIte] at h2
        rcases (IOTrace.bind_error _ _ _ _ _).mp h2 with ht | ⟨t, wt, _, hp⟩
        · exact absurd ht (IOTrace.baseIO_ne_error _ _ _ _)
        · cases hp

/-! ### The converses: when the actual functions return and when they fail -/

/-- `enqueue_success` with its converse: the actual `enqueue` returns at the state `w'` exactly when the record is an
    `async` call and the one statement of `enqueue_success` (the fixed `insertSql` with the same eight parameters, on
    the given connection, from the same IO state) returned at `w'`. Not included: what PostgreSQL does with the
    statement. -/
theorem enqueue_ok_iff (conn : LeanPq.Handle) (e : Authz.External) (w w' : Void IO.RealWorld) :
    enqueue conn e w = .ok () w' ↔
      ∃ destination method url body?,
        e.payload = .call destination method url body? .async ∧
        ∃ result, Postgres.exec conn insertSql
          #[e.generated.id, principalText e.principal, e.action.eid, e.table.id ++ "/" ++ e.key, destination,
            method.name, url, (body?.map CallSend.body).getD ""] .commandOk w = .ok result w' := by
  refine ⟨enqueue_success conn e w w', ?_⟩
  rintro ⟨destination, method, url, body?, hp, result, hexec⟩
  unfold enqueue
  simp only [hp]
  rw [IOTrace.bind_of_ok hexec]
  rfl

/-- `enqueue_error` with its converse: the actual `enqueue` ends with the error `err` at the state `w'` exactly in
    the two cases of `enqueue_error` (the record is not an `async` call: the fixed error, the state unchanged; or it
    is one and the single statement ended with that error at `w'`). -/
theorem enqueue_error_iff (conn : LeanPq.Handle) (e : Authz.External) (err : IO.Error) (w w' : Void IO.RealWorld) :
    enqueue conn e w = .error err w' ↔
      ((∀ destination method url body?, e.payload ≠ .call destination method url body? .async) ∧
        err = IO.userError "outbox: the record is not an async call" ∧ w' = w) ∨
      ∃ destination method url body?,
        e.payload = .call destination method url body? .async ∧
        Postgres.exec conn insertSql
          #[e.generated.id, principalText e.principal, e.action.eid, e.table.id ++ "/" ++ e.key, destination,
            method.name, url, (body?.map CallSend.body).getD ""] .commandOk w = .error err w' := by
  refine ⟨enqueue_error conn e err w w', ?_⟩
  rintro (⟨hne, rfl, rfl⟩ | ⟨destination, method, url, body?, hp, hexec⟩)
  · unfold enqueue
    rcases hp : e.payload with o | o | ⟨r, s, b⟩ | ⟨destination, method, url, body?, mode⟩
    · rfl
    · rfl
    · rfl
    · cases mode with
      | sync timeout response => rfl
      | async => exact absurd hp (hne _ _ _ _)
  · unfold enqueue
    simp only [hp]
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hexec)

/-- `Config.load_success` with its converse: the actual `Config.load` returns `config` at the state `w'` exactly when
    its three settings are the results of three successful runs of the actual `CallSend.natEnv` in consecutive IO
    states from the initial one to `w'`, each within its bound (`LimitRead`). -/
theorem Config.load_ok_iff (config : Config) (w w' : Void IO.RealWorld) :
    Config.load w = .ok config w' ↔
      ∃ w1 w2, LimitRead "NYXIS_OUTBOX_INTERVAL_SECONDS" 5 86400 config.intervalSeconds w w1 ∧
        LimitRead "NYXIS_OUTBOX_MAX_ATTEMPTS" 8 1000 config.maxAttempts w1 w2 ∧
        LimitRead "NYXIS_OUTBOX_BACKOFF_BASE_SECONDS" 10 86400 config.backoffBaseSeconds w2 w' := by
  refine ⟨Config.load_success config w w', ?_⟩
  rintro ⟨w1, w2, ⟨hi, hci⟩, ⟨hm, hcm⟩, ⟨hb, hcb⟩⟩
  unfold Config.load
  rw [IOTrace.bind_of_ok hi]
  refine (dguard_pass ⟨natEnv_pos (by decide) hi, hci⟩).trans ?_
  rw [IOTrace.bind_of_ok hm]
  refine (dguard_pass ⟨natEnv_pos (by decide) hm, hcm⟩).trans ?_
  rw [IOTrace.bind_of_ok hb]
  refine (dguard_pass ⟨natEnv_pos (by decide) hb, hcb⟩).trans ?_
  rfl

/-- `Config.load_error` with its converse: the actual `Config.load` ends with the error `e` at the state `w'` exactly
    when it stopped at one of the three settings (`LimitFailed`) after the settings before it were read in
    consecutive IO states starting from the initial one (`LimitRead`). -/
theorem Config.load_error_iff (w w' : Void IO.RealWorld) (e : IO.Error) :
    Config.load w = .error e w' ↔
      LimitFailed "NYXIS_OUTBOX_INTERVAL_SECONDS" 5 86400 w e w' ∨
      (∃ i w1, LimitRead "NYXIS_OUTBOX_INTERVAL_SECONDS" 5 86400 i w w1 ∧
        LimitFailed "NYXIS_OUTBOX_MAX_ATTEMPTS" 8 1000 w1 e w') ∨
      ∃ i m w1 w2, LimitRead "NYXIS_OUTBOX_INTERVAL_SECONDS" 5 86400 i w w1 ∧
        LimitRead "NYXIS_OUTBOX_MAX_ATTEMPTS" 8 1000 m w1 w2 ∧
        LimitFailed "NYXIS_OUTBOX_BACKOFF_BASE_SECONDS" 10 86400 w2 e w' := by
  refine ⟨Config.load_error w w' e, ?_⟩
  rintro ((hi | ⟨i, w1, hi, hlt, rfl, hemit⟩) |
    ⟨i, w1, ⟨hi, hci⟩, (hm | ⟨m, w2, hm, hlt, rfl, hemit⟩)⟩ |
    ⟨i, m, w1, w2, ⟨hi, hci⟩, ⟨hm, hcm⟩, (hb | ⟨b, w3, hb, hlt, rfl, hemit⟩)⟩)
  · unfold Config.load
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hi)
  · unfold Config.load
    rw [IOTrace.bind_of_ok hi]
    exact dguard_refused (fun hc => Nat.not_le_of_lt hlt hc.2) hemit
  · unfold Config.load
    rw [IOTrace.bind_of_ok hi]
    refine (dguard_pass ⟨natEnv_pos (by decide) hi, hci⟩).trans ?_
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hm)
  · unfold Config.load
    rw [IOTrace.bind_of_ok hi]
    refine (dguard_pass ⟨natEnv_pos (by decide) hi, hci⟩).trans ?_
    rw [IOTrace.bind_of_ok hm]
    exact dguard_refused (fun hc => Nat.not_le_of_lt hlt hc.2) hemit
  · unfold Config.load
    rw [IOTrace.bind_of_ok hi]
    refine (dguard_pass ⟨natEnv_pos (by decide) hi, hci⟩).trans ?_
    rw [IOTrace.bind_of_ok hm]
    refine (dguard_pass ⟨natEnv_pos (by decide) hm, hcm⟩).trans ?_
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hb)
  · unfold Config.load
    rw [IOTrace.bind_of_ok hi]
    refine (dguard_pass ⟨natEnv_pos (by decide) hi, hci⟩).trans ?_
    rw [IOTrace.bind_of_ok hm]
    refine (dguard_pass ⟨natEnv_pos (by decide) hm, hcm⟩).trans ?_
    rw [IOTrace.bind_of_ok hb]
    exact dguard_refused (fun hc => Nat.not_le_of_lt hlt hc.2) hemit

/-- `check_success` with its converse: the actual `check` returns at the state `w'` exactly when the state is
    unchanged and, if the approved schema declares an `async` call, the external API call configuration is
    present. -/
theorem check_ok_iff (schema : Authz.Schema) (calls : Option CallSend.Config) (w w' : Void IO.RealWorld) :
    check schema calls w = .ok () w' ↔ w' = w ∧ (declaresAsync schema = true → calls.isSome = true) := by
  refine ⟨check_success schema calls w w', ?_⟩
  rintro ⟨rfl, hs⟩
  have hc : (declaresAsync schema && calls.isNone) = false := by
    cases hd : declaresAsync schema with
    | false => rfl
    | true =>
      have := hs hd
      cases calls with
      | none => cases this
      | some c => rfl
  unfold check
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- `check_error` with its converse: the actual `check` ends with the error `e` at the state `w'` exactly when the
    approved schema declares an `async` call, there is no external API call configuration, `e` is the fixed refusal
    `asyncUnconfigured`, and the one call of `Log.emit` for it returned at `w'`. -/
theorem check_error_iff (schema : Authz.Schema) (calls : Option CallSend.Config) (w w' : Void IO.RealWorld)
    (e : IO.Error) :
    check schema calls w = .error e w' ↔
      declaresAsync schema = true ∧ calls = none ∧
        e = IO.userError (Log.Event.refused .asyncUnconfigured).line ∧
        Log.emit (.refused .asyncUnconfigured) w = .ok () w' := by
  refine ⟨check_error schema calls w w' e, ?_⟩
  rintro ⟨hd, rfl, rfl, hemit⟩
  unfold check
  simp only [hd, Option.isNone_none, Bool.and_self, ↓reduceIte]
  exact (Log.refuse_error_iff _ _ _ _).mpr ⟨rfl, hemit⟩

/-- `start_success` with its converse: the actual `start` returns at the state `w'` exactly when either nothing ran
    (the state is unchanged) and the approved schema declares no `async` call, or it declares one, the external API
    call configuration is present, and the one call of `IO.asTask` on the actual `loop` returned at `w'` from the
    initial state. Says nothing about what the started task does (that is `loop_eq`), nor that the runtime runs
    it. -/
theorem start_ok_iff (conninfo : String) (schema : Authz.Schema) (calls : Option CallSend.Config) (config : Config)
    (w w' : Void IO.RealWorld) :
    start conninfo schema calls config w = .ok () w' ↔
      (calls = none → declaresAsync schema = false ∧ w' = w) ∧
        ∀ c, calls = some c → (declaresAsync schema = false ∧ w' = w) ∨
          (declaresAsync schema = true ∧
            ∃ t, (IO.asTask (loop conninfo c config) .dedicated : IO _) w = .ok t w') := by
  refine ⟨start_success conninfo schema calls config w w', ?_⟩
  rintro ⟨hnone, hsome⟩
  cases calls with
  | none =>
    obtain ⟨hd, rfl⟩ := hnone rfl
    have hc : check schema none w' = .ok () w' :=
      (check_ok_iff schema none w' w').mpr ⟨rfl, fun ht => (by rw [hd] at ht; cases ht)⟩
    unfold start
    rw [IOTrace.bind_of_ok hc]
    rfl
  | some c =>
    have hc : check schema (some c) w = .ok () w :=
      (check_ok_iff schema (some c) w w).mpr ⟨rfl, fun _ => rfl⟩
    unfold start
    rw [IOTrace.bind_of_ok hc]
    dsimp only
    rcases hsome c rfl with ⟨hd, rfl⟩ | ⟨hd, t, ht⟩
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      rfl
    · simp only [hd, ↓reduceIte]
      rw [IOTrace.bind_of_ok ht]
      rfl

/-- `start_error` with its converse: the actual `start` ends with an error exactly when `check` ends with that error
    at that state (`check_error_iff`). -/
theorem start_error_iff (conninfo : String) (schema : Authz.Schema) (calls : Option CallSend.Config)
    (config : Config) (w w' : Void IO.RealWorld) (e : IO.Error) :
    start conninfo schema calls config w = .error e w' ↔ check schema calls w = .error e w' := by
  refine ⟨start_error conninfo schema calls config w w' e, fun hc => ?_⟩
  unfold start
  exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hc)

/-! ### The statements about `readDue`, `deliver` and `step` with their converses -/

/-- A guard of `readDue` whose condition holds continues with what follows it. -/
private theorem unless_pass {β : Type} {c : Bool} {x y : IO β} (hc : c = true) (w : Void IO.RealWorld) :
    (if c = true then x else y) w = x w := by
  subst hc; rfl

/-- A guard of `readDue` whose condition does not hold ends with the fixed error, the IO state unchanged. -/
private theorem unless_refused {β : Type} {c : Bool} {x : IO β} {k : Unit → IO β} (hc : c = false)
    (w : Void IO.RealWorld) :
    (if c = true then x else (invalid : IO Unit) >>= k) w = .error (IO.userError "outbox row is invalid") w := by
  subst hc; rfl

/-- The converse of `cell_ok`. -/
private theorem cell_of_read {r : PostgresResult.Reader} {c : Int} {s : String} {w w' : Void IO.RealWorld}
    (h : CellRead r c s w w') : cell r c w = .ok s w' := by
  obtain ⟨wm, hn, hv⟩ := h
  unfold cell
  refine (IOTrace.bind_of_ok hn).trans ?_
  refine (unless_pass (by rfl) _).trans ?_
  exact hv

/-- The converse of `cell_error`. -/
private theorem cell_of_failed {r : PostgresResult.Reader} {c : Int} {e : IO.Error} {w w' : Void IO.RealWorld}
    (h : CellFailed r c w e w') : cell r c w = .error e w' := by
  unfold cell
  rcases h with hn | ⟨n, hn, hne, rfl⟩ | ⟨wm, hn, hv⟩
  · exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hn)
  · refine (IOTrace.bind_of_ok hn).trans ?_
    exact unless_refused (by simpa using hne) _
  · refine (IOTrace.bind_of_ok hn).trans ?_
    refine (unless_pass (by rfl) _).trans ?_
    exact hv

/-- The read of the single taken-out row, written out so that it can be named. -/
private def rowOf (r : PostgresResult.Reader) : IO (Option Due) := do
  let id ← cell r 0
  let destination ← cell r 1
  let some method := methodOf? (← cell r 2) | invalid
  let url ← cell r 3
  let body? ← if (← r.isNull 0 4) == 1 then pure none else some <$> r.value 0 4
  let some attempts := (← cell r 5).toNat? | invalid
  return some { id, destination, method, url, body?, attempts }

/-- With the status `tuplesOk`, 6 columns and 0 rows, the actual `readDue` returns `none` after those three calls. -/
private theorem readDue_none {r : PostgresResult.Reader} {w w₁ w₂ w₃ : Void IO.RealWorld}
    (hs : r.status w = .ok .tuplesOk w₁) (hr : r.rowCount w₁ = .ok 0 w₂) (hc : r.columnCount w₂ = .ok 6 w₃) :
    readDue r w = .ok none w₃ := by
  unfold readDue
  refine (IOTrace.bind_of_ok hs).trans ?_
  refine (unless_pass (by rfl) _).trans ?_
  refine (IOTrace.bind_of_ok hr).trans ?_
  refine (IOTrace.bind_of_ok hc).trans ?_
  refine (unless_pass (by rfl) _).trans ?_
  rfl

/-- With the status `tuplesOk`, 6 columns and 1 row, the actual `readDue` is `rowOf` from the state those three
    calls left. -/
private theorem readDue_row {r : PostgresResult.Reader} {w w₁ w₂ w₃ : Void IO.RealWorld}
    (hs : r.status w = .ok .tuplesOk w₁) (hr : r.rowCount w₁ = .ok 1 w₂) (hc : r.columnCount w₂ = .ok 6 w₃) :
    readDue r w = rowOf r w₃ := by
  unfold readDue
  refine (IOTrace.bind_of_ok hs).trans ?_
  refine (unless_pass (by rfl) _).trans ?_
  refine (IOTrace.bind_of_ok hr).trans ?_
  refine (IOTrace.bind_of_ok hc).trans ?_
  refine (unless_pass (by rfl) _).trans ?_
  rfl

/-- The read of column 4 (the body), followed by any continuation `k`: when the reader reported null (`1`), `k` runs
    on `none` from the same state; otherwise the value is read and `k` runs on it from the state that read left. -/
private theorem body_read {r : PostgresResult.Reader} {n : Int} {a₅ b₅ : Void IO.RealWorld} {body? : Option String}
    (hb : (n = 1 ∧ body? = none ∧ b₅ = a₅) ∨ (n ≠ 1 ∧ ∃ body, r.value 0 4 a₅ = .ok body b₅ ∧ body? = some body))
    {β : Type} (k : Option String → IO β) :
    (if (n == 1) = true then (pure none : IO (Option String)) >>= k else some <$> r.value 0 4 >>= k) a₅ =
      k body? b₅ := by
  rcases hb with ⟨rfl, rfl, rfl⟩ | ⟨hn1, body, hval, rfl⟩
  · rfl
  · have hf : (n == 1) = false := by simpa using hn1
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    refine (IOTrace.bind_of_ok (a := some body) ?_).trans rfl
    exact (IOTrace.bind_of_ok hval).trans rfl

/-- A read of the row that stopped as `RowRefused` says is a failed `rowOf`. -/
private theorem rowOf_error {r : PostgresResult.Reader} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : RowRefused r w e w') : rowOf r w = .error e w' := by
  unfold rowOf
  rcases h with h0 | ⟨id, a₁, h0, h⟩
  · exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl (cell_of_failed h0))
  refine (IOTrace.bind_of_ok (cell_of_read h0)).trans ?_
  rcases h with h1 | ⟨destination, a₂, h1, h⟩
  · exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl (cell_of_failed h1))
  refine (IOTrace.bind_of_ok (cell_of_read h1)).trans ?_
  rcases h with h2 | ⟨methodText, a₃, h2, h⟩
  · exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl (cell_of_failed h2))
  refine (IOTrace.bind_of_ok (cell_of_read h2)).trans ?_
  rcases h with ⟨hm, rfl, rfl⟩ | ⟨method, hm, h⟩
  · simp only [hm]; rfl
  simp only [hm]
  rcases h with h3 | ⟨url, a₄, h3, h⟩
  · exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl (cell_of_failed h3))
  refine (IOTrace.bind_of_ok (cell_of_read h3)).trans ?_
  rcases h with hnull | ⟨n, a₅, hnull, h⟩
  · exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hnull)
  refine (IOTrace.bind_of_ok hnull).trans ?_
  rcases h with ⟨hn1, hval⟩ | ⟨b₅, hb, h⟩
  · have hf : (n == 1) = false := by simpa using hn1
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl ((IOTrace.bind_error _ _ _ _ _).mpr (.inl hval)))
  obtain ⟨body?, hb'⟩ : ∃ body? : Option String, (n = 1 ∧ body? = none ∧ b₅ = a₅) ∨
      (n ≠ 1 ∧ ∃ body, r.value 0 4 a₅ = .ok body b₅ ∧ body? = some body) := by
    rcases hb with ⟨h1, h2⟩ | ⟨h1, body, h2⟩
    · exact ⟨none, .inl ⟨h1, rfl, h2⟩⟩
    · exact ⟨some body, .inr ⟨h1, body, h2, rfl⟩⟩
  refine (body_read hb' _).trans ?_
  rcases h with h5 | ⟨text, h5, hn, rfl⟩
  · exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl (cell_of_failed h5))
  refine (IOTrace.bind_of_ok (cell_of_read h5)).trans ?_
  simp only [hn]; rfl

/-- `readDue_success` with its converse: the actual `readDue` returns `d` at the state `w'` exactly when the
    right-hand side of `readDue_success` holds. So the reader's answers alone — `tuplesOk`, 6 columns, and either 0
    rows, or 1 row whose six cells answer as listed, in this order of IO states — are a successful `readDue` with
    that result. The reader's calls stay as equations: nothing is said about what the reader (the FFI over
    PostgreSQL's result) answers. -/
theorem readDue_ok_iff (r : PostgresResult.Reader) (d : Option Due) (w w' : Void IO.RealWorld) :
    readDue r w = .ok d w' ↔
      ∃ rows w₁ w₂ w₃,
        r.status w = .ok .tuplesOk w₁ ∧ r.rowCount w₁ = .ok rows w₂ ∧ r.columnCount w₂ = .ok 6 w₃ ∧
        ((rows = 0 ∧ d = none ∧ w' = w₃) ∨
         (rows = 1 ∧ ∃ due attempts n a₀ a₁ b₁ a₂ b₂ a₃ b₃ a₄ a₅ b₅ c₅,
            d = some due ∧
            r.isNull 0 0 w₃ = .ok 0 a₀ ∧ r.value 0 0 a₀ = .ok due.id a₁ ∧
            r.isNull 0 1 a₁ = .ok 0 b₁ ∧ r.value 0 1 b₁ = .ok due.destination a₂ ∧
            r.isNull 0 2 a₂ = .ok 0 b₂ ∧ r.value 0 2 b₂ = .ok due.method.name a₃ ∧
            r.isNull 0 3 a₃ = .ok 0 b₃ ∧ r.value 0 3 b₃ = .ok due.url a₄ ∧
            r.isNull 0 4 a₄ = .ok n a₅ ∧
            ((n = 1 ∧ due.body? = none ∧ b₅ = a₅) ∨
             (n ≠ 1 ∧ ∃ body, r.value 0 4 a₅ = .ok body b₅ ∧ due.body? = some body)) ∧
            r.isNull 0 5 b₅ = .ok 0 c₅ ∧ r.value 0 5 c₅ = .ok attempts w' ∧
            attempts.toNat? = some due.attempts)) := by
  refine ⟨readDue_success r d w w', ?_⟩
  rintro ⟨rows, w₁, w₂, w₃, hs, hr, hc, ⟨rfl, rfl, rfl⟩ | ⟨rfl, due, attempts, n, a₀, a₁, b₁, a₂, b₂, a₃, b₃, a₄,
    a₅, b₅, c₅, rfl, hi0, hv0, hi1, hv1, hi2, hv2, hi3, hv3, hnull, hbody, hi5, hv5, hn⟩⟩
  · exact readDue_none hs hr hc
  refine (readDue_row hs hr hc).trans ?_
  unfold rowOf
  refine (IOTrace.bind_of_ok (cell_of_read ⟨a₀, hi0, hv0⟩)).trans ?_
  refine (IOTrace.bind_of_ok (cell_of_read ⟨b₁, hi1, hv1⟩)).trans ?_
  refine (IOTrace.bind_of_ok (cell_of_read ⟨b₂, hi2, hv2⟩)).trans ?_
  have hm : methodOf? due.method.name = some due.method := (methodOf?_eq_some_iff _ _).mpr rfl
  simp only [hm]
  refine (IOTrace.bind_of_ok (cell_of_read ⟨b₃, hi3, hv3⟩)).trans ?_
  refine (IOTrace.bind_of_ok hnull).trans ?_
  refine (body_read hbody _).trans ?_
  refine (IOTrace.bind_of_ok (cell_of_read ⟨c₅, hi5, hv5⟩)).trans ?_
  simp only [hn]
  rfl

/-- `readDue_error` with its converse: the actual `readDue` ends with the error `e` at the state `w'` exactly when
    the read stopped as `DueRefused` says. So every way of stopping that `DueRefused` lists is a failed `readDue`
    with exactly that error and final state, and there is no other. The reader's calls stay as equations. -/
theorem readDue_error_iff (r : PostgresResult.Reader) (e : IO.Error) (w w' : Void IO.RealWorld) :
    readDue r w = .error e w' ↔ DueRefused r w e w' := by
  refine ⟨readDue_error r e w w', ?_⟩
  rintro (hs | ⟨status, w₁, hs, ⟨hne, rfl, rfl⟩ | ⟨rfl, h⟩⟩)
  · unfold readDue
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hs)
  · unfold readDue
    refine (IOTrace.bind_of_ok hs).trans ?_
    exact unless_refused (by cases status <;> first | rfl | exact absurd rfl hne) _
  rcases h with hr | ⟨rows, w₂, hr, hc | ⟨columns, w₃, hc, ⟨hne, rfl, rfl⟩ | ⟨rfl, hz, ⟨ho, rfl, rfl⟩ | ⟨rfl, hrow⟩⟩⟩⟩
  · unfold readDue
    refine (IOTrace.bind_of_ok hs).trans ?_
    refine (unless_pass (by rfl) _).trans ?_
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hr)
  · unfold readDue
    refine (IOTrace.bind_of_ok hs).trans ?_
    refine (unless_pass (by rfl) _).trans ?_
    refine (IOTrace.bind_of_ok hr).trans ?_
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hc)
  · unfold readDue
    refine (IOTrace.bind_of_ok hs).trans ?_
    refine (unless_pass (by rfl) _).trans ?_
    refine (IOTrace.bind_of_ok hr).trans ?_
    refine (IOTrace.bind_of_ok hc).trans ?_
    exact unless_refused (by simpa using hne) _
  · unfold readDue
    refine (IOTrace.bind_of_ok hs).trans ?_
    refine (unless_pass (by rfl) _).trans ?_
    refine (IOTrace.bind_of_ok hr).trans ?_
    refine (IOTrace.bind_of_ok hc).trans ?_
    refine (unless_pass (by rfl) _).trans ?_
    have hz' : (rows == 0) = false := by simpa using hz
    simp only [hz', Bool.false_eq_true, ↓reduceIte]
    exact unless_refused (by simpa using ho) _
  · exact (readDue_row hs hr hc).trans (rowOf_error hrow)

/-- Which check of `deliver` did not pass, and that the checks before it passed, in the order `deliver` makes them:
    the destination has no configured authentication entry; or it has one and the row's URL does not pass
    `Db.isHttpsUrl`; or both passed and the row has a body that `CallSend.encodeBody` cannot put in the
    destination's declared format; or those three passed (the row has no body, or its body is encoded), the
    destination declares an idempotency header and the row's ID does not pass `CallSend.validKey`. A statement about
    the row and the configuration only (no IO). -/
def ConfigRefused (calls : CallSend.Config) (due : Due) : Prop :=
  calls.auth.lookup due.destination = none ∨
  ∃ auth, calls.auth.lookup due.destination = some auth ∧
    (Db.isHttpsUrl due.url = false ∨
     (Db.isHttpsUrl due.url = true ∧
      ((∃ json, due.body? = some json ∧ CallSend.encodeBody (calls.bodyOf due.destination) json = none) ∨
       ((due.body? = none ∨ ∃ json content, due.body? = some json ∧
           CallSend.encodeBody (calls.bodyOf due.destination) json = some content) ∧
         ∃ name, calls.idempotencyOf due.destination = some name ∧ CallSend.validKey due.id = false))))

/-- When one of the checks does not pass (`ConfigRefused`), the actual `deliver` returns `config` and leaves the IO
    state unchanged. -/
private theorem deliver_config {calls : CallSend.Config} {due : Due} (h : ConfigRefused calls due)
    (w : Void IO.RealWorld) : deliver calls due w = .ok .config w := by
  unfold deliver
  rcases h with ha | ⟨auth, ha, hurl | ⟨hurl, ⟨json, hb, he⟩ | ⟨hbody, name, hi, hk⟩⟩⟩
  · simp only [ha]; rfl
  · simp only [ha, hurl, Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [ha, hurl, hb, he, ↓reduceIte]; rfl
  · rcases hbody with hb | ⟨json, content, hb, he⟩
    · simp only [ha, hurl, hb, hi, hk, Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [ha, hurl, hb, he, hi, hk, Bool.false_eq_true, ↓reduceIte]; rfl

/-- When every check passed and the one run of curl returned, the actual `deliver` returns what the exit code and
    the output give, in the state curl left. -/
private theorem deliver_ran {calls : CallSend.Config} {due : Due} {w w' : Void IO.RealWorld} {r : Delivered}
    {auth : Option String} {content? : Option (String × String)} {idempotency : List String}
    {code : UInt32} {output : String}
    (ha : calls.auth.lookup due.destination = some auth) (hurl : Db.isHttpsUrl due.url = true)
    (hcontent : (due.body? = none ∧ content? = none) ∨ ∃ json content, due.body? = some json ∧
        CallSend.encodeBody (calls.bodyOf due.destination) json = some content ∧ content? = some content)
    (hidem : (calls.idempotencyOf due.destination = none ∧ idempotency = []) ∨
        ∃ name, calls.idempotencyOf due.destination = some name ∧ CallSend.validKey due.id = true ∧
          idempotency = [CallSend.idempotencyLine name due.id])
    (hrun : CurlStdin.run
        (CallSend.arguments calls.connectTimeout calls.maxTime calls.maxResponseBytes (discardBody := true))
        (CallSend.configTextWith due.url due.method content? (auth.toList ++ idempotency)) w = .ok (code, output) w')
    (hr : (r = .transport ∧ (code ≠ 0 ∨ CallSend.splitOutput output = none)) ∨
        ∃ status rest, code = 0 ∧ CallSend.splitOutput output = some (status, rest) ∧ r = .status status) :
    deliver calls due w = .ok r w' := by
  have tail : ((fun (p : UInt32 × String) =>
        match p with
        | (code, output) =>
          if (code == 0) = true then
            match CallSend.splitOutput output with
            | some (status, _) => pure (Delivered.status status)
            | _ => pure Delivered.transport
          else pure Delivered.transport : UInt32 × String → IO Delivered) (code, output)) w' = .ok r w' := by
    dsimp only
    rcases hr with ⟨rfl, hne | hs⟩ | ⟨status, rest, rfl, hs, rfl⟩
    · have hb : (code == 0) = false := by simpa using hne
      simp only [hb, Bool.false_eq_true, ↓reduceIte]; rfl
    · by_cases hc : code = 0
      · subst hc; simp only [beq_self_eq_true, ↓reduceIte, hs]; rfl
      · have hb : (code == 0) = false := by simpa using hc
        simp only [hb, Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [beq_self_eq_true, ↓reduceIte, hs]; rfl
  unfold deliver
  rcases hcontent with ⟨hb, rfl⟩ | ⟨json, content, hb, he, rfl⟩ <;>
  rcases hidem with ⟨hi, rfl⟩ | ⟨name, hi, hk, rfl⟩
  · simp only [ha, hurl, hb, hi, ↓reduceIte]
    exact (IOTrace.bind_of_ok hrun).trans tail
  · simp only [ha, hurl, hb, hi, hk, ↓reduceIte]
    exact (IOTrace.bind_of_ok hrun).trans tail
  · simp only [ha, hurl, hb, he, hi, ↓reduceIte]
    exact (IOTrace.bind_of_ok hrun).trans tail
  · simp only [ha, hurl, hb, he, hi, hk, ↓reduceIte]
    exact (IOTrace.bind_of_ok hrun).trans tail

/-- When every check passed and the one run of curl failed, the actual `deliver` fails with that error in that
    state. -/
private theorem deliver_failed {calls : CallSend.Config} {due : Due} {w w' : Void IO.RealWorld} {e : IO.Error}
    {auth : Option String} {content? : Option (String × String)} {idempotency : List String}
    (ha : calls.auth.lookup due.destination = some auth) (hurl : Db.isHttpsUrl due.url = true)
    (hcontent : (due.body? = none ∧ content? = none) ∨ ∃ json content, due.body? = some json ∧
        CallSend.encodeBody (calls.bodyOf due.destination) json = some content ∧ content? = some content)
    (hidem : (calls.idempotencyOf due.destination = none ∧ idempotency = []) ∨
        ∃ name, calls.idempotencyOf due.destination = some name ∧ CallSend.validKey due.id = true ∧
          idempotency = [CallSend.idempotencyLine name due.id])
    (hrun : CurlStdin.run
        (CallSend.arguments calls.connectTimeout calls.maxTime calls.maxResponseBytes (discardBody := true))
        (CallSend.configTextWith due.url due.method content? (auth.toList ++ idempotency)) w = .error e w') :
    deliver calls due w = .error e w' := by
  have fail : ((CurlStdin.run
        (CallSend.arguments calls.connectTimeout calls.maxTime calls.maxResponseBytes true)
        (CallSend.configTextWith due.url due.method content? (auth.toList ++ idempotency)) >>= fun __x =>
        match __x with
        | (code, output) =>
          if (code == 0) = true then
            match CallSend.splitOutput output with
            | some (status, _) => pure (Delivered.status status)
            | _ => pure Delivered.transport
          else pure Delivered.transport) : IO Delivered) w = .error e w' :=
    (IOTrace.bind_error _ _ _ _ _).mpr (.inl hrun)
  unfold deliver
  rcases hcontent with ⟨hb, rfl⟩ | ⟨json, content, hb, he, rfl⟩ <;>
  rcases hidem with ⟨hi, rfl⟩ | ⟨name, hi, hk, rfl⟩
  · simp only [ha, hurl, hb, hi, ↓reduceIte]
    exact fail
  · simp only [ha, hurl, hb, hi, hk, ↓reduceIte]
    exact fail
  · simp only [ha, hurl, hb, he, hi, ↓reduceIte]
    exact fail
  · simp only [ha, hurl, hb, he, hi, hk, ↓reduceIte]
    exact fail

/-- The checks of `deliver` either fail at one place (`ConfigRefused`) or all pass, with the content and the
    idempotency line they build. -/
private theorem deliver_checks (calls : CallSend.Config) (due : Due) :
    ConfigRefused calls due ∨
    ∃ auth content? idempotency,
      calls.auth.lookup due.destination = some auth ∧ Db.isHttpsUrl due.url = true ∧
      ((due.body? = none ∧ content? = none) ∨ ∃ json content, due.body? = some json ∧
        CallSend.encodeBody (calls.bodyOf due.destination) json = some content ∧ content? = some content) ∧
      ((calls.idempotencyOf due.destination = none ∧ idempotency = []) ∨
        ∃ name, calls.idempotencyOf due.destination = some name ∧ CallSend.validKey due.id = true ∧
          idempotency = [CallSend.idempotencyLine name due.id]) := by
  have ka : calls.auth.lookup due.destination = none ∨ ∃ a, calls.auth.lookup due.destination = some a := by
    cases calls.auth.lookup due.destination <;> simp
  have ku : Db.isHttpsUrl due.url = false ∨ Db.isHttpsUrl due.url = true := by
    cases Db.isHttpsUrl due.url <;> simp
  have kb : due.body? = none ∨ ∃ json, due.body? = some json := by
    cases due.body? <;> simp
  have ki : calls.idempotencyOf due.destination = none ∨ ∃ n, calls.idempotencyOf due.destination = some n := by
    cases calls.idempotencyOf due.destination <;> simp
  have kk : CallSend.validKey due.id = false ∨ CallSend.validKey due.id = true := by
    cases CallSend.validKey due.id <;> simp
  rcases ka with ha | ⟨auth, ha⟩
  · exact .inl (.inl ha)
  rcases ku with hurl | hurl
  · exact .inl (.inr ⟨auth, ha, .inl hurl⟩)
  have body : (∃ json, due.body? = some json ∧ CallSend.encodeBody (calls.bodyOf due.destination) json = none) ∨
      ∃ content?, (due.body? = none ∧ content? = none) ∨ ∃ json content, due.body? = some json ∧
        CallSend.encodeBody (calls.bodyOf due.destination) json = some content ∧ content? = some content := by
    rcases kb with hb | ⟨json, hb⟩
    · exact .inr ⟨none, .inl ⟨hb, rfl⟩⟩
    · have ke : CallSend.encodeBody (calls.bodyOf due.destination) json = none ∨
          ∃ c, CallSend.encodeBody (calls.bodyOf due.destination) json = some c := by
        cases CallSend.encodeBody (calls.bodyOf due.destination) json <;> simp
      rcases ke with he | ⟨content, he⟩
      · exact .inl ⟨json, hb, he⟩
      · exact .inr ⟨some content, .inr ⟨json, content, hb, he, rfl⟩⟩
  rcases body with hbad | ⟨content?, hcontent⟩
  · exact .inl (.inr ⟨auth, ha, .inr ⟨hurl, .inl hbad⟩⟩)
  rcases ki with hi | ⟨name, hi⟩
  · exact .inr ⟨auth, content?, [], ha, hurl, hcontent, .inl ⟨hi, rfl⟩⟩
  rcases kk with hk | hk
  · refine .inl (.inr ⟨auth, ha, .inr ⟨hurl, .inr ⟨?_, name, hi, hk⟩⟩⟩)
    rcases hcontent with ⟨hb, _⟩ | ⟨json, content, hb, he, _⟩
    · exact .inl hb
    · exact .inr ⟨json, content, hb, he⟩
  · exact .inr ⟨auth, content?, _, ha, hurl, hcontent, .inr ⟨name, hi, hk, rfl⟩⟩

/-- `deliver_success` with the check that did not pass, and its converse: the actual `deliver` returns `r` at the
    state `w'` exactly when one of two holds. (1) `r` is `config`, the IO state is unchanged, and one of the checks
    did not pass after the ones before it passed (`ConfigRefused`) — which `deliver_success` leaves out. (2) Every
    check passed, and the one run of `CurlStdin.run` with the fixed arguments and `CallSend.configTextWith` of the
    row's URL and method, the content and the header lines, returned between the same IO states as `deliver`; `r` is
    `status` of the code `CallSend.splitOutput` read when curl exited with 0, and `transport` otherwise. So `config`
    is returned exactly when a check does not pass, and then curl is not started. The call of `CurlStdin.run` stays
    as an equation: nothing is said about what curl sends or about the destination. -/
theorem deliver_ok_iff (calls : CallSend.Config) (due : Due) (w w' : Void IO.RealWorld) (r : Delivered) :
    deliver calls due w = .ok r w' ↔
      ((r = .config ∧ w' = w ∧ ConfigRefused calls due) ∨
       ∃ auth content? idempotency code output,
        calls.auth.lookup due.destination = some auth ∧ Db.isHttpsUrl due.url = true ∧
        ((due.body? = none ∧ content? = none) ∨ ∃ json content, due.body? = some json ∧
          CallSend.encodeBody (calls.bodyOf due.destination) json = some content ∧ content? = some content) ∧
        ((calls.idempotencyOf due.destination = none ∧ idempotency = []) ∨
          ∃ name, calls.idempotencyOf due.destination = some name ∧ CallSend.validKey due.id = true ∧
            idempotency = [CallSend.idempotencyLine name due.id]) ∧
        CurlStdin.run
          (CallSend.arguments calls.connectTimeout calls.maxTime calls.maxResponseBytes (discardBody := true))
          (CallSend.configTextWith due.url due.method content? (auth.toList ++ idempotency)) w = .ok (code, output) w' ∧
        ((r = .transport ∧ (code ≠ 0 ∨ CallSend.splitOutput output = none)) ∨
          ∃ status rest, code = 0 ∧ CallSend.splitOutput output = some (status, rest) ∧ r = .status status)) := by
  constructor
  · intro h
    rcases deliver_checks calls due with hc | ⟨auth, content?, idempotency, ha, hurl, hcontent, hidem⟩
    · rw [deliver_config hc] at h
      cases h
      exact .inl ⟨rfl, rfl, hc⟩
    · rcases deliver_success calls due w w' r h with ⟨rfl, -⟩ | hsent
      · exfalso
        cases hrun : CurlStdin.run
          (CallSend.arguments calls.connectTimeout calls.maxTime calls.maxResponseBytes (discardBody := true))
          (CallSend.configTextWith due.url due.method content? (auth.toList ++ idempotency)) w with
        | error e wm =>
          rw [deliver_failed ha hurl hcontent hidem hrun] at h
          cases h
        | ok p wm =>
          obtain ⟨code, output⟩ := p
          by_cases hc : code = 0
          · rcases hs : CallSend.splitOutput output with _ | ⟨status, rest⟩
            · rw [deliver_ran ha hurl hcontent hidem hrun (.inl ⟨rfl, .inr hs⟩)] at h
              cases h
            · rw [deliver_ran ha hurl hcontent hidem hrun (.inr ⟨status, rest, hc, hs, rfl⟩)] at h
              cases h
          · rw [deliver_ran ha hurl hcontent hidem hrun (.inl ⟨rfl, .inl hc⟩)] at h
            cases h
      · exact .inr hsent
  · rintro (⟨rfl, rfl, hc⟩ | ⟨auth, content?, idempotency, code, output, ha, hurl, hcontent, hidem, hrun, hr⟩)
    · exact deliver_config hc _
    · exact deliver_ran ha hurl hcontent hidem hrun hr

/-- `deliver_error` with its converse: the actual `deliver` ends with the error `e` at the state `w'` exactly when
    every check passed and the one run of `CurlStdin.run`, between the same IO states, itself ended with that error.
    The call of `CurlStdin.run` stays as an equation. -/
theorem deliver_error_iff (calls : CallSend.Config) (due : Due) (w w' : Void IO.RealWorld) (e : IO.Error) :
    deliver calls due w = .error e w' ↔
      ∃ auth content? idempotency,
        calls.auth.lookup due.destination = some auth ∧ Db.isHttpsUrl due.url = true ∧
        ((due.body? = none ∧ content? = none) ∨ ∃ json content, due.body? = some json ∧
          CallSend.encodeBody (calls.bodyOf due.destination) json = some content ∧ content? = some content) ∧
        ((calls.idempotencyOf due.destination = none ∧ idempotency = []) ∨
          ∃ name, calls.idempotencyOf due.destination = some name ∧ CallSend.validKey due.id = true ∧
            idempotency = [CallSend.idempotencyLine name due.id]) ∧
        CurlStdin.run
          (CallSend.arguments calls.connectTimeout calls.maxTime calls.maxResponseBytes (discardBody := true))
          (CallSend.configTextWith due.url due.method content? (auth.toList ++ idempotency)) w = .error e w' :=
  ⟨deliver_error calls due w w' e,
    fun ⟨_, _, _, ha, hurl, hcontent, hidem, hrun⟩ => deliver_failed ha hurl hcontent hidem hrun⟩

/-- The converse of `stepBody_success`. -/
private theorem stepBody_ok {calls : CallSend.Config} {config : Config} {conn : LeanPq.Handle}
    {w w' : Void IO.RealWorld} {r : Option Settled}
    (h : StepRan conn calls config r w w') : stepBody calls config conn w = .ok r w' := by
  obtain ⟨ws, wq, isolation, result, hiso, hsel, hcase⟩ := h
  unfold stepBody
  refine (IOTrace.bind_of_ok hiso).trans ?_
  refine (IOTrace.bind_of_ok hsel).trans ?_
  rcases hcase with ⟨hread, rfl⟩ | ⟨due, wr, delivered, wd, updated, hread, hdel, hupd, rfl⟩
  · exact (IOTrace.bind_of_ok hread).trans rfl
  · refine (IOTrace.bind_of_ok hread).trans ?_
    refine (IOTrace.bind_of_ok hdel).trans ?_
    exact (IOTrace.bind_of_ok hupd).trans rfl

/-- The converse of `stepBody_error`. -/
private theorem stepBody_failed {calls : CallSend.Config} {config : Config} {conn : LeanPq.Handle}
    {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : StepStopped conn calls config w e w') : stepBody calls config conn w = .error e w' := by
  unfold stepBody
  rcases h with hiso | ⟨isolation, ws, hiso, hsel | ⟨result, wq, hsel, hread | ⟨due, wr, hread, hdel |
    ⟨delivered, wd, hdel, hupd⟩⟩⟩⟩
  · exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hiso)
  · refine (IOTrace.bind_of_ok hiso).trans ?_
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hsel)
  · refine (IOTrace.bind_of_ok hiso).trans ?_
    refine (IOTrace.bind_of_ok hsel).trans ?_
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hread)
  · refine (IOTrace.bind_of_ok hiso).trans ?_
    refine (IOTrace.bind_of_ok hsel).trans ?_
    refine (IOTrace.bind_of_ok hread).trans ?_
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hdel)
  · refine (IOTrace.bind_of_ok hiso).trans ?_
    refine (IOTrace.bind_of_ok hsel).trans ?_
    refine (IOTrace.bind_of_ok hread).trans ?_
    refine (IOTrace.bind_of_ok hdel).trans ?_
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hupd)

/-- `step_success` with its converse: the actual `step` returns `r` at the state `w'` exactly when the right-hand
    side of `step_success` holds. So a new connection, the idle check, the checked `BEGIN`, the fixed `SET` and the
    fixed take-out, then either a `readDue` that found no row, or a `readDue` that returned one row, the actual
    `deliver` returning for that row and the one `updateSql` with the fields of `settle`, then the health check, the
    checked `COMMIT` and the idle check, succeeding in this order of IO states, are a successful `step` with that
    result (the outer layers are `Postgres.withTransaction_ok_iff` and `Postgres.transaction_ok_iff`). The calls of
    the driver, of `Postgres.exec`, of `readDue` and of `deliver` stay as equations (`readDue_ok_iff` and
    `deliver_ok_iff` say when the last two hold): nothing is said about what PostgreSQL does with the statements. -/
theorem step_ok_iff (conninfo : String) (calls : CallSend.Config) (config : Config)
    (w w' : Void IO.RealWorld) (r : Option Settled) :
    step conninfo calls config w = .ok r w' ↔
      ∃ conn wc w₀ w₁ w₂ w₃ w₄ w₅ ws wq isolation result,
        Postgres.connect conninfo w = .ok conn wc ∧
        (Postgres.driver conn).status wc = .ok .idle w₀ ∧
        (Postgres.driver conn).command "BEGIN ISOLATION LEVEL SERIALIZABLE" w₀ = .ok "BEGIN" w₁ ∧
        (Postgres.driver conn).status w₁ = .ok .inTransaction w₂ ∧
        Postgres.exec conn "SET TRANSACTION ISOLATION LEVEL READ COMMITTED" #[] .commandOk w₂ = .ok isolation ws ∧
        Postgres.exec conn selectDueSql #[] .tuplesOk ws = .ok result wq ∧
        ((readDue (PostgresResult.reader result) wq = .ok none w₃ ∧ r = none) ∨
         (∃ due wr delivered wd updated,
            readDue (PostgresResult.reader result) wq = .ok (some due) wr ∧
            deliver calls due wr = .ok delivered wd ∧
            Postgres.exec conn updateSql
              #[due.id, (settle config due.attempts delivered).state,
                toString (settle config due.attempts delivered).attempts,
                toString (settle config due.attempts delivered).delaySeconds,
                ((settle config due.attempts delivered).lastStatus.map toString).getD "",
                (settle config due.attempts delivered).lastError.getD ""] .commandOk wd = .ok updated w₃ ∧
            r = some (settle config due.attempts delivered))) ∧
        (Postgres.driver conn).status w₃ = .ok .inTransaction w₄ ∧
        (Postgres.driver conn).command "COMMIT" w₄ = .ok "COMMIT" w₅ ∧
        (Postgres.driver conn).status w₅ = .ok .idle w' := by
  refine ⟨step_success conninfo calls config w w' r, ?_⟩
  rintro ⟨conn, wc, w₀, w₁, w₂, w₃, w₄, w₅, ws, wq, isolation, result, hc, hi, hb, hs, hiso, hsel, hcase, hh, hm, he⟩
  rw [step_body]
  refine (Postgres.withTransaction_ok_iff _ _ _ _ _).mpr ⟨conn, wc, hc, ?_⟩
  exact Postgres.transaction_ok hi hb hs (stepBody_ok ⟨ws, wq, isolation, result, hiso, hsel, hcase⟩) hh hm he

/-- `step_error` with its converse: the actual `step` ends with the error `e` at the state `w'` exactly in the ways
    `step_error` names — the new connection did not open; or it opened and reading its status failed, or it was not
    idle (fixed error); or the idle check passed, the transaction failed at one place (`StepFailure`) with that
    error, and one ROLLBACK attempt from the state that failure left ended in the final state. So every such trace
    is a failed `step` with exactly that error and final state (the outer layers are
    `Postgres.withTransaction_error_iff` and `Postgres.transaction_error_iff`). The calls inside `StepFailure` stay
    as equations (`readDue_error_iff` and `deliver_error_iff` say when a failed `readDue` and a failed `deliver`
    hold). Not included, as in `step_error`: what PostgreSQL did with the statements and with the ROLLBACK. -/
theorem step_error_iff (conninfo : String) (calls : CallSend.Config) (config : Config)
    (w w' : Void IO.RealWorld) (e : IO.Error) :
    step conninfo calls config w = .error e w' ↔
      (Postgres.connect conninfo w = .error e w' ∨
       ∃ conn wc, Postgres.connect conninfo w = .ok conn wc ∧
        ((Postgres.driver conn).status wc = .error e w' ∨
          (∃ actual, (Postgres.driver conn).status wc = .ok actual w' ∧ actual ≠ .idle ∧
            e = IO.userError "PostgreSQL transaction requires idle connection") ∨
          ∃ w₀ wf, (Postgres.driver conn).status wc = .ok .idle w₀ ∧
            StepFailure conn calls config w₀ e wf ∧
            Postgres.RollbackAttempt (Postgres.driver conn) wf w')) := by
  refine ⟨step_error conninfo calls config w w' e, ?_⟩
  intro h
  rw [step_body]
  refine (Postgres.withTransaction_error_iff _ _ _ _ _).mpr ?_
  rcases h with hconn | ⟨conn, wc, hconn, h⟩
  · exact .inl hconn
  refine .inr ⟨conn, wc, hconn, (Postgres.transaction_error_iff _ _ _ _ _).mpr ?_⟩
  rcases h with hs | hs | ⟨w₀, wf, hidle, hfail, hroll⟩
  · exact .inl hs
  · exact .inr (.inl hs)
  refine .inr (.inr ⟨w₀, wf, hidle, ?_, hroll⟩)
  rcases hfail with hb | ⟨w₁, w₂, hb, ht, hstop | ⟨r, w₃, hran, hh | ⟨actual, hh, hne, rfl⟩ | ⟨w₄, hh, hcommit⟩⟩⟩
  · exact .begin hb
  · exact .body hb ht (stepBody_failed hstop)
  · exact .health hb ht (stepBody_ok hran) hh
  · exact .unhealthy hb ht (stepBody_ok hran) hh hne
  · exact .commit hb ht (stepBody_ok hran) hh hcommit

/-! ## The write's and the iteration's trace predicates over relations in place of `Postgres.exec` and the driver

`enqueue_ok_iff`, `enqueue_error_iff`, `step_ok_iff` and `step_error_iff` describe a run through equations of
`Postgres.exec` on the connection, of `(Postgres.driver conn).command` and of `(Postgres.driver conn).status`
(directly, and inside `StepRan`, `StepStopped`, `StepFailure`, `Postgres.ControlFailed` and
`Postgres.RollbackAttempt`). Below, the same descriptions are written as separate definitions over two relations: `X`
between a statement (text, parameters, expected status: `Postgres.Statement`), an IO state and an outcome, in place of
`Postgres.exec conn`, and `C` between a command text, an IO state and an outcome, in place of
`(Postgres.driver conn).command` (`EnqueuedOver`, `EnqueueErrorOver`, `StepRanOver`, `StepStoppedOver`,
`StepFailureOver`, and `SteppedOver`, `StepErrorOver` for the right-hand sides of the two `step` theorems, where the
relations and the status reader depend on the connection that was opened). The status reader, `readDue`, `deliver`
and `Postgres.connect` stay as they are. The `_listed` theorems state that a run of the actual `enqueue` or `step` is
described by those forms over the relation of `exec`'s own equations (`Postgres.issued conn`) restricted to the
statements whose text is in `issuedTexts`, and over the production driver's own command equations restricted to
`Postgres.controlTexts`; that is: every equation of `Postgres.exec` those descriptions hold is on one of the four
texts of `issuedTexts`, and every equation of the driver's `command` on one of the three of `controlTexts` (the `.on`
and `_on` theorems give the same for any sets that hold of the texts used). Every text these forms pass to a relation
is a constant of the definitions (`insertSql`, `selectDueSql`, `updateSql`, and literals), so each restriction holds
by the definition of the list; what a run did is the content of the `_iff` theorems, and these add only that the
equations are on those texts (the `.on`, `_on` and `_listed` equivalences are also what checks each second form
against its original). Nothing here is about the parameters, about `readDue`, `deliver` or the status reads,
about `tick` and `loop`, or about what PostgreSQL does with a statement. -/

/-- The texts `enqueue` (the first) and the body of `step` (the other three) pass to `Postgres.exec` — by their
    definitions, not a theorem; the `_listed` theorems below are about the descriptions of the `_iff` theorems. -/
def issuedTexts : List String :=
  [insertSql, "SET TRANSACTION ISOLATION LEVEL READ COMMITTED", selectDueSql, updateSql]

/-- The right-hand side of `enqueue_ok_iff` over a relation `X` in place of `Postgres.exec conn`: where that holds
    `Postgres.exec conn sql parameters expected w = r`, this holds `X (sql, parameters, expected) w r`. -/
def EnqueuedOver (X : IOTrace.Answers Postgres.Statement LeanPq.Extern.PGresult) (e : Authz.External)
    (w w' : Void IO.RealWorld) : Prop :=
  ∃ destination method url body?,
    e.payload = .call destination method url body? .async ∧
    ∃ result, X (insertSql,
      #[e.generated.id, principalText e.principal, e.action.eid, e.table.id ++ "/" ++ e.key, destination,
        method.name, url, (body?.map CallSend.body).getD ""], .commandOk) w (.ok result w')

/-- The right-hand side of `enqueue_error_iff` over a relation `X` in place of `Postgres.exec conn`. -/
def EnqueueErrorOver (X : IOTrace.Answers Postgres.Statement LeanPq.Extern.PGresult) (e : Authz.External)
    (err : IO.Error) (w w' : Void IO.RealWorld) : Prop :=
  ((∀ destination method url body?, e.payload ≠ .call destination method url body? .async) ∧
    err = IO.userError "outbox: the record is not an async call" ∧ w' = w) ∨
  ∃ destination method url body?,
    e.payload = .call destination method url body? .async ∧
    X (insertSql,
      #[e.generated.id, principalText e.principal, e.action.eid, e.table.id ++ "/" ++ e.key, destination,
        method.name, url, (body?.map CallSend.body).getD ""], .commandOk) w (.error err w')

/-- `StepRan` over a relation `X` in place of `Postgres.exec conn`. -/
def StepRanOver (X : IOTrace.Answers Postgres.Statement LeanPq.Extern.PGresult) (calls : CallSend.Config)
    (config : Config) (r : Option Settled) (w w' : Void IO.RealWorld) : Prop :=
  ∃ ws wq isolation result,
    X ("SET TRANSACTION ISOLATION LEVEL READ COMMITTED", #[], .commandOk) w (.ok isolation ws) ∧
    X (selectDueSql, #[], .tuplesOk) ws (.ok result wq) ∧
    ((readDue (PostgresResult.reader result) wq = .ok none w' ∧ r = none) ∨
     (∃ due wr delivered wd updated,
        readDue (PostgresResult.reader result) wq = .ok (some due) wr ∧
        deliver calls due wr = .ok delivered wd ∧
        X (updateSql,
          #[due.id, (settle config due.attempts delivered).state,
            toString (settle config due.attempts delivered).attempts,
            toString (settle config due.attempts delivered).delaySeconds,
            ((settle config due.attempts delivered).lastStatus.map toString).getD "",
            (settle config due.attempts delivered).lastError.getD ""], .commandOk) wd (.ok updated w') ∧
        r = some (settle config due.attempts delivered)))

/-- `StepStopped` over a relation `X` in place of `Postgres.exec conn`. -/
def StepStoppedOver (X : IOTrace.Answers Postgres.Statement LeanPq.Extern.PGresult) (calls : CallSend.Config)
    (config : Config) (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop :=
  X ("SET TRANSACTION ISOLATION LEVEL READ COMMITTED", #[], .commandOk) w (.error e w') ∨
  ∃ isolation ws,
    X ("SET TRANSACTION ISOLATION LEVEL READ COMMITTED", #[], .commandOk) w (.ok isolation ws) ∧
  (X (selectDueSql, #[], .tuplesOk) ws (.error e w') ∨
  ∃ result wq, X (selectDueSql, #[], .tuplesOk) ws (.ok result wq) ∧
  (readDue (PostgresResult.reader result) wq = .error e w' ∨
  ∃ due wr, readDue (PostgresResult.reader result) wq = .ok (some due) wr ∧
  (deliver calls due wr = .error e w' ∨
  ∃ delivered wd, deliver calls due wr = .ok delivered wd ∧
    X (updateSql,
      #[due.id, (settle config due.attempts delivered).state,
        toString (settle config due.attempts delivered).attempts,
        toString (settle config due.attempts delivered).delaySeconds,
        ((settle config due.attempts delivered).lastStatus.map toString).getD "",
        (settle config due.attempts delivered).lastError.getD ""], .commandOk) wd (.error e w'))))

/-- `StepFailure` over a relation `C` in place of `(Postgres.driver conn).command` and a relation `X` in place of
    `Postgres.exec conn`. `st` is in the place of `(Postgres.driver conn).status`. -/
def StepFailureOver (st : IO LeanPq.Extern.PGTransactionStatus) (C : IOTrace.Answers String String)
    (X : IOTrace.Answers Postgres.Statement LeanPq.Extern.PGresult) (calls : CallSend.Config) (config : Config)
    (w₀ : Void IO.RealWorld) (e : IO.Error) (wf : Void IO.RealWorld) : Prop :=
  Postgres.ControlFailedOver st C "BEGIN ISOLATION LEVEL SERIALIZABLE" "BEGIN" .inTransaction w₀ e wf ∨
  ∃ w₁ w₂,
    C "BEGIN ISOLATION LEVEL SERIALIZABLE" w₀ (.ok "BEGIN" w₁) ∧
    st w₁ = .ok .inTransaction w₂ ∧
    (StepStoppedOver X calls config w₂ e wf ∨
     ∃ r w₃, StepRanOver X calls config r w₂ w₃ ∧
       (st w₃ = .error e wf ∨
        (∃ actual, st w₃ = .ok actual wf ∧ actual ≠ .inTransaction ∧
          e = IO.userError "PostgreSQL transaction is not healthy") ∨
        ∃ w₄, st w₃ = .ok .inTransaction w₄ ∧
          Postgres.ControlFailedOver st C "COMMIT" "COMMIT" .idle w₄ e wf))

/-- The right-hand side of `step_ok_iff` over relations in place of `(Postgres.driver conn).command` and
    `Postgres.exec conn`, each given for every connection; `st conn` is in the place of
    `(Postgres.driver conn).status`. `Postgres.connect` stays as it is. -/
def SteppedOver (st : LeanPq.Handle → IO LeanPq.Extern.PGTransactionStatus)
    (C : LeanPq.Handle → IOTrace.Answers String String)
    (X : LeanPq.Handle → IOTrace.Answers Postgres.Statement LeanPq.Extern.PGresult)
    (conninfo : String) (calls : CallSend.Config) (config : Config)
    (w : Void IO.RealWorld) (r : Option Settled) (w' : Void IO.RealWorld) : Prop :=
  ∃ conn wc w₀ w₁ w₂ w₃ w₄ w₅,
    Postgres.connect conninfo w = .ok conn wc ∧
    st conn wc = .ok .idle w₀ ∧
    C conn "BEGIN ISOLATION LEVEL SERIALIZABLE" w₀ (.ok "BEGIN" w₁) ∧
    st conn w₁ = .ok .inTransaction w₂ ∧
    StepRanOver (X conn) calls config r w₂ w₃ ∧
    st conn w₃ = .ok .inTransaction w₄ ∧
    C conn "COMMIT" w₄ (.ok "COMMIT" w₅) ∧
    st conn w₅ = .ok .idle w'

/-- The right-hand side of `step_error_iff` over relations in place of `(Postgres.driver conn).command` and
    `Postgres.exec conn`, each given for every connection. -/
def StepErrorOver (st : LeanPq.Handle → IO LeanPq.Extern.PGTransactionStatus)
    (C : LeanPq.Handle → IOTrace.Answers String String)
    (X : LeanPq.Handle → IOTrace.Answers Postgres.Statement LeanPq.Extern.PGresult)
    (conninfo : String) (calls : CallSend.Config) (config : Config)
    (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop :=
  Postgres.connect conninfo w = .error e w' ∨
  ∃ conn wc, Postgres.connect conninfo w = .ok conn wc ∧
    (st conn wc = .error e w' ∨
      (∃ actual, st conn wc = .ok actual w' ∧ actual ≠ .idle ∧
        e = IO.userError "PostgreSQL transaction requires idle connection") ∨
      ∃ w₀ wf, st conn wc = .ok .idle w₀ ∧
        StepFailureOver (st conn) (C conn) (X conn) calls config w₀ e wf ∧
        Postgres.RollbackAttemptOver (st conn) (C conn) wf w')

/-- The actual `enqueue` returns exactly when `EnqueuedOver` holds over the relation of `exec`'s own equations on the
    connection restricted to any set of statements `Q` that holds of every statement with the text `insertSql`:
    `enqueue_ok_iff` with its `Postgres.exec conn sql parameters expected w = r` replaced by
    `Q (sql, parameters, expected) ∧ Postgres.exec conn sql parameters expected w = r`. -/
theorem enqueue_ok_iff_on (conn : LeanPq.Handle) (e : Authz.External) (w w' : Void IO.RealWorld)
    {Q : Postgres.Statement → Prop} (hq : ∀ parameters expected, Q (insertSql, parameters, expected)) :
    enqueue conn e w = .ok () w' ↔ EnqueuedOver ((Postgres.issued conn).on Q) e w w' := by
  rw [enqueue_ok_iff]
  unfold EnqueuedOver
  constructor
  · rintro ⟨destination, method, url, body?, hp, result, hx⟩
    exact ⟨destination, method, url, body?, hp, result, hq _ _, hx⟩
  · rintro ⟨destination, method, url, body?, hp, result, hx⟩
    exact ⟨destination, method, url, body?, hp, result, hx.2⟩

/-- The same for an `enqueue` that ended with an error (`enqueue_error_iff`). -/
theorem enqueue_error_iff_on (conn : LeanPq.Handle) (e : Authz.External) (err : IO.Error)
    (w w' : Void IO.RealWorld) {Q : Postgres.Statement → Prop}
    (hq : ∀ parameters expected, Q (insertSql, parameters, expected)) :
    enqueue conn e w = .error err w' ↔ EnqueueErrorOver ((Postgres.issued conn).on Q) e err w w' := by
  rw [enqueue_error_iff]
  unfold EnqueueErrorOver
  constructor
  · rintro (h | ⟨destination, method, url, body?, hp, hx⟩)
    · exact .inl h
    · exact .inr ⟨destination, method, url, body?, hp, hq _ _, hx⟩
  · rintro (h | ⟨destination, method, url, body?, hp, hx⟩)
    · exact .inl h
    · exact .inr ⟨destination, method, url, body?, hp, hx.2⟩

/-- A `StepRan` on a connection is a `StepRanOver` over the relation of `exec`'s own equations on that connection
    restricted to any set of statements `Q` that holds of every statement with one of the three texts of the body, and
    conversely: it holds exactly when it holds with every `Postgres.exec conn sql parameters expected w = r` it
    contains replaced by `Q (sql, parameters, expected) ∧ Postgres.exec conn sql parameters expected w = r`. -/
theorem StepRan.on {conn : LeanPq.Handle} {calls : CallSend.Config} {config : Config} {r : Option Settled}
    {w w' : Void IO.RealWorld} {Q : Postgres.Statement → Prop}
    (hi : ∀ parameters expected, Q ("SET TRANSACTION ISOLATION LEVEL READ COMMITTED", parameters, expected))
    (hs : ∀ parameters expected, Q (selectDueSql, parameters, expected))
    (hu : ∀ parameters expected, Q (updateSql, parameters, expected)) :
    StepRan conn calls config r w w' ↔ StepRanOver ((Postgres.issued conn).on Q) calls config r w w' := by
  unfold StepRan StepRanOver
  constructor
  · rintro ⟨ws, wq, isolation, result, hiso, hsel, hcase⟩
    refine ⟨ws, wq, isolation, result, ⟨hi _ _, hiso⟩, ⟨hs _ _, hsel⟩, ?_⟩
    rcases hcase with hn | ⟨due, wr, delivered, wd, updated, hread, hdel, hupd, hr⟩
    · exact .inl hn
    · exact .inr ⟨due, wr, delivered, wd, updated, hread, hdel, ⟨hu _ _, hupd⟩, hr⟩
  · rintro ⟨ws, wq, isolation, result, hiso, hsel, hcase⟩
    refine ⟨ws, wq, isolation, result, hiso.2, hsel.2, ?_⟩
    rcases hcase with hn | ⟨due, wr, delivered, wd, updated, hread, hdel, hupd, hr⟩
    · exact .inl hn
    · exact .inr ⟨due, wr, delivered, wd, updated, hread, hdel, hupd.2, hr⟩

/-- The same for `StepStopped`. -/
theorem StepStopped.on {conn : LeanPq.Handle} {calls : CallSend.Config} {config : Config}
    {w w' : Void IO.RealWorld} {e : IO.Error} {Q : Postgres.Statement → Prop}
    (hi : ∀ parameters expected, Q ("SET TRANSACTION ISOLATION LEVEL READ COMMITTED", parameters, expected))
    (hs : ∀ parameters expected, Q (selectDueSql, parameters, expected))
    (hu : ∀ parameters expected, Q (updateSql, parameters, expected)) :
    StepStopped conn calls config w e w' ↔ StepStoppedOver ((Postgres.issued conn).on Q) calls config w e w' := by
  unfold StepStopped StepStoppedOver
  constructor
  · rintro (hiso | ⟨isolation, ws, hiso, hsel | ⟨result, wq, hsel, hread | ⟨due, wr, hread, hdel |
      ⟨delivered, wd, hdel, hupd⟩⟩⟩⟩)
    · exact .inl ⟨hi _ _, hiso⟩
    · exact .inr ⟨isolation, ws, ⟨hi _ _, hiso⟩, .inl ⟨hs _ _, hsel⟩⟩
    · exact .inr ⟨isolation, ws, ⟨hi _ _, hiso⟩, .inr ⟨result, wq, ⟨hs _ _, hsel⟩, .inl hread⟩⟩
    · exact .inr ⟨isolation, ws, ⟨hi _ _, hiso⟩, .inr ⟨result, wq, ⟨hs _ _, hsel⟩, .inr ⟨due, wr, hread, .inl hdel⟩⟩⟩
    · exact .inr ⟨isolation, ws, ⟨hi _ _, hiso⟩, .inr ⟨result, wq, ⟨hs _ _, hsel⟩,
        .inr ⟨due, wr, hread, .inr ⟨delivered, wd, hdel, hu _ _, hupd⟩⟩⟩⟩
  · rintro (hiso | ⟨isolation, ws, hiso, hsel | ⟨result, wq, hsel, hread | ⟨due, wr, hread, hdel |
      ⟨delivered, wd, hdel, hupd⟩⟩⟩⟩)
    · exact .inl hiso.2
    · exact .inr ⟨isolation, ws, hiso.2, .inl hsel.2⟩
    · exact .inr ⟨isolation, ws, hiso.2, .inr ⟨result, wq, hsel.2, .inl hread⟩⟩
    · exact .inr ⟨isolation, ws, hiso.2, .inr ⟨result, wq, hsel.2, .inr ⟨due, wr, hread, .inl hdel⟩⟩⟩
    · exact .inr ⟨isolation, ws, hiso.2, .inr ⟨result, wq, hsel.2,
        .inr ⟨due, wr, hread, .inr ⟨delivered, wd, hdel, hupd.2⟩⟩⟩⟩

/-- The same for `StepFailure`, which also holds equations of the production driver's `command`, on the checked
    `BEGIN` and `COMMIT`: over the driver's own command equations restricted to any set of texts `P` that holds of
    those two, and `exec`'s own equations restricted to `Q` as in `StepRan.on`. The status reads are the same on both
    sides. -/
theorem StepFailure.on {conn : LeanPq.Handle} {calls : CallSend.Config} {config : Config}
    {w₀ wf : Void IO.RealWorld} {e : IO.Error} {P : String → Prop} {Q : Postgres.Statement → Prop}
    (hb : P "BEGIN ISOLATION LEVEL SERIALIZABLE") (hc : P "COMMIT")
    (hi : ∀ parameters expected, Q ("SET TRANSACTION ISOLATION LEVEL READ COMMITTED", parameters, expected))
    (hs : ∀ parameters expected, Q (selectDueSql, parameters, expected))
    (hu : ∀ parameters expected, Q (updateSql, parameters, expected)) :
    StepFailure conn calls config w₀ e wf ↔
      StepFailureOver (Postgres.driver conn).status ((IOTrace.Answers.of (Postgres.driver conn).command).on P)
        ((Postgres.issued conn).on Q) calls config w₀ e wf := by
  unfold StepFailure StepFailureOver
  simp only [Postgres.ControlFailed.on hb, Postgres.ControlFailed.on hc, StepStopped.on hi hs hu,
    StepRan.on hi hs hu]
  constructor
  · rintro (h | ⟨w₁, w₂, hx, ht, h⟩)
    · exact .inl h
    · exact .inr ⟨w₁, w₂, ⟨hb, hx⟩, ht, h⟩
  · rintro (h | ⟨w₁, w₂, hx, ht, h⟩)
    · exact .inl h
    · exact .inr ⟨w₁, w₂, hx.2, ht, h⟩

/-- The actual `step` returns exactly when `SteppedOver` holds over, for each connection, the production driver's
    status reader, its own command equations restricted to any set of texts `P` that holds of `BEGIN ISOLATION LEVEL
    SERIALIZABLE` and of `COMMIT`, and `exec`'s own equations on that connection restricted to any set of statements
    `Q` that holds of every statement with one of the three texts of the body: `step_ok_iff` with each equation of
    the driver's `command` and of `Postgres.exec` so replaced. -/
theorem step_ok_iff_on (conninfo : String) (calls : CallSend.Config) (config : Config)
    (w w' : Void IO.RealWorld) (r : Option Settled) {P : String → Prop} {Q : Postgres.Statement → Prop}
    (hb : P "BEGIN ISOLATION LEVEL SERIALIZABLE") (hc : P "COMMIT")
    (hi : ∀ parameters expected, Q ("SET TRANSACTION ISOLATION LEVEL READ COMMITTED", parameters, expected))
    (hs : ∀ parameters expected, Q (selectDueSql, parameters, expected))
    (hu : ∀ parameters expected, Q (updateSql, parameters, expected)) :
    step conninfo calls config w = .ok r w' ↔
      SteppedOver (fun conn => (Postgres.driver conn).status)
        (fun conn => (IOTrace.Answers.of (Postgres.driver conn).command).on P)
        (fun conn => (Postgres.issued conn).on Q) conninfo calls config w r w' := by
  rw [step_ok_iff]
  unfold SteppedOver
  constructor
  · rintro ⟨conn, wc, w₀, w₁, w₂, w₃, w₄, w₅, ws, wq, isolation, result, hconn, hidle, hx, ht, hiso, hsel, hcase,
      hh, hy, hend⟩
    exact ⟨conn, wc, w₀, w₁, w₂, w₃, w₄, w₅, hconn, hidle, ⟨hb, hx⟩, ht,
      (StepRan.on hi hs hu).mp ⟨ws, wq, isolation, result, hiso, hsel, hcase⟩, hh, ⟨hc, hy⟩, hend⟩
  · rintro ⟨conn, wc, w₀, w₁, w₂, w₃, w₄, w₅, hconn, hidle, hx, ht, hran, hh, hy, hend⟩
    obtain ⟨ws, wq, isolation, result, hiso, hsel, hcase⟩ := (StepRan.on hi hs hu).mpr hran
    exact ⟨conn, wc, w₀, w₁, w₂, w₃, w₄, w₅, ws, wq, isolation, result, hconn, hidle, hx.2, ht, hiso, hsel, hcase,
      hh, hy.2, hend⟩

/-- The same for a `step` that ended with an error (`step_error_iff`); `P` also holds of `ROLLBACK`. -/
theorem step_error_iff_on (conninfo : String) (calls : CallSend.Config) (config : Config)
    (w w' : Void IO.RealWorld) (e : IO.Error) {P : String → Prop} {Q : Postgres.Statement → Prop}
    (hb : P "BEGIN ISOLATION LEVEL SERIALIZABLE") (hc : P "COMMIT") (hr : P "ROLLBACK")
    (hi : ∀ parameters expected, Q ("SET TRANSACTION ISOLATION LEVEL READ COMMITTED", parameters, expected))
    (hs : ∀ parameters expected, Q (selectDueSql, parameters, expected))
    (hu : ∀ parameters expected, Q (updateSql, parameters, expected)) :
    step conninfo calls config w = .error e w' ↔
      StepErrorOver (fun conn => (Postgres.driver conn).status)
        (fun conn => (IOTrace.Answers.of (Postgres.driver conn).command).on P)
        (fun conn => (Postgres.issued conn).on Q) conninfo calls config w e w' := by
  rw [step_error_iff]
  unfold StepErrorOver
  simp only [StepFailure.on hb hc hi hs hu, Postgres.RollbackAttempt.on hr]

/-- The set of statements whose text is one of `issuedTexts`, whatever the parameters and the expected status. -/
def Listed (statement : Postgres.Statement) : Prop := statement.1 ∈ issuedTexts

/-- Every equation of `Postgres.exec` in the description of an `enqueue` that returned is on a statement whose text
    is in `issuedTexts` (by the definition of `EnqueuedOver`, not by this statement, the one text that form passes
    is `insertSql`): the actual `enqueue` returns exactly when `EnqueuedOver` holds over the
    relation that relates a statement, an IO state and an outcome exactly when the statement's text is one of the
    four and `Postgres.exec` on that connection has that outcome for it from that state. No premise. Not stated:
    anything about the parameters; what `Postgres.exec` does with a statement (`Postgres.exec_ok_iff`,
    `Postgres.exec_error_iff`); what PostgreSQL does with it. -/
theorem enqueue_ok_iff_listed (conn : LeanPq.Handle) (e : Authz.External) (w w' : Void IO.RealWorld) :
    enqueue conn e w = .ok () w' ↔ EnqueuedOver ((Postgres.issued conn).on Listed) e w w' :=
  enqueue_ok_iff_on conn e w w' (fun _ _ => by simp [Listed, issuedTexts])

/-- The same for an `enqueue` that ended with an error (`enqueue_error_iff`). No premise. The same things are not
    stated. -/
theorem enqueue_error_iff_listed (conn : LeanPq.Handle) (e : Authz.External) (err : IO.Error)
    (w w' : Void IO.RealWorld) :
    enqueue conn e w = .error err w' ↔ EnqueueErrorOver ((Postgres.issued conn).on Listed) e err w w' :=
  enqueue_error_iff_on conn e err w w' (fun _ _ => by simp [Listed, issuedTexts])

/-- Every equation of `Postgres.exec` in the description of a `step` that returned (`step_ok_iff`) is on a statement
    whose text is in `issuedTexts`, and every equation of the production driver's `command` in it is on one of the
    three texts of `Postgres.controlTexts`: the actual `step` returns exactly when `SteppedOver` holds over those two
    restricted relations. No premise. Not stated: anything about the parameters, `readDue`, `deliver`, the status
    reads or `Postgres.connect`, whose equations are the same on both sides; that each listed text was issued (a
    returned run has no `insertSql` and no `ROLLBACK`, and no `updateSql` when no row was read); that the two lists
    are disjoint or what a text is; what the production driver's `command` and `Postgres.exec` do with a text
    (`Postgres.driver_command_ok_iff`, `Postgres.exec_ok_iff` and their `_error_iff`); and what PostgreSQL does with
    a statement. -/
theorem step_ok_iff_listed (conninfo : String) (calls : CallSend.Config) (config : Config)
    (w w' : Void IO.RealWorld) (r : Option Settled) :
    step conninfo calls config w = .ok r w' ↔
      SteppedOver (fun conn => (Postgres.driver conn).status)
        (fun conn => (IOTrace.Answers.of (Postgres.driver conn).command).on (· ∈ Postgres.controlTexts))
        (fun conn => (Postgres.issued conn).on Listed) conninfo calls config w r w' :=
  step_ok_iff_on conninfo calls config w w' r (by simp [Postgres.controlTexts]) (by simp [Postgres.controlTexts])
    (fun _ _ => by simp [Listed, issuedTexts]) (fun _ _ => by simp [Listed, issuedTexts])
    (fun _ _ => by simp [Listed, issuedTexts])

/-- The same for a `step` that ended with an error (`step_error_iff`): every equation of `Postgres.exec` in its
    description (those of `StepFailure`, through `StepStopped` and `StepRan`) is on a statement whose text is in
    `issuedTexts`, and every equation of the production driver's `command` (those of `StepFailure`, of the
    `Postgres.ControlFailed` inside it, and of the `Postgres.RollbackAttempt` and the `Postgres.ControlFailed`
    inside that) is on one of the three texts of `Postgres.controlTexts`. No premise. The same things are not
    stated. -/
theorem step_error_iff_listed (conninfo : String) (calls : CallSend.Config) (config : Config)
    (w w' : Void IO.RealWorld) (e : IO.Error) :
    step conninfo calls config w = .error e w' ↔
      StepErrorOver (fun conn => (Postgres.driver conn).status)
        (fun conn => (IOTrace.Answers.of (Postgres.driver conn).command).on (· ∈ Postgres.controlTexts))
        (fun conn => (Postgres.issued conn).on Listed) conninfo calls config w e w' :=
  step_error_iff_on conninfo calls config w w' e (by simp [Postgres.controlTexts]) (by simp [Postgres.controlTexts])
    (by simp [Postgres.controlTexts]) (fun _ _ => by simp [Listed, issuedTexts])
    (fun _ _ => by simp [Listed, issuedTexts]) (fun _ _ => by simp [Listed, issuedTexts])

set_option maxRecDepth 100000 in
/-- None of the four texts of `issuedTexts` holds `_nyxis_received` or `_nyxis_applied` as a run of characters
    (`PostgresSql.occursIn`, as `PostgresSql.outbox_unnamed` for the fixed texts of that file). This is about the
    four texts; what PostgreSQL does with a statement that does not write a table's name is not stated. -/
theorem issuedTexts_unnamed : ∀ t ∈ issuedTexts,
    PostgresSql.occursIn PostgresSql.receivedTable.toList t.toList = false ∧
      PostgresSql.occursIn PostgresSql.appliedTable.toList t.toList = false := by decide +kernel

end Nyxis.Internal.Outbox
