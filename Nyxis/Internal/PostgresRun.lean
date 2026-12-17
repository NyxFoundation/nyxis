import Nyxis.Internal.PostgresLoad
import Nyxis.Internal.PostgresMaterials
import Nyxis.Internal.PostgresWrite
import Nyxis.ReadSafety
import Nyxis.Internal.PostgresShape
import Nyxis.Internal.ExternalSend
import Nyxis.Internal.Outbox

/-! The internal boundary from the model to SQL (Assumption 1 for what PostgreSQL does; the Lean control flow, its
converses and what it hands to the driver are proved below). There is no handler-facing API. Only the model generates
operations. The snapshot, replay and checked COMMIT share one SERIALIZABLE transaction, which on the
`handleStaged` / `handleReceived` paths starts with the caller's gate (`Gate`; `handleStaged_success`,
`handleReceived_success`); that the gate's reads and the body's see one snapshot is PostgreSQL's, trusted, not stated by a
theorem. Two failures of the transaction are answered with a fixed response instead of propagating: the error for an
external API response that did not match its declared type with the fixed 502 (`gatewayResponse`), and the gate's
refusal after other sources were applied (`changedError`) with the fixed 503 `applied sources changed`
(`changedResponse`), chosen from the exception value alone (`CallSend.isInvalidResponse`, `isChanged`; that no other
failure carries the same value is not a theorem). A disagreement with SQL aborts
without returning the handler's response (`handleStaged_success`, `handleStaged_body_failed`).

There are two paths. `handleStaged` (the path used by the real startup `PostgresHttp.handleVerified`; a verified
notification from an external service runs the same body after recording its ID, `handleReceived`) fetches, per
handler action call, the entities for the decision by core-generated point lookups (`PostgresMaterials.load`),
checks that
the fetch covers the decision materials, then decides, replays and matches, and continues with the result (the "Staged
execution" section). `handle` is a reference path that fetches all tables (`PostgresLoad.collect`), then computes
`Runtime.handleRequest` purely, and replays the issued operations to SQL and matches them; the real startup does not use
it (the check `scripts/check-postgres-values.py` verifies both paths, each against a separate real DB, against the same
expected values).
-/
namespace Nyxis.Internal.PostgresRun
open Nyxis Db Nyxis.Runtime

private def invalid : IO α := throw (IO.userError "PostgreSQL/model disagreement")

structure Driver where
  read : PostgresSql.Command → IO PostgresResult.Reader
  write : PostgresSql.Command → IO PostgresWrite.Reader
  /-- External effects (issuing signed URLs for attachments, sending mail, external API calls): called only for records
      from the authorization layer (`Authz.External`: principal, generated values, action, target, content
      `Authz.Payload`). For signed-URL issuance, `signed url` is the issued URL and `none` means the object does not
      exist. Mail is sent and returns `none`. A `sync` call is sent and returns the response (`called` / `calledError`).
      An `async` call is not sent; instead it writes one record row to the outbox on the same connection (the request's
      transaction) and returns `none` (`Nyxis.Internal.Outbox.enqueue`; the internal loop sends it after COMMIT).
      Failure is an exception (the whole request becomes 503, or the fixed 502 for `CallSend.invalidResponse`, or the fixed 503
      `applied sources changed` for an error equal to `changedError`, the value the gate `AppliedGuard.pin` refuses with; that no other failure
      carries it is not a theorem). Kinds
      with no configuration cannot be executed
      (exception). -/
  external : Authz.External → IO Authz.ExternalResult := fun _ => throw (IO.userError "external effects are not configured")

/-- Exact match of a primary-key read, including row absence. Extra or wrong primary keys and changed attributes are
rejected. Extraction also checks status, metadata, NULL and encoding.
-/
def verifyRead (schema : Authz.Schema) (op : Operation) (expected : Outcome)
    (reader : PostgresResult.Reader) : IO Unit := do
  let .read table key := op | invalid
  let result ← PostgresResult.extract schema table reader
  let .ok rows := PostgresSnapshot.tableRows schema table result | invalid
  match rows, expected with
  | [], .notFound => pure ()
  | [(uid, row)], .ok (some expectedRow) =>
    unless uid == op.target && uid.eid == key && row == expectedRow do invalid
  | _, _ => invalid

/-- Normal termination of read matching requires successful result extraction from the same starting state and
successful restoration; the restored rows are empty if absent, and if present exactly one expected row whose primary key
is the requested target. The matching itself does not change the IO state after extraction. The correctness of the
extract/tableRows internals and of the external DB's actual state is not included in this theorem. -/
theorem verifyRead_success (schema : Authz.Schema) (op : Operation) (expected : Outcome)
    (reader : PostgresResult.Reader) (w w' : Void IO.RealWorld)
    (h : verifyRead schema op expected reader w = .ok () w') :
    ∃ table key result rows, op = .read table key ∧
      PostgresResult.extract schema table reader w = .ok result w' ∧
      PostgresSnapshot.tableRows schema table result = .ok rows ∧
      ((rows = [] ∧ expected = .notFound) ∨
        ∃ row, rows = [(op.target, row)] ∧ expected = .ok (some row)) := by
  cases op with
  | insert _ _ _ | update _ _ _ | delete _ _ =>
    change EST.Out.error _ _ = EST.Out.ok _ _ at h
    cases h
  | read table key =>
    unfold verifyRead at h
    change EST.bind _ _ w = .ok () w' at h
    unfold EST.bind at h
    split at h
    · rename_i result wm he
      cases ht : PostgresSnapshot.tableRows schema table result with
      | error e =>
        simp only [ht] at h
        change EST.Out.error _ _ = EST.Out.ok _ _ at h
        cases h
      | ok rows =>
        simp only [ht] at h
        cases rows with
        | nil =>
          cases expected <;> try simp only at h
          all_goals try { change EST.Out.error _ _ = EST.Out.ok _ _ at h; cases h }
          cases h
          exact ⟨table, key, result, [], rfl, he, ht, Or.inl ⟨rfl, rfl⟩⟩
        | cons entry rest =>
          cases rest with
          | cons _ _ =>
            change EST.Out.error _ _ = EST.Out.ok _ _ at h
            cases h
          | nil =>
            rcases entry with ⟨uid, row⟩
            cases expected <;> try simp only at h
            all_goals try { change EST.Out.error _ _ = EST.Out.ok _ _ at h; cases h }
            rename_i expectedRow
            cases expectedRow with
            | none =>
              change EST.Out.error _ _ = EST.Out.ok _ _ at h
              cases h
            | some expectedRow =>
              change (if uid == (Operation.read table key).target && uid.eid == key &&
                row == expectedRow then (pure () : IO Unit) else invalid) wm = .ok () w' at h
              split at h
              · rename_i hc
                simp only [Bool.and_eq_true, beq_iff_eq] at hc
                obtain ⟨⟨hu, _⟩, hr⟩ := hc
                subst uid
                subst row
                cases h
                exact ⟨table, key, result, [((Operation.read table key).target, expectedRow)],
                  rfl, he, ht, Or.inr ⟨expectedRow, rfl, rfl⟩⟩
              · change EST.Out.error _ _ = EST.Out.ok _ _ at h
                cases h
    · cases h

private theorem invalid_error {α : Type} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : (invalid : IO α) w = .error e w') :
    e = IO.userError "PostgreSQL/model disagreement" ∧ w' = w := by
  change EST.Out.error _ _ = EST.Out.error _ _ at h
  cases h
  exact ⟨rfl, rfl⟩

/-- If read matching ends with an error, it stopped at one of these places (exclusive:
`VerifyReadFailed.At.unique`). The operation is not a read: the fixed error,
with no Reader call and the IO state unchanged. Or the operation is a read and result extraction from the same starting
state ended with that error. Or extraction returned a result and matching refused it with the fixed error without any
further IO — and then the result does not restore to rows that match: it is not the case that the restored rows are
empty with absence expected, nor that they are exactly one row with the requested target as primary key and equal to the
expected row (a result that does not restore at all is included). With `verifyRead_success`: once extraction has
returned, matching passes exactly when the result restores to the expected absence or the expected single row. Where a
failed extraction stopped, and the external DB's actual state, are not included in this theorem. -/
theorem verifyRead_error (schema : Authz.Schema) (op : Operation) (expected : Outcome)
    (reader : PostgresResult.Reader) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : verifyRead schema op expected reader w = .error e w') :
    ((∀ table key, op ≠ .read table key) ∧ e = IO.userError "PostgreSQL/model disagreement" ∧ w' = w) ∨
    ∃ table key, op = .read table key ∧
      (PostgresResult.extract schema table reader w = .error e w' ∨
        ∃ result, PostgresResult.extract schema table reader w = .ok result w' ∧
          e = IO.userError "PostgreSQL/model disagreement" ∧
          ∀ rows, PostgresSnapshot.tableRows schema table result = .ok rows →
            ¬((rows = [] ∧ expected = .notFound) ∨
              ∃ row, rows = [(op.target, row)] ∧ expected = .ok (some row))) := by
  cases op with
  | insert _ _ _ | update _ _ _ | delete _ _ =>
    exact .inl ⟨(by intro _ _ hh; cases hh), invalid_error h⟩
  | read table key =>
    refine .inr ⟨table, key, rfl, ?_⟩
    unfold verifyRead at h
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with he | ⟨result, wm, he, h1⟩
    · exact .inl he
    · have key : (e = IO.userError "PostgreSQL/model disagreement" ∧ w' = wm) ∧
          ∀ rows, PostgresSnapshot.tableRows schema table result = .ok rows →
            ¬((rows = [] ∧ expected = .notFound) ∨
              ∃ row, rows = [((Operation.read table key).target, row)] ∧ expected = .ok (some row)) := by
        cases ht : PostgresSnapshot.tableRows schema table result with
        | error err =>
          simp only [ht] at h1
          exact ⟨invalid_error h1, by intro rows hr; cases hr⟩
        | ok rows =>
          simp only [ht] at h1
          rcases rows with _ | ⟨⟨uid, row⟩, _ | _⟩
          · rcases expected with _ | _ | _ | (_ | _) | _
            all_goals first
              | (change EST.Out.ok _ _ = EST.Out.error _ _ at h1; cases h1)
              | exact ⟨invalid_error h1, by intro rows' hr; cases hr; simp⟩
          · rcases expected with _ | _ | _ | (_ | expectedRow) | _
            all_goals first
              | exact ⟨invalid_error h1, by intro rows' hr; cases hr; simp⟩
              | skip
            change (if uid == (Operation.read table key).target && uid.eid == key &&
              row == expectedRow then (pure () : IO Unit) else invalid) wm = .error e w' at h1
            split at h1
            · change EST.Out.ok _ _ = EST.Out.error _ _ at h1
              cases h1
            · rename_i hc
              refine ⟨invalid_error h1, ?_⟩
              intro rows' hr hm
              cases hr
              rcases hm with ⟨hn, _⟩ | ⟨row', hrows, hexp⟩
              · cases hn
              · cases hrows
                cases hexp
                exact hc (by simp [Operation.target])
          · exact ⟨invalid_error h1, by intro rows' hr; cases hr; simp⟩
      obtain ⟨⟨rfl, rfl⟩, hn⟩ := key
      exact .inr ⟨result, he, rfl, hn⟩

/-- The pure plan before SQL execution. The Store and SQL results are not added to the response. -/
structure Plan where
  commands : List (Authz.Issued × PostgresSql.Command)
  response : Http.Response

/-- Pre-checks all operations, preserving the order of issued. -/
def planCommands (schema : Authz.Schema) (shape : PostgresShape.Shape) :
    List Authz.Issued → Except String (List (Authz.Issued × PostgresSql.Command))
  | [] => .ok []
  | issued :: rest => do
    PostgresShape.validateOperation shape issued.store issued.op
    let command ← PostgresSql.operation schema issued.op
    let tail ← planCommands schema shape rest
    return (issued, command) :: tail

/-- The planner of the reference path (`process`); the staged path plans each stage with `planCommands`. No SQL
    is issued until all checks succeed. -/
def prepare (app : App) (shape : PostgresShape.Shape) (store : Store)
    (request : AuthenticatedRequest) : Except String Plan := do
  PostgresShape.validateSchema shape app.schema
  PostgresShape.validateStore shape store
  let run := handleRequest app store request
  let commands ← planCommands app.schema shape run.issued
  return ⟨commands, run.result⟩

/-- A successful SQL plan keeps the model's issued list without dropping, adding or reordering. -/
theorem planCommands_issued (schema : Authz.Schema) (shape : PostgresShape.Shape)
    (issued : List Authz.Issued) (commands : List (Authz.Issued × PostgresSql.Command))
    (h : planCommands schema shape issued = .ok commands) :
    commands.map Prod.fst = issued := by
  induction issued generalizing commands with
  | nil => simp [planCommands] at h; subst commands; rfl
  | cons i rest ih =>
    simp only [planCommands] at h
    cases hv : PostgresShape.validateOperation shape i.store i.op <;> simp [hv, bind, Except.bind, pure, Except.pure] at h
    cases hc : PostgresSql.operation schema i.op <;> simp [hc] at h
    cases ht : planCommands schema shape rest <;> simp [ht] at h
    subst commands
    simp [ih _ ht]

/-- Each SQL command of a successful plan is the successful SQL-generation value of the corresponding operation, and it
has also passed the shape check against the Store just before that operation. Nothing is said about the semantics of the
SQL strings. -/
theorem planCommands_compiled (schema : Authz.Schema) (shape : PostgresShape.Shape)
    (issued : List Authz.Issued) (commands : List (Authz.Issued × PostgresSql.Command))
    (h : planCommands schema shape issued = .ok commands) :
    ∀ i command, (i, command) ∈ commands →
      PostgresShape.validateOperation shape i.store i.op = .ok () ∧
      PostgresSql.operation schema i.op = .ok command := by
  induction issued generalizing commands with
  | nil => simp [planCommands] at h; subst commands; simp
  | cons i rest ih =>
    simp only [planCommands] at h
    cases hv : PostgresShape.validateOperation shape i.store i.op <;>
      simp [hv, bind, Except.bind, pure, Except.pure] at h
    cases hc : PostgresSql.operation schema i.op <;> simp [hc] at h
    cases ht : planCommands schema shape rest <;> simp [ht] at h
    subst commands
    intro j command hm
    rcases List.mem_cons.mp hm with he | hm
    · cases he
      exact ⟨hv, hc⟩
    · exact ih _ ht j command hm

/-- When planning on the real connection succeeds, the response is exactly the model response, and the list of
operations passed to SQL is exactly the model's issued list. The snapshot used for the authorization decision and the
SQL results are never put directly into the response. -/
theorem prepare_model (app : App) (shape : PostgresShape.Shape) (store : Store)
    (request : AuthenticatedRequest) (plan : Plan)
    (h : prepare app shape store request = .ok plan) :
    plan.response = (handleRequest app store request).result ∧
    plan.commands.map Prod.fst = (handleRequest app store request).issued := by
  simp only [prepare] at h
  cases hs : PostgresShape.validateSchema shape app.schema <;> simp [hs, bind, Except.bind, pure, Except.pure] at h
  cases hv : PostgresShape.validateStore shape store <;> simp [hv] at h
  cases hc : planCommands app.schema shape (handleRequest app store request).issued <;> simp [hc] at h
  subst plan
  exact ⟨rfl, planCommands_issued _ _ _ _ hc⟩

/-- In a successful real-connection plan, what SQL executes is authorized for the principal of the same request, and the
response can be reproduced by a replayer that does not receive the Store. Each row passed to the continuation is the
target row, in the Store just before it, of an authorized read in this plan. The correctness of SQL/FFI/COMMIT/HTTP
transport is not included. -/
theorem prepare_read_safety (app : App) (shape : PostgresShape.Shape) (store : Store)
    (request : AuthenticatedRequest) (plan : Plan)
    (h : prepare app shape store request = .ok plan) :
    ReadSafety.replayRequest app request (ReadSafety.requestOutcomes app store request) = some plan.response ∧
    (∀ i ∈ plan.commands.map Prod.fst,
      i.principal = request.principal ∧ Authz.Authorized app.schema app.policies i) ∧
    (∀ row, Outcome.ok (some row) ∈ ReadSafety.requestOutcomes app store request →
      ∃ i ∈ plan.commands.map Prod.fst,
        i.principal = request.principal ∧ Authz.Authorized app.schema app.policies i ∧
        ∃ table key, i.op = .read table key ∧ i.store.find? table key = some row) := by
  obtain ⟨hr, hi⟩ := prepare_model app shape store request plan h
  rw [hr, hi]
  exact ⟨(ReadSafety.handleRequest_read_safety app store request).1,
    fun i hi => let ⟨hp, _, ha⟩ := handleRequest_authorized app store request i hi; ⟨hp, ha⟩,
    (ReadSafety.handleRequest_read_safety app store request).2⟩

/-- Each SQL command of a successful real-connection plan corresponds to a model operation authorized for the principal
of the same request, and SQL generation and the shape check for that operation succeeded. The semantics of the SQL
generator and the correctness of external execution, COMMIT and HTTP transport are not included. -/
theorem prepare_sql_authorized (app : App) (shape : PostgresShape.Shape) (store : Store)
    (request : AuthenticatedRequest) (plan : Plan)
    (h : prepare app shape store request = .ok plan) :
    ∀ i command, (i, command) ∈ plan.commands →
      i.principal = request.principal ∧ Authz.Authorized app.schema app.policies i ∧
      PostgresShape.validateOperation shape i.store i.op = .ok () ∧
      PostgresSql.operation app.schema i.op = .ok command := by
  have compiled : ∀ i command, (i, command) ∈ plan.commands →
      PostgresShape.validateOperation shape i.store i.op = .ok () ∧
      PostgresSql.operation app.schema i.op = .ok command := by
    simp only [prepare] at h
    cases hs : PostgresShape.validateSchema shape app.schema <;>
      simp [hs, bind, Except.bind, pure, Except.pure] at h
    cases hv : PostgresShape.validateStore shape store <;> simp [hv] at h
    cases hc : planCommands app.schema shape (handleRequest app store request).issued <;>
      simp [hc] at h
    subst plan
    exact planCommands_compiled _ _ _ _ hc
  intro i command hm
  have hi : i ∈ plan.commands.map Prod.fst := List.mem_map.mpr ⟨(i, command), hm, rfl⟩
  obtain ⟨hp, ha⟩ := (prepare_read_safety app shape store request plan h).2.1 i hi
  exact ⟨hp, ha, compiled i command hm⟩

/-- Runs only inside the snapshot's transaction. The checked SQL results are discarded; the response is the planned
model response, exposed after the outer COMMIT. -/
def process (app : App) (shape : PostgresShape.Shape) (store : Store) (request : AuthenticatedRequest)
    (driver : Driver) : IO Http.Response := do
  let .ok plan := prepare app shape store request | invalid
  for (issued, command) in plan.commands do
    let expected := (issued.store.apply issued.op).2
    match issued.op with
    | .read _ _ => verifyRead app.schema issued.op expected (← driver.read command)
    | _ => PostgresWrite.verify issued.op expected (← driver.write command)
  return plan.response

/-- One SQL call and the matching of its result, with consecutive IO states. This states only Lean return values; the
meaning of the external SQL remains under Assumption 1. -/
def Checked (schema : Authz.Schema) (driver : Driver) (issued : Authz.Issued)
    (command : PostgresSql.Command) (w w' : Void IO.RealWorld) : Prop :=
  let expected := (issued.store.apply issued.op).2
  match issued.op with
  | .read _ _ => ∃ reader wm,
      driver.read command w = .ok reader wm ∧
      verifyRead schema issued.op expected reader wm = .ok () w'
  | _ => ∃ reader wm,
      driver.write command w = .ok reader wm ∧
      PostgresWrite.verify issued.op expected reader wm = .ok () w'

/-- Every planned command is executed in list order and passes matching. -/
inductive Executes (schema : Authz.Schema) (driver : Driver) :
    List (Authz.Issued × PostgresSql.Command) → Void IO.RealWorld → Void IO.RealWorld → Prop where
  | nil (w) : Executes schema driver [] w w
  | cons {issued command commands w wm w'} :
      Checked schema driver issued command w wm →
      Executes schema driver commands wm w' →
      Executes schema driver ((issued, command) :: commands) w w'

/-- One SQL call followed by an extraction that exactly matches Store.apply. For read matching, extracts the Reader
calls and the per-tag decoding of either row absence or exactly one expected target row. For write matching, returns the
expected Outcome containing no row and extracts the successful Reader calls. The final state is the extraction's state.
-/
def Extracted (schema : Authz.Schema) (driver : Driver) (issued : Authz.Issued)
    (command : PostgresSql.Command) (w w' : Void IO.RealWorld) : Prop :=
  let expected := (issued.store.apply issued.op).2
  match issued.op with
  | .read table _ => ∃ reader wm result rows,
      driver.read command w = .ok reader wm ∧
      PostgresResult.extract schema table reader wm = .ok result w' ∧
      PostgresSnapshot.tableRows schema table result = .ok rows ∧
      ((rows = [] ∧ expected = .notFound) ∨
        ∃ row, rows = [(issued.op.target, row)] ∧ expected = .ok (some row)) ∧
      (∃ count w1 w2 w3 wc,
        reader.status wm = .ok .tuplesOk w1 ∧
        reader.rowCount w1 = .ok count w2 ∧
        reader.columnCount w2 = .ok (Int.ofNat result.columns.length) w3 ∧
        0 ≤ count ∧ PostgresResult.Metadata reader result.columns.zipIdx w3 wc ∧
        PostgresResult.Rows reader (List.range result.columns.length)
          (List.range count.toNat) result.rows wc w' ∧
        result.rows.length = count.toNat ∧
        (∀ row ∈ result.rows, row.length = result.columns.length)) ∧
      (∃ columns,
        (schema.tables.find? (fun entry => entry.1 == table)).map Prod.snd = some columns ∧
        result.columns = "_nyxis_id" :: columns ∧
        List.Forall₂ (PostgresSnapshot.ValueRow table columns) result.rows rows)
  | _ => ∃ reader wm,
      driver.write command w = .ok reader wm ∧
      PostgresWrite.extract issued.op reader wm = .ok expected w' ∧
      (expected = .ok none ∨ expected = .conflict ∨ expected = .notFound) ∧
      ∃ tagStart count w1 w2 w3 w4,
        (match issued.op with
          | .insert _ _ _ => tagStart = "INSERT 0 "
          | .update _ _ _ => tagStart = "UPDATE "
          | .delete _ _ => tagStart = "DELETE "
          | .read _ _ => False) ∧
        reader.status wm = .ok .commandOk w1 ∧
        reader.rows w1 = .ok 0 w2 ∧ reader.columns w2 = .ok 0 w3 ∧
        reader.affected w3 = .ok count w4 ∧
        reader.tag w4 = .ok (tagStart ++ count) w' ∧
        (count = "0" ∨ count = "1") ∧
        expected = (if count = "1" then .ok none else
          match issued.op with
          | .insert _ _ _ => .conflict
          | .update _ _ _ | .delete _ _ | .read _ _ => .notFound)

/-- The result of each Driver call has an extraction result matching the expected value of Store.apply just before it.
For a read, the same Reader's status → row count → column count → projection metadata → NULL/value/UTF-8 byte-length
fetches of all cells are consecutive, preserving the row and column counts. All rows of the same result satisfy
ValueRow's per-tag JSON decoding relation, and are either absent or exactly one expected row with the target primary
key. A write is one of: success without rows, conflict, or absent. The write's status → row count → column count →
affected count → tag fetches are consecutive, and commandOk, zero rows and columns, a canonical count of 0/1, the
per-operation tag and the expected Outcome correspond. The state after matching remains the state at the end of
extraction. The external DB's actual state and SQL semantics are not included. -/
theorem Checked.extracted (schema : Authz.Schema) (driver : Driver)
    (issued : Authz.Issued) (command : PostgresSql.Command) (w w' : Void IO.RealWorld)
    (h : Checked schema driver issued command w w') :
    Extracted schema driver issued command w w' := by
  cases hop : issued.op <;> simp only [Checked, hop] at h
  all_goals obtain ⟨reader, wm, hr, hv⟩ := h
  all_goals simp only [Extracted, hop]
  case read table key =>
    obtain ⟨t, k, result, rows, he, hx, ht, ha⟩ :=
      verifyRead_success schema (.read table key) _ reader wm w' hv
    cases he
    exact ⟨reader, wm, result, rows, hr, hx, ht, ha,
      PostgresResult.extract_cells schema table reader result wm w' hx,
      PostgresSnapshot.tableRows_values schema table result rows ht⟩
  all_goals
    obtain ⟨hx, ha⟩ := PostgresWrite.verify_success _ _ reader wm w' hv
    exact ⟨reader, wm, hr, hx, ha, PostgresWrite.extract_success _ _ _ _ _ hx⟩

/-- For every command, extraction in execution order and an exact match with the model. -/
inductive Extracts (schema : Authz.Schema) (driver : Driver) :
    List (Authz.Issued × PostgresSql.Command) → Void IO.RealWorld → Void IO.RealWorld → Prop where
  | nil (w) : Extracts schema driver [] w w
  | cons {issued command commands w wm w'} :
      Extracted schema driver issued command w wm →
      Extracts schema driver commands wm w' →
      Extracts schema driver ((issued, command) :: commands) w w'

/-- From the successful execution/matching sequence in plan order, obtains the extraction-match sequence with the same
SQL list and the same start/end IO states. The IO states of adjacent SQL statements are also consecutive, and no
operation is dropped or added. -/
theorem Executes.extracts (schema : Authz.Schema) (driver : Driver)
    (commands : List (Authz.Issued × PostgresSql.Command)) (w w' : Void IO.RealWorld)
    (h : Executes schema driver commands w w') :
    Extracts schema driver commands w w' := by
  induction h with
  | nil w => exact .nil w
  | cons hc _ ih => exact .cons (Checked.extracted schema driver _ _ _ _ hc) ih

private def commandStep (schema : Authz.Schema) (driver : Driver)
    (entry : Authz.Issued × PostgresSql.Command) (_ : PUnit) : IO (ForInStep PUnit) := do
  let (issued, command) := entry
  let expected := (issued.store.apply issued.op).2
  match issued.op with
  | .read _ _ => verifyRead schema issued.op expected (← driver.read command)
  | _ => PostgresWrite.verify issued.op expected (← driver.write command)
  return .yield ()

private theorem commandStep_success (schema : Authz.Schema) (driver : Driver)
    (issued : Authz.Issued) (command : PostgresSql.Command)
    (w w' : Void IO.RealWorld) (step : ForInStep PUnit)
    (h : commandStep schema driver (issued, command) () w = .ok step w') :
    step = .yield () ∧ Checked schema driver issued command w w' := by
  unfold commandStep at h
  cases hop : issued.op <;> simp only [hop] at h <;>
    change EST.bind _ _ w = .ok step w' at h <;>
    unfold EST.bind at h <;> split at h
  all_goals try { cases h }
  all_goals
    rename_i reader wm hr
    change EST.bind _ (fun _ => EST.pure (ForInStep.yield ())) wm = .ok step w' at h
    unfold EST.bind at h
    split at h
    · rename_i u wn hv
      cases u
      change EST.Out.ok (ForInStep.yield ()) wn = EST.Out.ok step w' at h
      cases h
      refine ⟨rfl, ?_⟩
      simp only [Checked, hop]
      exact ⟨reader, wm, hr, hv⟩
    · cases h

private theorem commands_success (schema : Authz.Schema) (driver : Driver)
    (commands : List (Authz.Issued × PostgresSql.Command))
    (w w' : Void IO.RealWorld)
    (h : forIn commands () (commandStep schema driver) w = .ok () w') :
    Executes schema driver commands w w' := by
  induction commands generalizing w with
  | nil =>
    change EST.Out.ok () w = EST.Out.ok () w' at h
    cases h
    exact .nil _
  | cons entry rest ih =>
    rw [List.forIn_cons] at h
    change EST.bind _ _ w = .ok () w' at h
    unfold EST.bind at h
    split at h
    · rename_i step wm hs
      obtain ⟨he, hc⟩ := commandStep_success schema driver entry.1 entry.2 w wm step hs
      subst step
      exact .cons hc (ih wm h)
    · cases h

/-- If the real process terminates normally, the up-front plan of all SQL succeeded, and in plan order each Driver call
and the matching of its result against the Outcome of Store.apply just before it succeeded. The first call starts from
the state at the start of process, and the IO states of adjacent stages agree. The returned response is the plan's
response, and SQL results are not added to it. The matcher internals, SQL semantics, external effects, COMMIT and HTTP
transport are not included. -/
theorem process_success (app : App) (shape : PostgresShape.Shape) (store : Store)
    (request : AuthenticatedRequest) (driver : Driver)
    (w w' : Void IO.RealWorld) (response : Http.Response)
    (h : process app shape store request driver w = .ok response w') :
    ∃ plan, prepare app shape store request = .ok plan ∧
      Executes app.schema driver plan.commands w w' ∧ response = plan.response := by
  unfold process at h
  cases hp : prepare app shape store request with
  | error e =>
    simp only [hp] at h
    change EST.Out.error _ _ = EST.Out.ok _ _ at h
    cases h
  | ok plan =>
    simp only [hp] at h
    change EST.bind (forIn plan.commands () (commandStep app.schema driver))
      (fun _ => EST.pure plan.response) w = .ok response w' at h
    unfold EST.bind EST.pure at h
    split at h
    · rename_i u wm hs
      cases u
      cases h
      exact ⟨plan, rfl, commands_success app.schema driver plan.commands w w' hs, rfl⟩
    · cases h

/-- On normal termination of the real process, every SQL statement in the successfully executed and checked plan is
generated from an operation authorized for the same request principal, and also passes the shape check against the Store
just before it. The return value is the model response for the same Store/request. The meaning of the SQL strings and
the external effects of the FFI are not included. -/
theorem process_sql_authorized (app : App) (shape : PostgresShape.Shape) (store : Store)
    (request : AuthenticatedRequest) (driver : Driver)
    (w w' : Void IO.RealWorld) (response : Http.Response)
    (h : process app shape store request driver w = .ok response w') :
    ∃ plan, prepare app shape store request = .ok plan ∧
      Executes app.schema driver plan.commands w w' ∧
      response = (handleRequest app store request).result ∧
      ∀ i command, (i, command) ∈ plan.commands →
        i.principal = request.principal ∧ Authz.Authorized app.schema app.policies i ∧
        PostgresShape.validateOperation shape i.store i.op = .ok () ∧
        PostgresSql.operation app.schema i.op = .ok command := by
  obtain ⟨plan, hp, he, hr⟩ := process_success app shape store request driver w w' response h
  exact ⟨plan, hp, he, hr.trans (prepare_model app shape store request plan hp).1,
    prepare_sql_authorized app shape store request plan hp⟩

/-- For any Driver and starting IO state, if the actual process terminates normally, planning succeeded and the returned
response is exactly the model response for the same request. This works directly with the definitions of IO
bind/exceptions. FFI and SQL semantics, COMMIT and HTTP transport are not included. -/
theorem process_model (app : App) (shape : PostgresShape.Shape) (store : Store)
    (request : AuthenticatedRequest) (driver : Driver)
    (world world' : Void IO.RealWorld) (response : Http.Response)
    (h : process app shape store request driver world = .ok response world') :
    ∃ plan, prepare app shape store request = .ok plan ∧
      response = plan.response ∧ response = (handleRequest app store request).result := by
  unfold process at h
  cases hp : prepare app shape store request with
  | error e =>
    simp only [hp] at h
    change EST.Out.error _ _ = EST.Out.ok _ _ at h
    cases h
  | ok plan =>
    simp only [hp] at h
    change (EST.bind _ (fun _ => EST.pure plan.response)) world = .ok response world' at h
    unfold EST.bind EST.pure at h
    split at h
    · cases h
      exact ⟨plan, rfl, rfl, (prepare_model app shape store request plan hp).1⟩
    · cases h

/-- For the same App/authenticated request, if the model result lists passed to the continuation are equal and two
actual process runs terminate normally, their whole responses (status/body) are equal. The internal Store, shape, Driver
and IO states may each differ. Normal termination and equality of the result lists are hypotheses; availability on SQL
failure and permit/deny invariance are not claimed. -/
theorem process_response_eq_of_outcomes_eq (app : App) (request : AuthenticatedRequest)
    (s₁ s₂ : Store) (shape₁ shape₂ : PostgresShape.Shape) (driver₁ driver₂ : Driver)
    (w₁ w₁' w₂ w₂' : Void IO.RealWorld) (r₁ r₂ : Http.Response)
    (h₁ : process app shape₁ s₁ request driver₁ w₁ = .ok r₁ w₁')
    (h₂ : process app shape₂ s₂ request driver₂ w₂ = .ok r₂ w₂')
    (ho : ReadSafety.requestOutcomes app s₁ request = ReadSafety.requestOutcomes app s₂ request) :
    r₁ = r₂ := by
  obtain ⟨_, _, _, hr₁⟩ := process_model app shape₁ s₁ request driver₁ w₁ w₁' r₁ h₁
  obtain ⟨_, _, _, hr₂⟩ := process_model app shape₂ s₂ request driver₂ w₂ w₂' r₂ h₂
  exact hr₁.trans ((ReadSafety.response_eq_of_outcomes_eq app request s₁ s₂ ho).trans hr₂.symm)

/-- The real DB driver. External effects are dispatched by the record's content: an `async` call is written to the
    outbox on the same connection (the request's transaction) (`Outbox.enqueue`); everything else is sent or issued
    (`ExternalSend.send`). -/
def driver (conn : LeanPq.Handle) (external : ExternalSend.Config := {}) : Driver where
  read := fun command => do
    return PostgresResult.reader (← Postgres.exec conn command.sql command.parameters .tuplesOk)
  write := fun command => do
    return PostgresWrite.reader (← Postgres.exec conn command.sql command.parameters .commandOk)
  external := fun e =>
    match e.payload with
    | .call _ _ _ _ .async => do
      Outbox.enqueue conn e
      pure .none
    | payload => ExternalSend.send external e.generated.id payload

/-- The production driver's `read` terminates normally with a Reader exactly when the checked `Postgres.exec` of the
    command's SQL and parameters with the expected status `tuplesOk` succeeded on that connection between the same
    IO states, and the Reader is `PostgresResult.reader` over that result. Whatever the external configuration, no
    other IO is in `read`. What PostgreSQL did with the SQL is not included. -/
theorem driver_read_ok_iff (conn : LeanPq.Handle) (external : ExternalSend.Config)
    (command : PostgresSql.Command) (w w' : Void IO.RealWorld) (reader : PostgresResult.Reader) :
    (driver conn external).read command w = .ok reader w' ↔
      ∃ result, Postgres.exec conn command.sql command.parameters .tuplesOk w = .ok result w' ∧
        reader = PostgresResult.reader result := by
  constructor
  · intro h
    change EST.bind _ _ w = .ok reader w' at h
    obtain ⟨result, wm, hx, hp⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
    change EST.Out.ok _ wm = EST.Out.ok reader w' at hp
    cases hp
    exact ⟨result, hx, rfl⟩
  · rintro ⟨result, hx, rfl⟩
    change EST.bind _ _ w = .ok _ w'
    exact (IOTrace.bind_ok _ _ _ _ _).mpr ⟨result, w', hx, rfl⟩

/-- The production driver's `read` ends with an error exactly when the checked `Postgres.exec` of that command with
    the expected status `tuplesOk` ended with that error between the same IO states (`Postgres.exec_error_iff` says
    what that failure is). Nothing ran after it. -/
theorem driver_read_error_iff (conn : LeanPq.Handle) (external : ExternalSend.Config)
    (command : PostgresSql.Command) (w w' : Void IO.RealWorld) (e : IO.Error) :
    (driver conn external).read command w = .error e w' ↔
      Postgres.exec conn command.sql command.parameters .tuplesOk w = .error e w' := by
  constructor
  · intro h
    change EST.bind _ _ w = .error e w' at h
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with hx | ⟨result, wm, _, hp⟩
    · exact hx
    · change EST.Out.ok _ _ = EST.Out.error _ _ at hp
      cases hp
  · intro hx
    change EST.bind _ _ w = .error e w'
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hx)

/-- The production driver's `write` terminates normally with a Reader exactly when the checked `Postgres.exec` of the
    command's SQL and parameters with the expected status `commandOk` succeeded on that connection between the same
    IO states, and the Reader is `PostgresWrite.reader` over that result. Whatever the external configuration, no
    other IO is in `write`. What PostgreSQL did with the SQL is not included. -/
theorem driver_write_ok_iff (conn : LeanPq.Handle) (external : ExternalSend.Config)
    (command : PostgresSql.Command) (w w' : Void IO.RealWorld) (reader : PostgresWrite.Reader) :
    (driver conn external).write command w = .ok reader w' ↔
      ∃ result, Postgres.exec conn command.sql command.parameters .commandOk w = .ok result w' ∧
        reader = PostgresWrite.reader result := by
  constructor
  · intro h
    change EST.bind _ _ w = .ok reader w' at h
    obtain ⟨result, wm, hx, hp⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
    change EST.Out.ok _ wm = EST.Out.ok reader w' at hp
    cases hp
    exact ⟨result, hx, rfl⟩
  · rintro ⟨result, hx, rfl⟩
    change EST.bind _ _ w = .ok _ w'
    exact (IOTrace.bind_ok _ _ _ _ _).mpr ⟨result, w', hx, rfl⟩

/-- The production driver's `write` ends with an error exactly when the checked `Postgres.exec` of that command with
    the expected status `commandOk` ended with that error between the same IO states (`Postgres.exec_error_iff` says
    what that failure is). Nothing ran after it. -/
theorem driver_write_error_iff (conn : LeanPq.Handle) (external : ExternalSend.Config)
    (command : PostgresSql.Command) (w w' : Void IO.RealWorld) (e : IO.Error) :
    (driver conn external).write command w = .error e w' ↔
      Postgres.exec conn command.sql command.parameters .commandOk w = .error e w' := by
  constructor
  · intro h
    change EST.bind _ _ w = .error e w' at h
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with hx | ⟨result, wm, _, hp⟩
    · exact hx
    · change EST.Out.ok _ _ = EST.Out.error _ _ at hp
      cases hp
  · intro hx
    change EST.bind _ _ w = .error e w'
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hx)

/-- How the production driver executes a recorded external effect. If `(driver conn external).external e` terminates
    normally, then either the record's payload is an `async` call, the actual `Outbox.enqueue conn e` terminated
    normally between the same IO states (one INSERT on the request's connection; `Outbox.enqueue_success`) and the
    result is `none` — nothing is sent; or the payload is not an `async` call and the actual `ExternalSend.send`, given
    the configuration, the record's generated request ID and the record's payload and nothing else of the record,
    terminated normally with that result between the same IO states (per kind: `ExternalSend.send_upload_success`,
    `send_download_success`, `send_mail_success`, `send_sync_success`). Normal termination is the only premise. What
    the senders hand to curl and what the outside world does are not included. -/
theorem driver_external_success (conn : LeanPq.Handle) (external : ExternalSend.Config) (e : Authz.External)
    (result : Authz.ExternalResult) (w w' : Void IO.RealWorld)
    (h : (driver conn external).external e w = .ok result w') :
    (∃ destination method url body?, e.payload = .call destination method url body? .async ∧
        Outbox.enqueue conn e w = .ok () w' ∧ result = .none) ∨
    ((∀ destination method url body?, e.payload ≠ .call destination method url body? .async) ∧
        ExternalSend.send external e.generated.id e.payload w = .ok result w') := by
  simp only [driver] at h
  rcases hp : e.payload with o | o | ⟨r, s, b⟩ | ⟨destination, method, url, body?, mode⟩
  · simp only [hp] at h; exact .inr ⟨(fun _ _ _ _ hne => by cases hne), h⟩
  · simp only [hp] at h; exact .inr ⟨(fun _ _ _ _ hne => by cases hne), h⟩
  · simp only [hp] at h; exact .inr ⟨(fun _ _ _ _ hne => by cases hne), h⟩
  · cases mode with
    | sync timeout response =>
      simp only [hp] at h; exact .inr ⟨(fun _ _ _ _ hne => by cases hne), h⟩
    | async =>
      simp only [hp] at h
      obtain ⟨u, wm, henq, hrest⟩ := (IOTrace.bind_ok _ _ w w' _).mp h
      change EST.Out.ok Authz.ExternalResult.none wm = _ at hrest
      cases hrest
      exact .inl ⟨destination, method, url, body?, rfl, henq, rfl⟩

/-- How the production driver fails on a recorded external effect. If `(driver conn external).external e` ends with an
    error, then either the record's payload is an `async` call and the actual `Outbox.enqueue conn e` ended with that
    error between the same IO states (its one INSERT on the request's connection failed; `Outbox.enqueue_error`) —
    nothing was sent; or the payload is not an `async` call and the actual `ExternalSend.send`, given the
    configuration, the record's generated request ID and the record's payload and nothing else of the record, ended
    with that error between the same IO states (per kind: `ExternalSend.send_upload_error`, `send_download_error`,
    `send_mail_error`, `send_sync_error`). The driver did nothing else. That it ended with an error is the only
    premise. What the senders had handed to curl before failing and what the outside world did with it are not
    included. -/
theorem driver_external_error (conn : LeanPq.Handle) (external : ExternalSend.Config) (e : Authz.External)
    (err : IO.Error) (w w' : Void IO.RealWorld)
    (h : (driver conn external).external e w = .error err w') :
    (∃ destination method url body?, e.payload = .call destination method url body? .async ∧
        Outbox.enqueue conn e w = .error err w') ∨
    ((∀ destination method url body?, e.payload ≠ .call destination method url body? .async) ∧
        ExternalSend.send external e.generated.id e.payload w = .error err w') := by
  simp only [driver] at h
  rcases hp : e.payload with o | o | ⟨r, s, b⟩ | ⟨destination, method, url, body?, mode⟩
  · simp only [hp] at h; exact .inr ⟨(fun _ _ _ _ hne => by cases hne), h⟩
  · simp only [hp] at h; exact .inr ⟨(fun _ _ _ _ hne => by cases hne), h⟩
  · simp only [hp] at h; exact .inr ⟨(fun _ _ _ _ hne => by cases hne), h⟩
  · cases mode with
    | sync timeout response =>
      simp only [hp] at h; exact .inr ⟨(fun _ _ _ _ hne => by cases hne), h⟩
    | async =>
      simp only [hp] at h
      rcases (IOTrace.bind_error _ _ _ _ _).mp h with henq | ⟨u, wm, henq, hrest⟩
      · exact .inl ⟨destination, method, url, body?, rfl, henq⟩
      · change EST.Out.ok _ _ = EST.Out.error _ _ at hrest
        cases hrest

/-- A new connection. Returns only the filtered handler response, after a checked COMMIT. Authentication is the
responsibility of a separate part of the core; a principal chosen by the handler is not accepted.
-/
def handle (conninfo : String) (app : App) (shape : PostgresShape.Shape) (request : AuthenticatedRequest) : IO Http.Response := do
  let .ok () := PostgresShape.validateSchema shape app.schema | invalid
  PostgresLoad.withSnapshot conninfo app.schema fun conn store =>
    process app shape store request (driver conn)

/-- If the real handle terminates normally, there are a connection, a Store and IO states such that collect returned
that Store and process terminated normally with the same response from the state collect left; these states and the
connection are not tied to the run here (`handle_cells_read_safety` ties them). The returned response is exactly the
model response on that Store. The response can be
reproduced by a result-list replayer that does not receive the Store, each operation in the plan is authorized for the
request principal, and each successful single-row read result (`Outcome.ok (some row)`) passed to the continuation
comes from the target row of an authorized read in the plan.
The order BEGIN/collect/process/COMMIT is shown separately by withSnapshot_success. Nothing is claimed about the
external effects of SQL/FFI, agreement between the fetched Store and the real DB, or HTTP transport. -/
theorem handle_read_safety (conninfo : String) (app : App) (shape : PostgresShape.Shape)
    (request : AuthenticatedRequest) (w w' : Void IO.RealWorld) (response : Http.Response)
    (h : handle conninfo app shape request w = .ok response w') :
    ∃ conn store wa wb wc plan,
      PostgresLoad.collect app.schema (PostgresLoad.driver conn) wa = .ok store wb ∧
      process app shape store request (driver conn) wb = .ok response wc ∧
      prepare app shape store request = .ok plan ∧
      response = (handleRequest app store request).result ∧
      ReadSafety.replayRequest app request (ReadSafety.requestOutcomes app store request) = some response ∧
      (∀ i ∈ plan.commands.map Prod.fst,
        i.principal = request.principal ∧ Authz.Authorized app.schema app.policies i) ∧
      (∀ row, Outcome.ok (some row) ∈ ReadSafety.requestOutcomes app store request →
        ∃ i ∈ plan.commands.map Prod.fst,
          i.principal = request.principal ∧ Authz.Authorized app.schema app.policies i ∧
          ∃ table key, i.op = .read table key ∧ i.store.find? table key = some row) := by
  unfold handle at h
  cases hv : PostgresShape.validateSchema shape app.schema with
  | error e =>
    simp only [hv] at h
    change EST.Out.error _ _ = EST.Out.ok _ _ at h
    cases h
  | ok u =>
    cases u
    simp only [hv] at h
    obtain ⟨conn, store, _, _, _, wa, wb, wc, _, _, _, _, _, _, hcollect, hp, _, _, _⟩ :=
      PostgresLoad.withSnapshot_success conninfo app.schema _ w w' response h
    obtain ⟨plan, hplan, hr, hmodel⟩ := process_model app shape store request (driver conn) wb wc response hp
    obtain ⟨hreplay, ha, hrow⟩ := prepare_read_safety app shape store request plan hplan
    exact ⟨conn, store, wa, wb, wc, plan, hcollect, hp, hplan, hmodel,
      by simpa [← hr] using hreplay, ha, hrow⟩

/-- If the real handle terminates normally, everything from the new connection through idle, BEGIN/inTransaction,
up-front generation of all SELECTs and the real Reader's metadata and NULL/value/byte-length fetches, Store restoration,
process on the same Store, the health check, and COMMIT/idle succeeds in consecutive IO states. All rows of the same
extraction results satisfy the per-tag JSON decoding relation, and their Map.make is the model's input Store. The
response equals the model response on that Store and can be reproduced by a result-list replayer without the Store. Each
Driver call in plan order and its matching against the expected result of Store.apply just before it succeed in
consecutive IO states from the start to the end of process. Each SQL statement's extraction result is, for a read,
either absent or exactly one expected row with the target primary key, and for a write, exactly the expected Outcome.
The state after matching remains the state at the end of extraction, and this extraction-match sequence also has the
same order and IO states. For each read, the same Reader's status → row count → column count → projection metadata → all
cell fetches are consecutive, and NULL/value/UTF-8 byte length and the row and column counts correspond. All rows of the
same result have ValueRow's per-tag JSON decoding relation, tied all the way to the match with the expected row above.
For each write, the same Reader's status → row count → column count → affected count → tag fetches are consecutive, and
commandOk, zero rows and columns, a canonical count of 0/1 and the per-operation tag correspond to the expected Outcome.
Each SQL statement of the same plan is generated from an operation authorized for the request principal, and the
operation's shape check also succeeds. Each successful single-row read result (`Outcome.ok (some row)`) comes from the
row that an authorized read in that plan points to in the model Store just before it. Agreement with Map lookup, SQL
semantics, the external DB's actual state/persistence, FFI and HTTP transport is not included.
Determining the request
principal from the JWT is the responsibility of a separate connection boundary. -/
theorem handle_cells_read_safety (conninfo : String) (app : App) (shape : PostgresShape.Shape)
    (request : AuthenticatedRequest) (w w' : Void IO.RealWorld) (response : Http.Response)
    (h : handle conninfo app shape request w = .ok response w') :
    ∃ conn store wc w₀ w₁ w₂ w₃ w₄ w₅ w₆ commands results rows plan,
      PostgresShape.validateSchema shape app.schema = .ok () ∧
      Postgres.connect conninfo w = .ok conn wc ∧
      (Postgres.driver conn).status wc = .ok .idle w₀ ∧
      (Postgres.driver conn).command "BEGIN ISOLATION LEVEL SERIALIZABLE" w₀ = .ok "BEGIN" w₁ ∧
      (Postgres.driver conn).status w₁ = .ok .inTransaction w₂ ∧
      PostgresLoad.collect app.schema (PostgresLoad.driver conn) w₂ = .ok store w₃ ∧
      (app.schema.tables.map Prod.fst).eraseDups = app.schema.tables.map Prod.fst ∧
      List.Forall₂ (fun table entry => entry.1 = table ∧
        PostgresSql.selectTable app.schema table = .ok entry.2)
        (app.schema.tables.map Prod.fst) commands ∧
      PostgresLoad.SelectCells app.schema (PostgresLoad.driver conn) commands results w₂ w₃ ∧
      PostgresSnapshot.restore app.schema results = .ok store ∧
      List.Forall₂ (fun entry decoded => ∃ columns,
        (app.schema.tables.find? (fun table => table.1 == entry.1)).map Prod.snd = some columns ∧
        entry.2.columns = "_nyxis_id" :: columns ∧
        List.Forall₂ (PostgresSnapshot.ValueRow entry.1 columns) entry.2.rows decoded)
        results rows ∧
      store = Cedar.Data.Map.make rows.flatten ∧
      process app shape store request (driver conn) w₃ = .ok response w₄ ∧
      (Postgres.driver conn).status w₄ = .ok .inTransaction w₅ ∧
      (Postgres.driver conn).command "COMMIT" w₅ = .ok "COMMIT" w₆ ∧
      (Postgres.driver conn).status w₆ = .ok .idle w' ∧
      prepare app shape store request = .ok plan ∧
      Executes app.schema (driver conn) plan.commands w₃ w₄ ∧
      Extracts app.schema (driver conn) plan.commands w₃ w₄ ∧
      (∀ i command, (i, command) ∈ plan.commands →
        i.principal = request.principal ∧ Authz.Authorized app.schema app.policies i ∧
        PostgresShape.validateOperation shape i.store i.op = .ok () ∧
        PostgresSql.operation app.schema i.op = .ok command) ∧
      response = (handleRequest app store request).result ∧
      ReadSafety.replayRequest app request (ReadSafety.requestOutcomes app store request) = some response ∧
      (∀ i ∈ plan.commands.map Prod.fst,
        i.principal = request.principal ∧ Authz.Authorized app.schema app.policies i) ∧
      (∀ row, Outcome.ok (some row) ∈ ReadSafety.requestOutcomes app store request →
        ∃ i ∈ plan.commands.map Prod.fst,
          i.principal = request.principal ∧ Authz.Authorized app.schema app.policies i ∧
          ∃ table key, i.op = .read table key ∧ i.store.find? table key = some row) := by
  unfold handle at h
  cases hv : PostgresShape.validateSchema shape app.schema with
  | error e =>
    simp only [hv] at h
    change EST.Out.error _ _ = EST.Out.ok _ _ at h
    cases h
  | ok u =>
    cases u
    simp only [hv] at h
    obtain ⟨conn, store, wc, w₀, w₁, w₂, w₃, w₄, w₅, w₆,
      hc, hi, hb, hs, hcollect, hp, hh, hm, he⟩ :=
      PostgresLoad.withSnapshot_success conninfo app.schema _ w w' response h
    obtain ⟨distinct, commands, results, rows, compiled, selected, restored, related, constructed⟩ :=
      PostgresLoad.collect_cells_values app.schema (PostgresLoad.driver conn) w₂ w₃ store hcollect
    obtain ⟨plan, hplan, hexec, hmodel, hsql⟩ :=
      process_sql_authorized app shape store request (driver conn) w₃ w₄ response hp
    have hr := (prepare_model app shape store request plan hplan).1
    obtain ⟨hreplay, ha, hrow⟩ := prepare_read_safety app shape store request plan hplan
    exact ⟨conn, store, wc, w₀, w₁, w₂, w₃, w₄, w₅, w₆, commands, results, rows, plan,
      rfl, hc, hi, hb, hs, hcollect, distinct, compiled, selected, restored, related, constructed,
      hp, hh, hm, he, hplan, hexec, Executes.extracts _ _ _ _ _ hexec, hsql, hmodel, by simpa only [hr, ← hmodel] using hreplay, ha, hrow⟩

/-! ## Staged execution (point lookups)

`handle` fetches all tables, then computes `handleRequest` purely and replays the issued operations to SQL. The
per-request cost is proportional to the size of the whole DB. `handleStaged`, for each handler action call:

1. Fetches by point lookups (core-generated SELECTs only, `runStaged_confined`; that each is needed is not
   stated) and assembles the partial fetch `Known`
   (`PostgresMaterials.load`; for a list, the rows of the target table that match the query filters; also the rows seen
   by constraint decisions — rows with the same values for a uniqueness tuple, referenced rows, and rows referencing the
   rows removed by a delete).
2. Checks the shape of the fetched rows (`PostgresShape.validateStore`), and checks with the executable checks
   `Authz.coversStep` and `Authz.coversFilters` that the fetch covers the decision materials and recorded every filter
   the decision looks at (if either fails, the whole request is closed).
3. Makes the authorization layer's decision `Authz.step` using only the fetched rows, pre-checks the issued operations
   (`planCommands`), replays them to SQL, and matches them against the expected values from the preceding state (the
   fetched rows) (the same `verifyRead` / `PostgresWrite.verify` as `handle`).
4. If the decision recorded an external effect (issuing a signed URL for an attachment, sending mail, an external API
   call), then for that record only, asks Storage to issue, sends the mail, calls the external API, or writes an `async`
   call to the outbox in the same transaction (`Driver.external`; failure is an exception and the whole request becomes
   503 (the fixed 502 for a `sync` response that did not match its declared type), and one ROLLBACK is attempted).
5. Continues the handler with the decision's result (for an external effect, together with the issuance result).

No `Store` of all tables exists in Lean. `StagedRun` is the record of normal termination (each stage's fetch, checks,
decision, execution and issuance), and `Chain` states that each stage's fetch is consistent with the whole state at that
point (the state after applying the operations of the preceding stages) (derived by `StagedRun.chain` from the per-SELECT
premise `Snapshots`, which holds the Assumption 1 trust that "the results of point lookups are the DB's current rows");
from both, `StagedRun.model` derives with
`Authz.step_eq_of_fetched` that the response, the issued list (principal, action, operation) and the external-effect
records (principal, generated values, action, target, proposed values, content: `Authz.External.view`) match
`runHandler` (and hence `handleRequest`). That
the fetch asked for every filter the decision looks at is not part of that trust: it is checked at each stage
(`Authz.coversFilters`) and recorded in `StagedRun`. `Chain` itself is derived by `StagedRun.chain` from the
per-SELECT premise `Snapshots` (each successful core-generated SELECT of a stage decodes to the rows of that stage's
snapshot), so the trust about the fetches is reduced to the individual SELECTs; how the record is assembled from them
is proved (`PostgresMaterials.load_consistent`).
`StagedRun.sql` and `StagedRun.external` state, without trust, that each executed SQL statement (`commands`; this
excludes the INSERT written to the outbox inside `Driver.external`) and each requested issuance, send and outbox record
is authorized on the state it holds, built from the fetched rows (`StagedRun.issued`, `StagedRun.external_fetched`).
Starting a scheduled job (`AuthenticatedRequest.job`) also flows through the
same path (`App.handlerOf` selects the scheduled job). -/

open Nyxis.Materials (Known)

/-- If there is an external-effect record, performs the issuance/send (for an `async` call, the write to the outbox) for
    that record only (one call has at most one record). If there is no record, does nothing and has no result. -/
def sendExternal (driver : Driver) : List Authz.External → IO Authz.ExternalResult
  | [] => pure .none
  | e :: _ => driver.external e

/-- A failed `sendExternal` is a failure of the one `Driver.external` call for the first record: with no record
    `sendExternal` does not fail, and no record after the first is touched. The `send` constructor of `StagedFailure`
    holds this conclusion next to the failed `sendExternal` equation (`runStaged_error` fills it). -/
theorem sendExternal_error (driver : Driver) (externals : List Authz.External) (err : IO.Error)
    (w w' : Void IO.RealWorld) (h : sendExternal driver externals w = .error err w') :
    ∃ x rest, externals = x :: rest ∧ driver.external x w = .error err w' := by
  cases externals with
  | nil =>
    change EST.Out.ok _ _ = EST.Out.error _ _ at h
    cases h
  | cons x rest => exact ⟨x, rest, rfl, h⟩

/-- What the issuance/send stage of a failed request did under the production driver (`sendExternal_error` followed by
    `driver_external_error`): there was a record, and for the first record only, either it is an `async` call and its
    one INSERT into the outbox on the request's connection failed (`Outbox.enqueue_error`; nothing was sent), or it is
    not and the actual `ExternalSend.send` for that record's request ID and payload failed. Which sender that reached
    and where it stopped are `ExternalSend.send_upload_error` / `send_download_error` / `send_mail_error` /
    `send_sync_error` and `StorageSign.sign_error` / `MailSend.send_error` / `CallSend.call_error`: an unconfigured
    kind or a failed check stops before curl is started, and curl is started at most once. Not included: what curl had
    sent before the failure and what the outside did with it (a mail or a `sync` call may have been delivered even
    though the request then fails and a ROLLBACK of its transaction is attempted; Assumption 2 and, for `sync` calls,
    the idempotency key of Assumption 3). -/
theorem sendExternal_driver_error (conn : LeanPq.Handle) (external : ExternalSend.Config)
    (externals : List Authz.External) (err : IO.Error) (w w' : Void IO.RealWorld)
    (h : sendExternal (driver conn external) externals w = .error err w') :
    ∃ x rest, externals = x :: rest ∧
      ((∃ destination method url body?, x.payload = .call destination method url body? .async ∧
          Outbox.enqueue conn x w = .error err w') ∨
       ((∀ destination method url body?, x.payload ≠ .call destination method url body? .async) ∧
          ExternalSend.send external x.generated.id x.payload w = .error err w')) := by
  obtain ⟨x, rest, hx, hd⟩ := sendExternal_error _ externals err w w' h
  exact ⟨x, rest, hx, driver_external_error conn external x err w w' hd⟩

/-- Interprets the handler in stages. For each call: point lookups → shape check → closure check → check of the
    recorded filters → decision → SQL replay and matching → external-effect issuance → continuation. The value of an external effect's result does not change the
    decision (the issued operations and records) (`Authz.step_external_indep`), so SQL and issuance are performed with
    the decision's records from before the result is obtained, and after obtaining the result the same call proceeds
    with the result. -/
def runStaged (app : App) (shape : PostgresShape.Shape) (driver : Driver) (principal : Authz.Principal)
    (generated : Authz.Generated) : Handler Http.Response → IO Http.Response
  | .pure a => pure a
  | .call action key values query k => do
    let known ← PostgresMaterials.load app.schema app.policies driver.read principal generated action key values
      query
    let .ok () := PostgresShape.validateStore shape known.rows | invalid
    unless Authz.coversStep app.schema app.policies known principal generated action key values query do invalid
    unless Authz.coversFilters app.schema known action key values query do invalid
    let pre := Authz.step app.schema app.policies principal generated known.rows action key values query .none
    let .ok commands := planCommands app.schema shape pre.issued | invalid
    for (issued, command) in commands do
      let expected := (issued.store.apply issued.op).2
      match issued.op with
      | .read _ _ => verifyRead app.schema issued.op expected (← driver.read command)
      | _ => PostgresWrite.verify issued.op expected (← driver.write command)
    let ext ← sendExternal driver pre.external
    runStaged app shape driver principal generated
      (k (Authz.step app.schema app.policies principal generated known.rows action key values query ext).outcome)

/-- The record of normal termination of staged execution: the partial fetch used by each call (`knowns`), the executed
    SQL and its operations (`commands`, in execution order), the recorded external effects (`externals`, in order of
    occurrence), and the external-effect results obtained from outside (`exts`, one per call: Storage's signed URLs
    and external API responses). Each stage consists of a
    successful fetch, the shape check of the fetched rows, the closure check, the check that the fetch recorded every
    filter the decision looks at (`Authz.coversFilters`), the pre-check of `step`'s issuance using only the fetched rows, execution and matching in plan order (`Executes`), successful issuance/send for the recorded
    external effects (`sendExternal`), and the record of the continuation advanced with `step`'s result (together with
    the issuance result), with consecutive IO states. -/
inductive StagedRun (app : App) (shape : PostgresShape.Shape) (driver : Driver) (principal : Authz.Principal)
    (generated : Authz.Generated) :
    Handler Http.Response → List Known → List (Authz.Issued × PostgresSql.Command) → List Authz.External →
      List Authz.ExternalResult → Http.Response → Void IO.RealWorld → Void IO.RealWorld → Prop where
  | pure (a : Http.Response) (w : Void IO.RealWorld) :
      StagedRun app shape driver principal generated (.pure a) [] [] [] [] a w w
  | call {action : Cedar.Spec.EntityUID} {key : Key} {values : Row} {query : ListQuery}
      {k : Outcome → Handler Http.Response}
      {known : Known} {commands rest : List (Authz.Issued × PostgresSql.Command)} {knowns : List Known}
      {externals : List Authz.External} {ext : Authz.ExternalResult} {exts : List Authz.ExternalResult}
      {response : Http.Response} {w w₁ w₂ w₃ w' : Void IO.RealWorld} :
      PostgresMaterials.load app.schema app.policies driver.read principal generated action key values query w
        = .ok known w₁ →
      PostgresShape.validateStore shape known.rows = .ok () →
      Authz.coversStep app.schema app.policies known principal generated action key values query = true →
      Authz.coversFilters app.schema known action key values query = true →
      planCommands app.schema shape
        (Authz.step app.schema app.policies principal generated known.rows action key values query ext).issued
        = .ok commands →
      Executes app.schema driver commands w₁ w₂ →
      sendExternal driver
        (Authz.step app.schema app.policies principal generated known.rows action key values query ext).external w₂
        = .ok ext w₃ →
      StagedRun app shape driver principal generated
        (k (Authz.step app.schema app.policies principal generated known.rows action key values query ext).outcome)
        knowns rest externals exts response w₃ w' →
      StagedRun app shape driver principal generated (.call action key values query k) (known :: knowns)
        (commands ++ rest)
        ((Authz.step app.schema app.policies principal generated known.rows action key values query ext).external
          ++ externals)
        (ext :: exts) response w w'

/-- If the real runStaged terminates normally, then for each call, successful point lookups, the shape check of the
fetched rows, the closure check, the check of the recorded filters, the pre-check of step's issuance using only the fetched rows, SQL execution in plan
order and matching against the expected values from the preceding state, and successful issuance/send for the
recorded external effects succeed in consecutive IO states, and the continuation advances with step's result (together
with the issuance result) (`StagedRun`). Agreement between the fetch and the external DB, SQL semantics, Storage
behavior, COMMIT and HTTP transport are not included. -/
theorem runStaged_success (app : App) (shape : PostgresShape.Shape) (driver : Driver)
    (principal : Authz.Principal) (generated : Authz.Generated) (h : Handler Http.Response) :
    ∀ (w w' : Void IO.RealWorld) (response : Http.Response),
      runStaged app shape driver principal generated h w = .ok response w' →
      ∃ knowns commands externals exts,
        StagedRun app shape driver principal generated h knowns commands externals exts response w w' := by
  induction h with
  | pure a =>
    intro w w' response hr
    change EST.Out.ok a w = EST.Out.ok response w' at hr
    cases hr
    exact ⟨[], [], [], [], .pure a w⟩
  | call action key values query k ih =>
    intro w w' response hr
    rw [runStaged] at hr
    obtain ⟨known, w₁, hload, hr⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hr
    cases hv : PostgresShape.validateStore shape known.rows with
    | error e =>
      simp only [hv] at hr
      change EST.Out.error _ _ = EST.Out.ok _ _ at hr
      cases hr
    | ok u =>
      cases u
      simp only [hv] at hr
      cases hc : Authz.coversStep app.schema app.policies known principal generated action key values query with
      | false =>
        simp only [hc, Bool.false_eq_true, ↓reduceIte] at hr
        obtain ⟨_, _, hf, _⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hr
        change EST.Out.error _ _ = EST.Out.ok _ _ at hf
        cases hf
      | true =>
        simp only [hc, ↓reduceIte] at hr
        cases hfil : Authz.coversFilters app.schema known action key values query with
        | false =>
          simp only [hfil, Bool.false_eq_true, ↓reduceIte] at hr
          obtain ⟨_, _, hf, _⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hr
          change EST.Out.error _ _ = EST.Out.ok _ _ at hf
          cases hf
        | true =>
          simp only [hfil, ↓reduceIte] at hr
          cases hp : planCommands app.schema shape
              (Authz.step app.schema app.policies principal generated known.rows action key values query .none).issued with
          | error e =>
            simp only [hp] at hr
            change EST.Out.error _ _ = EST.Out.ok _ _ at hr
            cases hr
          | ok commands =>
            simp only [hp] at hr
            obtain ⟨u, w₂, hs, hr⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hr
            cases u
            obtain ⟨ext, w₃, hsign, hr⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hr
            obtain ⟨knowns, rest, externals, exts, hrest⟩ := ih _ w₃ w' response hr
            obtain ⟨hi, he, _⟩ :=
              Authz.step_external_indep app.schema app.policies principal generated known.rows action key values query .none ext
            refine ⟨known :: knowns, commands ++ rest, _, ext :: exts,
              .call hload hv hc hfil ?_ (commands_success app.schema driver commands w₁ w₂ hs) ?_ hrest⟩
            · rw [← hi]; exact hp
            · rw [← he]; exact hsign

/-- Each stage's fetch is consistent with the whole state at that point: the fetch is consistent with the whole state
    (`Known.Consistent`: a fetched row is that row of the whole, an entity recorded as absent is absent from the whole,
    and for each filter the fetch recorded as fully fetched, the matching rows are the same set as in the whole), and
    the same holds for the continuation with respect to the result decided on the whole state (if consistent, the same
    as the result on the fetched rows; the external-effect result is the same value `ext`) and the state after applying
    its operations. At the connection layer this corresponds to the trust that "the results of point lookups (for
    filters, the SELECT with a WHERE clause) are the DB's current rows" (`ASSUMPTIONS.md` Assumption 1), which cannot be
    checked in Lean; for the actual staged execution it is derived from that trust stated per SELECT (`Snapshots`,
    `StagedRun.chain`). It says nothing about which filters the decision needs: that the fetch recorded all of them is
    checked at each stage (`Authz.coversFilters`, a field of `StagedRun`), not assumed. -/
inductive Chain (schema : Authz.Schema) (policies : Cedar.Spec.Policies) (principal : Authz.Principal)
    (generated : Authz.Generated) : Store → Handler α → List Known → List Authz.ExternalResult → Prop where
  | pure (full : Store) (a : α) : Chain schema policies principal generated full (.pure a) [] []
  | call {full : Store} {action : Cedar.Spec.EntityUID} {key : Key} {values : Row} {query : ListQuery}
      {k : Outcome → Handler α} {known : Known} {knowns : List Known} {ext : Authz.ExternalResult}
      {exts : List Authz.ExternalResult} :
      known.Consistent full →
      Chain schema policies principal generated
        (Authz.step schema policies principal generated full action key values query ext).store
        (k (Authz.step schema policies principal generated full action key values query ext).outcome) knowns exts →
      Chain schema policies principal generated full (.call action key values query k) (known :: knowns) (ext :: exts)

/-- If each stage's fetch in the staged-execution record is consistent with the whole state at that point (`Chain`) and
the initial whole state is a canonical map (`Map.WellFormed`; a condition on the model's representation of the state,
which the model's operations preserve, `Authz.step_store_wf`), the
response is exactly the return value of the pure runHandler from the same initial state and the same list of
external-effect results, and the list of operations corresponding to each executed SQL statement (principal, generated
values, action, operation) and the list of recorded external effects (principal, generated values, action, target,
proposed values, content: `Authz.External.view`) also match runHandler's issued list and record list, including order (`Authz.step_eq_of_fetched`: the agreement
of the filtered rows the decision looks at follows from the recorded check `Authz.coversFilters` and the consistency of
the fetch, and is not a separate premise). Only the store
of each recorded operation and external effect is built from the fetched rows, which may differ from the whole state:
for an operation, the rows fetched at its stage, with the stage's earlier operations applied for a later operation of
its entry of `stagedIssued` (`StagedRun.issued`; that the record's operations from one stage, when more than one, are
all reads holding that stage's fetched rows themselves or all deletes is `StagedRun.issued` with
`stagedIssued_shape` and `StageShape.many`); for an
external effect, the rows of one of the fetched records
(`StagedRun.external_fetched`; which stage's is `StagedRun.external_at`). -/
theorem StagedRun.model {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response} {knowns : List Known}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {exts : List Authz.ExternalResult} {response : Http.Response} {w w' : Void IO.RealWorld}
    (hs : StagedRun app shape driver principal generated h knowns commands externals exts response w w') :
    ∀ full : Store, full.WellFormed → Chain app.schema app.policies principal generated full h knowns exts →
      response = (runHandler app.schema app.policies principal generated full exts h).result ∧
      (commands.map Prod.fst).map (fun i => (i.principal, i.generated, i.action, i.op))
        = (runHandler app.schema app.policies principal generated full exts h).issued.map
            (fun i => (i.principal, i.generated, i.action, i.op)) ∧
      externals.map Authz.External.view
        = (runHandler app.schema app.policies principal generated full exts h).external.map Authz.External.view := by
  induction hs with
  | pure a w =>
    intro full _ hc
    cases hc
    exact ⟨rfl, rfl, rfl⟩
  | call hload hshape hcov hfil hplan hexec hsign hrest ih =>
    intro full hwf hc
    cases hc with
    | call hcons hchain =>
      obtain ⟨ho, hi, he⟩ :=
        Authz.step_eq_of_fetched app.schema app.policies _ full principal generated _ _ _ _ _ hcons hwf hcov hfil
      rw [ho] at ih
      obtain ⟨hr, hissued, hext⟩ := ih _ (Authz.step_store_wf _ _ _ _ _ _ _ _ _ _ hwf) hchain
      simp only [runHandler, List.map_append, planCommands_issued _ _ _ _ hplan, List.headD_cons, List.tail_cons]
      exact ⟨hr, by rw [hi, hissued], by rw [he, hext]⟩

/-- The premise about the external DB for the stages of one staged execution, stated per SELECT instead of per fetched
    record. At each call, with `full` the whole state at that point (the state after applying the operations of the
    preceding stages), there is a predicate `W` on IO states that holds when the stage's fetch starts and under which
    the `select` boundary reads the snapshot `full` (`PostgresMaterials.ReadsSnapshot`: each successful core-generated
    SELECT issued inside `W` decodes to the rows of `full` and stays inside `W`). The same is required of the
    continuation, with the state after the model's operations of this stage, only for the IO states actually reached by
    this stage (its fetch, its planned SQL in order, and its issuance all succeeded from the starting state). `W` is
    chosen per stage: the stages are separated by the request's own writes, so no single predicate covers them. This
    is a premise and is not proved: it holds what remains trusted about PostgreSQL for the fetches (a transaction's
    reads see one snapshot, the generated SQL denotes the model's reads and filters, and the executed writes change
    the DB as `Store.apply` changes the model). It does not mention `Known.Consistent`. -/
inductive Snapshots (app : App) (shape : PostgresShape.Shape) (driver : Driver) (principal : Authz.Principal)
    (generated : Authz.Generated) :
    Store → Handler Http.Response → List Known → List Authz.ExternalResult → Void IO.RealWorld → Prop where
  | pure (full : Store) (a : Http.Response) (w : Void IO.RealWorld) :
      Snapshots app shape driver principal generated full (.pure a) [] [] w
  | call {full : Store} {action : Cedar.Spec.EntityUID} {key : Key} {values : Row} {query : ListQuery}
      {k : Outcome → Handler Http.Response} {known : Known} {knowns : List Known} {ext : Authz.ExternalResult}
      {exts : List Authz.ExternalResult} {w : Void IO.RealWorld} (W : Void IO.RealWorld → Prop) :
      PostgresMaterials.ReadsSnapshot app.schema driver.read full W →
      W w →
      (∀ (commands : List (Authz.Issued × PostgresSql.Command)) (w₁ w₂ w₃ : Void IO.RealWorld),
        PostgresMaterials.load app.schema app.policies driver.read principal generated action key values query w
          = .ok known w₁ →
        planCommands app.schema shape
          (Authz.step app.schema app.policies principal generated known.rows action key values query ext).issued
          = .ok commands →
        Executes app.schema driver commands w₁ w₂ →
        sendExternal driver
          (Authz.step app.schema app.policies principal generated known.rows action key values query ext).external w₂
          = .ok ext w₃ →
        Snapshots app shape driver principal generated
          (Authz.step app.schema app.policies principal generated full action key values query ext).store
          (k (Authz.step app.schema app.policies principal generated full action key values query ext).outcome)
          knowns exts w₃) →
      Snapshots app shape driver principal generated full (.call action key values query k) (known :: knowns)
        (ext :: exts) w

/-- `Chain` is derived, not assumed: for the record of the actual staged execution, if the initial whole state is a
canonical map and the SELECTs of each stage read that stage's snapshot (`Snapshots`), then each stage's fetched record
is consistent with the whole state at that point. Each stage applies `PostgresMaterials.load_consistent` to the actual
`load` of that stage (the assembly of the record from the individual SELECTs is proved from the code), and the
continuation is aligned with the model by `Authz.step_eq_of_fetched` using the stage's recorded checks
(`Authz.coversStep`, `Authz.coversFilters`). What stays trusted is `Snapshots` itself. -/
theorem StagedRun.chain {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response} {knowns : List Known}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {exts : List Authz.ExternalResult} {response : Http.Response} {w w' : Void IO.RealWorld}
    (hs : StagedRun app shape driver principal generated h knowns commands externals exts response w w') :
    ∀ full : Store, full.WellFormed → Snapshots app shape driver principal generated full h knowns exts w →
      Chain app.schema app.policies principal generated full h knowns exts := by
  induction hs with
  | pure a w =>
    intro full _ _
    exact .pure full a
  | call hload hshape hcov hfil hplan hexec hsign hrest ih =>
    intro full hwf hsn
    cases hsn with
    | call W hsnap hW hnext =>
      have hcons := (PostgresMaterials.load_consistent app.schema app.policies driver.read hsnap principal generated
        _ _ _ _ _ _ _ hW hload).2
      obtain ⟨ho, _, _⟩ :=
        Authz.step_eq_of_fetched app.schema app.policies _ full principal generated _ _ _ _ _ hcons hwf hcov hfil
      have hn := hnext _ _ _ _ hload hplan hexec hsign
      rw [ho] at ih
      exact .call hcons (ih _ (Authz.step_store_wf _ _ _ _ _ _ _ _ _ _ hwf) hn)

/-! ## The two coverage checks of a stage do not fail

`runStaged` evaluates `Authz.coversStep` and `Authz.coversFilters` on every fetched record and refuses the request if
either fails. Safety rests on those checks being made. The statements below are about the other direction: when the
schema value passed `PostgresShape.validateSchema` and the SELECTs of each stage read that stage's snapshot, the two
checks pass at every stage, so they never refuse a request. -/

/-- **The two checks of one action call pass.** If the schema value passed `PostgresShape.validateSchema` and the
    actual `load` of one action call terminates normally while every SELECT reads one snapshot
    (`PostgresMaterials.ReadsSnapshot`, a premise about the external DB), the returned record passes
    `Authz.coversStep` and `Authz.coversFilters`. Unlike `PostgresMaterials.load_covers_of_validated`, the action need
    not have a declared effect: for an action with none, `load` fetches nothing and both checks hold of the empty
    record. Not stated here: that `load` terminates normally. -/
theorem load_checks_pass (app : App) (shape : PostgresShape.Shape) (driver : Driver)
    {full : Store} {W : Void IO.RealWorld → Prop}
    (hsnap : PostgresMaterials.ReadsSnapshot app.schema driver.read full W)
    (hv : PostgresShape.validateSchema shape app.schema = .ok ())
    (principal : Authz.Principal) (generated : Authz.Generated) (action : Cedar.Spec.EntityUID) (key : Key)
    (values : Row) (query : ListQuery) (w w₁ : Void IO.RealWorld) (known : Known) (hW : W w)
    (hload : PostgresMaterials.load app.schema app.policies driver.read principal generated action key values query w
      = .ok known w₁) :
    Authz.coversStep app.schema app.policies known principal generated action key values query = true ∧
      Authz.coversFilters app.schema known action key values query = true := by
  cases he : app.schema.effectOf action with
  | some effect =>
    exact PostgresMaterials.load_covers_of_validated shape app.schema app.policies driver.read hsnap hv principal
      generated action key values query w w₁ known effect hW hload he
  | none =>
    refine ⟨?_, PostgresMaterials.load_coversFilters app.schema app.policies driver.read principal generated action
      key values query w w₁ known hload (fun e he' => by rw [he] at he'; cases he')⟩
    simp only [Authz.coversStep, he]

/-- `runStaged` with the two coverage checks removed and nothing else changed. The server never runs it and it is not
    visible outside this file: it exists only so that `runStaged_eq_unchecked` can say what `runStaged` does when the
    checks pass. It is not a safe interpreter on its own (`StagedRun.model` uses the two checks). -/
private def runStagedUnchecked (app : App) (shape : PostgresShape.Shape) (driver : Driver)
    (principal : Authz.Principal) (generated : Authz.Generated) : Handler Http.Response → IO Http.Response
  | .pure a => pure a
  | .call action key values query k => do
    let known ← PostgresMaterials.load app.schema app.policies driver.read principal generated action key values
      query
    let .ok () := PostgresShape.validateStore shape known.rows | invalid
    let pre := Authz.step app.schema app.policies principal generated known.rows action key values query .none
    let .ok commands := planCommands app.schema shape pre.issued | invalid
    for (issued, command) in commands do
      let expected := (issued.store.apply issued.op).2
      match issued.op with
      | .read _ _ => verifyRead app.schema issued.op expected (← driver.read command)
      | _ => PostgresWrite.verify issued.op expected (← driver.write command)
    let ext ← sendExternal driver pre.external
    runStagedUnchecked app shape driver principal generated
      (k (Authz.step app.schema app.policies principal generated known.rows action key values query ext).outcome)

/-- The premise about the external DB for one staged execution that may also fail part-way: `Snapshots` without the
    lists of a finished run. At each call, with `full` the whole state at that point, there is a predicate `W` on IO
    states that holds when the stage's fetch starts and under which the `select` boundary reads the snapshot `full`
    (`PostgresMaterials.ReadsSnapshot`); and the same is required of the continuation, with the state after the
    model's operations of this stage, for every IO state this stage can reach (its fetch, its planned SQL in order and
    its issuance all succeeded from the starting state, whatever record and external result they returned). This is a
    premise and is not proved; it holds the same trust about PostgreSQL as `Snapshots`. -/
inductive SnapshotsFrom (app : App) (shape : PostgresShape.Shape) (driver : Driver) (principal : Authz.Principal)
    (generated : Authz.Generated) : Store → Handler Http.Response → Void IO.RealWorld → Prop where
  | pure (full : Store) (a : Http.Response) (w : Void IO.RealWorld) :
      SnapshotsFrom app shape driver principal generated full (.pure a) w
  | call {full : Store} {action : Cedar.Spec.EntityUID} {key : Key} {values : Row} {query : ListQuery}
      {k : Outcome → Handler Http.Response} {w : Void IO.RealWorld} (W : Void IO.RealWorld → Prop) :
      PostgresMaterials.ReadsSnapshot app.schema driver.read full W →
      W w →
      (∀ (known : Known) (commands : List (Authz.Issued × PostgresSql.Command)) (ext : Authz.ExternalResult)
          (w₁ w₂ w₃ : Void IO.RealWorld),
        PostgresMaterials.load app.schema app.policies driver.read principal generated action key values query w
          = .ok known w₁ →
        planCommands app.schema shape
          (Authz.step app.schema app.policies principal generated known.rows action key values query ext).issued
          = .ok commands →
        Executes app.schema driver commands w₁ w₂ →
        sendExternal driver
          (Authz.step app.schema app.policies principal generated known.rows action key values query ext).external w₂
          = .ok ext w₃ →
        SnapshotsFrom app shape driver principal generated
          (Authz.step app.schema app.policies principal generated full action key values query ext).store
          (k (Authz.step app.schema app.policies principal generated full action key values query ext).outcome) w₃) →
      SnapshotsFrom app shape driver principal generated full (.call action key values query k) w

/-- `Snapshots` with the premise of each stage stated on the cells the Reader returned
    (`PostgresMaterials.ReadsCells`) instead of on the rows the core's own code makes of them
    (`PostgresMaterials.ReadsSnapshot`). Nothing else differs. It is a premise and is not proved; `Snapshots` follows
    from it (`CellSnapshots.snapshots`). -/
inductive CellSnapshots (app : App) (shape : PostgresShape.Shape) (driver : Driver) (principal : Authz.Principal)
    (generated : Authz.Generated) :
    Store → Handler Http.Response → List Known → List Authz.ExternalResult → Void IO.RealWorld → Prop where
  | pure (full : Store) (a : Http.Response) (w : Void IO.RealWorld) :
      CellSnapshots app shape driver principal generated full (.pure a) [] [] w
  | call {full : Store} {action : Cedar.Spec.EntityUID} {key : Key} {values : Row} {query : ListQuery}
      {k : Outcome → Handler Http.Response} {known : Known} {knowns : List Known} {ext : Authz.ExternalResult}
      {exts : List Authz.ExternalResult} {w : Void IO.RealWorld} (W : Void IO.RealWorld → Prop) :
      PostgresMaterials.ReadsCells app.schema driver.read full W →
      W w →
      (∀ (commands : List (Authz.Issued × PostgresSql.Command)) (w₁ w₂ w₃ : Void IO.RealWorld),
        PostgresMaterials.load app.schema app.policies driver.read principal generated action key values query w
          = .ok known w₁ →
        planCommands app.schema shape
          (Authz.step app.schema app.policies principal generated known.rows action key values query ext).issued
          = .ok commands →
        Executes app.schema driver commands w₁ w₂ →
        sendExternal driver
          (Authz.step app.schema app.policies principal generated known.rows action key values query ext).external w₂
          = .ok ext w₃ →
        CellSnapshots app shape driver principal generated
          (Authz.step app.schema app.policies principal generated full action key values query ext).store
          (k (Authz.step app.schema app.policies principal generated full action key values query ext).outcome)
          knowns exts w₃) →
      CellSnapshots app shape driver principal generated full (.call action key values query k) (known :: knowns)
        (ext :: exts) w

/-- `Snapshots` follows from `CellSnapshots`, stage by stage (`PostgresMaterials.ReadsCells.readsSnapshot`). So what
    is proved under `Snapshots` holds under the premise stated on the cells. -/
theorem CellSnapshots.snapshots {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {full : Store} {h : Handler Http.Response}
    {knowns : List Known} {exts : List Authz.ExternalResult} {w : Void IO.RealWorld}
    (hc : CellSnapshots app shape driver principal generated full h knowns exts w) :
    Snapshots app shape driver principal generated full h knowns exts w := by
  induction hc with
  | pure full a w => exact .pure full a w
  | call W hcells hW _ ih =>
    exact .call W hcells.readsSnapshot hW (fun commands w₁ w₂ w₃ hl hp he hx => ih commands w₁ w₂ w₃ hl hp he hx)

/-- `SnapshotsFrom` with the premise of each stage stated on the cells the Reader returned
    (`PostgresMaterials.ReadsCells`). It is a premise and is not proved; `SnapshotsFrom` follows from it
    (`CellSnapshotsFrom.snapshotsFrom`). -/
inductive CellSnapshotsFrom (app : App) (shape : PostgresShape.Shape) (driver : Driver)
    (principal : Authz.Principal) (generated : Authz.Generated) :
    Store → Handler Http.Response → Void IO.RealWorld → Prop where
  | pure (full : Store) (a : Http.Response) (w : Void IO.RealWorld) :
      CellSnapshotsFrom app shape driver principal generated full (.pure a) w
  | call {full : Store} {action : Cedar.Spec.EntityUID} {key : Key} {values : Row} {query : ListQuery}
      {k : Outcome → Handler Http.Response} {w : Void IO.RealWorld} (W : Void IO.RealWorld → Prop) :
      PostgresMaterials.ReadsCells app.schema driver.read full W →
      W w →
      (∀ (known : Known) (commands : List (Authz.Issued × PostgresSql.Command)) (ext : Authz.ExternalResult)
          (w₁ w₂ w₃ : Void IO.RealWorld),
        PostgresMaterials.load app.schema app.policies driver.read principal generated action key values query w
          = .ok known w₁ →
        planCommands app.schema shape
          (Authz.step app.schema app.policies principal generated known.rows action key values query ext).issued
          = .ok commands →
        Executes app.schema driver commands w₁ w₂ →
        sendExternal driver
          (Authz.step app.schema app.policies principal generated known.rows action key values query ext).external w₂
          = .ok ext w₃ →
        CellSnapshotsFrom app shape driver principal generated
          (Authz.step app.schema app.policies principal generated full action key values query ext).store
          (k (Authz.step app.schema app.policies principal generated full action key values query ext).outcome) w₃) →
      CellSnapshotsFrom app shape driver principal generated full (.call action key values query k) w

/-- `SnapshotsFrom` follows from `CellSnapshotsFrom`, stage by stage
    (`PostgresMaterials.ReadsCells.readsSnapshot`). -/
theorem CellSnapshotsFrom.snapshotsFrom {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {full : Store} {h : Handler Http.Response}
    {w : Void IO.RealWorld} (hc : CellSnapshotsFrom app shape driver principal generated full h w) :
    SnapshotsFrom app shape driver principal generated full h w := by
  induction hc with
  | pure full a w => exact .pure full a w
  | call W hcells hW _ ih =>
    exact .call W hcells.readsSnapshot hW
      (fun known commands ext w₁ w₂ w₃ hl hp he hx => ih known commands ext w₁ w₂ w₃ hl hp he hx)

private theorem bind_congr_at {α β : Type} {x : IO α} {f g : α → IO β} {w : Void IO.RealWorld}
    (h : ∀ a w', x w = .ok a w' → f a w' = g a w') : (x >>= f) w = (x >>= g) w := by
  change EST.bind x f w = EST.bind x g w
  unfold EST.bind
  cases hx : x w with
  | error e we => rfl
  | ok a wm => exact h a wm hx

/-- **The two coverage checks never refuse a request.** If the schema value passed `PostgresShape.validateSchema`,
    the initial whole state is a canonical map, and the SELECTs of each stage read that stage's snapshot
    (`SnapshotsFrom`, a premise about the external DB), the actual `runStaged` returns, from the same IO state, exactly
    what the same interpreter without the two checks returns (`runStagedUnchecked`): the same response and final state
    on normal termination, the same exception and state otherwise. So under these premises no exception of `runStaged`
    comes from `Authz.coversStep` or `Authz.coversFilters`. Each stage uses `load_checks_pass` on the actual `load`,
    and the continuation is aligned with the model by `PostgresMaterials.load_consistent` and
    `Authz.step_eq_of_fetched`. Not stated: that the fetch or anything else terminates normally, and anything about a
    run whose SELECTs do not read the stage's snapshot (there the checks may refuse, which is what they are for). -/
theorem runStaged_eq_unchecked (app : App) (shape : PostgresShape.Shape) (driver : Driver)
    (principal : Authz.Principal) (generated : Authz.Generated)
    (hv : PostgresShape.validateSchema shape app.schema = .ok ()) (h : Handler Http.Response) :
    ∀ (full : Store) (w : Void IO.RealWorld), full.WellFormed →
      SnapshotsFrom app shape driver principal generated full h w →
      runStaged app shape driver principal generated h w
        = runStagedUnchecked app shape driver principal generated h w := by
  induction h with
  | pure a => intro full w _ _; rfl
  | call action key values query k ih =>
    intro full w hwf hsn
    cases hsn with
    | call W hsnap hW hnext =>
      rw [runStaged, runStagedUnchecked]
      refine bind_congr_at ?_
      intro known w₁ hload
      obtain ⟨hcov, hfil⟩ := load_checks_pass app shape driver hsnap hv principal generated action key values query
        w w₁ known hW hload
      have hcons := (PostgresMaterials.load_consistent app.schema app.policies driver.read hsnap principal generated
        _ _ _ _ _ _ _ hW hload).2
      cases hvs : PostgresShape.validateStore shape known.rows with
      | error e => rfl
      | ok u =>
        cases u
        simp only [hcov, hfil, ↓reduceIte]
        cases hp : planCommands app.schema shape
            (Authz.step app.schema app.policies principal generated known.rows action key values query .none).issued with
        | error e => rfl
        | ok commands =>
          simp only []
          refine bind_congr_at ?_
          intro u w₂ hs
          cases u
          refine bind_congr_at ?_
          intro ext w₃ hsign
          obtain ⟨hi, he, _⟩ :=
            Authz.step_external_indep app.schema app.policies principal generated known.rows action key values query
              .none ext
          obtain ⟨ho, _, _⟩ :=
            Authz.step_eq_of_fetched app.schema app.policies known full principal generated action key values query
              ext hcons hwf hcov hfil
          rw [ho]
          exact ih _ _ w₃ (Authz.step_store_wf _ _ _ _ _ _ _ _ _ _ hwf)
            (hnext known commands ext w₁ w₂ w₃ hload (by rw [← hi]; exact hp)
              (commands_success app.schema driver commands w₁ w₂ hs) (by rw [← he]; exact hsign))

/-- The SQL of the operations issued in the staged-execution record (`commands`; the point-lookup SELECTs for decision
materials are outside the record, inside `PostgresMaterials.load`) is generated from operations for the principal of the
same request, authorized for that principal on the state the operation holds (`i.store`), and those operations also pass
the shape check against that state. How this state relates to the rows fetched at that stage is not part of this
statement; it is `StagedRun.issued` (the states are chained from the stage's fetched rows). This is a claim that does not trust agreement between the fetch and the external DB (authorization on the
whole state is connected by `StagedRun.model` and `Authz.step_eq_of_covers`). SQL string semantics are not included. -/
theorem StagedRun.sql {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response} {knowns : List Known}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {exts : List Authz.ExternalResult} {response : Http.Response} {w w' : Void IO.RealWorld}
    (hs : StagedRun app shape driver principal generated h knowns commands externals exts response w w') :
    ∀ i command, (i, command) ∈ commands →
      i.principal = principal ∧ Authz.Authorized app.schema app.policies i ∧
      PostgresShape.validateOperation shape i.store i.op = .ok () ∧
      PostgresSql.operation app.schema i.op = .ok command := by
  induction hs with
  | pure a w => intro i command hm; simp at hm
  | @call action key values query k known commands rest knowns externals ext exts response w w₁ w₂ w₃ w' hload hshape
      hcov hfil hplan hexec hsign hrest ih =>
    intro i command hm
    rcases List.mem_append.mp hm with hm | hm
    · have hi : i ∈ (Authz.step app.schema app.policies principal generated known.rows action key values
          query ext).issued := by
        rw [← planCommands_issued _ _ _ _ hplan]
        exact List.mem_map.mpr ⟨(i, command), hm, rfl⟩
      obtain ⟨hp, _, ha, _⟩ := Authz.step_authorized _ _ _ _ _ _ _ _ _ _ i hi
      exact ⟨hp, ha, planCommands_compiled _ _ _ _ hplan i command hm⟩
    · exact ih i command hm

/-- The external effects recorded in the staged-execution record (issuing signed URLs for attachments, sending mail,
external API calls) are for the principal and server-generated values of the same request and are authorized on the
state the record itself holds (`e.store`; `Authz.ExternalAuthorized`: a declared effect, a permit on the target row,
content determined by nyxis). How this state relates to the fetched rows is not part of this
statement; `StagedRun.external_fetched` says that the state is the rows of one of the fetched records, not which
stage's. Issuance to Storage, sending mail, calling the external API, and recording an `async` call in the outbox
(`Driver.external`) were performed at each stage for this record only (`sendExternal`). This is a claim that does not
trust agreement between the fetch and the external DB. The behavior of Storage, the relay and the destination, and the
internals of `Driver.external` (that the sent content and the outbox INSERT match the record), are not included. -/
theorem StagedRun.external {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response} {knowns : List Known}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {exts : List Authz.ExternalResult} {response : Http.Response} {w w' : Void IO.RealWorld}
    (hs : StagedRun app shape driver principal generated h knowns commands externals exts response w w') :
    ∀ e ∈ externals, e.principal = principal ∧ e.generated = generated ∧
      Authz.ExternalAuthorized app.schema app.policies e := by
  induction hs with
  | pure a w => intro e he; simp at he
  | call hload hshape hcov hfil hplan hexec hsign hrest ih =>
    intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨hp, hg, _, _, _, _, ha⟩ := Authz.step_external _ _ _ _ _ _ _ _ _ _ e he
      exact ⟨hp, hg, ha⟩
    · exact ih e he

/-- The staged-execution record has the list of results that each stage's step (the decision using only the fetched
rows) passed to the continuation, and the response can be reproduced by a replayer that does not receive the Store
(`ReadSafety.replay`) from only the handler and that result list. Each successful single-row read result
(`Outcome.ok (some row)`) is the row that an authorized read for the same principal, among the operations issued in the
same record (corresponding to SQL), points to in the state its decision record carries (the operation's `store`). This is a claim
that does not trust agreement between the fetch and the external DB, and there is no other input through which rows fetched for the authorization decision
reach the response (the same property as `replayRequest`/row provenance on the `handle` path). Observation of result
tags, handler constants, request-derived values and the content of signed URLs are not restricted. -/
theorem StagedRun.replay {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response} {knowns : List Known}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {exts : List Authz.ExternalResult} {response : Http.Response} {w w' : Void IO.RealWorld}
    (hs : StagedRun app shape driver principal generated h knowns commands externals exts response w w') :
    ∃ os : List Outcome, ReadSafety.replay h os = some response ∧
      ∀ row, Outcome.ok (some row) ∈ os →
        ∃ i ∈ commands.map Prod.fst,
          i.principal = principal ∧ Authz.Authorized app.schema app.policies i ∧
          ∃ table key, i.op = .read table key ∧ i.store.find? table key = some row := by
  induction hs with
  | pure a w => exact ⟨[], rfl, by intro row hm; simp at hm⟩
  | @call action key values query k known commands rest knowns externals ext exts response w w₁ w₂ w₃ w' hload hshape
      hcov hfil hplan hexec hsign hrest ih =>
    obtain ⟨os, hr, hrow⟩ := ih
    refine ⟨(Authz.step app.schema app.policies principal generated known.rows action key values query ext).outcome
      :: os, hr, ?_⟩
    intro row hm
    rcases List.mem_cons.mp hm with ho | ho
    · obtain ⟨i, hi, hp, _, ha, hstore, _, table, hop, hfind⟩ :=
        step_entries app.schema app.policies principal generated known.rows action key values query ext (key, row)
          (by rw [← ho]; simp [Outcome.entries])
      refine ⟨i, ?_, hp, ha, table, key, hop, by rw [hstore]; exact hfind⟩
      rw [List.map_append]
      apply List.mem_append_left
      rw [planCommands_issued _ _ _ _ hplan]
      exact hi
    · obtain ⟨i, hi, hrest'⟩ := hrow row ho
      exact ⟨i, by rw [List.map_append]; exact List.mem_append_right _ hi, hrest'⟩

/-- The results the stages of one staged execution passed to the continuation, each with the primary key of its call,
    in order: at each call, the result of `Authz.step` on the rows fetched at that stage (`known.rows`) with the
    external-effect result obtained at that stage (`ext`), then the same for the continuation applied to that result.
    A function of the handler and the two lists a staged-execution record holds (`knowns`, `exts`); it reads no IO
    state and no other state. An observation for the proofs, not an API. If the lists are shorter than the handler's
    calls the list stops there (for the lists of a `StagedRun` this does not happen, `StagedRun.outcomes`). -/
def stagedResults (app : App) (principal : Authz.Principal) (generated : Authz.Generated) :
    Handler Http.Response → List Known → List Authz.ExternalResult → List (Key × Outcome)
  | .call action key values query k, known :: knowns, ext :: exts =>
    (key, (Authz.step app.schema app.policies principal generated known.rows action key values query ext).outcome) ::
      stagedResults app principal generated
        (k (Authz.step app.schema app.policies principal generated known.rows action key values query ext).outcome)
        knowns exts
  | _, _, _ => []

/-- The results the stages of one staged execution passed to the continuation, in order (`stagedResults` without the
    primary keys). -/
def stagedOutcomes (app : App) (principal : Authz.Principal) (generated : Authz.Generated)
    (h : Handler Http.Response) (knowns : List Known) (exts : List Authz.ExternalResult) : List Outcome :=
  (stagedResults app principal generated h knowns exts).map Prod.snd

/-- **The result list of a staged execution, named.** For the staged-execution record, the replayer that does not
receive the Store (`ReadSafety.replay`) reproduces the response from the handler and exactly the list of the results
the stages passed to the continuation (`stagedOutcomes`, defined from the record's fetched rows and external-effect
results). Every (primary key, row) pair one of those results carries (`Outcome.entries`: for a successful single-row
read the call's primary key and that row; for a list, each returned pair) is the row that an authorized read of that
primary key for the same principal and generated values, among the operations issued in the same record
(corresponding to SQL), points to in the state its decision record carries (the operation's `store`;
`StagedRun.outcomes_fetched` gives, for the n-th result, such a read whose state is the rows fetched at the n-th
stage). No premise about the
external DB. Not stated: that the fetched rows are the DB's rows (`StagedRun.outcomes_model`, for a canonical whole state under `Chain`). -/
theorem StagedRun.outcomes {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response} {knowns : List Known}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {exts : List Authz.ExternalResult} {response : Http.Response} {w w' : Void IO.RealWorld}
    (hs : StagedRun app shape driver principal generated h knowns commands externals exts response w w') :
    ReadSafety.replay h (stagedOutcomes app principal generated h knowns exts) = some response ∧
      ∀ ko ∈ stagedResults app principal generated h knowns exts, ∀ kv ∈ ko.2.entries ko.1,
        ∃ i ∈ commands.map Prod.fst,
          i.principal = principal ∧ i.generated = generated ∧ Authz.Authorized app.schema app.policies i ∧
          ∃ table, i.op = .read table kv.1 ∧ i.store.find? table kv.1 = some kv.2 := by
  induction hs with
  | pure a w => exact ⟨rfl, by intro ko hm; simp [stagedResults] at hm⟩
  | @call action key values query k known commands rest knowns externals ext exts response w w₁ w₂ w₃ w' hload hshape
      hcov hfil hplan hexec hsign hrest ih =>
    obtain ⟨hr, hrow⟩ := ih
    refine ⟨hr, ?_⟩
    intro ko hm kv hkv
    simp only [stagedResults, List.mem_cons] at hm
    rcases hm with rfl | hm
    · obtain ⟨i, hi, hp, hg, ha, hstore, _, table, hop, hfind⟩ :=
        step_entries app.schema app.policies principal generated known.rows action key values query ext kv hkv
      refine ⟨i, ?_, hp, hg, ha, table, hop, by rw [hstore]; exact hfind⟩
      rw [List.map_append]
      apply List.mem_append_left
      rw [planCommands_issued _ _ _ _ hplan]
      exact hi
    · obtain ⟨i, hi, hrest'⟩ := hrow ko hm kv hkv
      exact ⟨i, by rw [List.map_append]; exact List.mem_append_right _ hi, hrest'⟩

/-- The single-row case of `StagedRun.outcomes`: each successful single-row read result (`Outcome.ok (some row)`) in
the list of the results the stages passed to the continuation is the row an authorized read for the same principal,
issued in the same record, points to in the state its decision record carries. -/
theorem StagedRun.outcomes_row {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response} {knowns : List Known}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {exts : List Authz.ExternalResult} {response : Http.Response} {w w' : Void IO.RealWorld}
    (hs : StagedRun app shape driver principal generated h knowns commands externals exts response w w') :
    ∀ row, Outcome.ok (some row) ∈ stagedOutcomes app principal generated h knowns exts →
      ∃ i ∈ commands.map Prod.fst,
        i.principal = principal ∧ Authz.Authorized app.schema app.policies i ∧
        ∃ table key, i.op = .read table key ∧ i.store.find? table key = some row := by
  intro row hm
  simp only [stagedOutcomes, List.mem_map] at hm
  obtain ⟨ko, hko, ho⟩ := hm
  obtain ⟨i, hi, hp, _, ha, table, hop, hfind⟩ :=
    hs.outcomes.2 ko hko (ko.1, row) (by rw [ho]; simp [Outcome.entries])
  exact ⟨i, hi, hp, ha, table, ko.1, hop, hfind⟩

/-- The state each recorded external effect holds is the rows fetched at a stage of the same record: for the
staged-execution record, every record of `externals` has, as its state (`e.store`, the state `StagedRun.external`
states the authorization on), the rows of one of the fetched records of `knowns`. No premise about the external DB.
Which stage is `StagedRun.external_at`. Not stated here: that the fetched rows are the DB's rows. -/
theorem StagedRun.external_fetched {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response} {knowns : List Known}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {exts : List Authz.ExternalResult} {response : Http.Response} {w w' : Void IO.RealWorld}
    (hs : StagedRun app shape driver principal generated h knowns commands externals exts response w w') :
    ∀ e ∈ externals, ∃ known ∈ knowns, e.store = known.rows := by
  induction hs with
  | pure a w => intro e he; simp at he
  | @call action key values query k known commands rest knowns externals ext exts response w w₁ w₂ w₃ w' hload hshape
      hcov hfil hplan hexec hsign hrest ih =>
    intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨_, _, hstore, _⟩ := Authz.step_external _ _ _ _ _ _ _ _ _ _ e he
      exact ⟨known, List.mem_cons_self, hstore⟩
    · obtain ⟨known', hk, hstore⟩ := ih e he
      exact ⟨known', List.mem_cons_of_mem _ hk, hstore⟩

/-- The external-effect records the completed stages of one staged execution recorded, stage by stage and in order,
    each list paired with the record that stage fetched: at each call (with a fetched record and an external-effect
    result both remaining) the fetched record `known` and the records `Authz.step` produced on the rows of that record
    with the result obtained at that stage, then the same for the continuation applied to that result. A function of
    the handler and the two lists a staged-execution record holds (`knowns`, `exts`), like `stagedIssued`; it reads no
    IO state. An observation for the proofs, not an API. -/
def stagedExternals (app : App) (principal : Authz.Principal) (generated : Authz.Generated) :
    Handler Http.Response → List Known → List Authz.ExternalResult → List (Known × List Authz.External)
  | .call action key values query k, known :: knowns, ext :: exts =>
    (known, (Authz.step app.schema app.policies principal generated known.rows action key values query ext).external) ::
      stagedExternals app principal generated
        (k (Authz.step app.schema app.policies principal generated known.rows action key values query ext).outcome)
        knowns exts
  | _, _, _ => []

/-- Every external-effect record of the `n`-th entry of `stagedExternals` holds the rows of the `n`-th fetched record
    `known` of `knowns`. For every handler and every two lists; no premise. -/
theorem stagedExternals_fetched (app : App) (principal : Authz.Principal) (generated : Authz.Generated) :
    ∀ (h : Handler Http.Response) (knowns : List Known) (exts : List Authz.ExternalResult) (n : Nat)
      (known : Known) (es : List Authz.External),
      (stagedExternals app principal generated h knowns exts)[n]? = some (known, es) →
        knowns[n]? = some known ∧ ∀ x ∈ es, x.store = known.rows
  | .call action key values query k, kn :: knowns, ext :: exts, n, known, es => by
    intro hm
    cases n with
    | zero =>
      simp only [stagedExternals, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      refine ⟨by simp, fun x hx => ?_⟩
      obtain ⟨_, _, hstore, _⟩ := Authz.step_external _ _ _ _ _ _ _ _ _ _ x hx
      exact hstore
    | succ n =>
      simp only [stagedExternals, List.getElem?_cons_succ] at hm
      obtain ⟨h1, h2⟩ := stagedExternals_fetched app principal generated _ knowns exts n known es hm
      exact ⟨by simpa using h1, h2⟩
  | .pure _, _, _, _, _, _ => by intro hm; simp [stagedExternals] at hm
  | .call .., [], _, _, _, _ => by intro hm; simp [stagedExternals] at hm
  | .call .., _ :: _, [], _, _, _ => by intro hm; simp [stagedExternals] at hm

/-- **Which stage's rows each recorded external effect holds.** For the staged-execution record, `stagedExternals` has
one entry per stage whose first components are exactly the fetched records `knowns` in order; the recorded external
effects (`externals`) are exactly the concatenation of the entries' record lists, in order; and for the `n`-th entry
(fetched record `known`, records `es`), `knowns` has `known` at position `n` and every record of `es` holds
`known.rows` as its state (`x.store`). So the state an external-effect record holds is the rows fetched at the stage
that recorded it, not only the rows of some stage (`StagedRun.external_fetched`). No premise about the external DB.
Not stated: that the fetched rows are the DB's rows. -/
theorem StagedRun.external_at {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response} {knowns : List Known}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {exts : List Authz.ExternalResult} {response : Http.Response} {w w' : Void IO.RealWorld}
    (hs : StagedRun app shape driver principal generated h knowns commands externals exts response w w') :
    (stagedExternals app principal generated h knowns exts).map Prod.fst = knowns ∧
      externals = (stagedExternals app principal generated h knowns exts).flatMap Prod.snd ∧
      ∀ (n : Nat) (known : Known) (es : List Authz.External),
        (stagedExternals app principal generated h knowns exts)[n]? = some (known, es) →
          knowns[n]? = some known ∧ ∀ x ∈ es, x.store = known.rows := by
  refine ⟨?_, ?_, stagedExternals_fetched app principal generated h knowns exts⟩
  · induction hs with
    | pure a w => rfl
    | call hload hshape hcov hfil hplan hexec hsign hrest ih =>
      simp only [stagedExternals, List.map_cons, ih]
  · induction hs with
    | pure a w => rfl
    | call hload hshape hcov hfil hplan hexec hsign hrest ih =>
      simp only [stagedExternals, List.flatMap_cons, ← ih]

/-- The operations the stages of one staged execution issued, stage by stage and in order, each list paired with the
    record that stage fetched: at each call, the fetched record `known` and the operations `Authz.step` issued on the
    rows of that record (`known.rows`) with the external-effect result obtained at that stage, then the same for the
    continuation applied to that result. A function of the handler and the two lists a staged-execution record holds
    (`knowns`, `exts`), like `stagedResults`; it reads no IO state. An observation for the proofs, not an API. -/
def stagedIssued (app : App) (principal : Authz.Principal) (generated : Authz.Generated) :
    Handler Http.Response → List Known → List Authz.ExternalResult → List (Known × List Authz.Issued)
  | .call action key values query k, known :: knowns, ext :: exts =>
    (known, (Authz.step app.schema app.policies principal generated known.rows action key values query ext).issued) ::
      stagedIssued app principal generated
        (k (Authz.step app.schema app.policies principal generated known.rows action key values query ext).outcome)
        knowns exts
  | _, _, _ => []

/-- **The state each issued operation holds is built from the rows fetched at its stage.** For the staged-execution
record, `stagedIssued` has one entry per stage, whose first components are exactly the fetched records `knowns` in
order; the operations corresponding to the executed SQL (`commands`) are exactly the concatenation of the entries'
operation lists, in order; and within each entry the states the operations hold are chained from that stage's fetched
rows (`Authz.Coherent`): the first operation holds `known.rows`, and each later one holds the state obtained by applying
the stage's preceding operations to it with the model's `Store.apply`. So the state `StagedRun.sql` speaks about
(`i.store`) is determined by the fetched records `knowns` and the issued operations themselves. The chaining holds of
`stagedIssued` by its definition (`Authz.step_coherent`); what the record adds is that its fetched records and its
executed operations are the ones `stagedIssued` lists. (Of the entries of `stagedIssued`, not by this statement but by
`stagedIssued_shape` with `StageShape.read_store` and `StageShape.many`: every read of an entry holds `known.rows`
itself, and an entry with more than one operation is all such reads or all deletes; of the record's operations, by
this statement combined with them.)
No premise about the external DB. Not stated: that the
fetched rows are the DB's rows (`StagedRun.chain` under `Snapshots`), or that PostgreSQL changes the DB as
`Store.apply` changes the model. -/
theorem StagedRun.issued {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response} {knowns : List Known}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {exts : List Authz.ExternalResult} {response : Http.Response} {w w' : Void IO.RealWorld}
    (hs : StagedRun app shape driver principal generated h knowns commands externals exts response w w') :
    (stagedIssued app principal generated h knowns exts).map Prod.fst = knowns ∧
      commands.map Prod.fst = (stagedIssued app principal generated h knowns exts).flatMap Prod.snd ∧
      ∀ p ∈ stagedIssued app principal generated h knowns exts, ∃ s, Authz.Coherent p.1.rows p.2 s := by
  induction hs with
  | pure a w => exact ⟨rfl, rfl, by intro p hm; simp [stagedIssued] at hm⟩
  | @call action key values query k known commands rest knowns externals ext exts response w w₁ w₂ w₃ w' hload hshape
      hcov hfil hplan hexec hsign hrest ih =>
    obtain ⟨hk, hc, hco⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · simp only [stagedIssued, List.map_cons, hk]
    · simp only [stagedIssued, List.map_append, List.flatMap_cons, planCommands_issued _ _ _ _ hplan, hc]
    · intro p hm
      simp only [stagedIssued, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact ⟨_, Authz.step_coherent _ _ _ _ _ _ _ _ _ _⟩
      · exact hco p hm

/-! ### The shape of what one stage issues

`Authz.Coherent` chains the states of a stage's operations but does not say what the operations are. The statements
below read the shape off the actual `Authz.step` (a case analysis of `Authz.step`, `Authz.stepOp` and
`Authz.externalStep`, and an induction over the plan in `Authz.cascadeRun`). They are statements about the pure
decision and read no IO state; the theorems about `Authz.step`, `Authz.stepOp` and the three lists of entries have no
premise. -/

/-- The shape of the operations one stage issues from the state `store`: either every operation is a read that holds
    `store` itself (the empty list included), or the list is one operation preceded by deletes, where the last
    operation is itself a delete if any delete precedes it and holds `store` itself if none does. A list of one read
    that holds `store` satisfies both. Not part of this shape (it says only that they are deletes): which rows the preceding
    deletes remove and by which action each was decided (`StepIssues`, `step_issues`, `StagedRun.cascade`;
    `Authz.cascadeRun_authorized`), and the states they hold (`Authz.Coherent`). -/
def StageShape (store : Store) (issued : List Authz.Issued) : Prop :=
  (∀ i ∈ issued, i.store = store ∧ ∃ table key, i.op = .read table key) ∨
    ∃ deletes last, issued = deletes ++ [last] ∧
      (∀ i ∈ deletes, ∃ table key, i.op = .delete table key) ∧
      (deletes ≠ [] → ∃ table key, last.op = .delete table key) ∧
      (deletes = [] → last.store = store)

private theorem cascadeRun_deletes (schema : Authz.Schema) (policies : Cedar.Spec.Policies)
    (principal : Authz.Principal) (generated : Authz.Generated) :
    ∀ (store : Store) (plan : List (Cedar.Spec.EntityUID × Table × Key)) (s : Store) (issued : List Authz.Issued),
      Authz.cascadeRun schema policies principal generated store plan = some (s, issued) →
        (∀ i ∈ issued, ∃ table key, i.op = .delete table key) ∧ (issued = [] → plan = [] ∧ s = store)
  | store, [], s, issued, h => by
    simp only [Authz.cascadeRun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp, fun _ => ⟨rfl, rfl⟩⟩
  | store, (action, t, k) :: rest, s, issued, h => by
    simp only [Authz.cascadeRun] at h
    split at h
    · split at h
      · rename_i s' issued' hrest
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨?_, by simp⟩
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact ⟨t, k, rfl⟩
        · exact (cascadeRun_deletes schema policies principal generated _ rest s' issued' hrest).1 i hi
      · cases h
    · cases h

private theorem deletePlan_delete (schema : Authz.Schema) (store : Store) (op : Operation)
    (h : Authz.deletePlan schema store op ≠ []) : ∃ table key, op = .delete table key := by
  cases op with
  | delete t k => exact ⟨t, k, rfl⟩
  | _ => exact absurd rfl h

/-- What the actual `Authz.stepOp` issues from `store` has the shape `StageShape store`. (By the definition, not by
    this statement: the list is empty, or `op` preceded by the deletes `Authz.cascadeRun` issued.) Deletes precede the
    last operation only when it is a delete, and with none before it, it holds `store`. No premise. -/
theorem stepOp_shape (schema : Authz.Schema) (policies : Cedar.Spec.Policies) (principal : Authz.Principal)
    (generated : Authz.Generated) (store : Store) (action : Cedar.Spec.EntityUID) (effect : Nyxis.Db.Effect)
    (op : Operation) :
    StageShape store (Authz.stepOp schema policies principal generated store action effect op).issued := by
  have hnil : StageShape store [] := .inl (by simp)
  unfold Authz.stepOp
  split
  · split
    · split
      · exact hnil
      · split
        · exact hnil
        · rename_i s issued hrun
          obtain ⟨hdel, hempty⟩ := cascadeRun_deletes schema policies principal generated store _ s issued hrun
          split
          · refine .inr ⟨issued, _, rfl, hdel, ?_, ?_⟩
            · intro hne
              refine deletePlan_delete schema store op ?_
              intro hp
              rw [hp] at hrun
              simp only [Authz.cascadeRun, Option.some.injEq, Prod.mk.injEq] at hrun
              exact hne hrun.2.symm
            · intro he
              exact (hempty he).2
          · exact hnil
    · exact hnil
  · exact hnil

/-- **What one call of the actual `Authz.step` issues from `store` has the shape `StageShape store`.** For every
    schema, policy set, principal, generated values, call and external-effect result; no premise. By the definitions
    (the cases of the proof), not by this statement: for a list effect every operation is a read that holds `store`;
    an external effect issues no operation; any other effect issues what `Authz.stepOp` issues (`stepOp_shape`); an
    action without an effect issues nothing. -/
theorem step_shape (schema : Authz.Schema) (policies : Cedar.Spec.Policies) (principal : Authz.Principal)
    (generated : Authz.Generated) (store : Store) (action : Cedar.Spec.EntityUID) (key : Key) (values : Row)
    (query : ListQuery) (external : Authz.ExternalResult) :
    StageShape store (Authz.step schema policies principal generated store action key values query external).issued := by
  have hnil : StageShape store [] := .inl (by simp)
  simp only [Authz.step]
  split
  · exact hnil
  · rename_i effect heff
    obtain ⟨kind, table⟩ := effect
    cases kind
    case list =>
      refine .inl ?_
      intro i hi
      obtain ⟨kv, _, rfl⟩ := List.mem_map.mp hi
      exact ⟨rfl, _, _, rfl⟩
    all_goals first
      | exact stepOp_shape schema policies principal generated store action _ _
      | (simp only [Authz.externalStep]; split <;> [split; skip] <;> exact hnil)

/-- In a list of the shape `StageShape store`, every read holds `store` itself. -/
theorem StageShape.read_store {store : Store} {issued : List Authz.Issued} (h : StageShape store issued)
    (i : Authz.Issued) (hi : i ∈ issued) (table : Table) (key : Key) (hop : i.op = .read table key) :
    i.store = store := by
  rcases h with h | ⟨deletes, last, rfl, hdel, hlast, hstore⟩
  · exact (h i hi).1
  · rcases List.mem_append.mp hi with hd | hl
    · obtain ⟨t, k, hd⟩ := hdel i hd
      rw [hd] at hop; cases hop
    · obtain rfl := List.mem_singleton.mp hl
      cases deletes with
      | nil => exact hstore rfl
      | cons d ds =>
        obtain ⟨t, k, hd⟩ := hlast (by simp)
        rw [hd] at hop; cases hop

/-- A list of the shape `StageShape store` with more than one operation is either all reads that hold `store`, or
    all deletes. So more than one write in one stage is always a run of deletes. -/
theorem StageShape.many {store : Store} {issued : List Authz.Issued} (h : StageShape store issued)
    (hlen : 1 < issued.length) :
    (∀ i ∈ issued, i.store = store ∧ ∃ table key, i.op = .read table key) ∨
      ∀ i ∈ issued, ∃ table key, i.op = .delete table key := by
  rcases h with h | ⟨deletes, last, rfl, hdel, hlast, _⟩
  · exact .inl h
  · refine .inr ?_
    have hne : deletes ≠ [] := by
      intro he; subst he; simp at hlen
    intro i hi
    rcases List.mem_append.mp hi with hd | hl
    · exact hdel i hd
    · obtain rfl := List.mem_singleton.mp hl
      exact hlast hne

/-- **Every entry of `stagedIssued` has the shape `StageShape` from the rows that stage fetched.** For every handler
    and every two lists: the operations of each entry are either all reads that hold `known.rows` itself, or one
    operation preceded by deletes (`StageShape`; with `StageShape.read_store` every read of an entry holds
    `known.rows`, and with `StageShape.many` an entry with more than one operation is all such reads or all deletes).
    A statement about the function `stagedIssued`, with no premise; that the fetched records and executed operations
    of a staged-execution record are the ones `stagedIssued` lists is `StagedRun.issued`. -/
theorem stagedIssued_shape (app : App) (principal : Authz.Principal) (generated : Authz.Generated) :
    ∀ (h : Handler Http.Response) (knowns : List Known) (exts : List Authz.ExternalResult),
      ∀ p ∈ stagedIssued app principal generated h knowns exts, StageShape p.1.rows p.2
  | .call action key values query k, known :: knowns, ext :: exts => by
    intro p hm
    simp only [stagedIssued, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact step_shape _ _ _ _ _ _ _ _ _ _
    · exact stagedIssued_shape app principal generated _ knowns exts p hm
  | .pure _, _, _ => by intro p hm; simp [stagedIssued] at hm
  | .call .., [], _ => by intro p hm; simp [stagedIssued] at hm
  | .call .., _ :: _, [] => by intro p hm; simp [stagedIssued] at hm

/-- What one call of `Authz.step` issues from `store`, in the model's terms: nothing; or, for a list effect of the
    action, the reads of the rows `query` selects among the permitted ones, each holding `store`; or, for an action whose
    effect is a read, an insert, an update or a delete, exactly the list `Authz.cascadeRun` issues from `store` for
    `Authz.deletePlan` of the call's operation (`Operation.ofEffect`) (the deletes, ending in the state `s`), followed
    by the call's own operation holding `s`; each of those deletes is for the same principal and generated values,
    authorized on the state it holds, and the deletion of a row of the plan by that plan's action
    (`Authz.cascadeRun_authorized`). A definition (the three cases); that the actual `Authz.step` issues a list of
    this form is `step_issues`. -/
def StepIssues (schema : Authz.Schema) (policies : Cedar.Spec.Policies) (principal : Authz.Principal)
    (generated : Authz.Generated) (store : Store) (action : Cedar.Spec.EntityUID) (key : Key) (values : Row)
    (query : ListQuery) (issued : List Authz.Issued) : Prop :=
  issued = [] ∨
  (∃ table, schema.effectOf action = some ⟨.list, table⟩ ∧
      issued = (query.select (Authz.permittedRows schema policies principal generated store action table query)).map
        (fun kv => (⟨principal, generated, store, action, .read table kv.1⟩ : Authz.Issued))) ∨
  ∃ effect s deletes, schema.effectOf action = some effect ∧
    (effect.kind = .read ∨ effect.kind = .insert ∨ (∃ columns, effect.kind = .update columns) ∨
      effect.kind = .delete) ∧
    Authz.cascadeRun schema policies principal generated store
      (Authz.deletePlan schema store (Operation.ofEffect effect key values)) = some (s, deletes) ∧
    issued = deletes ++ [⟨principal, generated, s, action, Operation.ofEffect effect key values⟩] ∧
    ∀ i ∈ deletes, i.principal = principal ∧ i.generated = generated ∧ Authz.Authorized schema policies i ∧
      ∃ t k, i.op = .delete t k ∧
        (i.action, t, k) ∈ Authz.deletePlan schema store (Operation.ofEffect effect key values)

/-- **What the actual `Authz.stepOp` issues from `store`:** nothing, or exactly the list `Authz.cascadeRun` issues from
    `store` for `Authz.deletePlan schema store op` (the deletes, ending in the state `s`) followed by `op` itself
    holding `s`, where each delete is for the same principal and generated values, authorized on the state it holds,
    and the deletion of a row of the plan by that plan's action (`Authz.cascadeRun_authorized`). For every schema,
    policy set, principal, generated values, action, effect and operation; no premise. -/
theorem stepOp_issues (schema : Authz.Schema) (policies : Cedar.Spec.Policies) (principal : Authz.Principal)
    (generated : Authz.Generated) (store : Store) (action : Cedar.Spec.EntityUID) (effect : Nyxis.Db.Effect)
    (op : Operation) :
    (Authz.stepOp schema policies principal generated store action effect op).issued = [] ∨
      ∃ s deletes, Authz.cascadeRun schema policies principal generated store (Authz.deletePlan schema store op)
          = some (s, deletes) ∧
        (Authz.stepOp schema policies principal generated store action effect op).issued
          = deletes ++ [⟨principal, generated, s, action, op⟩] ∧
        ∀ i ∈ deletes, i.principal = principal ∧ i.generated = generated ∧ Authz.Authorized schema policies i ∧
          ∃ t k, i.op = .delete t k ∧ (i.action, t, k) ∈ Authz.deletePlan schema store op := by
  unfold Authz.stepOp
  split
  · split
    · split
      · exact .inl rfl
      · split
        · exact .inl rfl
        · rename_i s issued hrun
          split
          · exact .inr ⟨s, issued, hrun, rfl, fun i hi => by
              obtain ⟨hp, hg, ha, t, k, hop, hmem⟩ :=
                Authz.cascadeRun_authorized schema policies principal generated _ _ s issued hrun i hi
              exact ⟨hp, hg, ha, t, k, hop, hmem⟩⟩
          · exact .inl rfl
    · exact .inl rfl
  · exact .inl rfl

/-- **What one call of the actual `Authz.step` issues from `store` is a list of the form `StepIssues`.** For every
    schema, policy set, principal, generated values, call and external-effect result; no premise. In particular, for a
    read, insert, update or delete action the operations issued are exactly the deletes `Authz.cascadeRun` issued for
    the declared cascade (`Authz.deletePlan` of the call's operation) followed by the call's own operation; the
    action of each delete is the one `Authz.cascadeRun_authorized` states. By the definitions, not by this statement:
    an external effect issues nothing and an action with no effect issues nothing. -/
theorem step_issues (schema : Authz.Schema) (policies : Cedar.Spec.Policies) (principal : Authz.Principal)
    (generated : Authz.Generated) (store : Store) (action : Cedar.Spec.EntityUID) (key : Key) (values : Row)
    (query : ListQuery) (external : Authz.ExternalResult) :
    StepIssues schema policies principal generated store action key values query
      (Authz.step schema policies principal generated store action key values query external).issued := by
  have hnil : StepIssues schema policies principal generated store action key values query [] := .inl rfl
  simp only [Authz.step]
  split
  · exact hnil
  · rename_i effect heff
    obtain ⟨kind, table⟩ := effect
    cases kind
    case list => exact .inr (.inl ⟨table, heff, rfl⟩)
    all_goals first
      | (rcases stepOp_issues schema policies principal generated store action _ (Operation.ofEffect ⟨_, table⟩ key values)
            with h | ⟨s, deletes, hrun, hi, hauth⟩
         · rw [h]; exact hnil
         · exact .inr (.inr ⟨_, s, deletes, heff, by simp, hrun, hi, hauth⟩))
      | (simp only [Authz.externalStep]; split <;> [split; skip] <;> exact hnil)

/-- The call of each completed stage of a staged execution, in order: at each call (with a fetched record and an
    external-effect result both remaining) the action, primary key, proposed values and query the handler passed, then
    the same for the continuation applied to that stage's result (`Authz.step` on the fetched rows). A function of the
    handler and the two lists a staged-execution record holds (`knowns`, `exts`), like `stagedIssued`; it reads no IO
    state. An observation for the proofs, not an API. -/
def stagedCalls (app : App) (principal : Authz.Principal) (generated : Authz.Generated) :
    Handler Http.Response → List Known → List Authz.ExternalResult →
      List (Cedar.Spec.EntityUID × Key × Row × ListQuery)
  | .call action key values query k, known :: knowns, ext :: exts =>
    (action, key, values, query) ::
      stagedCalls app principal generated
        (k (Authz.step app.schema app.policies principal generated known.rows action key values query ext).outcome)
        knowns exts
  | _, _, _ => []

/-- **Every entry of `stagedIssued` is what the model issues for the call of its stage.** For every handler and every
    two lists, and every position `n`: if the `n`-th entry of `stagedIssued` is the fetched record `known` with the
    operations `issued`, then `knowns` has `known` at `n`, the `n`-th call of the handler (`stagedCalls`) is some
    `action key values query`, and `issued` has the form `StepIssues` from `known.rows` for that call: nothing, the
    reads of a list, or exactly the deletes `Authz.cascadeRun` issued for `Authz.deletePlan` of the call's operation
    followed by the call's own operation. No premise; the entries are `Authz.step`'s `issued` by the definition of
    `stagedIssued`, so this is `step_issues` read at each stage. -/
theorem stagedIssued_cascade (app : App) (principal : Authz.Principal) (generated : Authz.Generated) :
    ∀ (h : Handler Http.Response) (knowns : List Known) (exts : List Authz.ExternalResult) (n : Nat)
      (known : Known) (issued : List Authz.Issued),
      (stagedIssued app principal generated h knowns exts)[n]? = some (known, issued) →
        knowns[n]? = some known ∧ ∃ action key values query,
          (stagedCalls app principal generated h knowns exts)[n]? = some (action, key, values, query) ∧
          StepIssues app.schema app.policies principal generated known.rows action key values query issued
  | .call action key values query k, kn :: knowns, ext :: exts, n, known, issued => by
    intro hm
    cases n with
    | zero =>
      simp only [stagedIssued, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨by simp, action, key, values, query, by simp [stagedCalls],
        step_issues _ _ _ _ _ _ _ _ _ _⟩
    | succ n =>
      simp only [stagedIssued, List.getElem?_cons_succ] at hm
      obtain ⟨h1, action', key', values', query', h2, h3⟩ :=
        stagedIssued_cascade app principal generated _ knowns exts n known issued hm
      exact ⟨by simpa using h1, action', key', values', query', by simpa [stagedCalls] using h2, h3⟩
  | .pure _, _, _, _, _, _ => by intro hm; simp [stagedIssued] at hm
  | .call .., [], _, _, _, _ => by intro hm; simp [stagedIssued] at hm
  | .call .., _ :: _, [], _, _, _ => by intro hm; simp [stagedIssued] at hm

/-- **The operations of each stage of the actual staged execution are what the model issues for that stage's call.**
    For the staged-execution record: `stagedIssued` has one entry per stage whose first components are exactly the
    fetched records `knowns` in order, the operations corresponding to the executed SQL (`commands`) are exactly the
    concatenation of the entries' operation lists (`StagedRun.issued`), and for the `n`-th entry (fetched record
    `known`, operations `issued`) the `n`-th call of the handler is some `action key values query` and `issued` has the
    form `StepIssues` from `known.rows`: nothing, the reads of a list, or exactly the deletes `Authz.cascadeRun` issued
    for `Authz.deletePlan` of the call's operation followed by the call's own operation (the action of each delete as
    in `Authz.cascadeRun_authorized`, which `StepIssues` carries). So the deletes before the last operation of an entry
    of the actual run are the cascade of the declared references, not an arbitrary run of deletes. No premise about the
    external DB. Not stated: that the fetched rows are the DB's rows, and that PostgreSQL deletes the same rows as
    `Store.apply`. -/
theorem StagedRun.cascade {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response} {knowns : List Known}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {exts : List Authz.ExternalResult} {response : Http.Response} {w w' : Void IO.RealWorld}
    (hs : StagedRun app shape driver principal generated h knowns commands externals exts response w w') :
    (stagedIssued app principal generated h knowns exts).map Prod.fst = knowns ∧
      commands.map Prod.fst = (stagedIssued app principal generated h knowns exts).flatMap Prod.snd ∧
      ∀ (n : Nat) (known : Known) (issued : List Authz.Issued),
        (stagedIssued app principal generated h knowns exts)[n]? = some (known, issued) →
          knowns[n]? = some known ∧ ∃ action key values query,
            (stagedCalls app principal generated h knowns exts)[n]? = some (action, key, values, query) ∧
            StepIssues app.schema app.policies principal generated known.rows action key values query issued :=
  ⟨hs.issued.1, hs.issued.2.1, stagedIssued_cascade app principal generated h knowns exts⟩

/-- **The rows a staged execution passes to the handler are rows fetched at the same stage.** `StagedRun.outcomes`
with the state named: for the staged-execution record, the `n`-th result the stages passed to the continuation
(`stagedResults`) belongs to the `n`-th fetched record `known` of `knowns`, and every (primary key, row) pair that
result carries is the row that an authorized read of that primary key for the same principal and generated values,
among the operations issued in the same record, points to in the rows fetched at that stage (`known.rows`); the state
that read holds (`i.store`) is `known.rows` itself. No premise about the external DB. Not stated: that the fetched
rows are the DB's rows (`StagedRun.chain` under `Snapshots`). -/
theorem StagedRun.outcomes_fetched {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response} {knowns : List Known}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {exts : List Authz.ExternalResult} {response : Http.Response} {w w' : Void IO.RealWorld}
    (hs : StagedRun app shape driver principal generated h knowns commands externals exts response w w') :
    ∀ (n : Nat) (ko : Key × Outcome), (stagedResults app principal generated h knowns exts)[n]? = some ko →
      ∃ known, knowns[n]? = some known ∧ ∀ kv ∈ ko.2.entries ko.1,
        ∃ i ∈ commands.map Prod.fst,
          i.principal = principal ∧ i.generated = generated ∧ Authz.Authorized app.schema app.policies i ∧
          i.store = known.rows ∧ ∃ table, i.op = .read table kv.1 ∧ known.rows.find? table kv.1 = some kv.2 := by
  induction hs with
  | pure a w => intro n ko hm; simp [stagedResults] at hm
  | @call action key values query k known commands rest knowns externals ext exts response w w₁ w₂ w₃ w' hload hshape
      hcov hfil hplan hexec hsign hrest ih =>
    intro n ko hm
    cases n with
    | zero =>
      simp only [stagedResults, List.getElem?_cons_zero, Option.some.injEq] at hm
      subst hm
      refine ⟨known, by simp, ?_⟩
      intro kv hkv
      obtain ⟨i, hi, hp, hg, ha, hstore, _, table, hop, hfind⟩ :=
        step_entries app.schema app.policies principal generated known.rows action key values query ext kv hkv
      refine ⟨i, ?_, hp, hg, ha, hstore, table, hop, hfind⟩
      rw [List.map_append]
      apply List.mem_append_left
      rw [planCommands_issued _ _ _ _ hplan]
      exact hi
    | succ n =>
      simp only [stagedResults, List.getElem?_cons_succ] at hm
      obtain ⟨known', hk, hrest'⟩ := ih n ko hm
      refine ⟨known', by simpa using hk, ?_⟩
      intro kv hkv
      obtain ⟨i, hi, hrest''⟩ := hrest' kv hkv
      exact ⟨i, by rw [List.map_append]; exact List.mem_append_right _ hi, hrest''⟩

/-- Under the consistency of each stage's fetch with the whole state (`Chain`; derived from the per-SELECT premise
`Snapshots` by `StagedRun.chain`) and a canonical initial state, the list of the results the stages passed to the
continuation is exactly the list of results the pure `runHandler` passes to the continuations on the same initial
state and the same external-effect results (`ReadSafety.outcomes`, the list `ReadSafety.replay_runHandler` and
`ReadSafety.outcomes_row_authorized` speak about). -/
theorem StagedRun.outcomes_model {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response} {knowns : List Known}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {exts : List Authz.ExternalResult} {response : Http.Response} {w w' : Void IO.RealWorld}
    (hs : StagedRun app shape driver principal generated h knowns commands externals exts response w w') :
    ∀ full : Store, full.WellFormed → Chain app.schema app.policies principal generated full h knowns exts →
      stagedOutcomes app principal generated h knowns exts
        = ReadSafety.outcomes app.schema app.policies principal generated full exts h := by
  induction hs with
  | pure a w =>
    intro full _ _
    rfl
  | call hload hshape hcov hfil hplan hexec hsign hrest ih =>
    intro full hwf hc
    cases hc with
    | call hcons hchain =>
      obtain ⟨ho, _, _⟩ :=
        Authz.step_eq_of_fetched app.schema app.policies _ full principal generated _ _ _ _ _ hcons hwf hcov hfil
      rw [ho] at ih
      have hrest' := ih _ (Authz.step_store_wf _ _ _ _ _ _ _ _ _ _ hwf) hchain
      simp only [stagedOutcomes, stagedResults, ReadSafety.outcomes, calls, List.map_cons, List.headD_cons,
        List.tail_cons] at hrest' ⊢
      rw [ho, hrest']

/-- The fixed response for a transaction that ended with the error `CallSend.invalidResponse` (raised by
    `CallSend.finish` when a 2xx response of an external API call (`sync`) did not match its declared type; that no
    other IO of the transaction raises an error with that message is not stated). It contains
    no diagnostics or response body. The transaction ended with that failure, with one ROLLBACK attempt whenever its
    idle check had passed (the failure path of `Postgres.transaction`, `handleStaged_gateway`); what PostgreSQL undid
    is not stated. -/
def gatewayResponse : Http.Response := { status := .badGateway, body := "external response invalid" }

/-- The fixed body of the answer to a request after other sources were applied: the text of the fixed 503
    `applied sources changed`. `AppliedGuard.changedBody` is this same definition. -/
def changedBody : String := "applied sources changed"

/-- The fixed error with which a refusing gate (`AppliedGuard.pin`) ends its transaction after it found other applied
    sources. `AppliedGuard.changedError` is this same definition. -/
def changedError : IO.Error := IO.userError changedBody

/-- Whether it is `changedError` (determined only by the exception value, as `CallSend.isInvalidResponse` is). That no
    other failure of a transaction carries this value (`IO.userError "applied sources changed"`) is not stated by a
    theorem: the response is chosen from the value alone. -/
def isChanged : IO.Error → Bool
  | .userError msg => msg == changedBody
  | _ => false

/-- The fixed response for a transaction that ended with `changedError` (a refusing gate): the fixed 503
    `applied sources changed`, no diagnostics. It is the response `AppliedGuard.wrap` gives for `Decision.changed` once built
    (`PostgresHttp.respond_changed_wire`: the same built response; what the server library sends is not stated). -/
def changedResponse : Http.Response := { status := .serviceUnavailable, body := changedBody }

theorem isChanged_changedError : isChanged changedError = true := by
  simp [isChanged, changedError, IO.userError]

/-- The two fixed errors are exclusive, for every exception: one that `isChanged` accepts is not the external-response
    error, so the order of the two tests in `checkedTransaction` does not matter. -/
theorem isChanged_not_invalid (e : IO.Error) (h : isChanged e = true) : CallSend.isInvalidResponse e = false := by
  cases e <;> simp_all [isChanged, CallSend.isInvalidResponse, changedBody, CallSend.invalidResponseMessage]

theorem changedError_not_invalid : CallSend.isInvalidResponse changedError = false :=
  isChanged_not_invalid _ isChanged_changedError

theorem invalidResponse_not_changed : isChanged CallSend.invalidResponse = false := by
  simp only [isChanged, CallSend.invalidResponse, changedBody, CallSend.invalidResponseMessage]
  decide

/-- Check the schema before starting a transaction and map two fixed failures after the transaction has failed: an
    invalid external response to the fixed 502, and the refusal of the gate after other sources were applied to the
    fixed 503 `applied sources changed`. All other exceptions propagate unchanged. -/
private def checkedTransaction (app : App) (shape : PostgresShape.Shape)
    (transaction : IO Http.Response) : IO Http.Response := do
  let .ok () := PostgresShape.validateSchema shape app.schema | invalid
  try transaction
  catch e =>
    if CallSend.isInvalidResponse e then pure gatewayResponse
    else if isChanged e then pure changedResponse
    else throw e

/-- Successful completion preserves the transaction's response and final IO state, or follows its invalid-response
    failure with the fixed 502 in that same state, or follows its failure with `changedError` with the fixed 503
    `changedResponse` in that same state. Schema validation succeeds in each case. -/
private theorem checkedTransaction_success (app : App) (shape : PostgresShape.Shape)
    (transaction : IO Http.Response) (w w' : Void IO.RealWorld) (response : Http.Response)
    (h : checkedTransaction app shape transaction w = .ok response w') :
    PostgresShape.validateSchema shape app.schema = .ok () ∧
    (transaction w = .ok response w' ∨
      (response = gatewayResponse ∧ ∃ e, CallSend.isInvalidResponse e = true ∧ transaction w = .error e w') ∨
      (response = changedResponse ∧ ∃ e, isChanged e = true ∧ transaction w = .error e w')) := by
  unfold checkedTransaction at h
  cases hv : PostgresShape.validateSchema shape app.schema with
  | error e =>
    simp only [hv] at h
    change EST.Out.error _ _ = EST.Out.ok _ _ at h
    cases h
  | ok u =>
    cases u
    simp only [hv] at h
    refine ⟨rfl, ?_⟩
    change EST.tryCatch transaction
      (fun e => if CallSend.isInvalidResponse e then pure gatewayResponse
        else if isChanged e then pure changedResponse else throw e) w = .ok response w' at h
    unfold EST.tryCatch at h
    cases ht : transaction w with
    | error e wt =>
      simp only [ht] at h
      by_cases hinv : CallSend.isInvalidResponse e = true
      · simp only [hinv, ↓reduceIte] at h
        change EST.Out.ok gatewayResponse wt = EST.Out.ok response w' at h
        cases h
        exact Or.inr (Or.inl ⟨rfl, e, hinv, rfl⟩)
      · by_cases hch : isChanged e = true
        · simp only [hinv, hch, ↓reduceIte] at h
          change EST.Out.ok changedResponse wt = EST.Out.ok response w' at h
          cases h
          exact Or.inr (Or.inr ⟨rfl, e, hch, rfl⟩)
        · simp only [hinv, hch] at h
          change EST.Out.error e wt = EST.Out.ok response w' at h
          cases h
    | ok value wt =>
      simp only [ht] at h
      change EST.Out.ok value wt = EST.Out.ok response w' at h
      cases h
      exact Or.inl rfl

/-- What runs first on the connection of a request's transaction, right after the checked `BEGIN` and before the
    body: an action that returns to let the body run, or fails to end the transaction with that error (one ROLLBACK
    attempt follows, as for any failure of the body). The real startup passes `AppliedGuard.pin guard`. -/
abbrev Gate := LeanPq.Handle → IO Unit

/-- The gate that does nothing (for the checks of `Test/` that call the backends directly, and for
    `PostgresHttp.handleServed`, which the real startup does not use). -/
def ungated : Gate := fun _ => pure ()

/-- `ungated` returns at once and leaves the IO state as it is. -/
theorem ungated_ok (conn : LeanPq.Handle) (w : Void IO.RealWorld) : ungated conn w = .ok () w := rfl

/-- A transaction body behind a gate: the gate first, then the body on the same connection, from the state the gate
    left. -/
def gated (gate : Gate) (body : LeanPq.Handle → IO Http.Response) (conn : LeanPq.Handle) : IO Http.Response := do
  gate conn
  body conn

/-- A gated body terminates normally exactly when the gate returned and then the body terminated normally from the
    state the gate left. -/
theorem gated_ok_iff (gate : Gate) (body : LeanPq.Handle → IO Http.Response) (conn : LeanPq.Handle)
    (w w' : Void IO.RealWorld) (response : Http.Response) :
    gated gate body conn w = .ok response w' ↔ ∃ wg, gate conn w = .ok () wg ∧ body conn wg = .ok response w' := by
  unfold gated
  rw [IOTrace.bind_ok]
  constructor
  · rintro ⟨⟨⟩, wg, hg, hb⟩
    exact ⟨wg, hg, hb⟩
  · rintro ⟨wg, hg, hb⟩
    exact ⟨(), wg, hg, hb⟩

/-- A gated body ends with an error exactly when the gate ended with it, or the gate returned and then the body ended
    with it from the state the gate left. -/
theorem gated_error_iff (gate : Gate) (body : LeanPq.Handle → IO Http.Response) (conn : LeanPq.Handle)
    (w w' : Void IO.RealWorld) (e : IO.Error) :
    gated gate body conn w = .error e w' ↔
      gate conn w = .error e w' ∨ ∃ wg, gate conn w = .ok () wg ∧ body conn wg = .error e w' := by
  unfold gated
  rw [IOTrace.bind_error]
  constructor
  · rintro (h | ⟨⟨⟩, wg, hg, hb⟩)
    · exact .inl h
    · exact .inr ⟨wg, hg, hb⟩
  · rintro (h | ⟨wg, hg, hb⟩)
    · exact .inl h
    · exact .inr ⟨(), wg, hg, hb⟩

/-- The body of the transaction on one connection: selects the handler by routing (for a scheduled-job start, that
    selection; `App.handlerOf`) and interprets it in stages. -/
def stagedBody (app : App) (shape : PostgresShape.Shape) (external : ExternalSend.Config)
    (request : AuthenticatedRequest) (conn : LeanPq.Handle) : IO Http.Response :=
  match app.handlerOf request with
  | none => pure { status := .notFound, body := "not found" }
  | some handler => runStaged app shape (driver conn external) request.principal request.generated handler

/-- A new connection. Selects the handler by routing (for a scheduled-job start, that selection; `App.handlerOf`),
    interprets it in stages, and returns the handler's filtered response only after a checked COMMIT (or one of the two
    fixed responses below). Authentication is the
    responsibility of a separate part of the core; a principal chosen by the handler is not accepted. An effect of a
    kind with no external-effect configuration fails (exception; the whole request becomes 503), and other effects are
    unaffected. Only a failure whose error is `CallSend.invalidResponse` (the error for an external API
    response that did not match its declared type) is mapped, after the transaction's failure (with one ROLLBACK
    attempt once its idle
    check had passed), to the fixed 502
    (`gatewayResponse`). Only a failure whose error is `changedError` (the fixed error of a refusing gate,
    `AppliedGuard.pin`, which has found other applied sources) is mapped, in the same way, to the fixed 503
    `applied sources changed` (`changedResponse`, the response `AppliedGuard.wrap` gives for the decision `changed`).
    Other exceptions propagate unchanged (the fixed 503 `backend unavailable` at the entry point), including a failed
    read of the gate (when its error is neither of the two fixed values; that it is neither is not a theorem).
    The transaction's body is `gated gate (stagedBody …)`: after the checked `BEGIN`, `gate` runs on the connection
    first, and the handler's staged execution starts only if it returned. -/
def handleStaged (gate : Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config) (request : AuthenticatedRequest) : IO Http.Response :=
  checkedTransaction app shape (Postgres.withTransaction conninfo (gated gate (stagedBody app shape external request)))

/-- The fixed response to a notification whose ID is already recorded for the same service: a 2xx (so the service
    stops resending), built without the handler, the authorization layer or any other DB operation. -/
def alreadyReceivedResponse : Http.Response := { status := .ok, body := "notification already processed" }

/-- The body of a received notification's transaction on one connection: first records the pair (`service`,
    `eventId`) in nyxis's reserved table `_nyxis_received` (`PostgresSql.recordReceived`, `INSERT … ON CONFLICT DO
    NOTHING`). If the pair is already recorded (`INSERT 0 0`), the fixed 2xx `alreadyReceivedResponse` is returned
    without calling the handler, the authorization layer or any other DB operation; if it was inserted (`INSERT 0 1`),
    the handler runs exactly as in `handleStaged` (`stagedBody`) on the same connection; any other tag is a failure. -/
def receivedBody (app : App) (shape : PostgresShape.Shape) (external : ExternalSend.Config)
    (service eventId : String) (request : AuthenticatedRequest) (conn : LeanPq.Handle) : IO Http.Response := do
  let record := PostgresSql.recordReceived service eventId
  let result ← Postgres.exec conn record.sql record.parameters .commandOk
  let tag ← (PostgresWrite.reader result).tag
  if tag == "INSERT 0 0" then pure alreadyReceivedResponse
  else if tag == "INSERT 0 1" then stagedBody app shape external request conn
  else invalid

/-- A verified notification (`PostgresHttp.handleReceiving`) of the receiving service `service` whose notification ID is
    `eventId`, in one new SERIALIZABLE transaction (`Postgres.withTransactionKeep`) whose body is `receivedBody`. The
    transaction is COMMITted only when the response is 2xx (a duplicate's fixed 2xx, or the handler's 2xx). A non-2xx
    response of the handler ends the transaction with a checked ROLLBACK (that PostgreSQL then keeps none of the
    handler's DB operations, its `async` outbox rows or the record is Assumption 1, not stated) and is then returned
    unchanged, so a resend is applied as if for the first time (if that ROLLBACK
    itself fails, the transaction ends with that error, the `rollback` case of `Postgres.KeepFailure` in
    `ReceivedStopped`; that this error is never the external-response one or `changedError`, and so becomes the fixed
    503 `backend unavailable` rather than the 502 or the fixed 503 `applied sources changed`, is not stated). A failure (exception) after the idle check is followed by one
    ROLLBACK attempt (`handleReceived_error`); every failure but the external-response one and `changedError` propagates (the fixed 503
    `backend unavailable` at the entry point); after a `COMMIT` that was sent but whose check did not pass, PostgreSQL may already have
    committed (`handleReceived_error` does not state what it committed or undid). The external-response failure is
    the fixed 502 and `changedError` the fixed 503 `applied sources changed`, as in `handleStaged`. The transaction's body is `gated gate (receivedBody …)`: `gate` runs first on
    the connection after the checked `BEGIN`, before the record's INSERT.
    Two concurrent deliveries of the same notification serialize on the pair's primary key: at most one commits its
    record and its handler's operations; the other sees the pair (fixed 2xx) or fails without applying anything
    (PostgreSQL's serialization failure; a non-2xx; this serialization is PostgreSQL's and is not stated by a theorem).
    No statement nyxis generates deletes the record (not stated as a theorem over every entry point). -/
def handleReceived (gate : Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config) (service eventId : String) (request : AuthenticatedRequest) :
    IO Http.Response :=
  checkedTransaction app shape
    (Postgres.withTransactionKeep conninfo (fun response : Http.Response => response.status.isSuccess)
      (gated gate (receivedBody app shape external service eventId request)))

/-- The staged-execution record of one request. If routing has no match, there is no fetch, no SQL and no issuance, and
    the response is 404. -/
def StagedRequest (app : App) (shape : PostgresShape.Shape) (driver : Driver) (request : AuthenticatedRequest)
    (knowns : List Known) (commands : List (Authz.Issued × PostgresSql.Command)) (externals : List Authz.External)
    (exts : List Authz.ExternalResult) (response : Http.Response) (w w' : Void IO.RealWorld) : Prop :=
  match app.handlerOf request with
  | none =>
    knowns = [] ∧ commands = [] ∧ externals = [] ∧ exts = [] ∧
      response = { status := .notFound, body := "not found" } ∧ w' = w
  | some handler =>
    StagedRun app shape driver request.principal request.generated handler knowns commands externals exts response w w'

/-- For one request, the whole state `full` is a canonical map (`Map.WellFormed`: a condition on how the model
    represents the DB state — any set of rows has exactly one such representation, `Map.make` — not a trust in the DB),
    and each stage's fetch is consistent with the whole state at that point (`Chain`). -/
def ChainRequest (app : App) (full : Store) (request : AuthenticatedRequest) (knowns : List Known)
    (exts : List Authz.ExternalResult) : Prop :=
  full.WellFormed ∧
  match app.handlerOf request with
  | none => knowns = [] ∧ exts = []
  | some handler => Chain app.schema app.policies request.principal request.generated full handler knowns exts

/-- If each stage's fetch in the staged-execution record of one request is consistent with the whole state, the response
is exactly the response of the pure handleRequest on the same initial state together with the list of external-effect
results obtained from outside, and the list of operations corresponding to each executed SQL statement (principal,
generated values, action, operation) and the list of recorded external effects (principal, generated values, action,
target, proposed values, content: `Authz.External.view`) match handleRequest's issued list and record list. -/
theorem StagedRequest.model {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {request : AuthenticatedRequest} {knowns : List Known}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {exts : List Authz.ExternalResult} {response : Http.Response} {w w' : Void IO.RealWorld}
    (hs : StagedRequest app shape driver request knowns commands externals exts response w w') :
    ∀ full : Store, ChainRequest app full request knowns exts →
      response = (handleRequest app full { request with externals := exts }).result ∧
      (commands.map Prod.fst).map (fun i => (i.principal, i.generated, i.action, i.op))
        = (handleRequest app full { request with externals := exts }).issued.map
            (fun i => (i.principal, i.generated, i.action, i.op)) ∧
      externals.map Authz.External.view
        = (handleRequest app full { request with externals := exts }).external.map Authz.External.view := by
  intro full hc
  unfold StagedRequest at hs
  unfold ChainRequest at hc
  obtain ⟨hwf, hc⟩ := hc
  simp only [handleRequest, App.handlerOf_externals]
  split at hs
  · rename_i hr
    obtain ⟨_, rfl, rfl, rfl, rfl, _⟩ := hs
    simp [hr]
  · rename_i handler hr
    simp only [hr] at hc ⊢
    exact hs.model full hwf hc

/-- For one request starting in IO state `w`, the whole state `full` is a canonical map and the SELECTs of each stage
    read that stage's snapshot (`Snapshots`). If routing has no match there is no fetch and nothing is required of the
    DB. -/
def SnapshotRequest (app : App) (shape : PostgresShape.Shape) (driver : Driver) (full : Store)
    (request : AuthenticatedRequest) (knowns : List Known) (exts : List Authz.ExternalResult)
    (w : Void IO.RealWorld) : Prop :=
  full.WellFormed ∧
  match app.handlerOf request with
  | none => True
  | some handler => Snapshots app shape driver request.principal request.generated full handler knowns exts w

/-- `SnapshotRequest` with the premise of each stage stated on the cells the Reader returned (`CellSnapshots`). It is
    a premise and is not proved; `SnapshotRequest` follows from it (`CellSnapshotRequest.snapshotRequest`). -/
def CellSnapshotRequest (app : App) (shape : PostgresShape.Shape) (driver : Driver) (full : Store)
    (request : AuthenticatedRequest) (knowns : List Known) (exts : List Authz.ExternalResult)
    (w : Void IO.RealWorld) : Prop :=
  full.WellFormed ∧
  match app.handlerOf request with
  | none => True
  | some handler => CellSnapshots app shape driver request.principal request.generated full handler knowns exts w

/-- `SnapshotRequest` follows from `CellSnapshotRequest` (`CellSnapshots.snapshots`). So every theorem that takes
    `SnapshotRequest` holds under the premise stated on the cells. -/
theorem CellSnapshotRequest.snapshotRequest {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {full : Store} {request : AuthenticatedRequest} {knowns : List Known} {exts : List Authz.ExternalResult}
    {w : Void IO.RealWorld} (hc : CellSnapshotRequest app shape driver full request knowns exts w) :
    SnapshotRequest app shape driver full request knowns exts w := by
  unfold CellSnapshotRequest at hc
  unfold SnapshotRequest
  refine ⟨hc.1, ?_⟩
  have h2 := hc.2
  split at h2
  · trivial
  · exact h2.snapshots

/-- For the staged-execution record of one request, `ChainRequest` follows from `SnapshotRequest`
(`StagedRun.chain`). -/
theorem StagedRequest.chain {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {request : AuthenticatedRequest} {knowns : List Known}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {exts : List Authz.ExternalResult} {response : Http.Response} {w w' : Void IO.RealWorld}
    (hs : StagedRequest app shape driver request knowns commands externals exts response w w') :
    ∀ full : Store, SnapshotRequest app shape driver full request knowns exts w →
      ChainRequest app full request knowns exts := by
  intro full hsn
  unfold StagedRequest at hs
  unfold SnapshotRequest at hsn
  unfold ChainRequest
  obtain ⟨hwf, hsn⟩ := hsn
  refine ⟨hwf, ?_⟩
  split at hs
  · obtain ⟨rfl, _, _, rfl, _⟩ := hs
    simp
  · rename_i handler hr
    simp only [hr] at hsn ⊢
    exact hs.chain full hwf hsn

/-- Agreement with `handleRequest` with the per-SELECT premise in place of `ChainRequest`: if the SELECTs of each stage
of the actual staged execution read that stage's snapshot (`SnapshotRequest`), the response, the sequence of operations
corresponding to the executed SQL and the sequence of external-effect records agree with `handleRequest` on the same
initial state and the list of results obtained from outside (`StagedRequest.chain` then `StagedRequest.model`). -/
theorem StagedRequest.model_of_snapshots {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {request : AuthenticatedRequest} {knowns : List Known}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {exts : List Authz.ExternalResult} {response : Http.Response} {w w' : Void IO.RealWorld}
    (hs : StagedRequest app shape driver request knowns commands externals exts response w w') :
    ∀ full : Store, SnapshotRequest app shape driver full request knowns exts w →
      response = (handleRequest app full { request with externals := exts }).result ∧
      (commands.map Prod.fst).map (fun i => (i.principal, i.generated, i.action, i.op))
        = (handleRequest app full { request with externals := exts }).issued.map
            (fun i => (i.principal, i.generated, i.action, i.op)) ∧
      externals.map Authz.External.view
        = (handleRequest app full { request with externals := exts }).external.map Authz.External.view :=
  fun full hsn => hs.model full (hs.chain full hsn)

/-- For the staged-execution record of one request, the response can be reproduced by a replayer that does not receive
the Store (`ReadSafety.replayRequest`) from only the request and each stage's result list, and each successful single-row
read result (`Outcome.ok (some row)`) is the row that an authorized read for the same principal, issued in the same record,
points to in the state its decision record carries (if routing has no match, the result list is empty). -/
theorem StagedRequest.replay {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {request : AuthenticatedRequest} {knowns : List Known}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {exts : List Authz.ExternalResult} {response : Http.Response} {w w' : Void IO.RealWorld}
    (hs : StagedRequest app shape driver request knowns commands externals exts response w w') :
    ∃ os : List Outcome, ReadSafety.replayRequest app request os = some response ∧
      ∀ row, Outcome.ok (some row) ∈ os →
        ∃ i ∈ commands.map Prod.fst,
          i.principal = request.principal ∧ Authz.Authorized app.schema app.policies i ∧
          ∃ table key, i.op = .read table key ∧ i.store.find? table key = some row := by
  unfold StagedRequest at hs
  split at hs
  · rename_i hr
    obtain ⟨_, rfl, _, _, rfl, _⟩ := hs
    exact ⟨[], by simp [ReadSafety.replayRequest, hr], by intro row hm; simp at hm⟩
  · rename_i handler hr
    obtain ⟨os, hreplay, hrow⟩ := hs.replay
    exact ⟨os, by simp only [ReadSafety.replayRequest, hr]; exact hreplay, hrow⟩

/-- The results the stages of one request's staged execution passed to the continuation, each with the primary key of
    its call (`stagedResults` for the routed handler with the request's principal and generated values). Empty if
    routing has no match. -/
def requestStagedResults (app : App) (request : AuthenticatedRequest) (knowns : List Known)
    (exts : List Authz.ExternalResult) : List (Key × Outcome) :=
  match app.handlerOf request with
  | none => []
  | some handler => stagedResults app request.principal request.generated handler knowns exts

/-- The results the stages of one request's staged execution passed to the continuation, in order
    (`requestStagedResults` without the primary keys). -/
def requestStagedOutcomes (app : App) (request : AuthenticatedRequest) (knowns : List Known)
    (exts : List Authz.ExternalResult) : List Outcome :=
  (requestStagedResults app request knowns exts).map Prod.snd

/-- **The result list of one request's staged execution, named.** For the staged-execution record of one request, the
replayer that does not receive the Store (`ReadSafety.replayRequest`) reproduces the response from the request and
exactly the list of the results the stages passed to the continuation (`requestStagedOutcomes`, defined from the
record's fetched rows and external-effect results), and every (primary key, row) pair one of those results carries
(`Outcome.entries`: a successful single-row read's row, and each pair of a list result) is the row that an authorized
read of that primary key for the request's principal and generated values, issued in the same record, points to in the
state its decision record carries (`StagedRun.outcomes`; if routing has no match, the list is empty). -/
theorem StagedRequest.outcomes {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {request : AuthenticatedRequest} {knowns : List Known}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {exts : List Authz.ExternalResult} {response : Http.Response} {w w' : Void IO.RealWorld}
    (hs : StagedRequest app shape driver request knowns commands externals exts response w w') :
    ReadSafety.replayRequest app request (requestStagedOutcomes app request knowns exts) = some response ∧
      ∀ ko ∈ requestStagedResults app request knowns exts, ∀ kv ∈ ko.2.entries ko.1,
        ∃ i ∈ commands.map Prod.fst,
          i.principal = request.principal ∧ i.generated = request.generated ∧
          Authz.Authorized app.schema app.policies i ∧
          ∃ table, i.op = .read table kv.1 ∧ i.store.find? table kv.1 = some kv.2 := by
  unfold StagedRequest at hs
  cases hr : app.handlerOf request with
  | none =>
    simp only [hr] at hs
    obtain ⟨_, rfl, _, _, rfl, _⟩ := hs
    simp [requestStagedOutcomes, requestStagedResults, ReadSafety.replayRequest, hr]
  | some handler =>
    simp only [hr] at hs
    simp only [requestStagedOutcomes, requestStagedResults, ReadSafety.replayRequest, hr]
    exact hs.outcomes

/-- The operations the stages of one request's staged execution issued, stage by stage, each list paired with the
    record that stage fetched (`stagedIssued` for the routed handler with the request's principal and generated
    values). Empty if routing has no match. -/
def requestStagedIssued (app : App) (request : AuthenticatedRequest) (knowns : List Known)
    (exts : List Authz.ExternalResult) : List (Known × List Authz.Issued) :=
  match app.handlerOf request with
  | none => []
  | some handler => stagedIssued app request.principal request.generated handler knowns exts

/-- `StagedRun.issued` for the staged-execution record of one request (the record the theorems about the actual
`handleStaged` and `handleReceived` return): `requestStagedIssued` has one entry per stage whose first components are
exactly the fetched records `knowns`; the operations corresponding to the executed SQL are exactly the concatenation
of the entries' operation lists; and within each entry the states the operations hold are chained from that stage's
fetched rows (`Authz.Coherent`). If routing has no match, all three lists are empty. -/
theorem StagedRequest.issued {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {request : AuthenticatedRequest} {knowns : List Known}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {exts : List Authz.ExternalResult} {response : Http.Response} {w w' : Void IO.RealWorld}
    (hs : StagedRequest app shape driver request knowns commands externals exts response w w') :
    (requestStagedIssued app request knowns exts).map Prod.fst = knowns ∧
      commands.map Prod.fst = (requestStagedIssued app request knowns exts).flatMap Prod.snd ∧
      ∀ p ∈ requestStagedIssued app request knowns exts, ∃ s, Authz.Coherent p.1.rows p.2 s := by
  unfold StagedRequest at hs
  cases hr : app.handlerOf request with
  | none =>
    simp only [hr] at hs
    obtain ⟨rfl, rfl, _⟩ := hs
    simp [requestStagedIssued, hr]
  | some handler =>
    simp only [hr] at hs
    simp only [requestStagedIssued, hr]
    exact hs.issued

/-- `StagedRun.external_fetched` for the staged-execution record of one request: the state every recorded external
effect holds is the rows of one of the fetched records of `knowns` (no record if routing has no match). Which stage is
`StagedRequest.external_at`. -/
theorem StagedRequest.external_fetched {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {request : AuthenticatedRequest} {knowns : List Known}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {exts : List Authz.ExternalResult} {response : Http.Response} {w w' : Void IO.RealWorld}
    (hs : StagedRequest app shape driver request knowns commands externals exts response w w') :
    ∀ e ∈ externals, ∃ known ∈ knowns, e.store = known.rows := by
  unfold StagedRequest at hs
  cases hr : app.handlerOf request with
  | none =>
    simp only [hr] at hs
    obtain ⟨_, _, rfl, _⟩ := hs
    intro e he
    simp at he
  | some handler =>
    simp only [hr] at hs
    exact hs.external_fetched

/-- The external-effect records the stages of one request's staged execution recorded, stage by stage, each list paired
    with the record that stage fetched (`stagedExternals` for the routed handler with the request's principal and
    generated values). Empty if routing has no match. -/
def requestStagedExternals (app : App) (request : AuthenticatedRequest) (knowns : List Known)
    (exts : List Authz.ExternalResult) : List (Known × List Authz.External) :=
  match app.handlerOf request with
  | none => []
  | some handler => stagedExternals app request.principal request.generated handler knowns exts

/-- The call of each completed stage of one request's staged execution (`stagedCalls` for the routed handler with the
    request's principal and generated values). Empty if routing has no match. -/
def requestStagedCalls (app : App) (request : AuthenticatedRequest) (knowns : List Known)
    (exts : List Authz.ExternalResult) : List (Cedar.Spec.EntityUID × Key × Row × ListQuery) :=
  match app.handlerOf request with
  | none => []
  | some handler => stagedCalls app request.principal request.generated handler knowns exts

/-- `StagedRun.external_at` for the staged-execution record of one request: `requestStagedExternals` has one entry per
stage whose first components are exactly the fetched records `knowns`; the recorded external effects are exactly the
concatenation of the entries' record lists; and for the `n`-th entry (fetched record `known`, records `es`), `knowns`
has `known` at position `n` and every record of `es` holds `known.rows` as its state. If routing has no match, all
lists are empty. -/
theorem StagedRequest.external_at {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {request : AuthenticatedRequest} {knowns : List Known}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {exts : List Authz.ExternalResult} {response : Http.Response} {w w' : Void IO.RealWorld}
    (hs : StagedRequest app shape driver request knowns commands externals exts response w w') :
    (requestStagedExternals app request knowns exts).map Prod.fst = knowns ∧
      externals = (requestStagedExternals app request knowns exts).flatMap Prod.snd ∧
      ∀ (n : Nat) (known : Known) (es : List Authz.External),
        (requestStagedExternals app request knowns exts)[n]? = some (known, es) →
          knowns[n]? = some known ∧ ∀ x ∈ es, x.store = known.rows := by
  unfold StagedRequest at hs
  cases hr : app.handlerOf request with
  | none =>
    simp only [hr] at hs
    obtain ⟨rfl, _, rfl, _⟩ := hs
    simp [requestStagedExternals, hr]
  | some handler =>
    simp only [hr] at hs
    simp only [requestStagedExternals, hr]
    exact hs.external_at

/-- `StagedRun.cascade` for the staged-execution record of one request (the record the theorems about the actual
`handleStaged` and `handleReceived` return): the entries of `requestStagedIssued` are exactly the fetched records
`knowns` paired with the operations of each stage, the operations corresponding to the executed SQL are exactly their
concatenation, and for the `n`-th entry (fetched record `known`, operations `issued`), `knowns` has `known` at `n`, the
`n`-th call of the routed handler (`requestStagedCalls`) is some `action key values query`, and `issued` has the form
`StepIssues` from `known.rows` for that call: nothing, the reads of a list, or exactly the deletes `Authz.cascadeRun`
issued for `Authz.deletePlan` of the call's operation followed by the call's own operation. If routing has no match,
the lists are empty. -/
theorem StagedRequest.cascade {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {request : AuthenticatedRequest} {knowns : List Known}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {exts : List Authz.ExternalResult} {response : Http.Response} {w w' : Void IO.RealWorld}
    (hs : StagedRequest app shape driver request knowns commands externals exts response w w') :
    (requestStagedIssued app request knowns exts).map Prod.fst = knowns ∧
      commands.map Prod.fst = (requestStagedIssued app request knowns exts).flatMap Prod.snd ∧
      ∀ (n : Nat) (known : Known) (issued : List Authz.Issued),
        (requestStagedIssued app request knowns exts)[n]? = some (known, issued) →
          knowns[n]? = some known ∧ ∃ action key values query,
            (requestStagedCalls app request knowns exts)[n]? = some (action, key, values, query) ∧
            StepIssues app.schema app.policies request.principal request.generated known.rows action key values query
              issued := by
  unfold StagedRequest at hs
  cases hr : app.handlerOf request with
  | none =>
    simp only [hr] at hs
    obtain ⟨rfl, rfl, _⟩ := hs
    simp [requestStagedIssued, hr]
  | some handler =>
    simp only [hr] at hs
    simp only [requestStagedIssued, requestStagedCalls, hr]
    exact hs.cascade

/-- `StagedRun.outcomes_fetched` for the staged-execution record of one request: the `n`-th result of
`requestStagedResults` belongs to the `n`-th fetched record of `knowns`, and every (primary key, row) pair it carries
is the row an authorized read of that primary key for the request's principal and generated values, issued in the same
record, points to in the rows fetched at that stage (`known.rows`, which is also the state that read holds). If
routing has no match, the list is empty. -/
theorem StagedRequest.outcomes_fetched {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {request : AuthenticatedRequest} {knowns : List Known}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {exts : List Authz.ExternalResult} {response : Http.Response} {w w' : Void IO.RealWorld}
    (hs : StagedRequest app shape driver request knowns commands externals exts response w w') :
    ∀ (n : Nat) (ko : Key × Outcome), (requestStagedResults app request knowns exts)[n]? = some ko →
      ∃ known, knowns[n]? = some known ∧ ∀ kv ∈ ko.2.entries ko.1,
        ∃ i ∈ commands.map Prod.fst,
          i.principal = request.principal ∧ i.generated = request.generated ∧
          Authz.Authorized app.schema app.policies i ∧
          i.store = known.rows ∧ ∃ table, i.op = .read table kv.1 ∧ known.rows.find? table kv.1 = some kv.2 := by
  unfold StagedRequest at hs
  cases hr : app.handlerOf request with
  | none =>
    intro n ko hm
    simp [requestStagedResults, hr] at hm
  | some handler =>
    simp only [hr] at hs
    simp only [requestStagedResults, hr]
    exact hs.outcomes_fetched

/-- The single-row case of `StagedRequest.outcomes`, in the form the theorems about the actual `handleStaged` and
`handleReceived` carry: the response is replayed from the request and the named result list, and each successful
single-row read result (`Outcome.ok (some row)`) in that list is the row an authorized read for the request's
principal, issued in the same record, points to in the state its decision record carries. -/
theorem StagedRequest.outcomes_row {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {request : AuthenticatedRequest} {knowns : List Known}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {exts : List Authz.ExternalResult} {response : Http.Response} {w w' : Void IO.RealWorld}
    (hs : StagedRequest app shape driver request knowns commands externals exts response w w') :
    ReadSafety.replayRequest app request (requestStagedOutcomes app request knowns exts) = some response ∧
      ∀ row, Outcome.ok (some row) ∈ requestStagedOutcomes app request knowns exts →
        ∃ i ∈ commands.map Prod.fst,
          i.principal = request.principal ∧ Authz.Authorized app.schema app.policies i ∧
          ∃ table key, i.op = .read table key ∧ i.store.find? table key = some row := by
  refine ⟨hs.outcomes.1, ?_⟩
  intro row hm
  simp only [requestStagedOutcomes, List.mem_map] at hm
  obtain ⟨ko, hko, ho⟩ := hm
  obtain ⟨i, hi, hp, _, ha, table, hop, hfind⟩ :=
    hs.outcomes.2 ko hko (ko.1, row) (by rw [ho]; simp [Outcome.entries])
  exact ⟨i, hi, hp, ha, table, ko.1, hop, hfind⟩

/-- If the SELECTs of each stage read that stage's snapshot of the whole state (`SnapshotRequest`, the premise about
PostgreSQL), the list of the results the stages passed to the continuation is exactly the list of results the pure
model passes to the continuations for the same request on the same initial state with the external-effect results
obtained from outside (`ReadSafety.requestOutcomes`, the list `ReadSafety.handleRequest_read_safety` names on the
`handle` path). -/
theorem StagedRequest.outcomes_model {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {request : AuthenticatedRequest} {knowns : List Known}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {exts : List Authz.ExternalResult} {response : Http.Response} {w w' : Void IO.RealWorld}
    (hs : StagedRequest app shape driver request knowns commands externals exts response w w') :
    ∀ full : Store, SnapshotRequest app shape driver full request knowns exts w →
      requestStagedOutcomes app request knowns exts
        = ReadSafety.requestOutcomes app full { request with externals := exts } := by
  intro full hsn
  have hc := hs.chain full hsn
  unfold StagedRequest at hs
  unfold ChainRequest at hc
  obtain ⟨hwf, hc⟩ := hc
  cases hr : app.handlerOf request with
  | none =>
    simp [requestStagedOutcomes, requestStagedResults, ReadSafety.requestOutcomes, requestCalls,
      App.handlerOf_externals, hr]
  | some handler =>
    simp only [hr] at hs hc
    simp only [requestStagedOutcomes, requestStagedResults, ReadSafety.requestOutcomes, requestCalls,
      App.handlerOf_externals, hr]
    exact hs.outcomes_model full hwf hc

/-- The external effects recorded in the staged-execution record of one request are authorized for the principal and
server-generated values of the same request on the state the record holds (no trust). -/
theorem StagedRequest.external {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {request : AuthenticatedRequest} {knowns : List Known}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {exts : List Authz.ExternalResult} {response : Http.Response} {w w' : Void IO.RealWorld}
    (hs : StagedRequest app shape driver request knowns commands externals exts response w w') :
    ∀ e ∈ externals, e.principal = request.principal ∧ e.generated = request.generated ∧
      Authz.ExternalAuthorized app.schema app.policies e := by
  unfold StagedRequest at hs
  split at hs
  · obtain ⟨_, _, rfl, _, _, _⟩ := hs
    intro e he; simp at he
  · exact hs.external

/-- If the transaction body `stagedBody` on a connection terminates normally, there is a staged-execution record of the
routed request from the same IO states, the SQL of the issued operations is generated from operations authorized for
the principal of the same request on the state each operation holds (and passes the shape check), the recorded
external effects are authorized for the principal and generated values of the same request, the response can be
reproduced from only the request and each stage's result list with each successful single-row read result
(`Outcome.ok (some row)`) pointed to by an authorized read,
and if the SELECTs of each stage read that stage's snapshot of the whole state (`SnapshotRequest`, a premise about
PostgreSQL stated per SELECT; the consistency of the fetched records, `ChainRequest`, is derived from it by
`StagedRequest.chain` and is not a premise), the response, the issued operations and the external
records match handleRequest on the same initial state. (The part of `handleStaged_success` about the body.) -/
theorem stagedBody_success (app : App) (shape : PostgresShape.Shape) (external : ExternalSend.Config)
    (request : AuthenticatedRequest) (conn : LeanPq.Handle) (w w' : Void IO.RealWorld) (response : Http.Response)
    (h : stagedBody app shape external request conn w = .ok response w') :
    ∃ knowns commands externals exts,
      StagedRequest app shape (driver conn external) request knowns commands externals exts response w w' ∧
      (∀ i command, (i, command) ∈ commands →
        i.principal = request.principal ∧ Authz.Authorized app.schema app.policies i ∧
        PostgresShape.validateOperation shape i.store i.op = .ok () ∧
        PostgresSql.operation app.schema i.op = .ok command) ∧
      (∀ e ∈ externals, e.principal = request.principal ∧ e.generated = request.generated ∧
        Authz.ExternalAuthorized app.schema app.policies e) ∧
      (ReadSafety.replayRequest app request (requestStagedOutcomes app request knowns exts) = some response ∧
        ∀ row, Outcome.ok (some row) ∈ requestStagedOutcomes app request knowns exts →
          ∃ i ∈ commands.map Prod.fst,
            i.principal = request.principal ∧ Authz.Authorized app.schema app.policies i ∧
            ∃ table key, i.op = .read table key ∧ i.store.find? table key = some row) ∧
      (∀ full : Store, SnapshotRequest app shape (driver conn external) full request knowns exts w →
        response = (handleRequest app full { request with externals := exts }).result ∧
        (commands.map Prod.fst).map (fun i => (i.principal, i.generated, i.action, i.op))
          = (handleRequest app full { request with externals := exts }).issued.map
              (fun i => (i.principal, i.generated, i.action, i.op)) ∧
        externals.map Authz.External.view
          = (handleRequest app full { request with externals := exts }).external.map Authz.External.view) := by
  unfold stagedBody at h
  cases hr : app.handlerOf request with
  | none =>
    simp only [hr] at h
    change EST.Out.ok _ w = EST.Out.ok response w' at h
    cases h
    refine ⟨[], [], [], [], ?_, ?_, ?_, ?_, ?_⟩
    · simp [StagedRequest, hr]
    · intro i command hm; simp at hm
    · intro e he; simp at he
    · simp [ReadSafety.replayRequest, requestStagedOutcomes, requestStagedResults, hr]
    · intro full _
      simp [handleRequest, App.handlerOf_externals, hr]
  | some handler =>
    simp only [hr] at h
    obtain ⟨knowns, commands, externals, exts, hstaged⟩ :=
      runStaged_success app shape (driver conn external) request.principal request.generated _ w w' response h
    have hreq : StagedRequest app shape (driver conn external) request knowns commands externals exts response w w' := by
      unfold StagedRequest
      simp only [hr]
      exact hstaged
    exact ⟨knowns, commands, externals, exts, hreq, hstaged.sql, hreq.external, hreq.outcomes_row,
      hreq.model_of_snapshots⟩

/-- If the real handleStaged terminates normally, the model/shape consistency check succeeds, and everything from the
new connection through idle, BEGIN/inTransaction, the gate (`gate conn`, which returns), the staged-execution record
of the routed request (for each call:
point lookups, shape check, closure check, decision using only the fetched rows, pre-check of issuance, SQL execution in
plan order and matching, issuance/send of the recorded external effects), the health check, and COMMIT/idle succeeds in
consecutive IO states. The SQL of the issued operations (`commands`; the point-lookup SELECTs for decision materials are
inside each stage's `load`) is generated from operations authorized for the principal of the same request on the
state each operation holds, and also passes the shape check. The recorded external effects (`externals`) are
authorized for the principal and generated values of the same request on the state the record holds, and
issuance to Storage, sending mail, calling the external API (`sync`) and, for an `async` call, the write to the
outbox were performed through `Driver.external` for these
records (the `sendExternal` equations of the `StagedRequest` record, by its definition). The response can be
reproduced by a replayer that does not receive the Store from only the request and each stage's result list, and each
successful single-row read result (`Outcome.ok (some row)`) is the row that an authorized read for the same principal
points to in the state its decision record carries (no trust). If the SELECTs of each stage read that stage's snapshot of the
whole state, starting from the IO state right after the gate (`SnapshotRequest`; the only premise about the external DB,
from which the consistency of each stage's fetched record is derived by `StagedRequest.chain`), the response is exactly
the response of handleRequest on the same initial state and the list of
results obtained from outside, and the list of operations corresponding to the SQL (principal, generated values, action,
operation) and the list of external-effect records match handleRequest's issued list and record list. Agreement between
the fetch and the external DB's actual state, SQL semantics, Storage behavior, persistence and HTTP transport are not
included. Determining the request principal from the JWT is the responsibility of a separate connection boundary. The
other normal terminations are the fixed 502 (`gatewayResponse`) that maps only a failure whose error is
`CallSend.invalidResponse` (the error for an external API response that did not match its declared type), and the
fixed 503 `applied sources changed` (`changedResponse`) that maps only a failure whose error satisfies `isChanged`
(`changedError`, which a refusing gate ends with); in either case the transaction of the same gated body
(`gated gate (stagedBody …)`) has failed with that exception (no checked `COMMIT` completed, `handleStaged_gateway`, and
the response is a fixed value containing no internally fetched rows or diagnostics). -/
theorem handleStaged_success (gate : Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config) (request : AuthenticatedRequest) (w w' : Void IO.RealWorld)
    (response : Http.Response)
    (h : handleStaged gate conninfo app shape external request w = .ok response w') :
    PostgresShape.validateSchema shape app.schema = .ok () ∧
    ((∃ conn wc w₀ w₁ w₂ wg w₃ w₄ w₅ knowns commands externals exts,
      Postgres.connect conninfo w = .ok conn wc ∧
      (Postgres.driver conn).status wc = .ok .idle w₀ ∧
      (Postgres.driver conn).command "BEGIN ISOLATION LEVEL SERIALIZABLE" w₀ = .ok "BEGIN" w₁ ∧
      (Postgres.driver conn).status w₁ = .ok .inTransaction w₂ ∧
      gate conn w₂ = .ok () wg ∧
      StagedRequest app shape (driver conn external) request knowns commands externals exts response wg w₃ ∧
      (Postgres.driver conn).status w₃ = .ok .inTransaction w₄ ∧
      (Postgres.driver conn).command "COMMIT" w₄ = .ok "COMMIT" w₅ ∧
      (Postgres.driver conn).status w₅ = .ok .idle w' ∧
      (∀ i command, (i, command) ∈ commands →
        i.principal = request.principal ∧ Authz.Authorized app.schema app.policies i ∧
        PostgresShape.validateOperation shape i.store i.op = .ok () ∧
        PostgresSql.operation app.schema i.op = .ok command) ∧
      (∀ e ∈ externals, e.principal = request.principal ∧ e.generated = request.generated ∧
        Authz.ExternalAuthorized app.schema app.policies e) ∧
      (ReadSafety.replayRequest app request (requestStagedOutcomes app request knowns exts) = some response ∧
        ∀ row, Outcome.ok (some row) ∈ requestStagedOutcomes app request knowns exts →
          ∃ i ∈ commands.map Prod.fst,
            i.principal = request.principal ∧ Authz.Authorized app.schema app.policies i ∧
            ∃ table key, i.op = .read table key ∧ i.store.find? table key = some row) ∧
      (∀ full : Store, SnapshotRequest app shape (driver conn external) full request knowns exts wg →
        response = (handleRequest app full { request with externals := exts }).result ∧
        (commands.map Prod.fst).map (fun i => (i.principal, i.generated, i.action, i.op))
          = (handleRequest app full { request with externals := exts }).issued.map
              (fun i => (i.principal, i.generated, i.action, i.op)) ∧
        externals.map Authz.External.view
          = (handleRequest app full { request with externals := exts }).external.map Authz.External.view)) ∨
     (response = gatewayResponse ∧ ∃ e, CallSend.isInvalidResponse e = true ∧
      Postgres.withTransaction conninfo (gated gate (stagedBody app shape external request)) w = .error e w') ∨
     (response = changedResponse ∧ ∃ e, isChanged e = true ∧
      Postgres.withTransaction conninfo (gated gate (stagedBody app shape external request)) w = .error e w')) := by
  obtain ⟨hv, htransaction⟩ := checkedTransaction_success app shape _ w w' response h
  refine ⟨hv, ?_⟩
  rcases htransaction with ht | herror
  · left
    obtain ⟨conn, wc, hc, ht⟩ := Postgres.withTransaction_success conninfo _ w w' response ht
    obtain ⟨w₀, w₁, w₂, w₃, w₄, w₅, hi, hb, hs, hbody, hh, hm, he⟩ :=
      Postgres.transaction_success _ _ wc w' response ht
    obtain ⟨wg, hg, hbody⟩ := (gated_ok_iff _ _ _ _ _ _).mp hbody
    obtain ⟨knowns, commands, externals, exts, hreq, hsql, hext, hreplay, hmodel⟩ :=
      stagedBody_success app shape external request conn wg w₃ response hbody
    exact ⟨conn, wc, w₀, w₁, w₂, wg, w₃, w₄, w₅, knowns, commands, externals, exts,
      hc, hi, hb, hs, hg, hreq, hh, hm, he, hsql, hext, hreplay, hmodel⟩
  · exact Or.inr herror

/-- If the body of a received notification's transaction terminates normally, the record's INSERT ran first on the same
connection, and either its tag was `INSERT 0 0` (already recorded) and the response is exactly the fixed
`alreadyReceivedResponse` with nothing else run, or its tag was `INSERT 0 1` and the response is exactly that of
`stagedBody` for the same request from the IO state right after. -/
theorem receivedBody_success (app : App) (shape : PostgresShape.Shape) (external : ExternalSend.Config)
    (service eventId : String) (request : AuthenticatedRequest) (conn : LeanPq.Handle)
    (w w' : Void IO.RealWorld) (response : Http.Response)
    (h : receivedBody app shape external service eventId request conn w = .ok response w') :
    ∃ result wx,
      Postgres.exec conn (PostgresSql.recordReceived service eventId).sql
        (PostgresSql.recordReceived service eventId).parameters .commandOk w = .ok result wx ∧
      (((PostgresWrite.reader result).tag wx = .ok "INSERT 0 0" w' ∧ response = alreadyReceivedResponse) ∨
       (∃ wr, (PostgresWrite.reader result).tag wx = .ok "INSERT 0 1" wr ∧
        stagedBody app shape external request conn wr = .ok response w')) := by
  unfold receivedBody at h
  obtain ⟨result, wx, hx, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  obtain ⟨tag, wt, ht, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  refine ⟨result, wx, hx, ?_⟩
  by_cases h0 : tag == "INSERT 0 0"
  · simp only [h0, ↓reduceIte] at h
    change EST.Out.ok _ wt = EST.Out.ok response w' at h
    cases h
    exact Or.inl ⟨by simpa [eq_of_beq h0] using ht, rfl⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h1 : tag == "INSERT 0 1"
    · simp only [h1, ↓reduceIte] at h
      exact Or.inr ⟨wt, by simpa [eq_of_beq h1] using ht, h⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      change EST.Out.error _ wt = EST.Out.ok response w' at h
      cases h

/-- If the real handleReceived (a verified notification of `service` with ID `eventId`) terminates normally, the
model/shape consistency check succeeds, and either
- from a new connection, the idle check, BEGIN/inTransaction, the gate (`gate conn`, which returns), the record's
  INSERT, then either the already-recorded
  case (tag `INSERT 0 0`; the response is exactly the fixed `alreadyReceivedResponse`; no handler, no authorization
  decision, no other SQL) or the newly recorded case (tag `INSERT 0 1`; a staged-execution record of the routed request
  with the same principal, whose issued SQL is generated only from operations authorized for that principal on the
state the record holds, whose recorded external effects are authorized for that principal and generated
  values, whose response can be reproduced from the result lists with each successful single-row read result
  (`Outcome.ok (some row)`) pointed to by an authorized read, and which matches handleRequest on the same initial state
  when the SELECTs of each stage read that stage's snapshot of the whole state, starting from the IO state right after
  the record's INSERT (`SnapshotRequest`)), and then the end of the transaction: when the response
  is 2xx the health check and COMMIT/idle succeed, and otherwise the checked ROLLBACK/idle succeed (COMMIT is not issued; what PostgreSQL undid is not stated); or
- the response is the fixed 502 (`gatewayResponse`) and the same transaction failed with the exception for an external
  API response that did not match its declared type; or
- the response is the fixed 503 `applied sources changed` (`changedResponse`) and the same transaction failed with an
  exception for which `isChanged` holds (`changedError`, the refusal of the gate).
The principal is the request's (on the receiving path, the service's principal `Receive.Route.principal`, see
`PostgresHttp.dispatch_received_read_safety`). SQL semantics, persistence, the uniqueness enforced by the primary key and
PostgreSQL's serialization are not included (the integration test checks them). -/
theorem handleReceived_success (gate : Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config) (service eventId : String) (request : AuthenticatedRequest)
    (w w' : Void IO.RealWorld) (response : Http.Response)
    (h : handleReceived gate conninfo app shape external service eventId request w = .ok response w') :
    PostgresShape.validateSchema shape app.schema = .ok () ∧
    ((∃ conn wc w₀ w₁ w₂ wg w₃ result wx,
      Postgres.connect conninfo w = .ok conn wc ∧
      (Postgres.driver conn).status wc = .ok .idle w₀ ∧
      (Postgres.driver conn).command "BEGIN ISOLATION LEVEL SERIALIZABLE" w₀ = .ok "BEGIN" w₁ ∧
      (Postgres.driver conn).status w₁ = .ok .inTransaction w₂ ∧
      gate conn w₂ = .ok () wg ∧
      Postgres.exec conn (PostgresSql.recordReceived service eventId).sql
        (PostgresSql.recordReceived service eventId).parameters .commandOk wg = .ok result wx ∧
      (((PostgresWrite.reader result).tag wx = .ok "INSERT 0 0" w₃ ∧ response = alreadyReceivedResponse) ∨
       (∃ wr knowns commands externals exts,
        (PostgresWrite.reader result).tag wx = .ok "INSERT 0 1" wr ∧
        StagedRequest app shape (driver conn external) request knowns commands externals exts response wr w₃ ∧
        (∀ i command, (i, command) ∈ commands →
          i.principal = request.principal ∧ Authz.Authorized app.schema app.policies i ∧
          PostgresShape.validateOperation shape i.store i.op = .ok () ∧
          PostgresSql.operation app.schema i.op = .ok command) ∧
        (∀ e ∈ externals, e.principal = request.principal ∧ e.generated = request.generated ∧
          Authz.ExternalAuthorized app.schema app.policies e) ∧
        (ReadSafety.replayRequest app request (requestStagedOutcomes app request knowns exts) = some response ∧
          ∀ row, Outcome.ok (some row) ∈ requestStagedOutcomes app request knowns exts →
            ∃ i ∈ commands.map Prod.fst,
              i.principal = request.principal ∧ Authz.Authorized app.schema app.policies i ∧
              ∃ table key, i.op = .read table key ∧ i.store.find? table key = some row) ∧
        (∀ full : Store, SnapshotRequest app shape (driver conn external) full request knowns exts wr →
          response = (handleRequest app full { request with externals := exts }).result ∧
          (commands.map Prod.fst).map (fun i => (i.principal, i.generated, i.action, i.op))
            = (handleRequest app full { request with externals := exts }).issued.map
                (fun i => (i.principal, i.generated, i.action, i.op)) ∧
          externals.map Authz.External.view
            = (handleRequest app full { request with externals := exts }).external.map
                Authz.External.view))) ∧
      ((response.status.isSuccess = true ∧ ∃ w₄ w₅,
          (Postgres.driver conn).status w₃ = .ok .inTransaction w₄ ∧
          (Postgres.driver conn).command "COMMIT" w₄ = .ok "COMMIT" w₅ ∧
          (Postgres.driver conn).status w₅ = .ok .idle w') ∨
       (response.status.isSuccess = false ∧ ∃ w₄,
          (Postgres.driver conn).command "ROLLBACK" w₃ = .ok "ROLLBACK" w₄ ∧
          (Postgres.driver conn).status w₄ = .ok .idle w'))) ∨
     (response = gatewayResponse ∧ ∃ e, CallSend.isInvalidResponse e = true ∧
      Postgres.withTransactionKeep conninfo (fun response : Http.Response => response.status.isSuccess)
        (gated gate (receivedBody app shape external service eventId request)) w = .error e w') ∨
     (response = changedResponse ∧ ∃ e, isChanged e = true ∧
      Postgres.withTransactionKeep conninfo (fun response : Http.Response => response.status.isSuccess)
        (gated gate (receivedBody app shape external service eventId request)) w = .error e w')) := by
  obtain ⟨hv, htransaction⟩ := checkedTransaction_success app shape _ w w' response h
  refine ⟨hv, ?_⟩
  rcases htransaction with ht | herror
  · left
    obtain ⟨conn, wc, hc, ht⟩ := Postgres.withTransactionKeep_success conninfo _ _ w w' response ht
    obtain ⟨w₀, w₁, w₂, w₃, hi, hb, hs, hbody, hend⟩ :=
      Postgres.transactionKeep_success _ _ _ wc w' response ht
    obtain ⟨wg, hg, hbody⟩ := (gated_ok_iff _ _ _ _ _ _).mp hbody
    obtain ⟨result, wx, hx, hcase⟩ := receivedBody_success app shape external service eventId request conn wg w₃
      response hbody
    refine ⟨conn, wc, w₀, w₁, w₂, wg, w₃, result, wx, hc, hi, hb, hs, hg, hx, ?_, hend⟩
    rcases hcase with hdup | ⟨wr, htag, hstaged⟩
    · exact Or.inl hdup
    · obtain ⟨knowns, commands, externals, exts, hreq, hsql, hext, hreplay, hmodel⟩ :=
        stagedBody_success app shape external request conn wr w₃ response hstaged
      exact Or.inr ⟨wr, knowns, commands, externals, exts, htag, hreq, hsql, hext, hreplay, hmodel⟩
  · exact Or.inr herror

/-! ## What a failed staged execution did

For the actual `runStaged`, `stagedBody`, `receivedBody`, `handleStaged` and `handleReceived` that ended with an error
(or with one of the two fixed responses, 502 or 503 `applied sources changed`). These say what the Lean control flow did before and after the failure; whether PostgreSQL
undid anything is not stated. -/

/-- One planned command that did not pass, from the state `w` to the state `w'` with the error `e`: the Driver call for
    that command failed, or it returned and matching its result against the expected Outcome of `Store.apply` failed.
    In both cases the first IO from `w` is the Driver call for this command. -/
def Unchecked (schema : Authz.Schema) (driver : Driver) (issued : Authz.Issued)
    (command : PostgresSql.Command) (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop :=
  let expected := (issued.store.apply issued.op).2
  match issued.op with
  | .read _ _ => driver.read command w = .error e w' ∨ ∃ reader wm,
      driver.read command w = .ok reader wm ∧
      verifyRead schema issued.op expected reader wm = .error e w'
  | _ => driver.write command w = .error e w' ∨ ∃ reader wm,
      driver.write command w = .ok reader wm ∧
      PostgresWrite.verify issued.op expected reader wm = .error e w'

/-- The execution of a plan that stopped: the commands before one command were executed in list order and passed
    matching (`Checked`), that one command did not pass (`Unchecked`), and the commands after it were not issued. -/
inductive ExecutesFailed (schema : Authz.Schema) (driver : Driver) :
    List (Authz.Issued × PostgresSql.Command) → Void IO.RealWorld → IO.Error → Void IO.RealWorld → Prop where
  | here {issued command commands w e w'} :
      Unchecked schema driver issued command w e w' →
      ExecutesFailed schema driver ((issued, command) :: commands) w e w'
  | later {issued command commands w wm e w'} :
      Checked schema driver issued command w wm →
      ExecutesFailed schema driver commands wm e w' →
      ExecutesFailed schema driver ((issued, command) :: commands) w e w'

private theorem commandStep_error (schema : Authz.Schema) (driver : Driver)
    (issued : Authz.Issued) (command : PostgresSql.Command)
    (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : commandStep schema driver (issued, command) () w = .error e w') :
    Unchecked schema driver issued command w e w' := by
  unfold commandStep at h
  cases hop : issued.op <;> simp only [hop] at h <;> simp only [Unchecked, hop]
  all_goals
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with hr | ⟨reader, wm, hr, h⟩
    · exact .inl hr
    · rcases (IOTrace.bind_error _ _ _ _ _).mp h with hv | ⟨_, _, _, hp⟩
      · exact .inr ⟨reader, wm, hr, hv⟩
      · cases hp

private theorem commands_error (schema : Authz.Schema) (driver : Driver)
    (commands : List (Authz.Issued × PostgresSql.Command))
    (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : forIn commands () (commandStep schema driver) w = .error e w') :
    ExecutesFailed schema driver commands w e w' := by
  induction commands generalizing w with
  | nil =>
    change EST.Out.ok () w = EST.Out.error e w' at h
    cases h
  | cons entry rest ih =>
    rw [List.forIn_cons] at h
    change EST.bind _ _ w = .error e w' at h
    unfold EST.bind at h
    split at h
    · rename_i step wm hs
      obtain ⟨he, hc⟩ := commandStep_success schema driver entry.1 entry.2 w wm step hs
      subst step
      exact .later hc (ih wm h)
    · rename_i e₀ wm hs
      cases h
      exact .here (commandStep_error schema driver entry.1 entry.2 _ _ _ hs)

/-- What one planned command that did not pass (`Unchecked`) did, with the two matchings opened by
    `verifyRead_error` and `PostgresWrite.verify_error`. For a read: the Driver's `read` for the command failed; or it
    returned a Reader and the extraction of the result from that state failed; or the extraction returned a result and
    the matching refused it with the fixed error without any further IO, and then the result does not restore to the
    expected absence or the expected single row. For a write: the Driver's `write` for the command failed; or it
    returned a Reader and the extraction from that state failed; or the extraction returned a value and the matching
    refused it with the fixed error without any further IO, and then the value is not the expected one of success
    without rows, conflict or absence. So a planned command stops at the Driver call, at the extraction of its result,
    or at a refusal that issues nothing more. Where a failed extraction stopped (`PostgresResult.extract_error`,
    `PostgresWrite.extract_error`) and what the external DB did with the statement are not included. -/
theorem Unchecked.stopped {schema : Authz.Schema} {driver : Driver} {issued : Authz.Issued}
    {command : PostgresSql.Command} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : Unchecked schema driver issued command w e w') :
    (∃ table key, issued.op = .read table key ∧
      (driver.read command w = .error e w' ∨ ∃ reader wm, driver.read command w = .ok reader wm ∧
        (PostgresResult.extract schema table reader wm = .error e w' ∨
          ∃ result, PostgresResult.extract schema table reader wm = .ok result w' ∧
            e = IO.userError "PostgreSQL/model disagreement" ∧
            ∀ rows, PostgresSnapshot.tableRows schema table result = .ok rows →
              ¬((rows = [] ∧ (issued.store.apply issued.op).2 = .notFound) ∨
                ∃ row, rows = [(issued.op.target, row)] ∧ (issued.store.apply issued.op).2 = .ok (some row))))) ∨
    ((∀ table key, issued.op ≠ .read table key) ∧
      (driver.write command w = .error e w' ∨ ∃ reader wm, driver.write command w = .ok reader wm ∧
        (PostgresWrite.extract issued.op reader wm = .error e w' ∨
          ∃ actual, PostgresWrite.extract issued.op reader wm = .ok actual w' ∧
            e = IO.userError "Invalid PostgreSQL write result" ∧
            ¬(actual = (issued.store.apply issued.op).2 ∧
              ((issued.store.apply issued.op).2 = .ok none ∨ (issued.store.apply issued.op).2 = .conflict ∨
                (issued.store.apply issued.op).2 = .notFound))))) := by
  cases hop : issued.op with
  | read table key =>
    simp only [Unchecked, hop] at h
    refine .inl ⟨table, key, rfl, ?_⟩
    rcases h with hd | ⟨reader, wm, hd, hv⟩
    · exact .inl hd
    · refine .inr ⟨reader, wm, hd, ?_⟩
      rcases verifyRead_error schema _ _ reader wm w' e hv with ⟨hne, _⟩ | ⟨t, k, heq, hrest⟩
      · exact absurd rfl (hne table key)
      · cases heq
        exact hrest
  | insert table key row =>
    simp only [Unchecked, hop] at h
    refine .inr ⟨(fun _ _ hx => by cases hx), ?_⟩
    rcases h with hd | ⟨reader, wm, hd, hv⟩
    · exact .inl hd
    · exact .inr ⟨reader, wm, hd, PostgresWrite.verify_error _ _ reader wm w' e hv⟩
  | update table key changes =>
    simp only [Unchecked, hop] at h
    refine .inr ⟨(fun _ _ hx => by cases hx), ?_⟩
    rcases h with hd | ⟨reader, wm, hd, hv⟩
    · exact .inl hd
    · exact .inr ⟨reader, wm, hd, PostgresWrite.verify_error _ _ reader wm w' e hv⟩
  | delete table key =>
    simp only [Unchecked, hop] at h
    refine .inr ⟨(fun _ _ hx => by cases hx), ?_⟩
    rcases h with hd | ⟨reader, wm, hd, hv⟩
    · exact .inl hd
    · exact .inr ⟨reader, wm, hd, PostgresWrite.verify_error _ _ reader wm w' e hv⟩

/-- The execution of a plan that stopped (`ExecutesFailed`) splits at one command (unique:
    `ExecutesFailed.split_unique`): the plan is
    `before ++ (issued, command) :: after`, the commands of `before` were executed in list order and passed matching
    from the starting state (`Executes`), and the one command did not pass from the state they left (`Unchecked`; what
    it did is `Unchecked.stopped`). `after` appears in no IO of the record: its commands were not issued. -/
theorem ExecutesFailed.split {schema : Authz.Schema} {driver : Driver}
    {commands : List (Authz.Issued × PostgresSql.Command)} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : ExecutesFailed schema driver commands w e w') :
    ∃ before issued command after wm, commands = before ++ (issued, command) :: after ∧
      Executes schema driver before w wm ∧ Unchecked schema driver issued command wm e w' := by
  induction h with
  | here hu => exact ⟨[], _, _, _, _, rfl, .nil _, hu⟩
  | later hc _ ih =>
    obtain ⟨before, issued, command, after, wm, hsplit, hbefore, hu⟩ := ih
    exact ⟨_ :: before, issued, command, after, wm, by rw [hsplit]; rfl, .cons hc hbefore, hu⟩

/-- If the real process (the reference path; the real startup does not use it) ends with an error, either the up-front
    plan of all SQL failed — the fixed error, with no Driver call and the IO state unchanged — or planning succeeded
    and `ExecutesFailed` holds for that plan: the commands before some command were executed in plan order and passed
    matching, and that command's Driver call or the matching of its result failed with that error (`Unchecked`; what a
    failed matching is, `verifyRead_error` and `PostgresWrite.verify_error`; the split is unique by
    `ExecutesFailed.split_unique`). No response was returned. What PostgreSQL does with the transaction afterwards,
    and SQL semantics, are not included. -/
theorem process_error (app : App) (shape : PostgresShape.Shape) (store : Store)
    (request : AuthenticatedRequest) (driver : Driver)
    (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : process app shape store request driver w = .error e w') :
    ((∃ reason, prepare app shape store request = .error reason) ∧
      e = IO.userError "PostgreSQL/model disagreement" ∧ w' = w) ∨
    ∃ plan, prepare app shape store request = .ok plan ∧
      ExecutesFailed app.schema driver plan.commands w e w' := by
  unfold process at h
  cases hp : prepare app shape store request with
  | error reason =>
    simp only [hp] at h
    exact .inl ⟨⟨reason, rfl⟩, invalid_error h⟩
  | ok plan =>
    simp only [hp] at h
    change ((forIn plan.commands () (commandStep app.schema driver) : IO PUnit) >>=
      fun _ => (pure plan.response : IO Http.Response)) w = .error e w' at h
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with hs | ⟨_, _, _, hpure⟩
    · exact .inr ⟨plan, rfl, commands_error app.schema driver plan.commands w w' e hs⟩
    · cases hpure

/-! ## One planned command: the converses, and the stopping place named

`verifyRead_success` / `verifyRead_error` and `Unchecked` say what a matching that passed or failed did. This section
states the other direction for the actual `verifyRead`, names the place at which a failed read matching and a failed
planned command stopped — the place inside `PostgresResult.extract` / `PostgresWrite.extract` included — and says
that the place, the error and the final state are the only ones from one starting state. Every statement is relative
to the Driver and the Reader: what the FFI behind them does is not stated. -/

/-- A read whose extraction returned a result that restores to the expected absence or the expected single row makes
    the actual `verifyRead` terminate normally in the state extraction left: the converse of `verifyRead_success`. -/
theorem verifyRead_ok {schema : Authz.Schema} {op : Operation} {expected : Outcome}
    {reader : PostgresResult.Reader} {w w' : Void IO.RealWorld} {table : Db.Table} {key : Key}
    {result : PostgresSnapshot.Result} {rows : List (Cedar.Spec.EntityUID × Row)}
    (hop : op = .read table key)
    (hx : PostgresResult.extract schema table reader w = .ok result w')
    (ht : PostgresSnapshot.tableRows schema table result = .ok rows)
    (hm : (rows = [] ∧ expected = .notFound) ∨ ∃ row, rows = [(op.target, row)] ∧ expected = .ok (some row)) :
    verifyRead schema op expected reader w = .ok () w' := by
  cases hv : verifyRead schema op expected reader w with
  | ok u wu =>
    obtain ⟨t, k, result₂, rows₂, hop₂, hx₂, -, -⟩ := verifyRead_success schema op expected reader w wu hv
    rw [hop] at hop₂; cases hop₂
    rw [hx] at hx₂; cases hx₂
    rfl
  | error e we =>
    rcases verifyRead_error schema op expected reader w we e hv with ⟨hne, -⟩ | ⟨t, k, hop₂, hrest⟩
    · exact absurd hop (hne table key)
    · rw [hop] at hop₂; cases hop₂
      rcases hrest with hx₂ | ⟨result₂, hx₂, -, hn⟩
      · rw [hx] at hx₂; cases hx₂
      · rw [hx] at hx₂; cases hx₂
        exact absurd hm (hn rows ht)

/-- The actual `verifyRead` terminates normally exactly when the operation is a read, extraction from the same
    starting state returns a result in the same final state, and that result restores to the expected absence or to
    exactly the expected row with the requested target as primary key. -/
theorem verifyRead_ok_iff (schema : Authz.Schema) (op : Operation) (expected : Outcome)
    (reader : PostgresResult.Reader) (w w' : Void IO.RealWorld) :
    verifyRead schema op expected reader w = .ok () w' ↔
      ∃ table key result rows, op = .read table key ∧
        PostgresResult.extract schema table reader w = .ok result w' ∧
        PostgresSnapshot.tableRows schema table result = .ok rows ∧
        ((rows = [] ∧ expected = .notFound) ∨
          ∃ row, rows = [(op.target, row)] ∧ expected = .ok (some row)) :=
  ⟨verifyRead_success schema op expected reader w w',
    fun ⟨_, _, _, _, hop, hx, ht, hm⟩ => verifyRead_ok hop hx ht hm⟩

/-- An operation that is not a read makes the actual `verifyRead` end with the fixed error in the starting state. -/
theorem verifyRead_not_read {schema : Authz.Schema} {op : Operation} {expected : Outcome}
    {reader : PostgresResult.Reader} {w : Void IO.RealWorld}
    (hne : ∀ table key, op ≠ .read table key) :
    verifyRead schema op expected reader w = .error (IO.userError "PostgreSQL/model disagreement") w := by
  cases hv : verifyRead schema op expected reader w with
  | ok u wu =>
    obtain ⟨t, k, -, -, hop, -⟩ := verifyRead_success schema op expected reader w wu hv
    exact absurd hop (hne t k)
  | error e we =>
    rcases verifyRead_error schema op expected reader w we e hv with ⟨-, rfl, rfl⟩ | ⟨t, k, hop, -⟩
    · rfl
    · exact absurd hop (hne t k)

/-- For a read, an extraction that ended with an error makes the actual `verifyRead` end with that error in that
    state. -/
theorem verifyRead_extract_error {schema : Authz.Schema} {op : Operation} {expected : Outcome}
    {reader : PostgresResult.Reader} {w w' : Void IO.RealWorld} {e : IO.Error} {table : Db.Table} {key : Key}
    (hop : op = .read table key)
    (hx : PostgresResult.extract schema table reader w = .error e w') :
    verifyRead schema op expected reader w = .error e w' := by
  cases hv : verifyRead schema op expected reader w with
  | ok u wu =>
    obtain ⟨t, k, result₂, -, hop₂, hx₂, -, -⟩ := verifyRead_success schema op expected reader w wu hv
    rw [hop] at hop₂; cases hop₂
    rw [hx] at hx₂; cases hx₂
  | error e₂ w₂ =>
    rcases verifyRead_error schema op expected reader w w₂ e₂ hv with ⟨hne, -⟩ | ⟨t, k, hop₂, hrest⟩
    · exact absurd hop (hne table key)
    · rw [hop] at hop₂; cases hop₂
      rcases hrest with hx₂ | ⟨result₂, hx₂, -, -⟩
      · rw [hx] at hx₂; cases hx₂
        rfl
      · rw [hx] at hx₂; cases hx₂

/-- For a read, an extraction that returned a result which does not restore to the expected absence or the expected
    single row makes the actual `verifyRead` end with the fixed error in the state extraction left. -/
theorem verifyRead_refused {schema : Authz.Schema} {op : Operation} {expected : Outcome}
    {reader : PostgresResult.Reader} {w w' : Void IO.RealWorld} {table : Db.Table} {key : Key}
    {result : PostgresSnapshot.Result}
    (hop : op = .read table key)
    (hx : PostgresResult.extract schema table reader w = .ok result w')
    (hn : ∀ rows, PostgresSnapshot.tableRows schema table result = .ok rows →
      ¬((rows = [] ∧ expected = .notFound) ∨ ∃ row, rows = [(op.target, row)] ∧ expected = .ok (some row))) :
    verifyRead schema op expected reader w = .error (IO.userError "PostgreSQL/model disagreement") w' := by
  cases hv : verifyRead schema op expected reader w with
  | ok u wu =>
    obtain ⟨t, k, result₂, rows₂, hop₂, hx₂, ht₂, hm₂⟩ := verifyRead_success schema op expected reader w wu hv
    rw [hop] at hop₂; cases hop₂
    rw [hx] at hx₂; cases hx₂
    exact absurd hm₂ (hn rows₂ ht₂)
  | error e₂ w₂ =>
    rcases verifyRead_error schema op expected reader w w₂ e₂ hv with ⟨hne, -⟩ | ⟨t, k, hop₂, hrest⟩
    · exact absurd hop (hne table key)
    · rw [hop] at hop₂; cases hop₂
      rcases hrest with hx₂ | ⟨result₂, hx₂, rfl, -⟩
      · rw [hx] at hx₂; cases hx₂
      · rw [hx] at hx₂; cases hx₂
        rfl

/-- The places at which `verifyRead` can stop: the operation is not a read, a named place of
    `PostgresResult.extract`, or the refusal of the result that extraction returned. -/
inductive VerifyReadStop where
  | notRead | extract (stop : PostgresResult.ExtractStop) | refused
  deriving DecidableEq, Repr

/-- Where a `verifyRead` that ended with the error `e` stopped, from the state `w` to the state `w'`, with the place
    named: the operation is not a read (the fixed error, the state unchanged); or the operation is a read and
    extraction stopped at the named place of `PostgresResult.ExtractFailed.At` with that error; or the operation is a
    read, extraction returned a result in the state `w'`, and matching refused it with the fixed error — the result
    does not restore to the expected absence or the expected single row. -/
def VerifyReadFailed.At (schema : Authz.Schema) (op : Operation) (expected : Outcome)
    (reader : PostgresResult.Reader) (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) :
    VerifyReadStop → Prop
  | .notRead => (∀ table key, op ≠ .read table key) ∧
      e = IO.userError "PostgreSQL/model disagreement" ∧ w' = w
  | .extract stop => ∃ table key, op = .read table key ∧
      PostgresResult.ExtractFailed.At schema table reader w e w' stop
  | .refused => ∃ table key result, op = .read table key ∧
      PostgresResult.extract schema table reader w = .ok result w' ∧
      e = IO.userError "PostgreSQL/model disagreement" ∧
      ∀ rows, PostgresSnapshot.tableRows schema table result = .ok rows →
        ¬((rows = [] ∧ expected = .notFound) ∨ ∃ row, rows = [(op.target, row)] ∧ expected = .ok (some row))

/-- The actual `verifyRead` ends with an error exactly when one named place of `VerifyReadFailed.At` holds. -/
theorem verifyRead_error_iff_at (schema : Authz.Schema) (op : Operation) (expected : Outcome)
    (reader : PostgresResult.Reader) (w w' : Void IO.RealWorld) (e : IO.Error) :
    verifyRead schema op expected reader w = .error e w' ↔
      ∃ stop, VerifyReadFailed.At schema op expected reader w e w' stop := by
  constructor
  · intro h
    rcases verifyRead_error schema op expected reader w w' e h with ⟨hne, he, hw⟩ | ⟨t, k, hop, hrest⟩
    · exact ⟨.notRead, hne, he, hw⟩
    · rcases hrest with hx | ⟨result, hx, he, hn⟩
      · obtain ⟨stop, hs⟩ := PostgresResult.extract_error_at schema t reader w w' e hx
        exact ⟨.extract stop, t, k, hop, hs⟩
      · exact ⟨.refused, t, k, result, hop, hx, he, hn⟩
  · rintro ⟨stop, h⟩
    cases stop with
    | notRead =>
      obtain ⟨hne, rfl, rfl⟩ := h
      exact verifyRead_not_read hne
    | extract stop =>
      obtain ⟨t, k, hop, hs⟩ := h
      exact verifyRead_extract_error hop hs.extract_fails
    | refused =>
      obtain ⟨t, k, result, hop, hx, rfl, hn⟩ := h
      exact verifyRead_refused hop hx hn

/-- The named places of a failed `verifyRead` are exclusive: for one schema, operation, expected value, Reader and
    starting state at most one of them holds — the place inside extraction included — with one error and one final
    state. -/
theorem VerifyReadFailed.At.unique {schema : Authz.Schema} {op : Operation} {expected : Outcome}
    {reader : PostgresResult.Reader} {w w' w₂ : Void IO.RealWorld} {e e₂ : IO.Error} {stop stop₂ : VerifyReadStop}
    (h : VerifyReadFailed.At schema op expected reader w e w' stop)
    (h₂ : VerifyReadFailed.At schema op expected reader w e₂ w₂ stop₂) :
    stop = stop₂ ∧ e = e₂ ∧ w' = w₂ := by
  cases stop with
  | notRead =>
    obtain ⟨hne, rfl, rfl⟩ := h
    cases stop₂ with
    | notRead =>
      obtain ⟨-, rfl, rfl⟩ := h₂
      exact ⟨rfl, rfl, rfl⟩
    | extract s₂ =>
      obtain ⟨t, k, hop, -⟩ := h₂
      exact absurd hop (hne t k)
    | refused =>
      obtain ⟨t, k, -, hop, -⟩ := h₂
      exact absurd hop (hne t k)
  | extract s =>
    obtain ⟨t, k, hop, hs⟩ := h
    cases stop₂ with
    | notRead => exact absurd hop (h₂.1 t k)
    | extract s₂ =>
      obtain ⟨t₂, k₂, hop₂, hs₂⟩ := h₂
      rw [hop] at hop₂; cases hop₂
      obtain ⟨rfl, rfl, rfl⟩ := PostgresResult.ExtractFailed.At.unique hs hs₂
      exact ⟨rfl, rfl, rfl⟩
    | refused =>
      obtain ⟨t₂, k₂, result, hop₂, hx, -, -⟩ := h₂
      rw [hop] at hop₂; cases hop₂
      exact absurd (PostgresResult.extract_extracted schema t reader result w w₂ hx) hs.not_extracted
  | refused =>
    obtain ⟨t, k, result, hop, hx, rfl, -⟩ := h
    cases stop₂ with
    | notRead => exact absurd hop (h₂.1 t k)
    | extract s₂ =>
      obtain ⟨t₂, k₂, hop₂, hs₂⟩ := h₂
      rw [hop] at hop₂; cases hop₂
      exact absurd (PostgresResult.extract_extracted schema t reader result w w' hx) hs₂.not_extracted
    | refused =>
      obtain ⟨t₂, k₂, result₂, hop₂, hx₂, rfl, -⟩ := h₂
      rw [hop] at hop₂; cases hop₂
      rw [hx] at hx₂; cases hx₂
      exact ⟨rfl, rfl, rfl⟩

/-- The place at which a failed `verifyRead` stopped is unique: one named place holds, and no other named place holds
    for the same schema, operation, expected value, Reader and starting state, with any error or final state. -/
theorem verifyRead_error_unique (schema : Authz.Schema) (op : Operation) (expected : Outcome)
    (reader : PostgresResult.Reader) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : verifyRead schema op expected reader w = .error e w') :
    ∃ stop, VerifyReadFailed.At schema op expected reader w e w' stop ∧
      ∀ stop₂ e₂ w₂, VerifyReadFailed.At schema op expected reader w e₂ w₂ stop₂ →
        stop₂ = stop ∧ e₂ = e ∧ w₂ = w' := by
  obtain ⟨stop, hs⟩ := (verifyRead_error_iff_at schema op expected reader w w' e).mp h
  refine ⟨stop, hs, fun stop₂ e₂ w₂ h₂ => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := hs.unique h₂
  exact ⟨rfl, rfl, rfl⟩

/-- The places at which one planned command can stop: the Driver call for it, a named place of the read matching of
    the result the Driver returned, or a named place of the write matching of that result. -/
inductive UncheckedStop where
  | driver | read (stop : VerifyReadStop) | write (stop : PostgresWrite.VerifyStop)
  deriving DecidableEq, Repr

/-- `Unchecked` with the place named. `driver`: the Driver call for the command (`read` for a read, `write`
    otherwise) ended with the error. `read stop`: the operation is a read, the Driver's `read` returned a Reader, and
    the read matching from the state it left stopped at the named place of `VerifyReadFailed.At`. `write stop`: the
    operation is not a read, the Driver's `write` returned a Reader, and the write matching from the state it left
    stopped at the named place of `PostgresWrite.VerifyFailed.At`. -/
def Unchecked.At (schema : Authz.Schema) (driver : Driver) (issued : Authz.Issued)
    (command : PostgresSql.Command) (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) :
    UncheckedStop → Prop
  | .driver => ((∃ table key, issued.op = .read table key) ∧ driver.read command w = .error e w') ∨
      ((∀ table key, issued.op ≠ .read table key) ∧ driver.write command w = .error e w')
  | .read stop => (∃ table key, issued.op = .read table key) ∧ ∃ reader wm,
      driver.read command w = .ok reader wm ∧
      VerifyReadFailed.At schema issued.op (issued.store.apply issued.op).2 reader wm e w' stop
  | .write stop => (∀ table key, issued.op ≠ .read table key) ∧ ∃ reader wm,
      driver.write command w = .ok reader wm ∧
      PostgresWrite.VerifyFailed.At issued.op (issued.store.apply issued.op).2 reader wm e w' stop

/-- A planned command did not pass exactly when one named place of `Unchecked.At` holds. -/
theorem Unchecked.iff_at {schema : Authz.Schema} {driver : Driver} {issued : Authz.Issued}
    {command : PostgresSql.Command} {w w' : Void IO.RealWorld} {e : IO.Error} :
    Unchecked schema driver issued command w e w' ↔
      ∃ stop, Unchecked.At schema driver issued command w e w' stop := by
  have key : ((∃ table key, issued.op = .read table key) ∧
        (driver.read command w = .error e w' ∨ ∃ reader wm, driver.read command w = .ok reader wm ∧
          verifyRead schema issued.op (issued.store.apply issued.op).2 reader wm = .error e w')) ∨
      ((∀ table key, issued.op ≠ .read table key) ∧
        (driver.write command w = .error e w' ∨ ∃ reader wm, driver.write command w = .ok reader wm ∧
          PostgresWrite.verify issued.op (issued.store.apply issued.op).2 reader wm = .error e w')) ↔
      ∃ stop, Unchecked.At schema driver issued command w e w' stop := by
    constructor
    · rintro (⟨hr, hd | ⟨reader, wm, hd, hv⟩⟩ | ⟨hn, hd | ⟨reader, wm, hd, hv⟩⟩)
      · exact ⟨.driver, .inl ⟨hr, hd⟩⟩
      · obtain ⟨stop, hs⟩ := (verifyRead_error_iff_at _ _ _ _ _ _ _).mp hv
        exact ⟨.read stop, hr, reader, wm, hd, hs⟩
      · exact ⟨.driver, .inr ⟨hn, hd⟩⟩
      · obtain ⟨stop, hs⟩ := (PostgresWrite.verify_error_iff_at _ _ _ _ _ _).mp hv
        exact ⟨.write stop, hn, reader, wm, hd, hs⟩
    · rintro ⟨stop, h⟩
      cases stop with
      | driver =>
        rcases h with ⟨hr, hd⟩ | ⟨hn, hd⟩
        · exact .inl ⟨hr, .inl hd⟩
        · exact .inr ⟨hn, .inl hd⟩
      | read stop =>
        obtain ⟨hr, reader, wm, hd, hs⟩ := h
        exact .inl ⟨hr, .inr ⟨reader, wm, hd, (verifyRead_error_iff_at _ _ _ _ _ _ _).mpr ⟨stop, hs⟩⟩⟩
      | write stop =>
        obtain ⟨hn, reader, wm, hd, hs⟩ := h
        exact .inr ⟨hn, .inr ⟨reader, wm, hd, (PostgresWrite.verify_error_iff_at _ _ _ _ _ _).mpr ⟨stop, hs⟩⟩⟩
  rw [← key]
  cases hop : issued.op <;> simp [Unchecked, hop]

/-- The named places of a planned command that did not pass are exclusive: for one schema, Driver, issued operation,
    command and starting state at most one of them holds — the place inside the matching and inside the extraction included —
    with one error and one final state. -/
theorem Unchecked.At.unique {schema : Authz.Schema} {driver : Driver} {issued : Authz.Issued}
    {command : PostgresSql.Command} {w w' w₂ : Void IO.RealWorld} {e e₂ : IO.Error} {stop stop₂ : UncheckedStop}
    (h : Unchecked.At schema driver issued command w e w' stop)
    (h₂ : Unchecked.At schema driver issued command w e₂ w₂ stop₂) :
    stop = stop₂ ∧ e = e₂ ∧ w' = w₂ := by
  cases stop with
  | driver =>
    cases stop₂ with
    | driver =>
      rcases h with ⟨⟨t, k, hop⟩, hd⟩ | ⟨hn, hd⟩ <;> rcases h₂ with ⟨⟨t₂, k₂, hop₂⟩, hd₂⟩ | ⟨hn₂, hd₂⟩
      · rw [hd] at hd₂; cases hd₂; exact ⟨rfl, rfl, rfl⟩
      · exact absurd hop (hn₂ t k)
      · exact absurd hop₂ (hn t₂ k₂)
      · rw [hd] at hd₂; cases hd₂; exact ⟨rfl, rfl, rfl⟩
    | read s₂ =>
      obtain ⟨⟨t₂, k₂, hop₂⟩, reader₂, wm₂, hd₂, -⟩ := h₂
      rcases h with ⟨-, hd⟩ | ⟨hn, -⟩
      · rw [hd] at hd₂; cases hd₂
      · exact absurd hop₂ (hn t₂ k₂)
    | write s₂ =>
      obtain ⟨hn₂, reader₂, wm₂, hd₂, -⟩ := h₂
      rcases h with ⟨⟨t, k, hop⟩, -⟩ | ⟨-, hd⟩
      · exact absurd hop (hn₂ t k)
      · rw [hd] at hd₂; cases hd₂
  | read s =>
    obtain ⟨⟨t, k, hop⟩, reader, wm, hd, hs⟩ := h
    cases stop₂ with
    | driver =>
      rcases h₂ with ⟨-, hd₂⟩ | ⟨hn₂, -⟩
      · rw [hd] at hd₂; cases hd₂
      · exact absurd hop (hn₂ t k)
    | read s₂ =>
      obtain ⟨-, reader₂, wm₂, hd₂, hs₂⟩ := h₂
      rw [hd] at hd₂; cases hd₂
      obtain ⟨rfl, rfl, rfl⟩ := hs.unique hs₂
      exact ⟨rfl, rfl, rfl⟩
    | write s₂ => exact absurd hop (h₂.1 t k)
  | write s =>
    obtain ⟨hn, reader, wm, hd, hs⟩ := h
    cases stop₂ with
    | driver =>
      rcases h₂ with ⟨⟨t₂, k₂, hop₂⟩, -⟩ | ⟨-, hd₂⟩
      · exact absurd hop₂ (hn t₂ k₂)
      · rw [hd] at hd₂; cases hd₂
    | read s₂ =>
      obtain ⟨⟨t₂, k₂, hop₂⟩, -⟩ := h₂
      exact absurd hop₂ (hn t₂ k₂)
    | write s₂ =>
      obtain ⟨-, reader₂, wm₂, hd₂, hs₂⟩ := h₂
      rw [hd] at hd₂; cases hd₂
      obtain ⟨rfl, rfl, rfl⟩ := hs.unique hs₂
      exact ⟨rfl, rfl, rfl⟩

/-- The place at which a planned command that did not pass stopped is unique: one named place holds, and no other
    named place holds for the same schema, Driver, issued operation, command and starting state, with any error or final
    state. -/
theorem Unchecked.stop_unique {schema : Authz.Schema} {driver : Driver} {issued : Authz.Issued}
    {command : PostgresSql.Command} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : Unchecked schema driver issued command w e w') :
    ∃ stop, Unchecked.At schema driver issued command w e w' stop ∧
      ∀ stop₂ e₂ w₂, Unchecked.At schema driver issued command w e₂ w₂ stop₂ →
        stop₂ = stop ∧ e₂ = e ∧ w₂ = w' := by
  obtain ⟨stop, hs⟩ := Unchecked.iff_at.mp h
  refine ⟨stop, hs, fun stop₂ e₂ w₂ h₂ => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := hs.unique h₂
  exact ⟨rfl, rfl, rfl⟩

/-- The state in which a planned command that passed ended is determined by the starting state. -/
theorem Checked.unique {schema : Authz.Schema} {driver : Driver} {issued : Authz.Issued}
    {command : PostgresSql.Command} {w w' w₂ : Void IO.RealWorld}
    (h : Checked schema driver issued command w w') (h₂ : Checked schema driver issued command w w₂) :
    w' = w₂ := by
  cases hop : issued.op <;> simp only [Checked, hop] at h h₂
  all_goals
    obtain ⟨reader, wm, hd, hv⟩ := h
    obtain ⟨reader₂, wm₂, hd₂, hv₂⟩ := h₂
    rw [hd] at hd₂; cases hd₂
    rw [hv] at hv₂; cases hv₂
    rfl

/-- A planned command that did not pass from a state did not pass matching from that state: `Unchecked` and `Checked`
    exclude each other for one command and starting state. -/
theorem Unchecked.not_checked {schema : Authz.Schema} {driver : Driver} {issued : Authz.Issued}
    {command : PostgresSql.Command} {w w' w₂ : Void IO.RealWorld} {e : IO.Error}
    (h : Unchecked schema driver issued command w e w') : ¬Checked schema driver issued command w w₂ := by
  intro hc
  cases hop : issued.op <;> simp only [Checked, Unchecked, hop] at h hc
  all_goals
    obtain ⟨reader, wm, hd, hv⟩ := hc
    rcases h with hd₂ | ⟨reader₂, wm₂, hd₂, hv₂⟩
    · rw [hd] at hd₂; cases hd₂
    · rw [hd] at hd₂; cases hd₂
      rw [hv] at hv₂; cases hv₂

/-- The state in which a plan executed in order and passed ended is determined by the starting state. -/
theorem Executes.unique {schema : Authz.Schema} {driver : Driver}
    {commands : List (Authz.Issued × PostgresSql.Command)} {w w' w₂ : Void IO.RealWorld}
    (h : Executes schema driver commands w w') (h₂ : Executes schema driver commands w w₂) : w' = w₂ := by
  induction h with
  | nil w => cases h₂; rfl
  | cons hc _ ih =>
    cases h₂ with
    | cons hc₂ hr₂ =>
      cases hc.unique hc₂
      exact ih hr₂

/-- A plan execution that stopped did not execute the whole plan from the same starting state. -/
theorem ExecutesFailed.not_executes {schema : Authz.Schema} {driver : Driver}
    {commands : List (Authz.Issued × PostgresSql.Command)} {w w' w₂ : Void IO.RealWorld} {e : IO.Error}
    (h : ExecutesFailed schema driver commands w e w') : ¬Executes schema driver commands w w₂ := by
  induction h with
  | here hu =>
    intro hx
    cases hx with
    | cons hc _ => exact hu.not_checked hc
  | later hc _ ih =>
    intro hx
    cases hx with
    | cons hc₂ hr₂ =>
      cases hc.unique hc₂
      exact ih hr₂

/-- The error and the final state of a plan execution that stopped are determined by the starting state. -/
theorem ExecutesFailed.unique {schema : Authz.Schema} {driver : Driver}
    {commands : List (Authz.Issued × PostgresSql.Command)} {w w' w₂ : Void IO.RealWorld} {e e₂ : IO.Error}
    (h : ExecutesFailed schema driver commands w e w') (h₂ : ExecutesFailed schema driver commands w e₂ w₂) :
    e = e₂ ∧ w' = w₂ := by
  induction h with
  | here hu =>
    cases h₂ with
    | here hu₂ =>
      obtain ⟨s, hs⟩ := Unchecked.iff_at.mp hu
      obtain ⟨s₂, hs₂⟩ := Unchecked.iff_at.mp hu₂
      obtain ⟨-, rfl, rfl⟩ := hs.unique hs₂
      exact ⟨rfl, rfl⟩
    | later hc₂ _ => exact absurd hc₂ hu.not_checked
  | later hc _ ih =>
    cases h₂ with
    | here hu₂ => exact absurd hc hu₂.not_checked
    | later hc₂ hr₂ =>
      cases hc.unique hc₂
      exact ih hr₂

/-- The command at which a plan execution stopped is unique: two splits of one plan, each with the commands before
    the split executed in order and passed from the same starting state and the command at the split not passed from
    the state they left, are the same split, with the same state before the command, the same error and the same
    final state. With `ExecutesFailed.split`, a plan execution that stopped stopped at one command only. -/
theorem ExecutesFailed.split_unique {schema : Authz.Schema} {driver : Driver}
    {before before₂ after after₂ : List (Authz.Issued × PostgresSql.Command)}
    {issued issued₂ : Authz.Issued} {command command₂ : PostgresSql.Command}
    {w wm wm₂ w' w₂ : Void IO.RealWorld} {e e₂ : IO.Error}
    (hs : before ++ (issued, command) :: after = before₂ ++ (issued₂, command₂) :: after₂)
    (hb : Executes schema driver before w wm) (hu : Unchecked schema driver issued command wm e w')
    (hb₂ : Executes schema driver before₂ w wm₂) (hu₂ : Unchecked schema driver issued₂ command₂ wm₂ e₂ w₂) :
    before = before₂ ∧ issued = issued₂ ∧ command = command₂ ∧ after = after₂ ∧ wm = wm₂ ∧ e = e₂ ∧ w' = w₂ := by
  induction hb generalizing before₂ with
  | nil w =>
    cases hb₂ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at hs
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
      obtain ⟨s, hs'⟩ := Unchecked.iff_at.mp hu
      obtain ⟨s₂, hs₂⟩ := Unchecked.iff_at.mp hu₂
      obtain ⟨-, rfl, rfl⟩ := hs'.unique hs₂
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | cons hc₂ hr₂ =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq, Prod.mk.injEq] at hs
      obtain ⟨⟨rfl, rfl⟩, -⟩ := hs
      exact absurd hc₂ hu.not_checked
  | cons hc hr ih =>
    cases hb₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq, Prod.mk.injEq] at hs
      obtain ⟨⟨rfl, rfl⟩, -⟩ := hs
      exact absurd hc hu₂.not_checked
    | cons hc₂ hr₂ =>
      simp only [List.cons_append, List.cons.injEq, Prod.mk.injEq] at hs
      obtain ⟨⟨rfl, rfl⟩, hs⟩ := hs
      cases hc.unique hc₂
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := ih hs hu hr₂
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The record of a staged execution that ended with the error `e`: the SQL of the plans whose execution was started
    (`commands`, in execution order: the whole plan of each completed stage, then the plan of the stage that stopped
    while executing or sending), the external-effect records for which issuance/send was requested (`externals`, in
    order), the partial fetch used by each stage whose plan was started (`knowns`, in the same order as the plans; the
    fetch of a stage that stopped at one of the checks is held by the `check` constructor and is not in this list,
    since that stage has no SQL and no external-effect record) and the external-effect results the completed stages
    obtained from outside (`exts`, one per completed stage). The stages before the failing one completed exactly
    as in `StagedRun` (`next`). The failing stage stopped at
    one of these places (that they exclude one another is not stated): the fetch failed (`load`: no SQL of this
    stage's plan and no send; the constructor also holds where
    inside the fetch it stopped, `PostgresMaterials.LoadFailed`, obtained from the failed fetch by
    `PostgresMaterials.load_error` with the driver's `read` as the boundary); the fetch returned and one of the
    checks refused — the shape check of the fetched rows, the closure check, the check of the recorded filters, or the
    up-front plan of the SQL — with the fixed error and without any further IO (`check`); a planned command did not
    pass, after the commands before it passed and before the ones after it were issued, and nothing was sent
    (`execute`, `ExecutesFailed`; the one command at which it split and what that command did are
    `ExecutesFailed.split` and `Unchecked.stopped`); or the whole plan passed and the one issuance/send for the stage's
    record failed (`send`: the constructor also holds that there was a record and that the one `Driver.external` call
    for the first record ended with that error, obtained from the failed `sendExternal` by `sendExternal_error`).
    Nothing of the continuation ran after the failure. -/
inductive StagedFailure (app : App) (shape : PostgresShape.Shape) (driver : Driver) (principal : Authz.Principal)
    (generated : Authz.Generated) :
    Handler Http.Response → List Known → List (Authz.Issued × PostgresSql.Command) → List Authz.External →
      List Authz.ExternalResult → IO.Error → Void IO.RealWorld → Void IO.RealWorld → Prop where
  | load {action : Cedar.Spec.EntityUID} {key : Key} {values : Row} {query : ListQuery}
      {k : Outcome → Handler Http.Response} {e : IO.Error} {w w' : Void IO.RealWorld} :
      PostgresMaterials.load app.schema app.policies driver.read principal generated action key values query w
        = .error e w' →
      PostgresMaterials.LoadFailed app.schema app.policies driver.read principal generated action key values query
        w e w' →
      StagedFailure app shape driver principal generated (.call action key values query k) [] [] [] [] e w w'
  | check {action : Cedar.Spec.EntityUID} {key : Key} {values : Row} {query : ListQuery}
      {k : Outcome → Handler Http.Response} {known : Known} {w w' : Void IO.RealWorld} :
      PostgresMaterials.load app.schema app.policies driver.read principal generated action key values query w
        = .ok known w' →
      (PostgresShape.validateStore shape known.rows ≠ .ok () ∨
       Authz.coversStep app.schema app.policies known principal generated action key values query = false ∨
       Authz.coversFilters app.schema known action key values query = false ∨
       ∃ m, planCommands app.schema shape
         (Authz.step app.schema app.policies principal generated known.rows action key values query .none).issued
         = .error m) →
      StagedFailure app shape driver principal generated (.call action key values query k) [] [] [] []
        (IO.userError "PostgreSQL/model disagreement") w w'
  | execute {action : Cedar.Spec.EntityUID} {key : Key} {values : Row} {query : ListQuery}
      {k : Outcome → Handler Http.Response} {known : Known}
      {commands : List (Authz.Issued × PostgresSql.Command)} {e : IO.Error} {w w₁ w' : Void IO.RealWorld} :
      PostgresMaterials.load app.schema app.policies driver.read principal generated action key values query w
        = .ok known w₁ →
      PostgresShape.validateStore shape known.rows = .ok () →
      Authz.coversStep app.schema app.policies known principal generated action key values query = true →
      Authz.coversFilters app.schema known action key values query = true →
      planCommands app.schema shape
        (Authz.step app.schema app.policies principal generated known.rows action key values query .none).issued
        = .ok commands →
      ExecutesFailed app.schema driver commands w₁ e w' →
      StagedFailure app shape driver principal generated (.call action key values query k) [known] commands [] []
        e w w'
  | send {action : Cedar.Spec.EntityUID} {key : Key} {values : Row} {query : ListQuery}
      {k : Outcome → Handler Http.Response} {known : Known}
      {commands : List (Authz.Issued × PostgresSql.Command)} {e : IO.Error} {w w₁ w₂ w' : Void IO.RealWorld} :
      PostgresMaterials.load app.schema app.policies driver.read principal generated action key values query w
        = .ok known w₁ →
      PostgresShape.validateStore shape known.rows = .ok () →
      Authz.coversStep app.schema app.policies known principal generated action key values query = true →
      Authz.coversFilters app.schema known action key values query = true →
      planCommands app.schema shape
        (Authz.step app.schema app.policies principal generated known.rows action key values query .none).issued
        = .ok commands →
      Executes app.schema driver commands w₁ w₂ →
      sendExternal driver
        (Authz.step app.schema app.policies principal generated known.rows action key values query .none).external w₂
        = .error e w' →
      (∃ x rest,
        (Authz.step app.schema app.policies principal generated known.rows action key values query .none).external
          = x :: rest ∧ driver.external x w₂ = .error e w') →
      StagedFailure app shape driver principal generated (.call action key values query k) [known] commands
        (Authz.step app.schema app.policies principal generated known.rows action key values query .none).external
        [] e w w'
  | next {action : Cedar.Spec.EntityUID} {key : Key} {values : Row} {query : ListQuery}
      {k : Outcome → Handler Http.Response}
      {known : Known} {commands rest : List (Authz.Issued × PostgresSql.Command)} {knowns : List Known}
      {externals : List Authz.External} {ext : Authz.ExternalResult} {exts : List Authz.ExternalResult}
      {e : IO.Error} {w w₁ w₂ w₃ w' : Void IO.RealWorld} :
      PostgresMaterials.load app.schema app.policies driver.read principal generated action key values query w
        = .ok known w₁ →
      PostgresShape.validateStore shape known.rows = .ok () →
      Authz.coversStep app.schema app.policies known principal generated action key values query = true →
      Authz.coversFilters app.schema known action key values query = true →
      planCommands app.schema shape
        (Authz.step app.schema app.policies principal generated known.rows action key values query ext).issued
        = .ok commands →
      Executes app.schema driver commands w₁ w₂ →
      sendExternal driver
        (Authz.step app.schema app.policies principal generated known.rows action key values query ext).external w₂
        = .ok ext w₃ →
      StagedFailure app shape driver principal generated
        (k (Authz.step app.schema app.policies principal generated known.rows action key values query ext).outcome)
        knowns rest externals exts e w₃ w' →
      StagedFailure app shape driver principal generated (.call action key values query k) (known :: knowns)
        (commands ++ rest)
        ((Authz.step app.schema app.policies principal generated known.rows action key values query ext).external
          ++ externals)
        (ext :: exts) e w w'

/-- If the real runStaged ends with an error, there is a record of what it did before failing (`StagedFailure`): the
    stages before the failing one completed as in a normal run, and the failing stage stopped at one of these places
    (the fetch — and inside it one stage of the fetch, `PostgresMaterials.LoadFailed` — one of the four
    checks with the fixed error, one planned command, or the issuance/send), after which nothing ran. Agreement between the fetch and the external DB, SQL semantics and what the outside did with a send
    that failed are not included. -/
theorem runStaged_error (app : App) (shape : PostgresShape.Shape) (driver : Driver)
    (principal : Authz.Principal) (generated : Authz.Generated) (h : Handler Http.Response) :
    ∀ (w w' : Void IO.RealWorld) (e : IO.Error),
      runStaged app shape driver principal generated h w = .error e w' →
      ∃ knowns commands externals exts,
        StagedFailure app shape driver principal generated h knowns commands externals exts e w w' := by
  induction h with
  | pure a =>
    intro w w' e hr
    change EST.Out.ok a w = EST.Out.error e w' at hr
    cases hr
  | call action key values query k ih =>
    intro w w' e hr
    rw [runStaged] at hr
    rcases (IOTrace.bind_error _ _ _ _ _).mp hr with hload | ⟨known, w₁, hload, hr⟩
    · exact ⟨[], [], [], [], .load hload
        (PostgresMaterials.load_error app.schema app.policies driver.read principal generated action key values
          query w w' e hload)⟩
    · cases hv : PostgresShape.validateStore shape known.rows with
      | error m =>
        simp only [hv] at hr
        change EST.Out.error _ _ = EST.Out.error e w' at hr
        cases hr
        exact ⟨[], [], [], [], .check hload (.inl (by rw [hv]; intro hx; cases hx))⟩
      | ok u =>
        cases u
        simp only [hv] at hr
        cases hc : Authz.coversStep app.schema app.policies known principal generated action key values query with
        | false =>
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at hr
          rcases (IOTrace.bind_error _ _ _ _ _).mp hr with hf | ⟨_, _, hf, _⟩
          · change EST.Out.error _ _ = EST.Out.error e w' at hf
            cases hf
            exact ⟨[], [], [], [], .check hload (.inr (.inl hc))⟩
          · change EST.Out.error _ _ = EST.Out.ok _ _ at hf
            cases hf
        | true =>
          simp only [hc, ↓reduceIte] at hr
          cases hfil : Authz.coversFilters app.schema known action key values query with
          | false =>
            simp only [hfil, Bool.false_eq_true, ↓reduceIte] at hr
            rcases (IOTrace.bind_error _ _ _ _ _).mp hr with hf | ⟨_, _, hf, _⟩
            · change EST.Out.error _ _ = EST.Out.error e w' at hf
              cases hf
              exact ⟨[], [], [], [], .check hload (.inr (.inr (.inl hfil)))⟩
            · change EST.Out.error _ _ = EST.Out.ok _ _ at hf
              cases hf
          | true =>
            simp only [hfil, ↓reduceIte] at hr
            cases hp : planCommands app.schema shape
                (Authz.step app.schema app.policies principal generated known.rows action key values query .none).issued with
            | error m =>
              simp only [hp] at hr
              change EST.Out.error _ _ = EST.Out.error e w' at hr
              cases hr
              exact ⟨[], [], [], [], .check hload (.inr (.inr (.inr ⟨m, hp⟩)))⟩
            | ok commands =>
              simp only [hp] at hr
              rcases (IOTrace.bind_error _ _ _ _ _).mp hr with hs | ⟨u, w₂, hs, hr⟩
              · exact ⟨[known], commands, [], [], .execute hload hv hc hfil hp
                  (commands_error app.schema driver commands w₁ w' e hs)⟩
              · cases u
                rcases (IOTrace.bind_error _ _ _ _ _).mp hr with hsign | ⟨ext, w₃, hsign, hr⟩
                · exact ⟨[known], commands, _, [], .send hload hv hc hfil hp
                    (commands_success app.schema driver commands w₁ w₂ hs) hsign
                    (sendExternal_error driver _ e w₂ w' hsign)⟩
                · obtain ⟨knowns, rest, externals, exts, hrest⟩ := ih _ w₃ w' e hr
                  obtain ⟨hi, he, _⟩ :=
                    Authz.step_external_indep app.schema app.policies principal generated known.rows action key values query .none ext
                  refine ⟨known :: knowns, commands ++ rest, _, ext :: exts,
                    .next hload hv hc hfil ?_ (commands_success app.schema driver commands w₁ w₂ hs) ?_ hrest⟩
                  · rw [← hi]; exact hp
                  · rw [← he]; exact hsign

private theorem planned_authorized (app : App) (shape : PostgresShape.Shape) (principal : Authz.Principal)
    (generated : Authz.Generated) {known : Known} {action : Cedar.Spec.EntityUID} {key : Key} {values : Row}
    {query : ListQuery} {ext : Authz.ExternalResult} {commands : List (Authz.Issued × PostgresSql.Command)}
    (hplan : planCommands app.schema shape
      (Authz.step app.schema app.policies principal generated known.rows action key values query ext).issued
      = .ok commands) :
    ∀ i command, (i, command) ∈ commands →
      i.principal = principal ∧ Authz.Authorized app.schema app.policies i ∧
      PostgresShape.validateOperation shape i.store i.op = .ok () ∧
      PostgresSql.operation app.schema i.op = .ok command := by
  intro i command hm
  have hi : i ∈ (Authz.step app.schema app.policies principal generated known.rows action key values
      query ext).issued := by
    rw [← planCommands_issued _ _ _ _ hplan]
    exact List.mem_map.mpr ⟨(i, command), hm, rfl⟩
  obtain ⟨hp, _, ha, _⟩ := Authz.step_authorized _ _ _ _ _ _ _ _ _ _ i hi
  exact ⟨hp, ha, planCommands_compiled _ _ _ _ hplan i command hm⟩

/-- Every SQL statement in the record of a failed staged execution — hence every statement of `commands` that was
    issued before the failure, including the one that did not pass — is generated from an operation for the same
    principal that is authorized on the state the operation holds (`i.store`), and that operation passes the shape check
    (no trust; the point-lookup SELECTs for decision materials are inside each stage's `load`). How this state relates
    to the rows fetched at that stage is `StagedFailure.issued`. Every such statement is of that form, whatever
    PostgreSQL does with the ROLLBACK that follows. -/
theorem StagedFailure.sql {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {knowns : List Known} {exts : List Authz.ExternalResult} {e : IO.Error} {w w' : Void IO.RealWorld}
    (hs : StagedFailure app shape driver principal generated h knowns commands externals exts e w w') :
    ∀ i command, (i, command) ∈ commands →
      i.principal = principal ∧ Authz.Authorized app.schema app.policies i ∧
      PostgresShape.validateOperation shape i.store i.op = .ok () ∧
      PostgresSql.operation app.schema i.op = .ok command := by
  induction hs with
  | load _ _ => intro i command hm; simp at hm
  | check _ _ => intro i command hm; simp at hm
  | execute hload hshape hcov hfil hplan hexec => exact planned_authorized app shape principal generated hplan
  | send hload hshape hcov hfil hplan hexec hsign _ => exact planned_authorized app shape principal generated hplan
  | next hload hshape hcov hfil hplan hexec hsign hrest ih =>
    intro i command hm
    rcases List.mem_append.mp hm with hm | hm
    · exact planned_authorized app shape principal generated hplan i command hm
    · exact ih i command hm

/-- The operations the stages of a staged execution that ended with an error issued, stage by stage and in order,
    each list paired with the record that stage fetched. A function of the handler and the two lists the record of the
    failure holds (`knowns`, `exts`), like `stagedIssued`: for a stage that completed (a fetched record and an
    external-effect result both remain), the fetched record `known` and the operations `Authz.step` issued on the rows
    of that record with the result obtained at that stage, then the same for the continuation applied to that result;
    for the stage that stopped while executing its plan or sending (a fetched record remains and no result), the
    fetched record and the operations `Authz.step` issued on its rows with no result (`.none`, the value the actual
    `runStaged` plans with before any result exists), and nothing after it. It reads no IO state. An observation for
    the proofs, not an API. -/
def failedIssued (app : App) (principal : Authz.Principal) (generated : Authz.Generated) :
    Handler Http.Response → List Known → List Authz.ExternalResult → List (Known × List Authz.Issued)
  | .call action key values query k, known :: knowns, ext :: exts =>
    (known, (Authz.step app.schema app.policies principal generated known.rows action key values query ext).issued) ::
      failedIssued app principal generated
        (k (Authz.step app.schema app.policies principal generated known.rows action key values query ext).outcome)
        knowns exts
  | .call action key values query _, known :: _, [] =>
    [(known, (Authz.step app.schema app.policies principal generated known.rows action key values query .none).issued)]
  | _, _, _ => []

/-- **In a failed staged execution too, the state each issued operation holds is built from the rows fetched at its
stage.** The record of a staged execution that ended with an error names the fetched records of the stages whose plan
was started (`knowns`, in order: each completed stage, then the stage that stopped while executing its plan or
sending, if the run stopped there) and the external-effect results of the completed stages (`exts`). For that record,
`failedIssued` has one entry per such stage, whose first components are exactly `knowns` in order; the operations
corresponding to the SQL statements of the record (`commands`: the statements `StagedFailure.sql` speaks about) are
exactly the concatenation of the entries' operation lists, in order; and within each entry the states the operations
hold are chained from that stage's fetched rows (`Authz.Coherent`: the first operation holds `known.rows`, and each
later one holds the state obtained by applying the stage's preceding operations to it with the model's `Store.apply`).
The chaining holds of `failedIssued` by its definition (`Authz.step_coherent`); what the record adds is that its fetched
records and its SQL statements are the ones `failedIssued` lists. That each record of `knowns` is what the actual
`PostgresMaterials.load` returned for that stage's own call, in the IO state the run had reached, is held by the
constructors of `StagedFailure` (as in `StagedRun`), not restated here. No premise about the external DB. Not stated:
the record fetched by a stage that stopped at the fetch or at one of the four checks is not in `knowns` (such a stage
has no SQL statement and no external-effect record in the record); which of the operations of the last entry had
passed before the failure (`ExecutesFailed.split`); that the fetched rows are the DB's rows (`StagedFailure.chain`
under `SnapshotsFrom`); and that PostgreSQL changes the DB as `Store.apply` changes the model. -/
theorem StagedFailure.issued {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {knowns : List Known} {exts : List Authz.ExternalResult} {e : IO.Error} {w w' : Void IO.RealWorld}
    (hs : StagedFailure app shape driver principal generated h knowns commands externals exts e w w') :
    (failedIssued app principal generated h knowns exts).map Prod.fst = knowns ∧
      commands.map Prod.fst = (failedIssued app principal generated h knowns exts).flatMap Prod.snd ∧
      ∀ p ∈ failedIssued app principal generated h knowns exts, ∃ s, Authz.Coherent p.1.rows p.2 s := by
  induction hs with
  | load _ _ => exact ⟨rfl, rfl, by intro p hm; simp [failedIssued] at hm⟩
  | check _ _ => exact ⟨rfl, rfl, by intro p hm; simp [failedIssued] at hm⟩
  | @execute action key values query k known commands e w w₁ w' hload hshape hcov hfil hplan hexec =>
    refine ⟨rfl, ?_, ?_⟩
    · simp only [failedIssued, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact planCommands_issued _ _ _ _ hplan
    · intro p hm
      simp only [failedIssued, List.mem_singleton] at hm
      subst hm
      exact ⟨_, Authz.step_coherent _ _ _ _ _ _ _ _ _ _⟩
  | @send action key values query k known commands e w w₁ w₂ w' hload hshape hcov hfil hplan hexec hsign _ =>
    refine ⟨rfl, ?_, ?_⟩
    · simp only [failedIssued, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact planCommands_issued _ _ _ _ hplan
    · intro p hm
      simp only [failedIssued, List.mem_singleton] at hm
      subst hm
      exact ⟨_, Authz.step_coherent _ _ _ _ _ _ _ _ _ _⟩
  | @next action key values query k known commands rest knowns externals ext exts e w w₁ w₂ w₃ w' hload hshape hcov
      hfil hplan hexec hsign hrest ih =>
    obtain ⟨hk, hc, hco⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · simp only [failedIssued, List.map_cons, hk]
    · simp only [failedIssued, List.map_append, List.flatMap_cons, planCommands_issued _ _ _ _ hplan, hc]
    · intro p hm
      simp only [failedIssued, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact ⟨_, Authz.step_coherent _ _ _ _ _ _ _ _ _ _⟩
      · exact hco p hm

/-- `stagedIssued_shape` for one request: every entry of `requestStagedIssued` has the shape `StageShape` from the
    rows that stage fetched. No premise. -/
theorem requestStagedIssued_shape (app : App) (request : AuthenticatedRequest) (knowns : List Known)
    (exts : List Authz.ExternalResult) :
    ∀ p ∈ requestStagedIssued app request knowns exts, StageShape p.1.rows p.2 := by
  intro p hm
  unfold requestStagedIssued at hm
  cases hr : app.handlerOf request with
  | none => simp [hr] at hm
  | some handler =>
    simp only [hr] at hm
    exact stagedIssued_shape app request.principal request.generated handler knowns exts p hm

/-- **Every entry of `failedIssued` has the shape `StageShape` from the rows that stage fetched**, the stage that
    stopped included (its operations are those `Authz.step` issues with no result). For every handler and every two
    lists; no premise. Which of the last entry's operations had passed before the failure is not stated here
    (`ExecutesFailed.split`). -/
theorem failedIssued_shape (app : App) (principal : Authz.Principal) (generated : Authz.Generated) :
    ∀ (h : Handler Http.Response) (knowns : List Known) (exts : List Authz.ExternalResult),
      ∀ p ∈ failedIssued app principal generated h knowns exts, StageShape p.1.rows p.2
  | .call action key values query k, known :: knowns, ext :: exts => by
    intro p hm
    simp only [failedIssued, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact step_shape _ _ _ _ _ _ _ _ _ _
    · exact failedIssued_shape app principal generated _ knowns exts p hm
  | .call action key values query k, known :: knowns, [] => by
    intro p hm
    simp only [failedIssued, List.mem_singleton] at hm
    subst hm
    exact step_shape _ _ _ _ _ _ _ _ _ _
  | .pure _, _, _ => by intro p hm; simp [failedIssued] at hm
  | .call .., [], _ => by intro p hm; simp [failedIssued] at hm

/-- The call of each stage of a staged execution that ended with an error whose plan was started, in order: at each call
    with a fetched record and an external-effect result both remaining, the action, primary key, proposed values and
    query the handler passed, then the same for the continuation applied to that stage's result; at a call with a
    fetched record and no result left, that call alone. The calls whose operations `failedIssued` lists. A function of
    the handler and the two lists; it reads no IO state. An observation for the proofs, not an API. -/
def failedCalls (app : App) (principal : Authz.Principal) (generated : Authz.Generated) :
    Handler Http.Response → List Known → List Authz.ExternalResult →
      List (Cedar.Spec.EntityUID × Key × Row × ListQuery)
  | .call action key values query k, known :: knowns, ext :: exts =>
    (action, key, values, query) ::
      failedCalls app principal generated
        (k (Authz.step app.schema app.policies principal generated known.rows action key values query ext).outcome)
        knowns exts
  | .call action key values query _, _ :: _, [] => [(action, key, values, query)]
  | _, _, _ => []

/-- **Every entry of `failedIssued` is what the model issues for the call of its stage.** For every handler and every
    two lists, and every position `n`: if the `n`-th entry of `failedIssued` is the fetched record `known` with the
    operations `issued`, then `knowns` has `known` at `n`, the `n`-th call of the handler (`failedCalls`) is some
    `action key values query`, and `issued` has the form `StepIssues` from `known.rows` for that call: nothing, the
    reads of a list, or exactly the deletes `Authz.cascadeRun` issued for `Authz.deletePlan` of the call's operation
    followed by the call's own operation. No premise; the entries are `Authz.step`'s `issued` by the definition of
    `failedIssued` (for the last entry, with no result), so this is `step_issues` read at each stage. -/
theorem failedIssued_cascade (app : App) (principal : Authz.Principal) (generated : Authz.Generated) :
    ∀ (h : Handler Http.Response) (knowns : List Known) (exts : List Authz.ExternalResult) (n : Nat)
      (known : Known) (issued : List Authz.Issued),
      (failedIssued app principal generated h knowns exts)[n]? = some (known, issued) →
        knowns[n]? = some known ∧ ∃ action key values query,
          (failedCalls app principal generated h knowns exts)[n]? = some (action, key, values, query) ∧
          StepIssues app.schema app.policies principal generated known.rows action key values query issued
  | .call action key values query k, kn :: knowns, ext :: exts, n, known, issued => by
    intro hm
    cases n with
    | zero =>
      simp only [failedIssued, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨by simp, action, key, values, query, by simp [failedCalls],
        step_issues _ _ _ _ _ _ _ _ _ _⟩
    | succ n =>
      simp only [failedIssued, List.getElem?_cons_succ] at hm
      obtain ⟨h1, action', key', values', query', h2, h3⟩ :=
        failedIssued_cascade app principal generated _ knowns exts n known issued hm
      exact ⟨by simpa using h1, action', key', values', query', by simpa [failedCalls] using h2, h3⟩
  | .call action key values query k, kn :: knowns, [], n, known, issued => by
    intro hm
    cases n with
    | zero =>
      simp only [failedIssued, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨by simp, action, key, values, query, by simp [failedCalls],
        step_issues _ _ _ _ _ _ _ _ _ _⟩
    | succ n => simp [failedIssued] at hm
  | .pure _, _, _, _, _, _ => by intro hm; simp [failedIssued] at hm
  | .call .., [], _, _, _, _ => by intro hm; simp [failedIssued] at hm

/-- **The operations of each stage of a failed staged execution are what the model issues for that stage's call.** For
    the record of a staged execution that ended with an error: `failedIssued` has one entry per such stage whose first
    components are exactly the fetched records `knowns` in order, the operations corresponding to the SQL statements of
    the record (`commands`) are exactly the concatenation of the entries' operation lists (`StagedFailure.issued`), and
    for the `n`-th entry (fetched record `known`, operations `issued`) the `n`-th call of the handler (`failedCalls`)
    is some `action key values query` and `issued` has the form `StepIssues` from `known.rows`: nothing, the reads of a
    list, or exactly the deletes `Authz.cascadeRun` issued for `Authz.deletePlan` of the call's operation followed by
    the call's own operation. No premise about the external DB. Not stated: which of the operations of the last entry
    had passed before the failure (`ExecutesFailed.split`); that the fetched rows are the DB's rows; and that
    PostgreSQL deletes the same rows as `Store.apply`. -/
theorem StagedFailure.cascade {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {knowns : List Known} {exts : List Authz.ExternalResult} {e : IO.Error} {w w' : Void IO.RealWorld}
    (hs : StagedFailure app shape driver principal generated h knowns commands externals exts e w w') :
    (failedIssued app principal generated h knowns exts).map Prod.fst = knowns ∧
      commands.map Prod.fst = (failedIssued app principal generated h knowns exts).flatMap Prod.snd ∧
      ∀ (n : Nat) (known : Known) (issued : List Authz.Issued),
        (failedIssued app principal generated h knowns exts)[n]? = some (known, issued) →
          knowns[n]? = some known ∧ ∃ action key values query,
            (failedCalls app principal generated h knowns exts)[n]? = some (action, key, values, query) ∧
            StepIssues app.schema app.policies principal generated known.rows action key values query issued :=
  ⟨hs.issued.1, hs.issued.2.1, failedIssued_cascade app principal generated h knowns exts⟩

/-- **In a failed staged execution too, the rows passed to the handler are rows fetched at the same stage.** For the
record of a staged execution that ended with an error, the `n`-th result a completed stage passed to the continuation
(`stagedResults` on the record's `knowns` and `exts`; by its definition, not by this statement, it has one entry per
completed stage, since it stops where the external-effect results end) belongs to the `n`-th fetched record `known` of `knowns`, and every (primary key, row)
pair that result carries is the row that an authorized read of that primary key for the same principal and generated
values, among the operations of the record's SQL statements, points to in the rows fetched at that stage
(`known.rows`); the state that read holds (`i.store`) is `known.rows` itself. So what the handler had been given
before the failure — which it may have proposed as values of a later call — is of the same form as in a completed run
(`StagedRun.outcomes_fetched`). No premise about the external DB. Not stated: that the read was issued at that stage
(it is among the record's operations), and that the fetched rows are the DB's rows. -/
theorem StagedFailure.outcomes_fetched {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {knowns : List Known} {exts : List Authz.ExternalResult} {e : IO.Error} {w w' : Void IO.RealWorld}
    (hs : StagedFailure app shape driver principal generated h knowns commands externals exts e w w') :
    ∀ (n : Nat) (ko : Key × Outcome), (stagedResults app principal generated h knowns exts)[n]? = some ko →
      ∃ known, knowns[n]? = some known ∧ ∀ kv ∈ ko.2.entries ko.1,
        ∃ i ∈ commands.map Prod.fst,
          i.principal = principal ∧ i.generated = generated ∧ Authz.Authorized app.schema app.policies i ∧
          i.store = known.rows ∧ ∃ table, i.op = .read table kv.1 ∧ known.rows.find? table kv.1 = some kv.2 := by
  induction hs with
  | load _ _ => intro n ko hm; simp [stagedResults] at hm
  | check _ _ => intro n ko hm; simp [stagedResults] at hm
  | execute hload hshape hcov hfil hplan hexec => intro n ko hm; simp [stagedResults] at hm
  | send hload hshape hcov hfil hplan hexec hsign _ => intro n ko hm; simp [stagedResults] at hm
  | @next action key values query k known commands rest knowns externals ext exts e w w₁ w₂ w₃ w' hload hshape hcov
      hfil hplan hexec hsign hrest ih =>
    intro n ko hm
    cases n with
    | zero =>
      simp only [stagedResults, List.getElem?_cons_zero, Option.some.injEq] at hm
      subst hm
      refine ⟨known, by simp, ?_⟩
      intro kv hkv
      obtain ⟨i, hi, hp, hg, ha, hstore, _, table, hop, hfind⟩ :=
        step_entries app.schema app.policies principal generated known.rows action key values query ext kv hkv
      refine ⟨i, ?_, hp, hg, ha, hstore, table, hop, hfind⟩
      rw [List.map_append]
      apply List.mem_append_left
      rw [planCommands_issued _ _ _ _ hplan]
      exact hi
    | succ n =>
      simp only [stagedResults, List.getElem?_cons_succ] at hm
      obtain ⟨known', hk, hrest'⟩ := ih n ko hm
      refine ⟨known', by simpa using hk, ?_⟩
      intro kv hkv
      obtain ⟨i, hi, hrest''⟩ := hrest' kv hkv
      exact ⟨i, by rw [List.map_append]; exact List.mem_append_right _ hi, hrest''⟩

/-- In a failed staged execution too, the state each external-effect record holds is the rows fetched at a stage of
the same record: every record of `externals` (the records `StagedFailure.external` speaks about, including the one
whose issuance/send failed) has, as its state (`x.store`), the rows of one of the fetched records of `knowns`. No
premise about the external DB. Which stage is `StagedFailure.external_at`. Not stated here: that the fetched rows are the DB's rows. -/
theorem StagedFailure.external_fetched {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {knowns : List Known} {exts : List Authz.ExternalResult} {e : IO.Error} {w w' : Void IO.RealWorld}
    (hs : StagedFailure app shape driver principal generated h knowns commands externals exts e w w') :
    ∀ x ∈ externals, ∃ known ∈ knowns, x.store = known.rows := by
  induction hs with
  | load _ _ => intro x hx; simp at hx
  | check _ _ => intro x hx; simp at hx
  | execute hload hshape hcov hfil hplan hexec => intro x hx; simp at hx
  | @send action key values query k known commands e w w₁ w₂ w' hload hshape hcov hfil hplan hexec hsign _ =>
    intro x hx
    obtain ⟨_, _, hstore, _⟩ := Authz.step_external _ _ _ _ _ _ _ _ _ _ x hx
    exact ⟨known, List.mem_singleton.mpr rfl, hstore⟩
  | @next action key values query k known commands rest knowns externals ext exts e w w₁ w₂ w₃ w' hload hshape hcov
      hfil hplan hexec hsign hrest ih =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨_, _, hstore, _⟩ := Authz.step_external _ _ _ _ _ _ _ _ _ _ x hx
      exact ⟨known, List.mem_cons_self, hstore⟩
    · obtain ⟨known', hk, hstore⟩ := ih x hx
      exact ⟨known', List.mem_cons_of_mem _ hk, hstore⟩

/-- The state `full` after the model's operations of the completed stages: at each call with an external-effect
    result remaining, the state after `Authz.step` on `full` with that result, then the same for the continuation
    applied to that stage's result. The whole state at which the stage after the completed ones (the one a failed run
    stopped at) starts, as in `FailedChain`. A function of the handler and the list of results; it reads no IO state. An
    observation for the proofs, not an API. -/
def stageState (app : App) (principal : Authz.Principal) (generated : Authz.Generated) :
    Store → Handler Http.Response → List Authz.ExternalResult → Store
  | full, .call action key values query k, ext :: exts =>
    stageState app principal generated
      (Authz.step app.schema app.policies principal generated full action key values query ext).store
      (k (Authz.step app.schema app.policies principal generated full action key values query ext).outcome) exts
  | full, _, _ => full

/-- The stage at which a staged execution that ended with an error stopped before its plan was started, given the
    external-effect results of the completed stages (`exts`) and the IO state `w` the run started in: after the
    completed stages (`next`, each as in `StagedRun`), the fetch of the next call failed (`load`, no fetched record) or
    returned and one of the four checks refused with the fixed error and without any further IO (`check`, the fetched
    record `known`). The index `e` and `w'` are the error and the IO state the failure ended with. A proof-only
    relation: it names the fetched record that the record of `StagedFailure` does not list
    (`StagedFailure.stopped`). -/
inductive StoppedStage (app : App) (shape : PostgresShape.Shape) (driver : Driver) (principal : Authz.Principal)
    (generated : Authz.Generated) :
    Handler Http.Response → List Authz.ExternalResult → Void IO.RealWorld → IO.Error → Void IO.RealWorld →
      Option Known → Prop where
  | load {action : Cedar.Spec.EntityUID} {key : Key} {values : Row} {query : ListQuery}
      {k : Outcome → Handler Http.Response} {e : IO.Error} {w w' : Void IO.RealWorld} :
      PostgresMaterials.load app.schema app.policies driver.read principal generated action key values query w
        = .error e w' →
      StoppedStage app shape driver principal generated (.call action key values query k) [] w e w' none
  | check {action : Cedar.Spec.EntityUID} {key : Key} {values : Row} {query : ListQuery}
      {k : Outcome → Handler Http.Response} {known : Known} {w w' : Void IO.RealWorld} :
      PostgresMaterials.load app.schema app.policies driver.read principal generated action key values query w
        = .ok known w' →
      (PostgresShape.validateStore shape known.rows ≠ .ok () ∨
       Authz.coversStep app.schema app.policies known principal generated action key values query = false ∨
       Authz.coversFilters app.schema known action key values query = false ∨
       ∃ m, planCommands app.schema shape
         (Authz.step app.schema app.policies principal generated known.rows action key values query .none).issued
         = .error m) →
      StoppedStage app shape driver principal generated (.call action key values query k) [] w
        (IO.userError "PostgreSQL/model disagreement") w' (some known)
  | next {action : Cedar.Spec.EntityUID} {key : Key} {values : Row} {query : ListQuery}
      {k : Outcome → Handler Http.Response}
      {known : Known} {commands : List (Authz.Issued × PostgresSql.Command)}
      {ext : Authz.ExternalResult} {exts : List Authz.ExternalResult} {stopped : Option Known}
      {e : IO.Error} {w w₁ w₂ w₃ w' : Void IO.RealWorld} :
      PostgresMaterials.load app.schema app.policies driver.read principal generated action key values query w
        = .ok known w₁ →
      PostgresShape.validateStore shape known.rows = .ok () →
      Authz.coversStep app.schema app.policies known principal generated action key values query = true →
      Authz.coversFilters app.schema known action key values query = true →
      planCommands app.schema shape
        (Authz.step app.schema app.policies principal generated known.rows action key values query ext).issued
        = .ok commands →
      Executes app.schema driver commands w₁ w₂ →
      sendExternal driver
        (Authz.step app.schema app.policies principal generated known.rows action key values query ext).external w₂
        = .ok ext w₃ →
      StoppedStage app shape driver principal generated
        (k (Authz.step app.schema app.policies principal generated known.rows action key values query ext).outcome)
        exts w₃ e w' stopped →
      StoppedStage app shape driver principal generated (.call action key values query k) (ext :: exts) w e w'
        stopped

/-- **The fetched record of the stage that stopped at a check, and which stage it was.** For the record of a staged
execution that ended with an error, if the record lists as many fetched records as external-effect results (`knowns`
and `exts`: every stage listed completed; the run stopped at the fetch or at one of the four checks, before any SQL of
its stage), then `StoppedStage` holds for the handler, the results `exts` and the run's IO states: after the
`exts.length` completed stages, the next call's fetch failed (`none`), or it returned the record `known`
(`some known`; the actual `PostgresMaterials.load` result in the IO state that stage reached) and one of the shape
check, the closure check, the check of the recorded filters and the up-front plan of the SQL refused with the fixed
error `PostgreSQL/model disagreement`. No premise about the external DB. Not stated: which of the four checks refused
(the constructor `check` of `StoppedStage` holds only the disjunction of the four refusals). -/
theorem StagedFailure.stopped {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {knowns : List Known} {exts : List Authz.ExternalResult} {e : IO.Error} {w w' : Void IO.RealWorld}
    (hs : StagedFailure app shape driver principal generated h knowns commands externals exts e w w')
    (hlen : knowns.length = exts.length) :
    ∃ stopped, StoppedStage app shape driver principal generated h exts w e w' stopped := by
  induction hs with
  | load hload _ => exact ⟨none, .load hload⟩
  | check hload hchk => exact ⟨_, .check hload hchk⟩
  | execute hload hshape hcov hfil hplan hexec => simp at hlen
  | send hload hshape hcov hfil hplan hexec hsign _ => simp at hlen
  | next hload hshape hcov hfil hplan hexec hsign hrest ih =>
    obtain ⟨stopped, hst⟩ := ih (by simpa using hlen)
    exact ⟨stopped, .next hload hshape hcov hfil hplan hexec hsign hst⟩

/-- **The fetched record of the stage that stopped at a check is consistent with the whole state at that point, as the
fetched records of the completed stages are.** If the stopped stage fetched the record `known` (`StoppedStage` with
`some known`), the initial whole state is a canonical map and the SELECTs of each stage read that stage's snapshot
(`SnapshotsFrom`, the premise `StagedFailure.chain` derives `FailedChain` from), then `known` is consistent
(`Known.Consistent`) with the whole state after the model's operations of the completed stages (`stageState`, the
state `FailedChain` gives a later stage). Like `StagedFailure.chain`, each completed stage applies
`PostgresMaterials.load_consistent` and `Authz.step_eq_of_fetched`; the stopped stage applies
`PostgresMaterials.load_consistent` to its own fetch. What stays trusted is `SnapshotsFrom` itself. Not stated: that
the check that refused was right to. -/
theorem StoppedStage.consistent {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response}
    {exts : List Authz.ExternalResult} {e : IO.Error} {w w' : Void IO.RealWorld} {stopped : Option Known}
    (hs : StoppedStage app shape driver principal generated h exts w e w' stopped) :
    ∀ known, stopped = some known → ∀ full : Store, full.WellFormed →
      SnapshotsFrom app shape driver principal generated full h w →
      known.Consistent (stageState app principal generated full h exts) := by
  induction hs with
  | load _ => intro known hk; cases hk
  | check hload hchk =>
    intro known hk full hwf hsn
    cases hk
    cases hsn with
    | call W hsnap hW hnext =>
      exact (PostgresMaterials.load_consistent app.schema app.policies driver.read hsnap principal generated
        _ _ _ _ _ _ _ hW hload).2
  | next hload hshape hcov hfil hplan hexec hsign hrest ih =>
    intro known hk full hwf hsn
    cases hsn with
    | call W hsnap hW hnext =>
      have hcons := (PostgresMaterials.load_consistent app.schema app.policies driver.read hsnap principal generated
        _ _ _ _ _ _ _ hW hload).2
      obtain ⟨ho, _, _⟩ :=
        Authz.step_eq_of_fetched app.schema app.policies _ full principal generated _ _ _ _ _ hcons hwf hcov hfil
      have hn := hnext _ _ _ _ _ _ hload hplan hexec hsign
      rw [ho] at ih
      exact ih known hk _ (Authz.step_store_wf _ _ _ _ _ _ _ _ _ _ hwf) hn

/-- **The stopped stage's fetched record, with its consistency.** For the record of a staged execution that ended with
an error and lists as many fetched records as external-effect results (`StagedFailure.stopped`), the stage it stopped
at either failed its fetch or has a fetched record `known` that the record does not list; and under a canonical initial
whole state and the per-SELECT premise `SnapshotsFrom` that record is consistent with the whole state after the model's
operations of the completed stages (`StoppedStage.consistent`), the same consistency `StagedFailure.chain` gives the
records of `knowns`. -/
theorem StagedFailure.stopped_consistent {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {knowns : List Known} {exts : List Authz.ExternalResult} {e : IO.Error} {w w' : Void IO.RealWorld}
    (hs : StagedFailure app shape driver principal generated h knowns commands externals exts e w w')
    (hlen : knowns.length = exts.length) :
    ∃ stopped, StoppedStage app shape driver principal generated h exts w e w' stopped ∧
      ∀ known, stopped = some known → ∀ full : Store, full.WellFormed →
        SnapshotsFrom app shape driver principal generated full h w →
        known.Consistent (stageState app principal generated full h exts) := by
  obtain ⟨stopped, hst⟩ := hs.stopped hlen
  exact ⟨stopped, hst, hst.consistent⟩

/-- **Which of the two lengths the lists of a failed staged execution have, and what each means.** For the record of a
staged execution that ended with an error, `knowns.length = exts.length` or `knowns.length = exts.length + 1`. In the
first case the stage that stopped did so at the fetch or at one of the four checks (`StoppedStage`, as in
`StagedFailure.stopped`). In the second, the fetched record `known` of position `exts.length` and the call
`action key values query` at that position (`failedCalls`) are such that the shape check and the closure check and the
check of the recorded filters passed on `known`, and the up-front plan of the SQL of the call succeeded with
`Authz.step`'s operations on `known.rows` with no result. No premise about the external DB. Not stated: which of
executing and sending stopped (the constructors `execute` and `send` of `StagedFailure`). -/
theorem StagedFailure.stopped_cases {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {knowns : List Known} {exts : List Authz.ExternalResult} {e : IO.Error} {w w' : Void IO.RealWorld}
    (hs : StagedFailure app shape driver principal generated h knowns commands externals exts e w w') :
    (knowns.length = exts.length ∧
        ∃ stopped, StoppedStage app shape driver principal generated h exts w e w' stopped) ∨
      (knowns.length = exts.length + 1 ∧ ∃ known action key values query commands',
        knowns[exts.length]? = some known ∧
        (failedCalls app principal generated h knowns exts)[exts.length]? = some (action, key, values, query) ∧
        PostgresShape.validateStore shape known.rows = .ok () ∧
        Authz.coversStep app.schema app.policies known principal generated action key values query = true ∧
        Authz.coversFilters app.schema known action key values query = true ∧
        planCommands app.schema shape
          (Authz.step app.schema app.policies principal generated known.rows action key values query .none).issued
          = .ok commands') := by
  have key : knowns.length = exts.length ∨ (knowns.length = exts.length + 1 ∧ ∃ known action key values query commands',
        knowns[exts.length]? = some known ∧
        (failedCalls app principal generated h knowns exts)[exts.length]? = some (action, key, values, query) ∧
        PostgresShape.validateStore shape known.rows = .ok () ∧
        Authz.coversStep app.schema app.policies known principal generated action key values query = true ∧
        Authz.coversFilters app.schema known action key values query = true ∧
        planCommands app.schema shape
          (Authz.step app.schema app.policies principal generated known.rows action key values query .none).issued
          = .ok commands') := by
    induction hs with
    | load _ _ => exact .inl rfl
    | check _ _ => exact .inl rfl
    | @execute action key values query k known commands e w w₁ w' hload hshape hcov hfil hplan hexec =>
      exact .inr ⟨rfl, known, action, key, values, query, commands, by simp, by simp [failedCalls], hshape, hcov, hfil,
        hplan⟩
    | @send action key values query k known commands e w w₁ w₂ w' hload hshape hcov hfil hplan hexec hsign _ =>
      exact .inr ⟨rfl, known, action, key, values, query, commands, by simp, by simp [failedCalls], hshape, hcov, hfil,
        hplan⟩
    | next hload hshape hcov hfil hplan hexec hsign hrest ih =>
      rcases ih with ih | ⟨hl, rest⟩
      · exact .inl (by simp [ih])
      · refine .inr ⟨by simp [hl], ?_⟩
        obtain ⟨known, action, key, values, query, commands', h1, h2, h3⟩ := rest
        exact ⟨known, action, key, values, query, commands', by simpa using h1, by simpa [failedCalls] using h2, h3⟩
  rcases key with hlen | ⟨hlen, rest⟩
  · exact .inl ⟨hlen, hs.stopped hlen⟩
  · exact .inr ⟨hlen, rest⟩

/-- **A failed staged execution that stopped at the fetch or at a check recorded no external effect of that stage.** For
the record of a staged execution that ended with an error: if `knowns.length = exts.length`, the recorded external
effects (`externals`) are exactly the concatenation of the record lists of the entries of `stagedExternals`, with
nothing after them. No premise about the external DB. Not stated: what the record holds when
`knowns.length = exts.length + 1`, beyond `StagedFailure.external_at`. -/
theorem StagedFailure.external_last {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {knowns : List Known} {exts : List Authz.ExternalResult} {e : IO.Error} {w w' : Void IO.RealWorld}
    (hs : StagedFailure app shape driver principal generated h knowns commands externals exts e w w')
    (hlen : knowns.length = exts.length) :
    externals = (stagedExternals app principal generated h knowns exts).flatMap Prod.snd := by
  induction hs with
  | load _ _ => simp [stagedExternals]
  | check _ _ => simp [stagedExternals]
  | execute hload hshape hcov hfil hplan hexec => simp at hlen
  | send hload hshape hcov hfil hplan hexec hsign _ => simp at hlen
  | next hload hshape hcov hfil hplan hexec hsign hrest ih =>
    simp only [stagedExternals, List.flatMap_cons, ← ih (by simpa using hlen)]

/-- **Which stage's rows each recorded external effect holds, in a failed staged execution too.** For the record of a
staged execution that ended with an error: `stagedExternals` (the completed stages, those with both a fetched record
and a result) has first components exactly the first `exts.length` fetched records; the recorded external effects
(`externals`) are exactly the concatenation of the entries' record lists followed by some list `last`, every record of
which holds the rows of the fetched record of position `exts.length` as its state (when `knowns.length = exts.length`,
`last` is empty: `StagedFailure.external_last`); and for the `n`-th entry (fetched record `known`, records `es`),
`knowns` has `known` at position `n` and every record of `es` holds `known.rows`. No premise about the external DB.
Not stated: that the fetched rows are the DB's rows. -/
theorem StagedFailure.external_at {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {knowns : List Known} {exts : List Authz.ExternalResult} {e : IO.Error} {w w' : Void IO.RealWorld}
    (hs : StagedFailure app shape driver principal generated h knowns commands externals exts e w w') :
    (stagedExternals app principal generated h knowns exts).map Prod.fst = knowns.take exts.length ∧
      (∃ last, externals = (stagedExternals app principal generated h knowns exts).flatMap Prod.snd ++ last ∧
        ∀ x ∈ last, ∃ known, knowns[exts.length]? = some known ∧ x.store = known.rows) ∧
      ∀ (n : Nat) (known : Known) (es : List Authz.External),
        (stagedExternals app principal generated h knowns exts)[n]? = some (known, es) →
          knowns[n]? = some known ∧ ∀ x ∈ es, x.store = known.rows := by
  refine ⟨?_, ?_, stagedExternals_fetched app principal generated h knowns exts⟩
  · induction hs with
    | load _ _ => simp [stagedExternals]
    | check _ _ => simp [stagedExternals]
    | execute hload hshape hcov hfil hplan hexec => simp [stagedExternals]
    | send hload hshape hcov hfil hplan hexec hsign _ => simp [stagedExternals]
    | next hload hshape hcov hfil hplan hexec hsign hrest ih =>
      simp only [stagedExternals, List.map_cons, ih, List.length_cons, List.take_succ_cons]
  · induction hs with
    | load _ _ => exact ⟨[], by simp [stagedExternals], by simp⟩
    | check _ _ => exact ⟨[], by simp [stagedExternals], by simp⟩
    | execute hload hshape hcov hfil hplan hexec => exact ⟨[], by simp [stagedExternals], by simp⟩
    | @send action key values query k known commands e w w₁ w₂ w' hload hshape hcov hfil hplan hexec hsign _ =>
      refine ⟨(Authz.step app.schema app.policies principal generated known.rows action key values query .none).external,
        by simp [stagedExternals], ?_⟩
      intro x hx
      obtain ⟨_, _, hstore, _⟩ := Authz.step_external _ _ _ _ _ _ _ _ _ _ x hx
      exact ⟨_, by simp, hstore⟩
    | next hload hshape hcov hfil hplan hexec hsign hrest ih =>
      obtain ⟨last, hl, hx⟩ := ih
      refine ⟨last, ?_, ?_⟩
      · simp only [stagedExternals, List.flatMap_cons, List.append_assoc, ← hl]
      · intro x hxl
        obtain ⟨known', hk, hs'⟩ := hx x hxl
        exact ⟨known', by simpa using hk, hs'⟩

/-- `Chain` for a staged execution that ended with an error: each fetched record the record of the failure names is
    consistent with the whole state at that point (`Known.Consistent`), where the whole state of a later stage is the
    state after the model's operations of the stages before it, decided on the whole state with the external-effect
    result that stage obtained. The list may stop anywhere: with no further record (the run stopped at a fetch or at
    one of the checks, `stopped`), or with one last record and no result (the run stopped while executing that stage's
    plan or sending, `last`). Like `Chain`, it is derived for the actual staged execution from a premise stated per
    SELECT (`SnapshotsFrom`, `StagedFailure.chain`). -/
inductive FailedChain (schema : Authz.Schema) (policies : Cedar.Spec.Policies) (principal : Authz.Principal)
    (generated : Authz.Generated) : Store → Handler α → List Known → List Authz.ExternalResult → Prop where
  | stopped (full : Store) (h : Handler α) : FailedChain schema policies principal generated full h [] []
  | last {full : Store} {action : Cedar.Spec.EntityUID} {key : Key} {values : Row} {query : ListQuery}
      {k : Outcome → Handler α} {known : Known} :
      known.Consistent full →
      FailedChain schema policies principal generated full (.call action key values query k) [known] []
  | call {full : Store} {action : Cedar.Spec.EntityUID} {key : Key} {values : Row} {query : ListQuery}
      {k : Outcome → Handler α} {known : Known} {knowns : List Known} {ext : Authz.ExternalResult}
      {exts : List Authz.ExternalResult} :
      known.Consistent full →
      FailedChain schema policies principal generated
        (Authz.step schema policies principal generated full action key values query ext).store
        (k (Authz.step schema policies principal generated full action key values query ext).outcome) knowns exts →
      FailedChain schema policies principal generated full (.call action key values query k) (known :: knowns)
        (ext :: exts)

/-- `FailedChain` is derived, not assumed: for the record of the actual staged execution that ended with an error, if
the initial whole state is a canonical map and the SELECTs of each stage read that stage's snapshot (`SnapshotsFrom`,
the premise about the external DB that does not need the lists of a finished run), then each fetched record the
record names is consistent with the whole state at that point. As in `StagedRun.chain`, each stage applies
`PostgresMaterials.load_consistent` to the actual `load` of that stage and the continuation is aligned with the model
by `Authz.step_eq_of_fetched` using the stage's recorded checks. What stays trusted is `SnapshotsFrom` itself. Not
stated here: the record fetched by a stage that stopped at one of the checks (it is not in the list; its
consistency is `StagedFailure.stopped_consistent`). -/
theorem StagedFailure.chain {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {knowns : List Known} {exts : List Authz.ExternalResult} {e : IO.Error} {w w' : Void IO.RealWorld}
    (hs : StagedFailure app shape driver principal generated h knowns commands externals exts e w w') :
    ∀ full : Store, full.WellFormed → SnapshotsFrom app shape driver principal generated full h w →
      FailedChain app.schema app.policies principal generated full h knowns exts := by
  induction hs with
  | load _ _ => intro full _ _; exact .stopped full _
  | check _ _ => intro full _ _; exact .stopped full _
  | execute hload hshape hcov hfil hplan hexec =>
    intro full hwf hsn
    cases hsn with
    | call W hsnap hW hnext =>
      exact .last (PostgresMaterials.load_consistent app.schema app.policies driver.read hsnap principal generated
        _ _ _ _ _ _ _ hW hload).2
  | send hload hshape hcov hfil hplan hexec hsign _ =>
    intro full hwf hsn
    cases hsn with
    | call W hsnap hW hnext =>
      exact .last (PostgresMaterials.load_consistent app.schema app.policies driver.read hsnap principal generated
        _ _ _ _ _ _ _ hW hload).2
  | next hload hshape hcov hfil hplan hexec hsign hrest ih =>
    intro full hwf hsn
    cases hsn with
    | call W hsnap hW hnext =>
      have hcons := (PostgresMaterials.load_consistent app.schema app.policies driver.read hsnap principal generated
        _ _ _ _ _ _ _ hW hload).2
      obtain ⟨ho, _, _⟩ :=
        Authz.step_eq_of_fetched app.schema app.policies _ full principal generated _ _ _ _ _ hcons hwf hcov hfil
      have hn := hnext _ _ _ _ _ _ hload hplan hexec hsign
      rw [ho] at ih
      exact .call hcons (ih _ (Authz.step_store_wf _ _ _ _ _ _ _ _ _ _ hwf) hn)

/-- **What a failed staged execution issued is the beginning of what the model issues.** If each fetched record of the
record of a staged execution that ended with an error is consistent with the whole state at that point (`FailedChain`;
derived from the per-SELECT premise `SnapshotsFrom` by `StagedFailure.chain`) and the initial whole state is a
canonical map, then the list of operations corresponding to the record's SQL statements (principal, generated values,
action, operation) is a prefix of the issued list of the pure `runHandler` from the same initial state with the
external-effect results the completed stages obtained (`exts`; `runHandler` takes no result, `.none`, where the list
has ended), and the list of the record's external-effect records (principal, generated values, action, target table
and key, proposed values, content: `Authz.External.view`) is a prefix of `runHandler`'s record list. So every operation and external effect of a failed request,
including the one at which it stopped, is one the model issues on the whole state, in the model's order. The
comparison leaves out the store each recorded operation and external effect holds: that store is built from the
stage's fetched rows (`StagedFailure.issued`, `StagedFailure.external_fetched`), not from the whole state. Not stated:
that the prefix ends exactly where the model's stage of the last record of `knowns` ends; the same for other
continuations of `exts`; and anything about the responses (a failed run has none). -/
theorem StagedFailure.model {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {knowns : List Known} {exts : List Authz.ExternalResult} {e : IO.Error} {w w' : Void IO.RealWorld}
    (hs : StagedFailure app shape driver principal generated h knowns commands externals exts e w w') :
    ∀ full : Store, full.WellFormed → FailedChain app.schema app.policies principal generated full h knowns exts →
      (commands.map Prod.fst).map (fun i => (i.principal, i.generated, i.action, i.op))
        <+: (runHandler app.schema app.policies principal generated full exts h).issued.map
            (fun i => (i.principal, i.generated, i.action, i.op)) ∧
      externals.map Authz.External.view
        <+: (runHandler app.schema app.policies principal generated full exts h).external.map Authz.External.view := by
  induction hs with
  | load _ _ => intro full _ _; exact ⟨List.nil_prefix, List.nil_prefix⟩
  | check _ _ => intro full _ _; exact ⟨List.nil_prefix, List.nil_prefix⟩
  | execute hload hshape hcov hfil hplan hexec =>
    intro full hwf hc
    cases hc with
    | last hcons =>
      obtain ⟨_, hi, _⟩ :=
        Authz.step_eq_of_fetched app.schema app.policies _ full principal generated _ _ _ _ .none hcons hwf hcov hfil
      simp only [runHandler, List.headD_nil, List.map_append, planCommands_issued _ _ _ _ hplan, List.map_nil]
      exact ⟨by rw [hi]; exact List.prefix_append _ _, List.nil_prefix⟩
  | send hload hshape hcov hfil hplan hexec hsign _ =>
    intro full hwf hc
    cases hc with
    | last hcons =>
      obtain ⟨_, hi, he⟩ :=
        Authz.step_eq_of_fetched app.schema app.policies _ full principal generated _ _ _ _ .none hcons hwf hcov hfil
      simp only [runHandler, List.headD_nil, List.map_append, planCommands_issued _ _ _ _ hplan]
      exact ⟨by rw [hi]; exact List.prefix_append _ _, by rw [he]; exact List.prefix_append _ _⟩
  | next hload hshape hcov hfil hplan hexec hsign hrest ih =>
    intro full hwf hc
    cases hc with
    | call hcons hchain =>
      obtain ⟨ho, hi, he⟩ :=
        Authz.step_eq_of_fetched app.schema app.policies _ full principal generated _ _ _ _ _ hcons hwf hcov hfil
      rw [ho] at ih
      obtain ⟨hissued, hext⟩ := ih _ (Authz.step_store_wf _ _ _ _ _ _ _ _ _ _ hwf) hchain
      simp only [runHandler, List.map_append, planCommands_issued _ _ _ _ hplan, List.headD_cons, List.tail_cons]
      exact ⟨by rw [hi]; exact (List.prefix_append_right_inj _).mpr hissued,
        by rw [he]; exact (List.prefix_append_right_inj _).mpr hext⟩

/-- Under the consistency of each named fetched record with the whole state (`FailedChain`) and a canonical initial
state, the list of the results the completed stages of a failed staged execution passed to the continuation
(`stagedOutcomes` on the record's `knowns` and `exts`) is a prefix of the list of results the pure `runHandler` passes
to the continuations on the same initial state with the same external-effect results (`ReadSafety.outcomes`, the list
`ReadSafety.outcomes_row_authorized` speaks about). The form of `StagedRun.outcomes_model` for a run that stopped. -/
theorem StagedFailure.outcomes_model {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {knowns : List Known} {exts : List Authz.ExternalResult} {e : IO.Error} {w w' : Void IO.RealWorld}
    (hs : StagedFailure app shape driver principal generated h knowns commands externals exts e w w') :
    ∀ full : Store, full.WellFormed → FailedChain app.schema app.policies principal generated full h knowns exts →
      stagedOutcomes app principal generated h knowns exts
        <+: ReadSafety.outcomes app.schema app.policies principal generated full exts h := by
  induction hs with
  | load _ _ => intro full _ _; simp [stagedOutcomes, stagedResults]
  | check _ _ => intro full _ _; simp [stagedOutcomes, stagedResults]
  | execute hload hshape hcov hfil hplan hexec => intro full _ _; simp [stagedOutcomes, stagedResults]
  | send hload hshape hcov hfil hplan hexec hsign _ => intro full _ _; simp [stagedOutcomes, stagedResults]
  | next hload hshape hcov hfil hplan hexec hsign hrest ih =>
    intro full hwf hc
    cases hc with
    | call hcons hchain =>
      obtain ⟨ho, _, _⟩ :=
        Authz.step_eq_of_fetched app.schema app.policies _ full principal generated _ _ _ _ _ hcons hwf hcov hfil
      rw [ho] at ih
      have hrest' := ih _ (Authz.step_store_wf _ _ _ _ _ _ _ _ _ _ hwf) hchain
      simp only [stagedOutcomes, stagedResults, ReadSafety.outcomes, calls, List.map_cons, List.headD_cons,
        List.tail_cons] at hrest' ⊢
      rw [ho]
      exact List.cons_prefix_cons.mpr ⟨rfl, hrest'⟩

/-- Every external-effect record in the record of a failed staged execution — the records of the completed stages,
    whose issuance/send succeeded, and the record whose issuance/send failed — is authorized for the principal and
    server-generated values of the same request on the state the record holds (no trust). So the effects a
    failed request performed outside the DB before failing (which no ROLLBACK undoes: mail, a `sync` call, a signed
    URL) were requested only for authorized records. The internals of `Driver.external` are not included. -/
theorem StagedFailure.external {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {knowns : List Known} {exts : List Authz.ExternalResult} {e : IO.Error} {w w' : Void IO.RealWorld}
    (hs : StagedFailure app shape driver principal generated h knowns commands externals exts e w w') :
    ∀ x ∈ externals, x.principal = principal ∧ x.generated = generated ∧
      Authz.ExternalAuthorized app.schema app.policies x := by
  induction hs with
  | load _ _ => intro x hx; simp at hx
  | check _ _ => intro x hx; simp at hx
  | execute hload hshape hcov hfil hplan hexec => intro x hx; simp at hx
  | send hload hshape hcov hfil hplan hexec hsign _ =>
    intro x hx
    obtain ⟨hp, hg, _, _, _, _, ha⟩ := Authz.step_external _ _ _ _ _ _ _ _ _ _ x hx
    exact ⟨hp, hg, ha⟩
  | next hload hshape hcov hfil hplan hexec hsign hrest ih =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨hp, hg, _, _, _, _, ha⟩ := Authz.step_external _ _ _ _ _ _ _ _ _ _ x hx
      exact ⟨hp, hg, ha⟩
    · exact ih x hx

/-- If the transaction body `stagedBody` on a connection ends with an error, routing had selected a handler (a request
    with no matching route does not fail), and there is a record of what the staged execution did before failing
    (`StagedFailure`) in which every SQL statement is generated from an operation authorized for the principal of the
    same request and every external-effect record is authorized for that principal and the request's generated values
    (`StagedFailure.sql`, `StagedFailure.external`). -/
theorem stagedBody_error (app : App) (shape : PostgresShape.Shape) (external : ExternalSend.Config)
    (request : AuthenticatedRequest) (conn : LeanPq.Handle) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : stagedBody app shape external request conn w = .error e w') :
    ∃ handler knowns commands externals exts,
      app.handlerOf request = some handler ∧
      StagedFailure app shape (driver conn external) request.principal request.generated handler knowns commands
        externals exts e w w' ∧
      (∀ i command, (i, command) ∈ commands →
        i.principal = request.principal ∧ Authz.Authorized app.schema app.policies i ∧
        PostgresShape.validateOperation shape i.store i.op = .ok () ∧
        PostgresSql.operation app.schema i.op = .ok command) ∧
      (∀ x ∈ externals, x.principal = request.principal ∧ x.generated = request.generated ∧
        Authz.ExternalAuthorized app.schema app.policies x) := by
  unfold stagedBody at h
  cases hr : app.handlerOf request with
  | none =>
    simp only [hr] at h
    change EST.Out.ok _ w = EST.Out.error e w' at h
    cases h
  | some handler =>
    simp only [hr] at h
    obtain ⟨knowns, commands, externals, exts, hfail⟩ :=
      runStaged_error app shape (driver conn external) request.principal request.generated _ w w' e h
    exact ⟨handler, knowns, commands, externals, exts, rfl, hfail, hfail.sql, hfail.external⟩

/-- If the body of a received notification's transaction ends with an error, then the record's INSERT failed; or it
    returned and reading its tag failed; or the tag was neither `INSERT 0 0` nor `INSERT 0 1` and the error is the
    fixed one, with nothing else run; or the tag was `INSERT 0 1` and `stagedBody` for the same request failed with
    that error from the IO state right after (`stagedBody_error`). A duplicate (`INSERT 0 0`) does not fail. -/
theorem receivedBody_error (app : App) (shape : PostgresShape.Shape) (external : ExternalSend.Config)
    (service eventId : String) (request : AuthenticatedRequest) (conn : LeanPq.Handle)
    (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : receivedBody app shape external service eventId request conn w = .error e w') :
    Postgres.exec conn (PostgresSql.recordReceived service eventId).sql
      (PostgresSql.recordReceived service eventId).parameters .commandOk w = .error e w' ∨
    ∃ result wx,
      Postgres.exec conn (PostgresSql.recordReceived service eventId).sql
        (PostgresSql.recordReceived service eventId).parameters .commandOk w = .ok result wx ∧
      ((PostgresWrite.reader result).tag wx = .error e w' ∨
       (∃ tag, (PostgresWrite.reader result).tag wx = .ok tag w' ∧ tag ≠ "INSERT 0 0" ∧ tag ≠ "INSERT 0 1" ∧
          e = IO.userError "PostgreSQL/model disagreement") ∨
       (∃ wr, (PostgresWrite.reader result).tag wx = .ok "INSERT 0 1" wr ∧
          stagedBody app shape external request conn wr = .error e w')) := by
  unfold receivedBody at h
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with hx | ⟨result, wx, hx, h⟩
  · exact .inl hx
  · refine .inr ⟨result, wx, hx, ?_⟩
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with ht | ⟨tag, wt, ht, h⟩
    · exact .inl ht
    · by_cases h0 : tag == "INSERT 0 0"
      · simp only [h0, ↓reduceIte] at h
        change EST.Out.ok _ wt = EST.Out.error e w' at h
        cases h
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h1 : tag == "INSERT 0 1"
        · simp only [h1, ↓reduceIte] at h
          exact .inr (.inr ⟨wt, by simpa [eq_of_beq h1] using ht, h⟩)
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
          change EST.Out.error _ wt = EST.Out.error e w' at h
          cases h
          exact .inr (.inl ⟨tag, ht, fun heq => h0 (by simp [heq]), fun heq => h1 (by simp [heq]), rfl⟩)

private theorem checkedTransaction_error (app : App) (shape : PostgresShape.Shape)
    (transaction : IO Http.Response) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : checkedTransaction app shape transaction w = .error e w') :
    (PostgresShape.validateSchema shape app.schema ≠ .ok () ∧
      e = IO.userError "PostgreSQL/model disagreement" ∧ w' = w) ∨
    (PostgresShape.validateSchema shape app.schema = .ok () ∧ CallSend.isInvalidResponse e = false ∧
      isChanged e = false ∧ transaction w = .error e w') := by
  unfold checkedTransaction at h
  cases hv : PostgresShape.validateSchema shape app.schema with
  | error m =>
    simp only [hv] at h
    change EST.Out.error _ _ = EST.Out.error e w' at h
    cases h
    exact .inl ⟨fun hx => (by cases hx), rfl, rfl⟩
  | ok u =>
    cases u
    simp only [hv] at h
    change EST.tryCatch transaction
      (fun e => if CallSend.isInvalidResponse e then pure gatewayResponse
        else if isChanged e then pure changedResponse else throw e) w = .error e w' at h
    unfold EST.tryCatch at h
    cases ht : transaction w with
    | error e₀ wt =>
      simp only [ht] at h
      by_cases hinv : CallSend.isInvalidResponse e₀ = true
      · simp only [hinv, ↓reduceIte] at h
        change EST.Out.ok gatewayResponse wt = EST.Out.error e w' at h
        cases h
      · by_cases hch : isChanged e₀ = true
        · simp only [hinv, hch, ↓reduceIte] at h
          change EST.Out.ok changedResponse wt = EST.Out.error e w' at h
          cases h
        · simp only [hinv, hch] at h
          change EST.Out.error e₀ wt = EST.Out.error e w' at h
          cases h
          exact .inr ⟨rfl, by simpa using hinv, by simpa using hch, rfl⟩
    | ok value wt =>
      simp only [ht] at h
      change EST.Out.ok value wt = EST.Out.error e w' at h
      cases h

private theorem checkedTransaction_of_error (app : App) (shape : PostgresShape.Shape)
    (transaction : IO Http.Response) (w w' : Void IO.RealWorld) (e : IO.Error)
    (hv : PostgresShape.validateSchema shape app.schema = .ok ())
    (ht : transaction w = .error e w') :
    (CallSend.isInvalidResponse e = true → checkedTransaction app shape transaction w = .ok gatewayResponse w') ∧
    (isChanged e = true → checkedTransaction app shape transaction w = .ok changedResponse w') ∧
    (CallSend.isInvalidResponse e = false → isChanged e = false →
      checkedTransaction app shape transaction w = .error e w') := by
  cases hres : checkedTransaction app shape transaction w with
  | ok response wr =>
    obtain ⟨_, hok | ⟨rfl, e', hinv, herr⟩ | ⟨rfl, e', hch, herr⟩⟩ := checkedTransaction_success _ _ _ _ _ _ hres
    · rw [ht] at hok; cases hok
    · rw [ht] at herr; cases herr
      refine ⟨fun _ => rfl, fun hc => ?_, fun hf => ?_⟩
      · have := isChanged_not_invalid _ hc
        rw [hinv] at this; cases this
      · rw [hinv] at hf; cases hf
    · rw [ht] at herr; cases herr
      refine ⟨fun hi => ?_, fun _ => rfl, fun _ hf => ?_⟩
      · have := isChanged_not_invalid _ hch
        rw [hi] at this; cases this
      · rw [hch] at hf; cases hf
  | error e' wr =>
    rcases checkedTransaction_error _ _ _ _ _ _ hres with ⟨hne, _, _⟩ | ⟨_, hinv, hch, herr⟩
    · exact absurd hv hne
    · rw [ht] at herr; cases herr
      exact ⟨fun hf => (by rw [hinv] at hf; cases hf), fun hf => (by rw [hch] at hf; cases hf), fun _ _ => rfl⟩

/-- How the transaction of one request (`Postgres.withTransaction` with the body `gated gate (stagedBody …)`) ended
    with the error `e`, from the state `w` to the state `w'`: the new connection did not open (nothing else was done); or it opened
    and the transaction never began — reading the status failed, or the connection was not idle; or the idle check
    passed, the transaction failed at one of these places (`Postgres.TransactionFailure`: the checked `BEGIN`; the gated body,
    whose failure is the gate's or the body's (`gated_error_iff`; `stagedBody_error` applies to the body's); the health
    check after a normally terminated gated body, which is the gate's return followed by the body's
    (`gated_ok_iff`; `stagedBody_success` applies to the body), in which case `COMMIT` was not issued; or the checked
    `COMMIT`) with exactly that error, and from the state that failure left one `ROLLBACK` was attempted as the last IO
    (`Postgres.RollbackAttempt`). -/
def StagedStopped (gate : Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape) (external : ExternalSend.Config)
    (request : AuthenticatedRequest) (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop :=
  Postgres.connect conninfo w = .error e w' ∨
  ∃ conn wc, Postgres.connect conninfo w = .ok conn wc ∧
    ((Postgres.driver conn).status wc = .error e w' ∨
     (∃ actual, (Postgres.driver conn).status wc = .ok actual w' ∧ actual ≠ .idle ∧
        e = IO.userError "PostgreSQL transaction requires idle connection") ∨
     ∃ w₀ wf, (Postgres.driver conn).status wc = .ok .idle w₀ ∧
       Postgres.TransactionFailure (Postgres.driver conn) (gated gate (stagedBody app shape external request) conn) w₀ e wf ∧
       Postgres.RollbackAttempt (Postgres.driver conn) wf w')

/-- A failed transaction of one request is `StagedStopped` (`Postgres.withTransaction_error`,
    `Postgres.transaction_error`). -/
theorem stagedStopped_of_error (gate : Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config) (request : AuthenticatedRequest) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : Postgres.withTransaction conninfo (gated gate (stagedBody app shape external request)) w = .error e w') :
    StagedStopped gate conninfo app shape external request w e w' := by
  rcases Postgres.withTransaction_error _ _ _ _ _ h with hc | ⟨conn, wc, hc, ht⟩
  · exact .inl hc
  · exact .inr ⟨conn, wc, hc, Postgres.transaction_error _ _ _ _ _ ht⟩

/-- If the real handleStaged ends with an error, then either the model/shape consistency check refused before any IO
    (the fixed error; the IO state is unchanged and no connection was opened), or that check succeeded, the error is
    neither the one for an external API response that did not match its declared type nor `changedError` (those two are
    never propagated: they become the fixed 502 and the fixed 503 `applied sources changed`,
    `handleStaged_gateway`), and the request's transaction ended with exactly that error
    (`StagedStopped`): no connection, no transaction, or one failure followed by one ROLLBACK attempt as the last IO.
    So a failed handleStaged is never one whose checked `COMMIT` completed (answered `COMMIT`, then read as idle:
    `Postgres.TransactionFailure.not_committed`); a
    `COMMIT` that was answered but whose status check did not pass is reported as an error (`Postgres.ControlFailed`),
    and what PostgreSQL had committed then, like what it did with the ROLLBACK, is not stated. -/
theorem handleStaged_error (gate : Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config) (request : AuthenticatedRequest) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : handleStaged gate conninfo app shape external request w = .error e w') :
    (PostgresShape.validateSchema shape app.schema ≠ .ok () ∧
      e = IO.userError "PostgreSQL/model disagreement" ∧ w' = w) ∨
    (PostgresShape.validateSchema shape app.schema = .ok () ∧ CallSend.isInvalidResponse e = false ∧
      isChanged e = false ∧ StagedStopped gate conninfo app shape external request w e w') := by
  rcases checkedTransaction_error app shape _ w w' e h with hx | ⟨hv, hinv, hch, ht⟩
  · exact .inl hx
  · exact .inr ⟨hv, hinv, hch, stagedStopped_of_error gate conninfo app shape external request w w' e ht⟩

/-- Every normal termination of the real handleStaged is either the normal termination of the request's transaction
    with the same response and final state (`handleStaged_success` states what that transaction did), or the fixed 502
    (`gatewayResponse`) after that transaction ended with the error for an external API response that did not match its
    declared type, or the fixed 503 `applied sources changed` (`changedResponse`) after it ended with an error for
    which `isChanged` holds (`changedError`, the refusal of the gate), in the way `StagedStopped` says in either
    case: in particular without a completed checked `COMMIT` (`Postgres.TransactionFailure.not_committed`), and with
    one ROLLBACK attempt as the last IO whenever the idle check had passed. -/
theorem handleStaged_gateway (gate : Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config) (request : AuthenticatedRequest) (w w' : Void IO.RealWorld)
    (response : Http.Response)
    (h : handleStaged gate conninfo app shape external request w = .ok response w') :
    Postgres.withTransaction conninfo (gated gate (stagedBody app shape external request)) w = .ok response w' ∨
    (response = gatewayResponse ∧ ∃ e, CallSend.isInvalidResponse e = true ∧
      StagedStopped gate conninfo app shape external request w e w') ∨
    (response = changedResponse ∧ ∃ e, isChanged e = true ∧
      StagedStopped gate conninfo app shape external request w e w') := by
  obtain ⟨_, ht | ⟨hresp, e, hinv, herr⟩ | ⟨hresp, e, hch, herr⟩⟩ :=
    checkedTransaction_success app shape _ w w' response h
  · exact .inl ht
  · exact .inr (.inl ⟨hresp, e, hinv, stagedStopped_of_error gate conninfo app shape external request w w' e herr⟩)
  · exact .inr (.inr ⟨hresp, e, hch, stagedStopped_of_error gate conninfo app shape external request w w' e herr⟩)

/-- For the actual handleStaged: when the model/shape consistency check succeeds, the new connection opened, the idle
    check and the checked `BEGIN` succeeded and the gated body `gated gate (stagedBody …)` failed with `e` at the state
    `w₃` (the gate's failure, or the body's after the gate returned: `gated_error_iff`), the only IO
    after the body's failure is the one ROLLBACK attempt from `w₃` on that connection (neither the health check nor
    `COMMIT` is issued), and the call ends from the state that attempt left with exactly the error `e` — or, when `e`
    is the error for an external API response that did not match its declared type, with the fixed 502, or, when
    `isChanged e` holds, with the fixed 503 `applied sources changed` (`changedResponse`). The two tests exclude each
    other (`isChanged_not_invalid`). -/
theorem handleStaged_body_failed (gate : Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config) (request : AuthenticatedRequest) (conn : LeanPq.Handle)
    (w wc w₀ w₁ w₂ w₃ : Void IO.RealWorld) (e : IO.Error)
    (hv : PostgresShape.validateSchema shape app.schema = .ok ())
    (hc : Postgres.connect conninfo w = .ok conn wc)
    (hs : (Postgres.driver conn).status wc = .ok .idle w₀)
    (hb : (Postgres.driver conn).command "BEGIN ISOLATION LEVEL SERIALIZABLE" w₀ = .ok "BEGIN" w₁)
    (ht : (Postgres.driver conn).status w₁ = .ok .inTransaction w₂)
    (he : gated gate (stagedBody app shape external request) conn w₂ = .error e w₃) :
    ∃ w', Postgres.RollbackAttempt (Postgres.driver conn) w₃ w' ∧
      (CallSend.isInvalidResponse e = true →
        handleStaged gate conninfo app shape external request w = .ok gatewayResponse w') ∧
      (isChanged e = true →
        handleStaged gate conninfo app shape external request w = .ok changedResponse w') ∧
      (CallSend.isInvalidResponse e = false → isChanged e = false →
        handleStaged gate conninfo app shape external request w = .error e w') := by
  obtain ⟨w', hres, hattempt⟩ :=
    Postgres.withTransaction_body_error conninfo (gated gate (stagedBody app shape external request)) conn w wc w₀ w₁ w₂ w₃ e
      hc hs hb ht he
  exact ⟨w', hattempt, checkedTransaction_of_error app shape _ w w' e hv hres⟩

/-- How the transaction of one received notification (`Postgres.withTransactionKeep` with the body
    `gated gate (receivedBody …)`, kept only for a 2xx response) ended with the error `e`, from the state `w` to the state `w'`: the new connection
    did not open; or it opened and the transaction never began — reading the status failed, or the connection was not
    idle; or the idle check passed, the transaction failed at one of these places (`Postgres.KeepFailure`: the checked
    `BEGIN`; the gated body, whose failure is the gate's or the body's (`gated_error_iff`; `receivedBody_error`
    applies to the body's); after a gated body that returned a 2xx response (the gate's return followed by the body's,
    `gated_ok_iff`), the health check or the checked `COMMIT`; or, after a gated body that returned a non-2xx
    response, the checked `ROLLBACK` that ends it, in which case `COMMIT` was not issued) with exactly that error, and from the state that failure left one
    `ROLLBACK` was attempted as the last IO (`Postgres.RollbackAttempt`). -/
def ReceivedStopped (gate : Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape) (external : ExternalSend.Config)
    (service eventId : String) (request : AuthenticatedRequest) (w : Void IO.RealWorld) (e : IO.Error)
    (w' : Void IO.RealWorld) : Prop :=
  Postgres.connect conninfo w = .error e w' ∨
  ∃ conn wc, Postgres.connect conninfo w = .ok conn wc ∧
    ((Postgres.driver conn).status wc = .error e w' ∨
     (∃ actual, (Postgres.driver conn).status wc = .ok actual w' ∧ actual ≠ .idle ∧
        e = IO.userError "PostgreSQL transaction requires idle connection") ∨
     ∃ w₀ wf, (Postgres.driver conn).status wc = .ok .idle w₀ ∧
       Postgres.KeepFailure (Postgres.driver conn) (fun response : Http.Response => response.status.isSuccess)
         (gated gate (receivedBody app shape external service eventId request) conn) w₀ e wf ∧
       Postgres.RollbackAttempt (Postgres.driver conn) wf w')

/-- A failed transaction of one received notification is `ReceivedStopped` (`Postgres.withTransactionKeep_error`,
    `Postgres.transactionKeep_error`). -/
theorem receivedStopped_of_error (gate : Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config) (service eventId : String) (request : AuthenticatedRequest)
    (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : Postgres.withTransactionKeep conninfo (fun response : Http.Response => response.status.isSuccess)
      (gated gate (receivedBody app shape external service eventId request)) w = .error e w') :
    ReceivedStopped gate conninfo app shape external service eventId request w e w' := by
  rcases Postgres.withTransactionKeep_error _ _ _ _ _ _ h with hc | ⟨conn, wc, hc, ht⟩
  · exact .inl hc
  · exact .inr ⟨conn, wc, hc, Postgres.transactionKeep_error _ _ _ _ _ _ ht⟩

/-- If the real handleReceived ends with an error, then either the model/shape consistency check refused before any IO
    (the fixed error; the IO state is unchanged and no connection was opened), or that check succeeded, the error is
    neither the one for an external API response that did not match its declared type nor `changedError`, and the
    notification's transaction ended with exactly that error (`ReceivedStopped`): no connection, no transaction, or one failure followed by one
    ROLLBACK attempt as the last IO. So a failed handleReceived is never one whose checked `COMMIT` completed (answered
    `COMMIT`, then read as idle: `Postgres.KeepFailure.not_kept`); a `COMMIT` that was answered but whose status
    check did not pass is reported as an
    error (`Postgres.ControlFailed`). What PostgreSQL had committed then, and what it did with the ROLLBACK — that
    neither the handler's operations nor the notification's record remain — is not stated. -/
theorem handleReceived_error (gate : Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config) (service eventId : String) (request : AuthenticatedRequest)
    (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : handleReceived gate conninfo app shape external service eventId request w = .error e w') :
    (PostgresShape.validateSchema shape app.schema ≠ .ok () ∧
      e = IO.userError "PostgreSQL/model disagreement" ∧ w' = w) ∨
    (PostgresShape.validateSchema shape app.schema = .ok () ∧ CallSend.isInvalidResponse e = false ∧
      isChanged e = false ∧ ReceivedStopped gate conninfo app shape external service eventId request w e w') := by
  rcases checkedTransaction_error app shape _ w w' e h with hx | ⟨hv, hinv, hch, ht⟩
  · exact .inl hx
  · exact .inr ⟨hv, hinv, hch, receivedStopped_of_error gate conninfo app shape external service eventId request w w' e ht⟩

/-- Every normal termination of the real handleReceived is either the normal termination of the notification's
    transaction with the same response and final state (`handleReceived_success` states what that transaction did), or
    the fixed 502 (`gatewayResponse`) after that transaction ended with the error for an external API response that did
    not match its declared type, or the fixed 503 `applied sources changed` (`changedResponse`) after it ended with an
    error for which `isChanged` holds (`changedError`, the refusal of the gate), in the way `ReceivedStopped` says in
    either case: in particular without a completed checked `COMMIT` (`Postgres.KeepFailure.not_kept`). -/
theorem handleReceived_gateway (gate : Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config) (service eventId : String) (request : AuthenticatedRequest)
    (w w' : Void IO.RealWorld) (response : Http.Response)
    (h : handleReceived gate conninfo app shape external service eventId request w = .ok response w') :
    Postgres.withTransactionKeep conninfo (fun response : Http.Response => response.status.isSuccess)
      (gated gate (receivedBody app shape external service eventId request)) w = .ok response w' ∨
    (response = gatewayResponse ∧ ∃ e, CallSend.isInvalidResponse e = true ∧
      ReceivedStopped gate conninfo app shape external service eventId request w e w') ∨
    (response = changedResponse ∧ ∃ e, isChanged e = true ∧
      ReceivedStopped gate conninfo app shape external service eventId request w e w') := by
  obtain ⟨_, ht | ⟨hresp, e, hinv, herr⟩ | ⟨hresp, e, hch, herr⟩⟩ :=
    checkedTransaction_success app shape _ w w' response h
  · exact .inl ht
  · exact .inr (.inl ⟨hresp, e, hinv,
      receivedStopped_of_error gate conninfo app shape external service eventId request w w' e herr⟩)
  · exact .inr (.inr ⟨hresp, e, hch,
      receivedStopped_of_error gate conninfo app shape external service eventId request w w' e herr⟩)

/-- For the actual handleReceived: when the model/shape consistency check succeeds, the new connection opened, the idle
    check and the checked `BEGIN` succeeded and the gated body `gated gate (receivedBody …)` failed with `e` at the state
    `w₃` (the gate's failure, or after the gate returned the body's: the record's INSERT, its tag, or the handler's
    staged execution, `gated_error_iff` and `receivedBody_error`), the only IO after the body's failure is
    the one ROLLBACK attempt from `w₃` on that connection (neither the health check nor `COMMIT` is issued), and the
    call ends from the state that attempt left with exactly the error `e` — or, when `e` is the error for an external
    API response that did not match its declared type, with the fixed 502, or, when `isChanged e` holds, with the
    fixed 503 `applied sources changed` (`changedResponse`). -/
theorem handleReceived_body_failed (gate : Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config) (service eventId : String) (request : AuthenticatedRequest)
    (conn : LeanPq.Handle) (w wc w₀ w₁ w₂ w₃ : Void IO.RealWorld) (e : IO.Error)
    (hv : PostgresShape.validateSchema shape app.schema = .ok ())
    (hc : Postgres.connect conninfo w = .ok conn wc)
    (hs : (Postgres.driver conn).status wc = .ok .idle w₀)
    (hb : (Postgres.driver conn).command "BEGIN ISOLATION LEVEL SERIALIZABLE" w₀ = .ok "BEGIN" w₁)
    (ht : (Postgres.driver conn).status w₁ = .ok .inTransaction w₂)
    (he : gated gate (receivedBody app shape external service eventId request) conn w₂ = .error e w₃) :
    ∃ w', Postgres.RollbackAttempt (Postgres.driver conn) w₃ w' ∧
      (CallSend.isInvalidResponse e = true →
        handleReceived gate conninfo app shape external service eventId request w = .ok gatewayResponse w') ∧
      (isChanged e = true →
        handleReceived gate conninfo app shape external service eventId request w = .ok changedResponse w') ∧
      (CallSend.isInvalidResponse e = false → isChanged e = false →
        handleReceived gate conninfo app shape external service eventId request w = .error e w') := by
  obtain ⟨w', hres, hattempt⟩ :=
    Postgres.withTransactionKeep_body_error conninfo (fun response : Http.Response => response.status.isSuccess)
      (gated gate (receivedBody app shape external service eventId request)) conn w wc w₀ w₁ w₂ w₃ e hc hs hb ht he
  exact ⟨w', hattempt, checkedTransaction_of_error app shape _ w w' e hv hres⟩

/-- A gate that refuses with `changedError` as the gate of a request's transaction gives the fixed 503: when the model/shape
    consistency check succeeds, the new connection opened, the idle check and the checked `BEGIN` succeeded and
    `gate conn` ended with `changedError` at `w₃` (so the body `stagedBody …` was not run: `gated_error_iff`), the only
    IO after that is the one ROLLBACK attempt from `w₃` on that connection, and the real `handleStaged` terminates
    normally with `changedResponse` from the state that attempt left (the same fixed response as
    `AppliedGuard.wrap` gives for `Decision.changed`, `PostgresHttp.respond_changed_wire`). No `COMMIT` is issued.
    Whether PostgreSQL undid anything is not stated. -/
theorem handleStaged_gate_changed (gate : Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config) (request : AuthenticatedRequest) (conn : LeanPq.Handle)
    (w wc w₀ w₁ w₂ w₃ : Void IO.RealWorld)
    (hv : PostgresShape.validateSchema shape app.schema = .ok ())
    (hc : Postgres.connect conninfo w = .ok conn wc)
    (hs : (Postgres.driver conn).status wc = .ok .idle w₀)
    (hb : (Postgres.driver conn).command "BEGIN ISOLATION LEVEL SERIALIZABLE" w₀ = .ok "BEGIN" w₁)
    (ht : (Postgres.driver conn).status w₁ = .ok .inTransaction w₂)
    (hg : gate conn w₂ = .error changedError w₃) :
    ∃ w', Postgres.RollbackAttempt (Postgres.driver conn) w₃ w' ∧
      handleStaged gate conninfo app shape external request w = .ok changedResponse w' := by
  obtain ⟨w', hattempt, _, hch, _⟩ := handleStaged_body_failed gate conninfo app shape external request conn
    w wc w₀ w₁ w₂ w₃ changedError hv hc hs hb ht ((gated_error_iff _ _ _ _ _ _).mpr (.inl hg))
  exact ⟨w', hattempt, hch isChanged_changedError⟩

/-- `handleStaged_gate_changed` for a received notification: the record's INSERT and the handler are not run, and
    `handleReceived` terminates normally with `changedResponse`. -/
theorem handleReceived_gate_changed (gate : Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config) (service eventId : String) (request : AuthenticatedRequest)
    (conn : LeanPq.Handle) (w wc w₀ w₁ w₂ w₃ : Void IO.RealWorld)
    (hv : PostgresShape.validateSchema shape app.schema = .ok ())
    (hc : Postgres.connect conninfo w = .ok conn wc)
    (hs : (Postgres.driver conn).status wc = .ok .idle w₀)
    (hb : (Postgres.driver conn).command "BEGIN ISOLATION LEVEL SERIALIZABLE" w₀ = .ok "BEGIN" w₁)
    (ht : (Postgres.driver conn).status w₁ = .ok .inTransaction w₂)
    (hg : gate conn w₂ = .error changedError w₃) :
    ∃ w', Postgres.RollbackAttempt (Postgres.driver conn) w₃ w' ∧
      handleReceived gate conninfo app shape external service eventId request w = .ok changedResponse w' := by
  obtain ⟨w', hattempt, _, hch, _⟩ := handleReceived_body_failed gate conninfo app shape external service eventId
    request conn w wc w₀ w₁ w₂ w₃ changedError hv hc hs hb ht ((gated_error_iff _ _ _ _ _ _).mpr (.inl hg))
  exact ⟨w', hattempt, hch isChanged_changedError⟩

/-! ## The reference path and the staged run: the converses

`process_success` / `process_error` and `runStaged_success` / `runStaged_error` say what a run of the actual function
that terminated normally or ended with an error did. This section states the other direction for the actual `process`
and the actual `runStaged`: a named record of a normal run makes the function terminate normally with that response in
that state, and a named record of a failure makes it end with that error in that state. It also says that the record of
a staged run and of a staged failure is the only one from one starting state. Every statement is relative to the
Driver and the Readers it returns: what the FFI behind them does is not stated. -/

/-- A plan that the up-front planning returned and whose commands were all executed in order and passed matching makes
    the actual `process` terminate normally with the plan's response in the state the last command left: the converse
    of `process_success`. -/
theorem process_ok {app : App} {shape : PostgresShape.Shape} {store : Store} {request : AuthenticatedRequest}
    {driver : Driver} {plan : Plan} {w w' : Void IO.RealWorld}
    (hp : prepare app shape store request = .ok plan)
    (hx : Executes app.schema driver plan.commands w w') :
    process app shape store request driver w = .ok plan.response w' := by
  cases hv : process app shape store request driver w with
  | ok r wu =>
    obtain ⟨plan₂, hp₂, hx₂, rfl⟩ := process_success app shape store request driver w wu r hv
    rw [hp] at hp₂; cases hp₂
    cases hx.unique hx₂
    rfl
  | error e we =>
    rcases process_error app shape store request driver w we e hv with ⟨⟨reason, hr⟩, -⟩ | ⟨plan₂, hp₂, hf⟩
    · rw [hp] at hr; cases hr
    · rw [hp] at hp₂; cases hp₂
      exact absurd hx hf.not_executes

/-- The actual `process` terminates normally with a response exactly when the up-front planning returned a plan, every
    command of that plan was executed in order and passed matching from the starting state to the final state, and the
    response is the plan's response. -/
theorem process_ok_iff (app : App) (shape : PostgresShape.Shape) (store : Store) (request : AuthenticatedRequest)
    (driver : Driver) (w w' : Void IO.RealWorld) (response : Http.Response) :
    process app shape store request driver w = .ok response w' ↔
      ∃ plan, prepare app shape store request = .ok plan ∧
        Executes app.schema driver plan.commands w w' ∧ response = plan.response :=
  ⟨process_success app shape store request driver w w' response,
    fun ⟨_, hp, hx, hr⟩ => hr ▸ process_ok hp hx⟩

/-- When the up-front planning failed, the actual `process` ends with the fixed error in the starting state. -/
theorem process_prepare_error {app : App} {shape : PostgresShape.Shape} {store : Store}
    {request : AuthenticatedRequest} {driver : Driver} {reason : String} {w : Void IO.RealWorld}
    (hp : prepare app shape store request = .error reason) :
    process app shape store request driver w = .error (IO.userError "PostgreSQL/model disagreement") w := by
  cases hv : process app shape store request driver w with
  | ok r wu =>
    obtain ⟨plan, hp₂, -⟩ := process_success app shape store request driver w wu r hv
    rw [hp] at hp₂; cases hp₂
  | error e we =>
    rcases process_error app shape store request driver w we e hv with ⟨-, rfl, rfl⟩ | ⟨plan, hp₂, -⟩
    · rfl
    · rw [hp] at hp₂; cases hp₂

/-- A plan that the up-front planning returned and whose execution stopped (`ExecutesFailed`) makes the actual
    `process` end with that error in that state: the converse of the second case of `process_error`. -/
theorem process_executes_error {app : App} {shape : PostgresShape.Shape} {store : Store}
    {request : AuthenticatedRequest} {driver : Driver} {plan : Plan} {w w' : Void IO.RealWorld} {e : IO.Error}
    (hp : prepare app shape store request = .ok plan)
    (hf : ExecutesFailed app.schema driver plan.commands w e w') :
    process app shape store request driver w = .error e w' := by
  cases hv : process app shape store request driver w with
  | ok r wu =>
    obtain ⟨plan₂, hp₂, hx₂, -⟩ := process_success app shape store request driver w wu r hv
    rw [hp] at hp₂; cases hp₂
    exact absurd hx₂ hf.not_executes
  | error e₂ w₂ =>
    rcases process_error app shape store request driver w w₂ e₂ hv with ⟨⟨reason, hr⟩, -⟩ | ⟨plan₂, hp₂, hf₂⟩
    · rw [hp] at hr; cases hr
    · rw [hp] at hp₂; cases hp₂
      obtain ⟨rfl, rfl⟩ := hf.unique hf₂
      rfl

/-- The actual `process` ends with an error exactly when the up-front planning failed and the error is the fixed one
    in the starting state, or the planning returned a plan and the execution of that plan stopped with that error in
    that state (`ExecutesFailed`). -/
theorem process_error_iff (app : App) (shape : PostgresShape.Shape) (store : Store) (request : AuthenticatedRequest)
    (driver : Driver) (w w' : Void IO.RealWorld) (e : IO.Error) :
    process app shape store request driver w = .error e w' ↔
      ((∃ reason, prepare app shape store request = .error reason) ∧
        e = IO.userError "PostgreSQL/model disagreement" ∧ w' = w) ∨
      ∃ plan, prepare app shape store request = .ok plan ∧
        ExecutesFailed app.schema driver plan.commands w e w' := by
  refine ⟨process_error app shape store request driver w w' e, ?_⟩
  rintro (⟨⟨reason, hp⟩, rfl, rfl⟩ | ⟨plan, hp, hf⟩)
  · exact process_prepare_error hp
  · exact process_executes_error hp hf

/-- When the schema check passed, the actual `handle` of the reference path is, as an IO action, `withSnapshot` on a
    new connection with `process` on the collected Store as its continuation. No premise about the result. -/
theorem handle_valid {conninfo : String} {app : App} {shape : PostgresShape.Shape} {request : AuthenticatedRequest}
    (hv : PostgresShape.validateSchema shape app.schema = .ok ()) :
    handle conninfo app shape request =
      PostgresLoad.withSnapshot conninfo app.schema fun conn store =>
        process app shape store request (driver conn) := by
  unfold handle
  simp only [hv]

/-- When the schema check failed, the actual `handle` ends with the fixed error in the starting state: no connection
    is opened. -/
theorem handle_invalid {conninfo : String} {app : App} {shape : PostgresShape.Shape} {request : AuthenticatedRequest}
    {reason : String} {w : Void IO.RealWorld}
    (hv : PostgresShape.validateSchema shape app.schema = .error reason) :
    handle conninfo app shape request w = .error (IO.userError "PostgreSQL/model disagreement") w := by
  unfold handle
  simp only [hv]
  rfl

/-- The actual `handle` of the reference path terminates normally with a response exactly when the schema check passed
    and, in consecutive IO states: the new connection opened, it was idle, the checked `BEGIN` succeeded, `collect` on
    that connection returned a Store (`Collected`), the up-front planning on that Store returned a plan, every command
    of the plan was executed and passed matching (`Executes`), the health check and the checked `COMMIT` succeeded, and
    the response is the plan's response. Relative to the connection and the driver: what PostgreSQL did is not stated.
    -/
theorem handle_ok_iff (conninfo : String) (app : App) (shape : PostgresShape.Shape)
    (request : AuthenticatedRequest) (w w' : Void IO.RealWorld) (response : Http.Response) :
    handle conninfo app shape request w = .ok response w' ↔
      PostgresShape.validateSchema shape app.schema = .ok () ∧
      ∃ conn store plan wc w₀ w₁ w₂ w₃ w₄ w₅ w₆,
        Postgres.connect conninfo w = .ok conn wc ∧
        (Postgres.driver conn).status wc = .ok .idle w₀ ∧
        (Postgres.driver conn).command "BEGIN ISOLATION LEVEL SERIALIZABLE" w₀ = .ok "BEGIN" w₁ ∧
        (Postgres.driver conn).status w₁ = .ok .inTransaction w₂ ∧
        PostgresLoad.Collected app.schema (PostgresLoad.driver conn) store w₂ w₃ ∧
        prepare app shape store request = .ok plan ∧
        Executes app.schema (driver conn) plan.commands w₃ w₄ ∧
        response = plan.response ∧
        (Postgres.driver conn).status w₄ = .ok .inTransaction w₅ ∧
        (Postgres.driver conn).command "COMMIT" w₅ = .ok "COMMIT" w₆ ∧
        (Postgres.driver conn).status w₆ = .ok .idle w' := by
  constructor
  · intro h
    cases hv : PostgresShape.validateSchema shape app.schema with
    | error reason =>
      rw [handle_invalid hv] at h
      cases h
    | ok u =>
      cases u
      rw [handle_valid hv] at h
      obtain ⟨conn, wc, hc, ht⟩ := (PostgresLoad.withSnapshot_ok_iff conninfo app.schema _ w w' response).mp h
      obtain ⟨w₀, w₁, w₂, w₄, w₅, w₆, hi, hb, hs, hbody, hh, hm, he⟩ :=
        (Postgres.transaction_ok_iff _ _ wc w' response).mp ht
      obtain ⟨store, w₃, hcol, hp⟩ :=
        (PostgresLoad.collect_bind_ok_iff app.schema (PostgresLoad.driver conn) _ w₂ w₄ response).mp hbody
      obtain ⟨plan, hplan, hx, hr⟩ := (process_ok_iff app shape store request (driver conn) w₃ w₄ response).mp hp
      exact ⟨rfl, conn, store, plan, wc, w₀, w₁, w₂, w₃, w₄, w₅, w₆, hc, hi, hb, hs, hcol, hplan, hx, hr, hh, hm, he⟩
  · rintro ⟨hv, conn, store, plan, wc, w₀, w₁, w₂, w₃, w₄, w₅, w₆, hc, hi, hb, hs, hcol, hplan, hx, hr, hh, hm, he⟩
    rw [handle_valid hv]
    refine (PostgresLoad.withSnapshot_ok_iff conninfo app.schema _ w w' response).mpr ⟨conn, wc, hc, ?_⟩
    refine (Postgres.transaction_ok_iff _ _ wc w' response).mpr ⟨w₀, w₁, w₂, w₄, w₅, w₆, hi, hb, hs, ?_, hh, hm, he⟩
    refine (PostgresLoad.collect_bind_ok_iff app.schema (PostgresLoad.driver conn) _ w₂ w₄ response).mpr
      ⟨store, w₃, hcol, ?_⟩
    exact (process_ok_iff app shape store request (driver conn) w₃ w₄ response).mpr ⟨plan, hplan, hx, hr⟩

/-- The body of the transaction of `handle` — `collect` followed by `process` on the collected Store — ends with an
    error exactly when `collect` failed at one of its five named places with that error and final state, or `collect`
    returned a Store (`Collected`) and, from the state right after, either the up-front planning on that Store failed
    (the fixed error, no further IO) or it returned a plan whose execution stopped with that error in that state
    (`ExecutesFailed`). -/
theorem handle_body_error_iff (app : App) (shape : PostgresShape.Shape) (request : AuthenticatedRequest)
    (conn : LeanPq.Handle) (w w' : Void IO.RealWorld) (e : IO.Error) :
    (PostgresLoad.collect app.schema (PostgresLoad.driver conn) >>= fun store =>
        process app shape store request (driver conn)) w = .error e w' ↔
      ((∃ stop, PostgresLoad.CollectFailed.At app.schema (PostgresLoad.driver conn) w e w' stop) ∨
       ∃ store wm, PostgresLoad.Collected app.schema (PostgresLoad.driver conn) store w wm ∧
         (((∃ reason, prepare app shape store request = .error reason) ∧
             e = IO.userError "PostgreSQL/model disagreement" ∧ w' = wm) ∨
          ∃ plan, prepare app shape store request = .ok plan ∧
            ExecutesFailed app.schema (driver conn) plan.commands wm e w')) := by
  rw [PostgresLoad.collect_bind_error_iff]
  constructor
  · rintro (hc | ⟨store, wm, hc, hp⟩)
    · exact .inl hc
    · exact .inr ⟨store, wm, hc, (process_error_iff app shape store request (driver conn) wm w' e).mp hp⟩
  · rintro (hc | ⟨store, wm, hc, hp⟩)
    · exact .inl hc
    · exact .inr ⟨store, wm, hc, (process_error_iff app shape store request (driver conn) wm w' e).mpr hp⟩

/-- The actual `handle` of the reference path ends with an error exactly in one of these ways. The schema check
    failed: the fixed error in the starting state, with no connection opened. Or the schema check passed and the new
    connection did not open, with that error. Or it opened and reading its status failed; or it was not idle (the fixed
    error, nothing else done); or the idle check passed, the transaction whose body is `collect` followed by `process`
    failed at one place (`Postgres.TransactionFailure`; a failure of that body is described by
    `handle_body_error_iff`) with exactly that error, and one ROLLBACK attempt from the state that failure left ended
    in the final state. What PostgreSQL did with the ROLLBACK, and what it had committed when a `COMMIT` was sent and
    its check did not pass (`Postgres.ControlFailed`), are not stated. -/
theorem handle_error_iff (conninfo : String) (app : App) (shape : PostgresShape.Shape)
    (request : AuthenticatedRequest) (w w' : Void IO.RealWorld) (e : IO.Error) :
    handle conninfo app shape request w = .error e w' ↔
      (((∃ reason, PostgresShape.validateSchema shape app.schema = .error reason) ∧
          e = IO.userError "PostgreSQL/model disagreement" ∧ w' = w) ∨
       (PostgresShape.validateSchema shape app.schema = .ok () ∧
         (Postgres.connect conninfo w = .error e w' ∨
          ∃ conn wc, Postgres.connect conninfo w = .ok conn wc ∧
            ((Postgres.driver conn).status wc = .error e w' ∨
             (∃ actual, (Postgres.driver conn).status wc = .ok actual w' ∧ actual ≠ .idle ∧
               e = IO.userError "PostgreSQL transaction requires idle connection") ∨
             ∃ w₀ wf, (Postgres.driver conn).status wc = .ok .idle w₀ ∧
               Postgres.TransactionFailure (Postgres.driver conn)
                 (PostgresLoad.collect app.schema (PostgresLoad.driver conn) >>= fun store =>
                   process app shape store request (driver conn)) w₀ e wf ∧
               Postgres.RollbackAttempt (Postgres.driver conn) wf w')))) := by
  cases hv : PostgresShape.validateSchema shape app.schema with
  | error reason =>
    rw [handle_invalid hv]
    constructor
    · intro h
      cases h
      exact .inl ⟨⟨reason, rfl⟩, rfl, rfl⟩
    · rintro (⟨-, rfl, rfl⟩ | ⟨h, -⟩)
      · rfl
      · cases h
  | ok u =>
    cases u
    rw [handle_valid hv, PostgresLoad.withSnapshot_error_iff]
    constructor
    · rintro (hc | ⟨conn, wc, hc, ht⟩)
      · exact .inr ⟨rfl, .inl hc⟩
      · exact .inr ⟨rfl, .inr ⟨conn, wc, hc, (Postgres.transaction_error_iff _ _ wc w' e).mp ht⟩⟩
    · rintro (⟨⟨reason, h⟩, -⟩ | ⟨-, hc | ⟨conn, wc, hc, ht⟩⟩)
      · cases h
      · exact .inl hc
      · exact .inr ⟨conn, wc, hc, (Postgres.transaction_error_iff _ _ wc w' e).mpr ht⟩

/-- The record of a staged run that terminated normally is determined by the handler and the starting state: two
    records of one handler from one starting state have the same fetched materials, the same SQL, the same
    external-effect records, the same external-effect results, the same response and the same final state. -/
theorem StagedRun.unique {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response}
    {knowns knowns₂ : List Known} {commands commands₂ : List (Authz.Issued × PostgresSql.Command)}
    {externals externals₂ : List Authz.External} {exts exts₂ : List Authz.ExternalResult}
    {response response₂ : Http.Response} {w w' w₂ : Void IO.RealWorld}
    (hr : StagedRun app shape driver principal generated h knowns commands externals exts response w w')
    (hr₂ : StagedRun app shape driver principal generated h knowns₂ commands₂ externals₂ exts₂ response₂ w w₂) :
    knowns = knowns₂ ∧ commands = commands₂ ∧ externals = externals₂ ∧ exts = exts₂ ∧ response = response₂ ∧
      w' = w₂ := by
  induction hr generalizing knowns₂ commands₂ externals₂ exts₂ response₂ w₂ with
  | pure a w =>
    cases hr₂
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | @call action key values query k known commands rest knowns externals ext exts response w w₁ wx w₃ w'
      hl hv hc hfil hp hx hs hrest ih =>
    cases hr₂ with
    | @call _ _ _ _ _ known₂ commands₂ rest₂ knowns₂ externals₂ ext₂ exts₂ _ _ w₁₂ wx₂ w₃₂ _
        hl₂ hv₂ hc₂ hfil₂ hp₂ hx₂ hs₂ hrest₂ =>
      rw [hl] at hl₂; cases hl₂
      obtain ⟨hi, he, -⟩ := Authz.step_external_indep app.schema app.policies principal generated known.rows
        action key values query ext ext₂
      rw [hi, hp₂] at hp; cases hp
      cases hx.unique hx₂
      rw [he, hs₂] at hs; cases hs
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := ih hrest₂
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem check_refused_absurd {app : App} {shape : PostgresShape.Shape} {principal : Authz.Principal}
    {generated : Authz.Generated} {known : Known} {action : Cedar.Spec.EntityUID} {key : Key} {values : Row}
    {query : ListQuery} {ext : Authz.ExternalResult} {commands : List (Authz.Issued × PostgresSql.Command)}
    (hor : PostgresShape.validateStore shape known.rows ≠ .ok () ∨
       Authz.coversStep app.schema app.policies known principal generated action key values query = false ∨
       Authz.coversFilters app.schema known action key values query = false ∨
       ∃ m, planCommands app.schema shape
         (Authz.step app.schema app.policies principal generated known.rows action key values query .none).issued
         = .error m)
    (hv : PostgresShape.validateStore shape known.rows = .ok ())
    (hc : Authz.coversStep app.schema app.policies known principal generated action key values query = true)
    (hfil : Authz.coversFilters app.schema known action key values query = true)
    (hp : planCommands app.schema shape
        (Authz.step app.schema app.policies principal generated known.rows action key values query ext).issued
        = .ok commands) : False := by
  rcases hor with h1 | h1 | h1 | ⟨m, h1⟩
  · exact h1 hv
  · rw [hc] at h1; cases h1
  · rw [hfil] at h1; cases h1
  · rw [(Authz.step_external_indep app.schema app.policies principal generated known.rows action key values query
      .none ext).1, hp] at h1
    cases h1

/-- A staged execution that ended with an error did not terminate normally from the same starting state: no record of
    a normal run (`StagedRun`) of the same handler starts where a record of a failure (`StagedFailure`) starts. -/
theorem StagedFailure.not_run {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response}
    {commands commands₂ : List (Authz.Issued × PostgresSql.Command)} {externals externals₂ : List Authz.External}
    {knowns knowns₂ : List Known} {exts exts₂ : List Authz.ExternalResult} {response : Http.Response}
    {e : IO.Error} {w w' w₂ : Void IO.RealWorld}
    (hf : StagedFailure app shape driver principal generated h knowns commands externals exts e w w') :
    ¬StagedRun app shape driver principal generated h knowns₂ commands₂ externals₂ exts₂ response w w₂ := by
  induction hf generalizing knowns₂ commands₂ externals₂ exts₂ response w₂ with
  | load hl _ =>
    intro hr
    cases hr with
    | call hl₂ => rw [hl] at hl₂; cases hl₂
  | check hl hor =>
    intro hr
    cases hr with
    | call hl₂ hv₂ hc₂ hfil₂ hp₂ =>
      rw [hl] at hl₂; cases hl₂
      exact check_refused_absurd hor hv₂ hc₂ hfil₂ hp₂
  | @execute action key values query k known commands e w w₁ w' hl hv hc hfil hp hx =>
    intro hr
    cases hr with
    | @call _ _ _ _ _ known₂ commands₂ rest₂ knowns₂ externals₂ ext₂ exts₂ _ _ w₁₂ wx₂ w₃₂ _
        hl₂ hv₂ hc₂ hfil₂ hp₂ hx₂ hs₂ hrest₂ =>
      rw [hl] at hl₂; cases hl₂
      rw [(Authz.step_external_indep app.schema app.policies principal generated known.rows action key values query
        .none ext₂).1, hp₂] at hp
      cases hp
      exact hx.not_executes hx₂
  | @send action key values query k known commands e w w₁ wx w' hl hv hc hfil hp hx hs _ =>
    intro hr
    cases hr with
    | @call _ _ _ _ _ known₂ commands₂ rest₂ knowns₂ externals₂ ext₂ exts₂ _ _ w₁₂ wx₂ w₃₂ _
        hl₂ hv₂ hc₂ hfil₂ hp₂ hx₂ hs₂ hrest₂ =>
      rw [hl] at hl₂; cases hl₂
      obtain ⟨hi, he, -⟩ := Authz.step_external_indep app.schema app.policies principal generated known.rows
        action key values query .none ext₂
      rw [hi, hp₂] at hp; cases hp
      cases hx.unique hx₂
      rw [he, hs₂] at hs; cases hs
  | @next action key values query k known commands rest knowns externals ext exts e w w₁ wx w₃ w' hl hv hc hfil hp hx hs hrest
      ih =>
    intro hr
    cases hr with
    | @call _ _ _ _ _ known₂ commands₂ rest₂ knowns₂ externals₂ ext₂ exts₂ _ _ w₁₂ wx₂ w₃₂ _
        hl₂ hv₂ hc₂ hfil₂ hp₂ hx₂ hs₂ hrest₂ =>
      rw [hl] at hl₂; cases hl₂
      obtain ⟨hi, he, -⟩ := Authz.step_external_indep app.schema app.policies principal generated known.rows
        action key values query ext ext₂
      rw [hi, hp₂] at hp; cases hp
      cases hx.unique hx₂
      rw [he, hs₂] at hs; cases hs
      exact ih hrest₂

/-- The record of a staged execution that ended with an error is determined by the handler and the starting state:
    two records of one handler from one starting state have the same fetched records, the same SQL, the same
    external-effect records, the same external-effect results, the same error and the same final state. Which case of `StagedFailure` each record is, and at which stage it stopped, is
    not part of the statement. -/
theorem StagedFailure.unique {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response}
    {commands commands₂ : List (Authz.Issued × PostgresSql.Command)} {externals externals₂ : List Authz.External}
    {knowns knowns₂ : List Known} {exts exts₂ : List Authz.ExternalResult}
    {e e₂ : IO.Error} {w w' w₂ : Void IO.RealWorld}
    (hf : StagedFailure app shape driver principal generated h knowns commands externals exts e w w')
    (hf₂ : StagedFailure app shape driver principal generated h knowns₂ commands₂ externals₂ exts₂ e₂ w w₂) :
    knowns = knowns₂ ∧ commands = commands₂ ∧ externals = externals₂ ∧ exts = exts₂ ∧ e = e₂ ∧ w' = w₂ := by
  induction hf generalizing knowns₂ commands₂ externals₂ exts₂ e₂ w₂ with
  | load hl _ =>
    cases hf₂ with
    | load hl₂ _ => rw [hl] at hl₂; cases hl₂; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | check hl₂ _ => rw [hl] at hl₂; cases hl₂
    | execute hl₂ => rw [hl] at hl₂; cases hl₂
    | send hl₂ => rw [hl] at hl₂; cases hl₂
    | next hl₂ => rw [hl] at hl₂; cases hl₂
  | check hl hor =>
    cases hf₂ with
    | load hl₂ _ => rw [hl] at hl₂; cases hl₂
    | check hl₂ _ => rw [hl] at hl₂; cases hl₂; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | execute hl₂ hv₂ hc₂ hfil₂ hp₂ =>
      rw [hl] at hl₂; cases hl₂
      exact (check_refused_absurd hor hv₂ hc₂ hfil₂ hp₂).elim
    | send hl₂ hv₂ hc₂ hfil₂ hp₂ =>
      rw [hl] at hl₂; cases hl₂
      exact (check_refused_absurd hor hv₂ hc₂ hfil₂ hp₂).elim
    | next hl₂ hv₂ hc₂ hfil₂ hp₂ =>
      rw [hl] at hl₂; cases hl₂
      exact (check_refused_absurd hor hv₂ hc₂ hfil₂ hp₂).elim
  | @execute action key values query k known commands e w w₁ w' hl hv hc hfil hp hx =>
    cases hf₂ with
    | load hl₂ _ => rw [hl] at hl₂; cases hl₂
    | check hl₂ hor₂ =>
      rw [hl] at hl₂; cases hl₂
      exact (check_refused_absurd hor₂ hv hc hfil hp).elim
    | execute hl₂ hv₂ hc₂ hfil₂ hp₂ hx₂ =>
      rw [hl] at hl₂; cases hl₂
      rw [hp₂] at hp; cases hp
      obtain ⟨rfl, rfl⟩ := hx.unique hx₂
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | send hl₂ hv₂ hc₂ hfil₂ hp₂ hx₂ =>
      rw [hl] at hl₂; cases hl₂
      rw [hp₂] at hp; cases hp
      exact absurd hx₂ hx.not_executes
    | @next _ _ _ _ _ known₂ commands₂ rest₂ knowns₂ externals₂ ext₂ exts₂ _ _ w₁₂ wx₂ w₃₂ _ hl₂ hv₂ hc₂ hfil₂ hp₂ hx₂ =>
      rw [hl] at hl₂; cases hl₂
      rw [(Authz.step_external_indep app.schema app.policies principal generated known.rows action key values query
        .none ext₂).1, hp₂] at hp
      cases hp
      exact absurd hx₂ hx.not_executes
  | @send action key values query k known commands e w w₁ wx w' hl hv hc hfil hp hx hs _ =>
    cases hf₂ with
    | load hl₂ _ => rw [hl] at hl₂; cases hl₂
    | check hl₂ hor₂ =>
      rw [hl] at hl₂; cases hl₂
      exact (check_refused_absurd hor₂ hv hc hfil hp).elim
    | execute hl₂ hv₂ hc₂ hfil₂ hp₂ hx₂ =>
      rw [hl] at hl₂; cases hl₂
      rw [hp₂] at hp; cases hp
      exact absurd hx hx₂.not_executes
    | send hl₂ hv₂ hc₂ hfil₂ hp₂ hx₂ hs₂ =>
      rw [hl] at hl₂; cases hl₂
      rw [hp₂] at hp; cases hp
      cases hx.unique hx₂
      rw [hs₂] at hs; cases hs
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | @next _ _ _ _ _ known₂ commands₂ rest₂ knowns₂ externals₂ ext₂ exts₂ _ _ w₁₂ wx₂ w₃₂ _ hl₂ hv₂ hc₂ hfil₂ hp₂ hx₂ hs₂ =>
      rw [hl] at hl₂; cases hl₂
      obtain ⟨hi, he, -⟩ := Authz.step_external_indep app.schema app.policies principal generated known.rows
        action key values query .none ext₂
      rw [hi, hp₂] at hp; cases hp
      cases hx.unique hx₂
      rw [he, hs₂] at hs; cases hs
  | @next action key values query k known commands rest knowns externals ext exts e w w₁ wx w₃ w' hl hv hc hfil hp hx hs hrest
      ih =>
    cases hf₂ with
    | load hl₂ _ => rw [hl] at hl₂; cases hl₂
    | check hl₂ hor₂ =>
      rw [hl] at hl₂; cases hl₂
      exact (check_refused_absurd hor₂ hv hc hfil hp).elim
    | execute hl₂ hv₂ hc₂ hfil₂ hp₂ hx₂ =>
      rw [hl] at hl₂; cases hl₂
      rw [(Authz.step_external_indep app.schema app.policies principal generated known.rows action key values query
        ext .none).1, hp₂] at hp
      cases hp
      exact absurd hx hx₂.not_executes
    | send hl₂ hv₂ hc₂ hfil₂ hp₂ hx₂ hs₂ =>
      rw [hl] at hl₂; cases hl₂
      obtain ⟨hi, he, -⟩ := Authz.step_external_indep app.schema app.policies principal generated known.rows
        action key values query ext .none
      rw [hi, hp₂] at hp; cases hp
      cases hx.unique hx₂
      rw [he, hs₂] at hs; cases hs
    | @next _ _ _ _ _ known₂ commands₂ rest₂ knowns₂ externals₂ ext₂ exts₂ _ _ w₁₂ wx₂ w₃₂ _ hl₂ hv₂ hc₂ hfil₂ hp₂
        hx₂ hs₂ hrest₂ =>
      rw [hl] at hl₂; cases hl₂
      obtain ⟨hi, he, -⟩ := Authz.step_external_indep app.schema app.policies principal generated known.rows
        action key values query ext ext₂
      rw [hi, hp₂] at hp; cases hp
      cases hx.unique hx₂
      rw [he, hs₂] at hs; cases hs
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := ih hrest₂
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A record of a normal staged run (`StagedRun`) makes the actual `runStaged` terminate normally with that response
    in that state: the converse of `runStaged_success`. -/
theorem runStaged_ok {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response}
    {knowns : List Known} {commands : List (Authz.Issued × PostgresSql.Command)}
    {externals : List Authz.External} {exts : List Authz.ExternalResult}
    {response : Http.Response} {w w' : Void IO.RealWorld}
    (hr : StagedRun app shape driver principal generated h knowns commands externals exts response w w') :
    runStaged app shape driver principal generated h w = .ok response w' := by
  cases hv : runStaged app shape driver principal generated h w with
  | ok r wu =>
    obtain ⟨knowns₂, commands₂, externals₂, exts₂, hr₂⟩ :=
      runStaged_success app shape driver principal generated h w wu r hv
    obtain ⟨-, -, -, -, rfl, rfl⟩ := hr.unique hr₂
    rfl
  | error e we =>
    obtain ⟨knowns₃, commands₂, externals₂, exts₃, hf⟩ :=
      runStaged_error app shape driver principal generated h w we e hv
    exact absurd hr hf.not_run

/-- The actual `runStaged` terminates normally with a response exactly when there is a record of a normal staged run
    of the handler from the starting state to the final state with that response (`StagedRun`). -/
theorem runStaged_ok_iff (app : App) (shape : PostgresShape.Shape) (driver : Driver)
    (principal : Authz.Principal) (generated : Authz.Generated) (h : Handler Http.Response)
    (w w' : Void IO.RealWorld) (response : Http.Response) :
    runStaged app shape driver principal generated h w = .ok response w' ↔
      ∃ knowns commands externals exts,
        StagedRun app shape driver principal generated h knowns commands externals exts response w w' :=
  ⟨runStaged_success app shape driver principal generated h w w' response,
    fun ⟨_, _, _, _, hr⟩ => runStaged_ok hr⟩

/-- A record of a staged execution that ended with an error (`StagedFailure`) makes the actual `runStaged` end with
    that error in that state: the converse of `runStaged_error`. -/
theorem runStaged_fails {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response}
    {knowns : List Known} {commands : List (Authz.Issued × PostgresSql.Command)}
    {externals : List Authz.External} {exts : List Authz.ExternalResult}
    {e : IO.Error} {w w' : Void IO.RealWorld}
    (hf : StagedFailure app shape driver principal generated h knowns commands externals exts e w w') :
    runStaged app shape driver principal generated h w = .error e w' := by
  cases hv : runStaged app shape driver principal generated h w with
  | ok r wu =>
    obtain ⟨knowns₂, commands₂, externals₂, exts₂, hr₂⟩ :=
      runStaged_success app shape driver principal generated h w wu r hv
    exact absurd hr₂ hf.not_run
  | error e₂ w₂ =>
    obtain ⟨knowns₂, commands₂, externals₂, exts₂, hf₂⟩ :=
      runStaged_error app shape driver principal generated h w w₂ e₂ hv
    obtain ⟨-, -, -, -, rfl, rfl⟩ := hf.unique hf₂
    rfl

/-- The actual `runStaged` ends with an error exactly when there is a record of a staged execution of the handler that
    ended with that error from the starting state to the final state (`StagedFailure`). -/
theorem runStaged_error_iff (app : App) (shape : PostgresShape.Shape) (driver : Driver)
    (principal : Authz.Principal) (generated : Authz.Generated) (h : Handler Http.Response)
    (w w' : Void IO.RealWorld) (e : IO.Error) :
    runStaged app shape driver principal generated h w = .error e w' ↔
      ∃ knowns commands externals exts,
        StagedFailure app shape driver principal generated h knowns commands externals exts e w w' :=
  ⟨runStaged_error app shape driver principal generated h w w' e,
    fun ⟨_, _, _, _, hf⟩ => runStaged_fails hf⟩

/-! ## The callers of the staged run: the converses

`stagedBody_success` / `stagedBody_error`, `receivedBody_success` / `receivedBody_error` and `handleStaged_success` /
`handleStaged_error` / `handleReceived_success` / `handleReceived_error` say what a run of the actual function that
terminated normally or ended with an error did. This section states the other direction for the actual `stagedBody`,
`receivedBody`, `handleStaged` and `handleReceived`, one layer at a time: the body in terms of the record of the routed
request, the gated body in terms of the gate and the body (`gated_ok_iff`, `gated_error_iff`), and the entry in
terms of the schema check and the transaction of the gated body (whose own equivalences are
`Postgres.withTransaction_ok_iff`, `Postgres.transaction_ok_iff` and the ones next to them). The layers are not
composed into one statement. Every statement is relative to the Driver, the Readers it returns and the connection:
what the FFI behind them does is not stated. -/

/-- The actual `stagedBody` terminates normally with a response exactly when there is a staged-execution record of the
    routed request (`StagedRequest`) from the starting state to the final state with that response: with no matching
    route, the fixed 404 in the starting state; otherwise a record of a normal staged run of the selected handler. -/
theorem stagedBody_ok_iff (app : App) (shape : PostgresShape.Shape) (external : ExternalSend.Config)
    (request : AuthenticatedRequest) (conn : LeanPq.Handle) (w w' : Void IO.RealWorld) (response : Http.Response) :
    stagedBody app shape external request conn w = .ok response w' ↔
      ∃ knowns commands externals exts,
        StagedRequest app shape (driver conn external) request knowns commands externals exts response w w' := by
  constructor
  · intro h
    obtain ⟨knowns, commands, externals, exts, hreq, -⟩ :=
      stagedBody_success app shape external request conn w w' response h
    exact ⟨knowns, commands, externals, exts, hreq⟩
  · rintro ⟨knowns, commands, externals, exts, hreq⟩
    unfold StagedRequest at hreq
    unfold stagedBody
    cases hr : app.handlerOf request with
    | none =>
      simp only [hr] at hreq
      obtain ⟨-, -, -, -, rfl, rfl⟩ := hreq
      rfl
    | some handler =>
      simp only [hr] at hreq
      exact runStaged_ok hreq

/-- The actual `stagedBody` ends with an error exactly when routing selected a handler and there is a record of a
    staged execution of that handler that ended with that error from the starting state to the final state
    (`StagedFailure`). -/
theorem stagedBody_error_iff (app : App) (shape : PostgresShape.Shape) (external : ExternalSend.Config)
    (request : AuthenticatedRequest) (conn : LeanPq.Handle) (w w' : Void IO.RealWorld) (e : IO.Error) :
    stagedBody app shape external request conn w = .error e w' ↔
      ∃ handler knowns commands externals exts,
        app.handlerOf request = some handler ∧
        StagedFailure app shape (driver conn external) request.principal request.generated handler knowns commands
          externals exts e w w' := by
  constructor
  · intro h
    obtain ⟨handler, knowns, commands, externals, exts, hr, hf, -⟩ :=
      stagedBody_error app shape external request conn w w' e h
    exact ⟨handler, knowns, commands, externals, exts, hr, hf⟩
  · rintro ⟨handler, knowns, commands, externals, exts, hr, hf⟩
    unfold stagedBody
    simp only [hr]
    exact runStaged_fails hf

/-- The actual `receivedBody` terminates normally with a response exactly when the record's INSERT returned and
    either its tag was `INSERT 0 0`, the response is the fixed `alreadyReceivedResponse` and the final state is the one
    reading the tag left, or its tag was `INSERT 0 1` and `stagedBody` for the same request terminated normally with
    that response from the state right after (`stagedBody_ok_iff`). -/
theorem receivedBody_ok_iff (app : App) (shape : PostgresShape.Shape) (external : ExternalSend.Config)
    (service eventId : String) (request : AuthenticatedRequest) (conn : LeanPq.Handle)
    (w w' : Void IO.RealWorld) (response : Http.Response) :
    receivedBody app shape external service eventId request conn w = .ok response w' ↔
      ∃ result wx,
        Postgres.exec conn (PostgresSql.recordReceived service eventId).sql
          (PostgresSql.recordReceived service eventId).parameters .commandOk w = .ok result wx ∧
        (((PostgresWrite.reader result).tag wx = .ok "INSERT 0 0" w' ∧ response = alreadyReceivedResponse) ∨
         (∃ wr, (PostgresWrite.reader result).tag wx = .ok "INSERT 0 1" wr ∧
          stagedBody app shape external request conn wr = .ok response w')) := by
  refine ⟨receivedBody_success app shape external service eventId request conn w w' response, ?_⟩
  rintro ⟨result, wx, hx, h⟩
  unfold receivedBody
  refine (IOTrace.bind_ok _ _ _ _ _).mpr ⟨result, wx, hx, ?_⟩
  rcases h with ⟨ht, rfl⟩ | ⟨wr, ht, hb⟩
  · refine (IOTrace.bind_ok _ _ _ _ _).mpr ⟨"INSERT 0 0", w', ht, ?_⟩
    simp only [beq_self_eq_true, ↓reduceIte]
    rfl
  · refine (IOTrace.bind_ok _ _ _ _ _).mpr ⟨"INSERT 0 1", wr, ht, ?_⟩
    have h0 : ("INSERT 0 1" == "INSERT 0 0") = false := by decide
    simp only [h0, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    exact hb

/-- The actual `receivedBody` ends with an error exactly in the four ways `receivedBody_error` names: the record's
    INSERT failed; it returned and reading its tag failed; the tag was neither `INSERT 0 0` nor `INSERT 0 1` and the
    error is the fixed one in the state reading the tag left; or the tag was `INSERT 0 1` and `stagedBody` for the same
    request ended with that error from the state right after (`stagedBody_error_iff`). -/
theorem receivedBody_error_iff (app : App) (shape : PostgresShape.Shape) (external : ExternalSend.Config)
    (service eventId : String) (request : AuthenticatedRequest) (conn : LeanPq.Handle)
    (w w' : Void IO.RealWorld) (e : IO.Error) :
    receivedBody app shape external service eventId request conn w = .error e w' ↔
      (Postgres.exec conn (PostgresSql.recordReceived service eventId).sql
        (PostgresSql.recordReceived service eventId).parameters .commandOk w = .error e w' ∨
      ∃ result wx,
        Postgres.exec conn (PostgresSql.recordReceived service eventId).sql
          (PostgresSql.recordReceived service eventId).parameters .commandOk w = .ok result wx ∧
        ((PostgresWrite.reader result).tag wx = .error e w' ∨
         (∃ tag, (PostgresWrite.reader result).tag wx = .ok tag w' ∧ tag ≠ "INSERT 0 0" ∧ tag ≠ "INSERT 0 1" ∧
            e = IO.userError "PostgreSQL/model disagreement") ∨
         (∃ wr, (PostgresWrite.reader result).tag wx = .ok "INSERT 0 1" wr ∧
            stagedBody app shape external request conn wr = .error e w'))) := by
  refine ⟨receivedBody_error app shape external service eventId request conn w w' e, ?_⟩
  rintro (hx | ⟨result, wx, hx, h⟩)
  · unfold receivedBody
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hx)
  · unfold receivedBody
    refine (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨result, wx, hx, ?_⟩)
    rcases h with ht | ⟨tag, ht, h0, h1, rfl⟩ | ⟨wr, ht, hb⟩
    · exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl ht)
    · refine (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨tag, w', ht, ?_⟩)
      have h0' : (tag == "INSERT 0 0") = false := by simpa using h0
      have h1' : (tag == "INSERT 0 1") = false := by simpa using h1
      simp only [h0', h1', Bool.false_eq_true, ↓reduceIte]
      rfl
    · refine (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨"INSERT 0 1", wr, ht, ?_⟩)
      have h0 : ("INSERT 0 1" == "INSERT 0 0") = false := by decide
      simp only [h0, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
      exact hb

private theorem checkedTransaction_of_ok (app : App) (shape : PostgresShape.Shape)
    (transaction : IO Http.Response) (w w' : Void IO.RealWorld) (response : Http.Response)
    (hv : PostgresShape.validateSchema shape app.schema = .ok ())
    (ht : transaction w = .ok response w') :
    checkedTransaction app shape transaction w = .ok response w' := by
  cases hres : checkedTransaction app shape transaction w with
  | ok r wr =>
    obtain ⟨_, hok | ⟨_, e', _, herr⟩ | ⟨_, e', _, herr⟩⟩ := checkedTransaction_success _ _ _ _ _ _ hres
    · rw [ht] at hok; cases hok; rfl
    · rw [ht] at herr; cases herr
    · rw [ht] at herr; cases herr
  | error e' wr =>
    rcases checkedTransaction_error _ _ _ _ _ _ hres with ⟨hne, _, _⟩ | ⟨_, _, _, herr⟩
    · exact absurd hv hne
    · rw [ht] at herr; cases herr

private theorem checkedTransaction_of_invalid (app : App) (shape : PostgresShape.Shape)
    (transaction : IO Http.Response) (w : Void IO.RealWorld)
    (hne : PostgresShape.validateSchema shape app.schema ≠ .ok ()) :
    checkedTransaction app shape transaction w = .error (IO.userError "PostgreSQL/model disagreement") w := by
  cases hres : checkedTransaction app shape transaction w with
  | ok r wr =>
    obtain ⟨hv, _⟩ := checkedTransaction_success _ _ _ _ _ _ hres
    exact absurd hv hne
  | error e' wr =>
    rcases checkedTransaction_error _ _ _ _ _ _ hres with ⟨_, rfl, rfl⟩ | ⟨hv, _, _, _⟩
    · rfl
    · exact absurd hv hne

/-- `StagedStopped` is exactly the failure of the request's transaction: the actual `Postgres.withTransaction` with
    the body `gated gate (stagedBody …)` ends with the error `e` from `w` to `w'` exactly when `StagedStopped` holds
    (`Postgres.withTransaction_error_iff`, `Postgres.transaction_error_iff`). -/
theorem stagedStopped_iff (gate : Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config) (request : AuthenticatedRequest) (w w' : Void IO.RealWorld) (e : IO.Error) :
    StagedStopped gate conninfo app shape external request w e w' ↔
      Postgres.withTransaction conninfo (gated gate (stagedBody app shape external request)) w = .error e w' := by
  refine ⟨?_, stagedStopped_of_error gate conninfo app shape external request w w' e⟩
  intro h
  unfold StagedStopped at h
  rcases h with hc | ⟨conn, wc, hc, ht⟩
  · exact (Postgres.withTransaction_error_iff _ _ _ _ _).mpr (.inl hc)
  · exact (Postgres.withTransaction_error_iff _ _ _ _ _).mpr
      (.inr ⟨conn, wc, hc, (Postgres.transaction_error_iff _ _ _ _ _).mpr ht⟩)

/-- The actual `handleStaged` terminates normally with a response exactly when the model/shape consistency check
    succeeds and either the request's transaction (`Postgres.withTransaction` with the body `gated gate (stagedBody …)`) terminated
    normally with that response in that state, or the response is the fixed 502 (`gatewayResponse`) and that
    transaction ended, in the way `StagedStopped` says, with an error for an external API response that did not match
    its declared type, or the response is the fixed 503 `applied sources changed` (`changedResponse`) and that
    transaction ended, in the way `StagedStopped` says, with `changedError` (an error for which `isChanged` holds). -/
theorem handleStaged_ok_iff (gate : Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config) (request : AuthenticatedRequest) (w w' : Void IO.RealWorld)
    (response : Http.Response) :
    handleStaged gate conninfo app shape external request w = .ok response w' ↔
      PostgresShape.validateSchema shape app.schema = .ok () ∧
      (Postgres.withTransaction conninfo (gated gate (stagedBody app shape external request)) w = .ok response w' ∨
       (response = gatewayResponse ∧ ∃ e, CallSend.isInvalidResponse e = true ∧
         StagedStopped gate conninfo app shape external request w e w') ∨
       (response = changedResponse ∧ ∃ e, isChanged e = true ∧
         StagedStopped gate conninfo app shape external request w e w')) := by
  constructor
  · intro h
    exact ⟨(checkedTransaction_success app shape _ w w' response h).1,
      handleStaged_gateway gate conninfo app shape external request w w' response h⟩
  · rintro ⟨hv, ht | ⟨rfl, e, hinv, hstop⟩ | ⟨rfl, e, hch, hstop⟩⟩
    · exact checkedTransaction_of_ok app shape _ w w' response hv ht
    · exact (checkedTransaction_of_error app shape _ w w' e hv
        ((stagedStopped_iff gate conninfo app shape external request w w' e).mp hstop)).1 hinv
    · exact (checkedTransaction_of_error app shape _ w w' e hv
        ((stagedStopped_iff gate conninfo app shape external request w w' e).mp hstop)).2.1 hch

/-- The actual `handleStaged` ends with an error exactly in the two ways `handleStaged_error` names: the model/shape
    consistency check refused and the error is the fixed one in the starting state, or that check succeeded, the error
    is neither the one for an external API response that did not match its declared type nor `changedError` (both
    become fixed responses, `handleStaged_ok_iff`), and the request's transaction ended with that error in that state
    (`StagedStopped`). -/
theorem handleStaged_error_iff (gate : Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config) (request : AuthenticatedRequest) (w w' : Void IO.RealWorld) (e : IO.Error) :
    handleStaged gate conninfo app shape external request w = .error e w' ↔
      ((PostgresShape.validateSchema shape app.schema ≠ .ok () ∧
        e = IO.userError "PostgreSQL/model disagreement" ∧ w' = w) ∨
       (PostgresShape.validateSchema shape app.schema = .ok () ∧ CallSend.isInvalidResponse e = false ∧
        isChanged e = false ∧ StagedStopped gate conninfo app shape external request w e w')) := by
  refine ⟨handleStaged_error gate conninfo app shape external request w w' e, ?_⟩
  rintro (⟨hne, rfl, hw⟩ | ⟨hv, hinv, hch, hstop⟩)
  · rw [hw]
    exact checkedTransaction_of_invalid app shape _ w hne
  · exact (checkedTransaction_of_error app shape _ w w' e hv
      ((stagedStopped_iff gate conninfo app shape external request w w' e).mp hstop)).2.2 hinv hch

/-- `ReceivedStopped` is exactly the failure of the notification's transaction: the actual
    `Postgres.withTransactionKeep` with the body `gated gate (receivedBody …)`, kept only for a 2xx response, ends with
    the error `e` from `w` to `w'` exactly when `ReceivedStopped` holds (`Postgres.withTransactionKeep_error_iff`,
    `Postgres.transactionKeep_error_iff`). -/
theorem receivedStopped_iff (gate : Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config) (service eventId : String) (request : AuthenticatedRequest)
    (w w' : Void IO.RealWorld) (e : IO.Error) :
    ReceivedStopped gate conninfo app shape external service eventId request w e w' ↔
      Postgres.withTransactionKeep conninfo (fun response : Http.Response => response.status.isSuccess)
        (gated gate (receivedBody app shape external service eventId request)) w = .error e w' := by
  refine ⟨?_, receivedStopped_of_error gate conninfo app shape external service eventId request w w' e⟩
  intro h
  unfold ReceivedStopped at h
  rcases h with hc | ⟨conn, wc, hc, ht⟩
  · exact (Postgres.withTransactionKeep_error_iff _ _ _ _ _ _).mpr (.inl hc)
  · exact (Postgres.withTransactionKeep_error_iff _ _ _ _ _ _).mpr
      (.inr ⟨conn, wc, hc, (Postgres.transactionKeep_error_iff _ _ _ _ _ _).mpr ht⟩)

/-- The actual `handleReceived` terminates normally with a response exactly when the model/shape consistency check
    succeeds and either the notification's transaction (`Postgres.withTransactionKeep` with the body
    `gated gate (receivedBody …)`, kept only for a 2xx response) terminated normally with that response in that state, or the response is the fixed
    502 (`gatewayResponse`) and that transaction ended, in the way `ReceivedStopped` says, with an error for an
    external API response that did not match its declared type, or the response is the fixed 503
    `applied sources changed` (`changedResponse`) and that transaction ended, in the way `ReceivedStopped` says, with
    `changedError` (an error for which `isChanged` holds). -/
theorem handleReceived_ok_iff (gate : Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config) (service eventId : String) (request : AuthenticatedRequest)
    (w w' : Void IO.RealWorld) (response : Http.Response) :
    handleReceived gate conninfo app shape external service eventId request w = .ok response w' ↔
      PostgresShape.validateSchema shape app.schema = .ok () ∧
      (Postgres.withTransactionKeep conninfo (fun response : Http.Response => response.status.isSuccess)
          (gated gate (receivedBody app shape external service eventId request)) w = .ok response w' ∨
       (response = gatewayResponse ∧ ∃ e, CallSend.isInvalidResponse e = true ∧
         ReceivedStopped gate conninfo app shape external service eventId request w e w') ∨
       (response = changedResponse ∧ ∃ e, isChanged e = true ∧
         ReceivedStopped gate conninfo app shape external service eventId request w e w')) := by
  constructor
  · intro h
    exact ⟨(checkedTransaction_success app shape _ w w' response h).1,
      handleReceived_gateway gate conninfo app shape external service eventId request w w' response h⟩
  · rintro ⟨hv, ht | ⟨rfl, e, hinv, hstop⟩ | ⟨rfl, e, hch, hstop⟩⟩
    · exact checkedTransaction_of_ok app shape _ w w' response hv ht
    · exact (checkedTransaction_of_error app shape _ w w' e hv
        ((receivedStopped_iff gate conninfo app shape external service eventId request w w' e).mp hstop)).1 hinv
    · exact (checkedTransaction_of_error app shape _ w w' e hv
        ((receivedStopped_iff gate conninfo app shape external service eventId request w w' e).mp hstop)).2.1 hch

/-- The actual `handleReceived` ends with an error exactly in the two ways `handleReceived_error` names: the
    model/shape consistency check refused and the error is the fixed one in the starting state, or that check
    succeeded, the error is neither the one for an external API response that did not match its declared type nor
    `changedError` (both become fixed responses, `handleReceived_ok_iff`), and the notification's transaction ended with
    that error in that state (`ReceivedStopped`). -/
theorem handleReceived_error_iff (gate : Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config) (service eventId : String) (request : AuthenticatedRequest)
    (w w' : Void IO.RealWorld) (e : IO.Error) :
    handleReceived gate conninfo app shape external service eventId request w = .error e w' ↔
      ((PostgresShape.validateSchema shape app.schema ≠ .ok () ∧
        e = IO.userError "PostgreSQL/model disagreement" ∧ w' = w) ∨
       (PostgresShape.validateSchema shape app.schema = .ok () ∧ CallSend.isInvalidResponse e = false ∧
        isChanged e = false ∧ ReceivedStopped gate conninfo app shape external service eventId request w e w')) := by
  refine ⟨handleReceived_error gate conninfo app shape external service eventId request w w' e, ?_⟩
  rintro (⟨hne, rfl, hw⟩ | ⟨hv, hinv, hch, hstop⟩)
  · rw [hw]
    exact checkedTransaction_of_invalid app shape _ w hne
  · exact (checkedTransaction_of_error app shape _ w w' e hv
      ((receivedStopped_iff gate conninfo app shape external service eventId request w w' e).mp hstop)).2.2 hinv hch

/-! ## What the two interpreters hand to the driver, whether they succeed or fail

`runStaged_ok_iff` / `runStaged_error_iff` and `process_ok_iff` / `process_error_iff` describe a run through the record
of what it did. The statements below are of another kind and need no record: the actual `runStaged` and the actual
`process`, as IO actions, depend on the driver only through its answers to core-generated SELECTs and primary-key
reads (for `process`: the primary-key reads named by `Reads`), to the statements named by `Writes`, and to the
external-effect records named by `Sends`. They hold alike for a run that completed and for one that ended with an
error part-way. They are of the same kind as `PostgresMaterials.load_agree` / `load_confined` (the fetch of one call)
and `PostgresLoad.collect_agree` / `collect_confined` (the snapshot of the reference path); the proof of
`runStaged_agree` uses `load_agree`. -/

/-- The commands the replay may hand to `Driver.write`: the core-generated statement (`PostgresSql.operation`) of an
    operation that is not a read and that some issued operation for `principal` and the request's server-generated
    values `generated`, within its legitimate authority (`Authz.Authorized`), carries. The issued operation is
    existential in its state and action: they are some state and some action, not tied here to the rows the run
    fetched or to the action the handler called (for the operations of one call's `Authz.step`:
    `Authz.step_coherent` gives their states, starting from the rows that call was given, and `Authz.step_authorized`
    gives their action — the action the handler called, or the delete action of a cascade declared by the schema,
    `Authz.ActionOrigin`). -/
def Writes (schema : Authz.Schema) (policies : Cedar.Spec.Policies) (principal : Authz.Principal)
    (generated : Authz.Generated) (command : PostgresSql.Command) : Prop :=
  ∃ i : Authz.Issued, i.principal = principal ∧ i.generated = generated ∧ Authz.Authorized schema policies i ∧
    (∀ table key, i.op ≠ .read table key) ∧ PostgresSql.operation schema i.op = .ok command

/-- The commands the replay of the reference path may hand to `Driver.read`: the core-generated primary-key read
    (`PostgresSql.operation` of a `read`) that some issued read for `principal` and `generated`, within its legitimate
    authority (`Authz.Authorized`), carries. Existential in its state and action, as in `Writes`. -/
def Reads (schema : Authz.Schema) (policies : Cedar.Spec.Policies) (principal : Authz.Principal)
    (generated : Authz.Generated) (command : PostgresSql.Command) : Prop :=
  ∃ i : Authz.Issued, i.principal = principal ∧ i.generated = generated ∧ Authz.Authorized schema policies i ∧
    (∃ table key, i.op = .read table key) ∧ PostgresSql.operation schema i.op = .ok command

/-- The records staged execution may hand to `Driver.external`: a record for `principal` and the request's
    server-generated values that is within the legitimate authority (`Authz.ExternalAuthorized`, on the state and for
    the action the record itself holds; these are not tied here to the run's fetched rows or to the action the handler
    called — `Authz.step_external` states that for the records of one call). -/
def Sends (schema : Authz.Schema) (policies : Cedar.Spec.Policies) (principal : Authz.Principal)
    (generated : Authz.Generated) (e : Authz.External) : Prop :=
  e.principal = principal ∧ e.generated = generated ∧ Authz.ExternalAuthorized schema policies e

/-- Two drivers that are the same IO action wherever staged execution for `principal` and `generated` can call them:
    `read` on every command the acquisition of decision materials generates (`PostgresMaterials.Acquires`: a
    core-generated filtered SELECT or primary-key read; the replay's reads are primary-key reads, and the acquisition
    may issue any of them, so `read` is not narrowed to `Reads` here), `write` on every command of `Writes`, and
    `external` on every record of `Sends`. On anything else they may differ arbitrarily. -/
structure DriverAgree (schema : Authz.Schema) (policies : Cedar.Spec.Policies) (principal : Authz.Principal)
    (generated : Authz.Generated) (driver driver' : Driver) : Prop where
  read : PostgresMaterials.Agree schema driver.read driver'.read
  write : ∀ command, Writes schema policies principal generated command →
    driver.write command = driver'.write command
  external : ∀ e, Sends schema policies principal generated e → driver.external e = driver'.external e

private theorem bind_congr_both {α β : Type} {x y : IO α} {f g : α → IO β} {w : Void IO.RealWorld}
    (hx : x = y) (h : ∀ a w', x w = .ok a w' → f a w' = g a w') : (x >>= f) w = (y >>= g) w := by
  subst hx
  exact bind_congr_at h

private theorem forIn_congr_mem {α : Type} (l : List α) (f g : α → PUnit → IO (ForInStep PUnit))
    (h : ∀ a ∈ l, f a = g a) : ∀ b, (forIn l b f : IO PUnit) = forIn l b g := by
  induction l with
  | nil => intro b; rfl
  | cons a rest ih =>
    intro b
    have ih' := ih (fun x hx => h x (List.mem_cons.mpr (.inr hx)))
    rw [List.forIn_cons, List.forIn_cons, h a (List.mem_cons.mpr (.inl rfl))]
    exact congrArg (fun k => g a b >>= k)
      (funext fun x => by
        cases x with
        | done b' => rfl
        | yield b' => exact ih' b')

private theorem commandStep_agree (schema : Authz.Schema) (driver driver' : Driver)
    (issued : Authz.Issued) (command : PostgresSql.Command)
    (hr : ∀ table key, issued.op = .read table key → driver.read command = driver'.read command)
    (hw : (∀ table key, issued.op ≠ .read table key) → driver.write command = driver'.write command) :
    commandStep schema driver (issued, command) = commandStep schema driver' (issued, command) := by
  funext u
  unfold commandStep
  cases hop : issued.op with
  | read table key => simp only [hop, hr table key hop]
  | insert table key row => simp only [hop, hw (fun _ _ hh => by rw [hop] at hh; cases hh)]
  | update table key row => simp only [hop, hw (fun _ _ hh => by rw [hop] at hh; cases hh)]
  | delete table key => simp only [hop, hw (fun _ _ hh => by rw [hop] at hh; cases hh)]

private theorem commands_agree (schema : Authz.Schema) (driver driver' : Driver)
    (commands : List (Authz.Issued × PostgresSql.Command))
    (h : ∀ i command, (i, command) ∈ commands →
      (∀ table key, i.op = .read table key → driver.read command = driver'.read command) ∧
      ((∀ table key, i.op ≠ .read table key) → driver.write command = driver'.write command)) :
    (forIn commands () (commandStep schema driver) : IO PUnit) = forIn commands () (commandStep schema driver') :=
  forIn_congr_mem commands _ _
    (fun entry he => commandStep_agree schema driver driver' entry.1 entry.2
      (h entry.1 entry.2 he).1 (h entry.1 entry.2 he).2) ()

private theorem sendExternal_agree (driver driver' : Driver) (externals : List Authz.External)
    (h : ∀ e ∈ externals, driver.external e = driver'.external e) :
    sendExternal driver externals = sendExternal driver' externals := by
  cases externals with
  | nil => rfl
  | cons e rest => exact h e (List.mem_cons.mpr (.inl rfl))

private theorem prepare_generated (app : App) (shape : PostgresShape.Shape) (store : Store)
    (request : AuthenticatedRequest) (plan : Plan) (h : prepare app shape store request = .ok plan) :
    ∀ i command, (i, command) ∈ plan.commands → i.generated = request.generated := by
  intro i command hm
  have hi : i ∈ (handleRequest app store request).issued := by
    rw [← (prepare_model app shape store request plan h).2]
    exact List.mem_map.mpr ⟨(i, command), hm, rfl⟩
  exact (handleRequest_authorized app store request i hi).2.1

private theorem planned_generated (app : App) (shape : PostgresShape.Shape) (principal : Authz.Principal)
    (generated : Authz.Generated) {known : Known} {action : Cedar.Spec.EntityUID} {key : Key} {values : Row}
    {query : ListQuery} {ext : Authz.ExternalResult} {commands : List (Authz.Issued × PostgresSql.Command)}
    (hplan : planCommands app.schema shape
      (Authz.step app.schema app.policies principal generated known.rows action key values query ext).issued
      = .ok commands) :
    ∀ i command, (i, command) ∈ commands → i.generated = generated := by
  intro i command hm
  have hi : i ∈ (Authz.step app.schema app.policies principal generated known.rows action key values
      query ext).issued := by
    rw [← planCommands_issued _ _ _ _ hplan]
    exact List.mem_map.mpr ⟨(i, command), hm, rfl⟩
  exact (Authz.step_authorized _ _ _ _ _ _ _ _ _ _ i hi).2.1

/-- The actual `process` (the reference path) depends on the driver only through its answers to the primary-key reads
    named by `Reads` and to the statements named by `Writes`. If two drivers have the same `read` on every
    core-generated primary-key read of a read authorized for the request's principal and generated values (`Reads`)
    and the same `write` on every core-generated statement of an operation that is not a read and is authorized for
    them (`Writes`), then `process` over one and `process` over the other are the same IO action:
    from every IO state they end alike — in the same response or in the same error, and in the same IO state.
    `process` does not call `Driver.external`, and nothing is required of it. No premise about termination. Not
    stated: how many statements a failed `process` issued before failing (`process_error_iff` states where it
    stopped), that the authorization is on the snapshot `process` was given (`Reads` and `Writes` ask for some state;
    the plan's operations are those of `handleRequest` on that snapshot by `prepare_model`, and
    `handleRequest_coherent` states their states), and what PostgreSQL does with a statement. -/
theorem process_agree (app : App) (shape : PostgresShape.Shape) (store : Store) (request : AuthenticatedRequest)
    (driver driver' : Driver)
    (hr : ∀ command, Reads app.schema app.policies request.principal request.generated command →
      driver.read command = driver'.read command)
    (hw : ∀ command, Writes app.schema app.policies request.principal request.generated command →
      driver.write command = driver'.write command) :
    process app shape store request driver = process app shape store request driver' := by
  funext w
  unfold process
  cases hp : prepare app shape store request with
  | error e => rfl
  | ok plan =>
    simp only []
    refine bind_congr_both (commands_agree app.schema driver driver' plan.commands (fun i command hm => ?_)) ?_
    · obtain ⟨hpr, ha, _, hc⟩ := prepare_sql_authorized app shape store request plan hp i command hm
      have hg := prepare_generated app shape store request plan hp i command hm
      exact ⟨fun table key hop => hr command ⟨i, hpr, hg, ha, ⟨table, key, hop⟩, hc⟩,
        fun hn => hw command ⟨i, hpr, hg, ha, hn, hc⟩⟩
    · intro _ _ _
      rfl

/-- The actual `runStaged` (the path the real startup uses) depends on the driver only through its answers to
    core-generated SELECTs of the acquisition, to the statements named by `Writes` and to the records named by
    `Sends`. If two drivers agree as `DriverAgree` states — the same `read` on every core-generated filtered SELECT
    and primary-key read, the same `write` on every core-generated statement of an operation that is not a read and is
    authorized for the principal and the generated values (`Writes`), the same `external` on every record for the
    principal and the generated values that is authorized (`Sends`) — then `runStaged` over one and `runStaged` over
    the other are the same IO action for every handler: from every IO state they end alike — in the same response or
    in the same error, and in the same IO state. No premise about termination or about the external DB: this covers a
    run that failed at any stage of any call as much as one that completed. Not stated: that the operation or record
    is authorized on the rows this run fetched or on the DB's state (`Writes` and `Sends` ask for authorization on some
    state; the record of a run, `StagedRun` / `StagedFailure`, holds for each call that its operations and records are
    those of `Authz.step` on the rows that call's `load` returned, and `StagedRun.sql` / `StagedRun.external` and
    `StagedFailure.sql` / `StagedFailure.external` state that each is authorized on the state it holds), that a SELECT
    of the acquisition is one this call needs, and what PostgreSQL and the outside do with what they are handed. -/
theorem runStaged_agree (app : App) (shape : PostgresShape.Shape) (driver driver' : Driver)
    (principal : Authz.Principal) (generated : Authz.Generated)
    (h : DriverAgree app.schema app.policies principal generated driver driver')
    (handler : Handler Http.Response) :
    runStaged app shape driver principal generated handler =
      runStaged app shape driver' principal generated handler := by
  induction handler with
  | pure a => rfl
  | call action key values query k ih =>
    funext w
    rw [runStaged, runStaged,
      PostgresMaterials.load_agree app.schema app.policies driver.read driver'.read h.read principal generated action
        key values query]
    refine bind_congr_at ?_
    intro known w₁ _
    cases hvs : PostgresShape.validateStore shape known.rows with
    | error e => rfl
    | ok u =>
      cases u
      cases hcov : Authz.coversStep app.schema app.policies known principal generated action key values query with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; rfl
      | true =>
        cases hfil : Authz.coversFilters app.schema known action key values query with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; rfl
        | true =>
          simp only [↓reduceIte]
          cases hp : planCommands app.schema shape
              (Authz.step app.schema app.policies principal generated known.rows action key values query .none).issued with
          | error e => rfl
          | ok commands =>
            simp only []
            have hsend : sendExternal driver
                (Authz.step app.schema app.policies principal generated known.rows action key values query
                  .none).external =
                sendExternal driver'
                  (Authz.step app.schema app.policies principal generated known.rows action key values query
                    .none).external :=
              sendExternal_agree driver driver' _ (fun e he => by
                obtain ⟨hpr, hg, _, _, _, _, ha⟩ := Authz.step_external _ _ _ _ _ _ _ _ _ _ e he
                exact h.external e ⟨hpr, hg, ha⟩)
            refine bind_congr_both (commands_agree app.schema driver driver' commands (fun i command hm => ?_)) ?_
            · obtain ⟨hpr, ha, _, hc⟩ := planned_authorized app shape principal generated hp i command hm
              have hg := planned_generated app shape principal generated hp i command hm
              exact ⟨fun table key hop => h.read command (.inr ⟨⟨table, key⟩, by rw [← hop]; exact hc⟩),
                fun hn => h.write command ⟨i, hpr, hg, ha, hn, hc⟩⟩
            · intro _ w₂ _
              refine bind_congr_both hsend ?_
              intro ext w₃ _
              exact congrFun (ih _) w₃

open Classical in
/-- The same driver, except that it refuses — without calling the given one — everything outside `Acquires`,
    `Writes` and `Sends` for `principal` and `generated`: `read` refuses every command that is not a core-generated
    SELECT of the acquisition (`PostgresMaterials.confined`), `write` every command that is not the statement of an
    authorized operation that is not a read (`Writes`), and `external` every record that is not an authorized record
    for the principal and the generated values (`Sends`). Used only to state `runStaged_confined` and
    `process_confined`; nothing executes it. -/
noncomputable def confinedDriver (schema : Authz.Schema) (policies : Cedar.Spec.Policies)
    (principal : Authz.Principal) (generated : Authz.Generated) (driver : Driver) : Driver where
  read := PostgresMaterials.confined schema driver.read
  write := fun command =>
    if Writes schema policies principal generated command then driver.write command else invalid
  external := fun e => if Sends schema policies principal generated e then driver.external e else invalid

theorem confinedDriver_agree (schema : Authz.Schema) (policies : Cedar.Spec.Policies)
    (principal : Authz.Principal) (generated : Authz.Generated) (driver : Driver) :
    DriverAgree schema policies principal generated driver
      (confinedDriver schema policies principal generated driver) where
  read := PostgresMaterials.confined_agree schema driver.read
  write := by
    intro command hc
    simp only [confinedDriver, hc, ↓reduceIte]
  external := by
    intro e he
    simp only [confinedDriver, he, ↓reduceIte]

/-- The actual `runStaged` never needs the driver for anything else, for any handler and on any path. Replacing the
    driver by the one that refuses, without calling the given driver, every `read` that is not a core-generated SELECT
    of the acquisition, every `write` outside `Writes` for the principal and the generated values, and every
    `external` on a record outside `Sends` for them (`confinedDriver`) changes nothing: `runStaged` is the same IO
    action, so a run that ended in an error ends in the same error and the same IO state over the refusing driver,
    and so does one that completed. This is an equality of IO actions and not a record of calls: it says that on no
    path, completed or failed, and for no handler does `runStaged` need the driver for a write outside `Writes` or a
    record outside `Sends`. (The refusal is the fixed error of this file, the one a failed matching also raises, so
    the equality alone does not exhibit each call.) -/
theorem runStaged_confined (app : App) (shape : PostgresShape.Shape) (driver : Driver) (principal : Authz.Principal)
    (generated : Authz.Generated) (handler : Handler Http.Response) :
    runStaged app shape driver principal generated handler =
      runStaged app shape (confinedDriver app.schema app.policies principal generated driver) principal generated
        handler :=
  runStaged_agree app shape driver _ principal generated
    (confinedDriver_agree app.schema app.policies principal generated driver) handler

/-- The same for the actual `process` of the reference path: over the refusing driver (`confinedDriver` for the
    request's principal and generated values) it is the same IO action. `confinedDriver` refuses reads outside
    `Acquires`, which is wider than `Reads`; the narrower dependence of `process` on `read` is `process_agree`. -/
theorem process_confined (app : App) (shape : PostgresShape.Shape) (store : Store) (request : AuthenticatedRequest)
    (driver : Driver) :
    process app shape store request driver =
      process app shape store request
        (confinedDriver app.schema app.policies request.principal request.generated driver) :=
  process_agree app shape store request driver _
    (fun command hc => by
      obtain ⟨i, _, _, _, ⟨table, key, hop⟩, hcmd⟩ := hc
      exact (confinedDriver_agree app.schema app.policies request.principal request.generated driver).read command
        (.inr ⟨⟨table, key⟩, by rw [← hop]; exact hcmd⟩))
    (confinedDriver_agree app.schema app.policies request.principal request.generated driver).write

/-- The text of every command of `Writes` is read by `PostgresSql.ReadUnreserved`
    (`PostgresSql.operation_readUnreserved`); the premise is only that the command is one of `Writes`. -/
theorem Writes.readUnreserved {schema : Authz.Schema} {policies : Cedar.Spec.Policies} {principal : Authz.Principal}
    {generated : Authz.Generated} {command : PostgresSql.Command}
    (h : Writes schema policies principal generated command) : PostgresSql.ReadUnreserved command.sql := by
  obtain ⟨i, _, _, _, _, hc⟩ := h
  exact PostgresSql.operation_readUnreserved _ _ _ hc

/-- The text of every command of `Reads` is read by `PostgresSql.ReadUnreserved`. -/
theorem Reads.readUnreserved {schema : Authz.Schema} {policies : Cedar.Spec.Policies} {principal : Authz.Principal}
    {generated : Authz.Generated} {command : PostgresSql.Command}
    (h : Reads schema policies principal generated command) : PostgresSql.ReadUnreserved command.sql := by
  obtain ⟨i, _, _, _, _, hc⟩ := h
  exact PostgresSql.operation_readUnreserved _ _ _ hc

/-- `runStaged_agree` with the commands named by their texts alone: if two drivers are the same IO action for `read`
    and for `write` on every command whose text is read by `PostgresSql.ReadUnreserved` (outside its quoted names no
    `.` other than one directly after a quoted name, and no name written directly after `"public".` is the name of
    one of nyxis's reserved tables), and for `external` on every record of `Sends`, then `runStaged` over one and over
    the other are the same IO action, for every handler. So the actual `runStaged`, whether it completes or fails,
    depends on `Driver.read` and `Driver.write` only through their answers to commands whose text is read this way.
    An equality of IO actions, not a record of calls: it does not say which commands a run handed over. Not stated:
    anything about the statements issued outside the driver's `read` and `write` (the transaction commands,
    `recordReceived`, the outbox's statements behind `Driver.external`), and PostgreSQL's reading of a text. -/
theorem runStaged_readUnreserved (app : App) (shape : PostgresShape.Shape) (driver driver' : Driver)
    (principal : Authz.Principal) (generated : Authz.Generated)
    (hr : ∀ command, PostgresSql.ReadUnreserved command.sql → driver.read command = driver'.read command)
    (hw : ∀ command, PostgresSql.ReadUnreserved command.sql → driver.write command = driver'.write command)
    (he : ∀ e, Sends app.schema app.policies principal generated e → driver.external e = driver'.external e)
    (handler : Handler Http.Response) :
    runStaged app shape driver principal generated handler =
      runStaged app shape driver' principal generated handler :=
  runStaged_agree app shape driver driver' principal generated
    ⟨fun command hc => hr command hc.readUnreserved, fun command hc => hw command hc.readUnreserved, he⟩ handler

/-- The same for the actual `process` of the reference path: it depends on `Driver.read` and `Driver.write` only at
    commands whose text is read by `PostgresSql.ReadUnreserved`. -/
theorem process_readUnreserved (app : App) (shape : PostgresShape.Shape) (store : Store)
    (request : AuthenticatedRequest) (driver driver' : Driver)
    (hr : ∀ command, PostgresSql.ReadUnreserved command.sql → driver.read command = driver'.read command)
    (hw : ∀ command, PostgresSql.ReadUnreserved command.sql → driver.write command = driver'.write command) :
    process app shape store request driver = process app shape store request driver' :=
  process_agree app shape store request driver driver' (fun command hc => hr command hc.readUnreserved)
    (fun command hc => hw command hc.readUnreserved)

/-- `driver_external_success` with its converse: `(driver conn external).external e` returns `result` at the state
    `w'` exactly when either the record's payload is an `async` call, the actual `Outbox.enqueue conn e` returned
    from `w` to `w'` and `result` is `none`, or the payload is not an `async` call and the actual
    `ExternalSend.send`, given the configuration, the record's generated request ID and the record's payload,
    returned `result` from `w` to `w'`. What the senders hand to curl and what the outside world does are not
    included. -/
theorem driver_external_ok_iff (conn : LeanPq.Handle) (external : ExternalSend.Config) (e : Authz.External)
    (result : Authz.ExternalResult) (w w' : Void IO.RealWorld) :
    (driver conn external).external e w = .ok result w' ↔
      (∃ destination method url body?, e.payload = .call destination method url body? .async ∧
          Outbox.enqueue conn e w = .ok () w' ∧ result = .none) ∨
      ((∀ destination method url body?, e.payload ≠ .call destination method url body? .async) ∧
          ExternalSend.send external e.generated.id e.payload w = .ok result w') := by
  refine ⟨driver_external_success conn external e result w w', ?_⟩
  rintro (⟨destination, method, url, body?, hp, henq, rfl⟩ | ⟨hne, hsend⟩)
  · simp only [driver, hp]
    rw [IOTrace.bind_of_ok henq]
    rfl
  · simp only [driver]
    rcases hp : e.payload with o | o | ⟨r, s, b⟩ | ⟨destination, method, url, body?, mode⟩
    · rw [hp] at hsend; exact hsend
    · rw [hp] at hsend; exact hsend
    · rw [hp] at hsend; exact hsend
    · cases mode with
      | sync timeout response => rw [hp] at hsend; exact hsend
      | async => exact absurd hp (hne _ _ _ _)

/-- `driver_external_error` with its converse: `(driver conn external).external e` ends with the error `err` at the
    state `w'` exactly when either the record's payload is an `async` call and the actual `Outbox.enqueue conn e`
    ended with `err` from `w` to `w'`, or the payload is not an `async` call and the actual `ExternalSend.send` with
    the same arguments ended with `err` from `w` to `w'`. -/
theorem driver_external_error_iff (conn : LeanPq.Handle) (external : ExternalSend.Config) (e : Authz.External)
    (err : IO.Error) (w w' : Void IO.RealWorld) :
    (driver conn external).external e w = .error err w' ↔
      (∃ destination method url body?, e.payload = .call destination method url body? .async ∧
          Outbox.enqueue conn e w = .error err w') ∨
      ((∀ destination method url body?, e.payload ≠ .call destination method url body? .async) ∧
          ExternalSend.send external e.generated.id e.payload w = .error err w') := by
  refine ⟨driver_external_error conn external e err w w', ?_⟩
  rintro (⟨destination, method, url, body?, hp, henq⟩ | ⟨hne, hsend⟩)
  · simp only [driver, hp]
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl henq)
  · simp only [driver]
    rcases hp : e.payload with o | o | ⟨r, s, b⟩ | ⟨destination, method, url, body?, mode⟩
    · rw [hp] at hsend; exact hsend
    · rw [hp] at hsend; exact hsend
    · rw [hp] at hsend; exact hsend
    · cases mode with
      | sync timeout response => rw [hp] at hsend; exact hsend
      | async => exact absurd hp (hne _ _ _ _)

/-- A normal termination of the actual `sendExternal`, as an equivalence: it returns `result` at the state `w'` exactly
    when either there is no record, `result` is `none` and the state is unchanged, or the one `Driver.external` call
    for the first record returned `result` from `w` to `w'`. No record after the first is touched. -/
theorem sendExternal_ok_iff (driver : Driver) (externals : List Authz.External) (result : Authz.ExternalResult)
    (w w' : Void IO.RealWorld) :
    sendExternal driver externals w = .ok result w' ↔
      (externals = [] ∧ result = .none ∧ w' = w) ∨
      ∃ x rest, externals = x :: rest ∧ driver.external x w = .ok result w' := by
  cases externals with
  | nil =>
    constructor
    · intro h
      change EST.Out.ok _ _ = EST.Out.ok _ _ at h
      cases h
      exact .inl ⟨rfl, rfl, rfl⟩
    · rintro (⟨_, rfl, rfl⟩ | ⟨x, rest, hx, _⟩)
      · rfl
      · cases hx
  | cons x rest =>
    constructor
    · intro h
      exact .inr ⟨x, rest, rfl, h⟩
    · rintro (⟨hx, _⟩ | ⟨x', rest', hx, h⟩)
      · cases hx
      · cases hx
        exact h

/-- `sendExternal_error` with its converse: the actual `sendExternal` ends with the error `err` at the state `w'`
    exactly when there is a record and the one `Driver.external` call for the first record ended with `err` from `w`
    to `w'`. -/
theorem sendExternal_error_iff (driver : Driver) (externals : List Authz.External) (err : IO.Error)
    (w w' : Void IO.RealWorld) :
    sendExternal driver externals w = .error err w' ↔
      ∃ x rest, externals = x :: rest ∧ driver.external x w = .error err w' := by
  refine ⟨sendExternal_error driver externals err w w', ?_⟩
  rintro ⟨x, rest, rfl, h⟩
  exact h

/-- One action call records at most one external effect: the list `Authz.step` builds, which `runStaged` passes to
    `sendExternal`, is empty or holds one record, whatever the schema, the policies and the inputs. -/
theorem step_external_length (schema : Authz.Schema) (policies : Cedar.Spec.Policies) (principal : Authz.Principal)
    (generated : Authz.Generated) (store : Store) (action : Cedar.Spec.EntityUID) (key : Key) (values : Row)
    (query : ListQuery) (external : Authz.ExternalResult) :
    (Authz.step schema policies principal generated store action key values query external).external.length ≤ 1 := by
  simp only [Authz.step]
  split
  · exact Nat.zero_le _
  · rename_i effect heff
    have hext : ∀ effect : Nyxis.Db.Effect,
        (Authz.externalStep schema policies principal generated store action effect key values
          external).external.length ≤ 1 := by
      intro effect
      unfold Authz.externalStep
      split
      · split
        · exact Nat.zero_le _
        · exact Nat.le_refl _
      · exact Nat.zero_le _
    split
    · exact Nat.zero_le _
    all_goals first
      | exact hext _
      | (rw [Authz.stepOp_external]; exact Nat.zero_le _)

/-- `sendExternal_ok_iff` for the list of one action call (`step_external_length`): the stage returns normally exactly
    when the call recorded nothing (the result is `none`, the state unchanged) or it recorded exactly one effect and
    the one `Driver.external` call for it returned. So every external record of a stage was passed to the driver. -/
theorem sendExternal_step_ok_iff (driver : Driver) (schema : Authz.Schema) (policies : Cedar.Spec.Policies)
    (principal : Authz.Principal) (generated : Authz.Generated) (store : Store) (action : Cedar.Spec.EntityUID)
    (key : Key) (values : Row) (query : ListQuery) (external result : Authz.ExternalResult)
    (w w' : Void IO.RealWorld) :
    sendExternal driver
        (Authz.step schema policies principal generated store action key values query external).external w
        = .ok result w' ↔
      ((Authz.step schema policies principal generated store action key values query external).external = [] ∧
        result = .none ∧ w' = w) ∨
      ∃ x, (Authz.step schema policies principal generated store action key values query external).external = [x] ∧
        driver.external x w = .ok result w' := by
  have hlen := step_external_length schema policies principal generated store action key values query external
  rw [sendExternal_ok_iff]
  constructor
  · rintro (h | ⟨x, rest, hx, h⟩)
    · exact .inl h
    · rw [hx] at hlen
      cases rest with
      | nil => exact .inr ⟨x, hx, h⟩
      | cons y ys => simp at hlen
  · rintro (h | ⟨x, hx, h⟩)
    · exact .inl h
    · exact .inr ⟨x, [], hx, h⟩

/-- `sendExternal_error_iff` for the list of one action call: the stage ends with an error exactly when the call
    recorded exactly one effect and the one `Driver.external` call for it ended with that error. -/
theorem sendExternal_step_error_iff (driver : Driver) (schema : Authz.Schema) (policies : Cedar.Spec.Policies)
    (principal : Authz.Principal) (generated : Authz.Generated) (store : Store) (action : Cedar.Spec.EntityUID)
    (key : Key) (values : Row) (query : ListQuery) (external : Authz.ExternalResult) (err : IO.Error)
    (w w' : Void IO.RealWorld) :
    sendExternal driver
        (Authz.step schema policies principal generated store action key values query external).external w
        = .error err w' ↔
      ∃ x, (Authz.step schema policies principal generated store action key values query external).external = [x] ∧
        driver.external x w = .error err w' := by
  have hlen := step_external_length schema policies principal generated store action key values query external
  rw [sendExternal_error_iff]
  constructor
  · rintro ⟨x, rest, hx, h⟩
    rw [hx] at hlen
    cases rest with
    | nil => exact ⟨x, hx, h⟩
    | cons y ys => simp at hlen
  · rintro ⟨x, hx, h⟩
    exact ⟨x, [], hx, h⟩

/-! ## The answers of the driver one run of the two interpreters depends on

`runStaged_agree` and `process_agree` are equalities of IO actions over two drivers that agree, from every IO state,
on every command and record of the kinds they name (`runStaged_agree`: `Acquires`, `Writes`, `Sends`;
`process_agree`: `Reads`, `Writes`). The statements below are about one
run and give a finite list for it (`IOTrace.Consults`): queries to the driver — a command for `read` or for
`write`, or an external-effect record for `external`, each paired with an IO state — each of one of those kinds,
such that the run is the same over every driver that returns, for each listed query, what the given driver returns.
They hold alike for a run that returned and for one that ended with an error. They are statements of dependence
and are not stated over `StagedRun` / `StagedFailure` / `Executes` / `ExecutesFailed`: nothing here says that the
listed queries are the driver calls those name. -/

/-- One query to a `Driver`: a command for `read`, a command for `write`, or an external-effect record for
    `external`, each with the IO state it is answered from. -/
inductive Call where
  | read (command : PostgresSql.Command) (w : Void IO.RealWorld)
  | write (command : PostgresSql.Command) (w : Void IO.RealWorld)
  | external (e : Authz.External) (w : Void IO.RealWorld)

/-- Two drivers answer one query alike: the second returns, for that command or record from that IO state, the
    result (or error) and the IO state the first returns, through the same field. -/
def Call.Same (driver driver' : Driver) : Call → Prop
  | .read command w => driver'.read command w = driver.read command w
  | .write command w => driver'.write command w = driver.write command w
  | .external e w => driver'.external e w = driver.external e w

/-- A property of a query by its kind: `R` of a command for `read`, `W` of a command for `write`, `S` of a record
    for `external`. The IO state is not looked at. -/
def Call.Holds (R W : PostgresSql.Command → Prop) (S : Authz.External → Prop) : Call → Prop
  | .read command _ => R command
  | .write command _ => W command
  | .external e _ => S e

private theorem read_consults {P : Call → Prop} (driver : Driver) (command : PostgresSql.Command)
    (w : Void IO.RealWorld) (h : P (.read command w)) :
    IOTrace.Consults Call.Same P (fun d => d.read command) driver w :=
  ⟨[.read command w], fun q hq => by rw [List.mem_singleton.mp hq]; exact h,
    fun _ hs => hs (.read command w) (List.mem_singleton.mpr rfl)⟩

private theorem write_consults {P : Call → Prop} (driver : Driver) (command : PostgresSql.Command)
    (w : Void IO.RealWorld) (h : P (.write command w)) :
    IOTrace.Consults Call.Same P (fun d => d.write command) driver w :=
  ⟨[.write command w], fun q hq => by rw [List.mem_singleton.mp hq]; exact h,
    fun _ hs => hs (.write command w) (List.mem_singleton.mpr rfl)⟩

private theorem sendExternal_consults {P : Call → Prop} (driver : Driver) (externals : List Authz.External)
    (w : Void IO.RealWorld) (h : ∀ e ∈ externals, P (.external e w)) :
    IOTrace.Consults Call.Same P (fun d => sendExternal d externals) driver w := by
  cases externals with
  | nil => exact IOTrace.Consults.const _
  | cons e rest =>
    exact ⟨[.external e w], fun q hq => by
        rw [List.mem_singleton.mp hq]; exact h e (List.mem_cons.mpr (.inl rfl)),
      fun _ hs => hs (.external e w) (List.mem_singleton.mpr rfl)⟩

private theorem commandStep_consults {P : Call → Prop} (schema : Authz.Schema) (driver : Driver)
    (issued : Authz.Issued) (command : PostgresSql.Command) (u : PUnit) (w : Void IO.RealWorld)
    (hr : ∀ table key, issued.op = .read table key → P (.read command w))
    (hw : (∀ table key, issued.op ≠ .read table key) → P (.write command w)) :
    IOTrace.Consults Call.Same P (fun d => commandStep schema d (issued, command) u) driver w := by
  unfold commandStep
  cases hop : issued.op with
  | read table key =>
    simp only [hop]
    exact IOTrace.Consults.bind (read_consults driver command w (hr table key hop))
      (fun _ _ _ => IOTrace.Consults.const _)
  | insert table key row =>
    simp only [hop]
    exact IOTrace.Consults.bind (write_consults driver command w (hw (fun _ _ hh => by rw [hop] at hh; cases hh)))
      (fun _ _ _ => IOTrace.Consults.const _)
  | update table key row =>
    simp only [hop]
    exact IOTrace.Consults.bind (write_consults driver command w (hw (fun _ _ hh => by rw [hop] at hh; cases hh)))
      (fun _ _ _ => IOTrace.Consults.const _)
  | delete table key =>
    simp only [hop]
    exact IOTrace.Consults.bind (write_consults driver command w (hw (fun _ _ hh => by rw [hop] at hh; cases hh)))
      (fun _ _ _ => IOTrace.Consults.const _)

private theorem commands_consults {R W : PostgresSql.Command → Prop} {S : Authz.External → Prop}
    (schema : Authz.Schema) (driver : Driver) (commands : List (Authz.Issued × PostgresSql.Command))
    (h : ∀ i command, (i, command) ∈ commands →
      (∀ table key, i.op = .read table key → R command) ∧ ((∀ table key, i.op ≠ .read table key) → W command))
    (w : Void IO.RealWorld) :
    IOTrace.Consults Call.Same (Call.Holds R W S) (fun d => forIn commands () (commandStep schema d)) driver w :=
  IOTrace.Consults.forIn commands
    (fun entry u w he => commandStep_consults schema driver entry.1 entry.2 u w
      (fun table key hop => (h entry.1 entry.2 he).1 table key hop)
      (fun hn => (h entry.1 entry.2 he).2 hn)) () w

/-- One run of the actual `process` (the reference path) depends on the driver through finitely many queries:
    for every driver and every IO state `w` there is a list of queries, each a command for `read` that is one of
    `Reads` or a command for `write` that is one of `Writes` (for the request's principal and generated values),
    paired with an IO state — and no query to `external` — such that over every driver that returns, for each
    listed query, what the given driver returns, `process` run from `w` ends alike: in the same response or the same
    error, and in the same IO state. No premise about termination. A statement of dependence. Not stated: that
    each listed query was needed, the order of the list, that the listed queries are the driver calls `Executes` /
    `ExecutesFailed` name for the run (`process_ok_iff` and `process_error_iff` describe a run by those), and what
    PostgreSQL does with a statement. -/
theorem process_consults (app : App) (shape : PostgresShape.Shape) (store : Store) (request : AuthenticatedRequest)
    (driver : Driver) (w : Void IO.RealWorld) :
    IOTrace.Consults Call.Same
      (Call.Holds (Reads app.schema app.policies request.principal request.generated)
        (Writes app.schema app.policies request.principal request.generated) (fun _ => False))
      (fun d => process app shape store request d) driver w := by
  unfold process
  cases hp : prepare app shape store request with
  | error e => exact IOTrace.Consults.const _
  | ok plan =>
    simp only []
    refine IOTrace.Consults.bind (commands_consults app.schema driver plan.commands (fun i command hm => ?_) w)
      (fun _ _ _ => IOTrace.Consults.const _)
    obtain ⟨hpr, ha, _, hc⟩ := prepare_sql_authorized app shape store request plan hp i command hm
    have hg := prepare_generated app shape store request plan hp i command hm
    exact ⟨fun table key hop => ⟨i, hpr, hg, ha, ⟨table, key, hop⟩, hc⟩, fun hn => ⟨i, hpr, hg, ha, hn, hc⟩⟩

/-- One run of the actual `runStaged` (the path the real startup uses) depends on the driver through finitely many
    queries. For every driver, every handler and every IO state `w` there is a list of queries, each paired with
    an IO state and each one of: a command for `read` that is a core-generated filtered SELECT or primary-key read
    (`PostgresMaterials.Acquires`; the primary-key reads of the replay are among these), a command for `write` that is one of `Writes`, or a record for `external` that
    is one of `Sends` (for the principal and the generated values) — such that over every driver that returns, for
    each listed query, what the given driver returns through the same field, `runStaged` run from `w` ends alike:
    in the same response or the same error, and in the same IO state. No premise about termination or about the
    external DB: the run may have completed or failed at any stage of any call. So the outcome of that one run is a
    function of the driver's answers to those finitely many queries. Unlike `runStaged_agree`, the other driver
    need not agree on a command or record outside the list, or on a listed one from another state. A statement of
    dependence. Not stated: that each listed query was needed, the order of the list and how the listed states
    follow one another, that the listed queries are the driver calls the records `StagedRun` / `StagedFailure`
    name for the run (`runStaged_ok_iff` and `runStaged_error_iff` describe a run by those), that an
    operation or record is authorized on the rows this run fetched (`Writes` and `Sends` ask for some state), and
    what PostgreSQL and the outside do with what they are handed. -/
theorem runStaged_consults (app : App) (shape : PostgresShape.Shape) (driver : Driver) (principal : Authz.Principal)
    (generated : Authz.Generated) (handler : Handler Http.Response) :
    ∀ w, IOTrace.Consults Call.Same
      (Call.Holds (PostgresMaterials.Acquires app.schema) (Writes app.schema app.policies principal generated)
        (Sends app.schema app.policies principal generated))
      (fun d => runStaged app shape d principal generated handler) driver w := by
  induction handler with
  | pure a => intro w; exact IOTrace.Consults.const (pure a)
  | call action key values query k ih =>
    intro w
    simp only [runStaged]
    refine IOTrace.Consults.bind
      ((PostgresMaterials.load_acquiring app.schema app.policies driver.read principal generated action key values
        query w).comap (same' := Call.Same) (fun d : Driver => d.read)
          (fun q : PostgresSql.Command × Void IO.RealWorld => Call.read q.1 q.2) (fun _ _ h => h) (fun _ h => h))
      (fun known w₁ _ => ?_)
    cases hvs : PostgresShape.validateStore shape known.rows with
    | error e => exact IOTrace.Consults.const _
    | ok u =>
      cases u
      simp only []
      cases hcov : Authz.coversStep app.schema app.policies known principal generated action key values query with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine IOTrace.Consults.bind (IOTrace.Consults.const _) (fun _ _ hr => ?_)
        change EST.Out.error _ _ = EST.Out.ok _ _ at hr
        cases hr
      | true =>
        simp only [↓reduceIte]
        cases hfil : Authz.coversFilters app.schema known action key values query with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine IOTrace.Consults.bind (IOTrace.Consults.const _) (fun _ _ hr => ?_)
          change EST.Out.error _ _ = EST.Out.ok _ _ at hr
          cases hr
        | true =>
          simp only [↓reduceIte]
          cases hp : planCommands app.schema shape
              (Authz.step app.schema app.policies principal generated known.rows action key values query .none).issued with
          | error e => exact IOTrace.Consults.const _
          | ok commands =>
            simp only []
            refine IOTrace.Consults.bind
              (commands_consults app.schema driver commands (fun i command hm => ?_) w₁) (fun _ w₂ _ => ?_)
            · obtain ⟨hpr, ha, _, hc⟩ := planned_authorized app shape principal generated hp i command hm
              have hg := planned_generated app shape principal generated hp i command hm
              exact ⟨fun table key hop => .inr ⟨⟨table, key⟩, by rw [← hop]; exact hc⟩,
                fun hn => ⟨i, hpr, hg, ha, hn, hc⟩⟩
            · refine IOTrace.Consults.bind (sendExternal_consults driver _ w₂ (fun e he => ?_))
                (fun ext w₃ _ => ih _ w₃)
              obtain ⟨hpr, hg, _, _, _, _, ha⟩ := Authz.step_external _ _ _ _ _ _ _ _ _ _ e he
              exact ⟨hpr, hg, ha⟩

/-- `runStaged_consults` with the commands named by their texts alone: every listed command for `read` or for
    `write` has a text read by `PostgresSql.ReadUnreserved` (outside its quoted names no `.` other than one directly
    after a quoted name, and no name written directly after `"public".` is the name of one of nyxis's reserved
    tables; `PostgresMaterials.Acquires.readUnreserved`, `Writes.readUnreserved`), and every listed record for
    `external` is one of `Sends`. So for one run of the actual `runStaged`, completed or failed, there is a finite
    list of commands with such a text and of such records, each paired with an IO state, and the driver's answers
    to them determine the run. Not stated: anything about the statements issued outside the driver's `read` and
    `write` (the transaction commands, `recordReceived`, the outbox's statements behind `Driver.external`), and
    PostgreSQL's reading of a text (the reading is that of `PostgresSql.lean`). -/
theorem runStaged_consults_readUnreserved (app : App) (shape : PostgresShape.Shape) (driver : Driver)
    (principal : Authz.Principal) (generated : Authz.Generated) (handler : Handler Http.Response)
    (w : Void IO.RealWorld) :
    IOTrace.Consults Call.Same
      (Call.Holds (fun command => PostgresSql.ReadUnreserved command.sql)
        (fun command => PostgresSql.ReadUnreserved command.sql) (Sends app.schema app.policies principal generated))
      (fun d => runStaged app shape d principal generated handler) driver w :=
  (runStaged_consults app shape driver principal generated handler w).mono (fun q h => by
    cases q with
    | read command w => exact PostgresMaterials.Acquires.readUnreserved h
    | write command w => exact Writes.readUnreserved h
    | external e w => exact h)

/-- The same for the actual `process` of the reference path: every listed command, for `read` or for `write`, has
    a text read by `PostgresSql.ReadUnreserved`, and no listed query is a query to `external`. -/
theorem process_consults_readUnreserved (app : App) (shape : PostgresShape.Shape) (store : Store)
    (request : AuthenticatedRequest) (driver : Driver) (w : Void IO.RealWorld) :
    IOTrace.Consults Call.Same
      (Call.Holds (fun command => PostgresSql.ReadUnreserved command.sql)
        (fun command => PostgresSql.ReadUnreserved command.sql) (fun _ => False))
      (fun d => process app shape store request d) driver w :=
  (process_consults app shape store request driver w).mono (fun q h => by
    cases q with
    | read command w => exact Reads.readUnreserved h
    | write command w => exact Writes.readUnreserved h
    | external e w => exact h)

/-! ## The texts of the commands the records of a run hold

`StagedRun`, `StagedFailure` and, for `process`, `Executes` / `ExecutesFailed` hold the commands of the replay as a
list. The theorems below state that every command of such a list has a text read by `PostgresSql.ReadUnreserved`.
That every `driver.read` and `driver.write` equation that `Executes` / `ExecutesFailed` hold (through `Checked` and
`Unchecked`) is on a command of the list they are given is `Executes.listed` / `ExecutesFailed.listed`, in the next
section; that the equations of `driver.read` and `driver.write` a whole record (`StagedRun`, `StagedFailure`) holds
are on commands of its list or, for a stage's fetch, of `PostgresMaterials.Acquires`, and its equations of
`driver.external` on external-effect records of its list, is `StagedRun.listed` / `StagedFailure.listed`, in the
section "The records of a staged run over relations in place of the driver". The SELECTs of each
stage's fetch are not in the list: a record holds them as an equation of `PostgresMaterials.load` (a normal stage:
`load … = .ok known w₁`, described by `PostgresMaterials.LoadTrace` through `PostgresMaterials.load_ok_iff`; the
`load` constructor of `StagedFailure` also holds `PostgresMaterials.LoadFailed` itself), and nothing in this section
is about them. -/

/-- Every command of the list a record of a normal staged run holds has a text read by `PostgresSql.ReadUnreserved`
    (`StagedRun.sql`, `PostgresSql.operation_readUnreserved`). The premise is only the record. Not stated:
    PostgreSQL's reading of a text. -/
theorem StagedRun.readUnreserved {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response} {knowns : List Known}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {exts : List Authz.ExternalResult} {response : Http.Response} {w w' : Void IO.RealWorld}
    (hs : StagedRun app shape driver principal generated h knowns commands externals exts response w w') :
    ∀ i command, (i, command) ∈ commands → PostgresSql.ReadUnreserved command.sql :=
  fun i command hm => PostgresSql.operation_readUnreserved _ _ _ (hs.sql i command hm).2.2.2

/-- The same for the list a record of a staged execution that ended with an error holds (`StagedFailure.sql`,
    `PostgresSql.operation_readUnreserved`). By the definition of `StagedFailure`, not by this statement, that list
    is the whole plan of each completed stage and of the stage that stopped while executing or sending. -/
theorem StagedFailure.readUnreserved {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {knowns : List Known} {exts : List Authz.ExternalResult} {e : IO.Error} {w w' : Void IO.RealWorld}
    (hs : StagedFailure app shape driver principal generated h knowns commands externals exts e w w') :
    ∀ i command, (i, command) ∈ commands → PostgresSql.ReadUnreserved command.sql :=
  fun i command hm => PostgresSql.operation_readUnreserved _ _ _ (hs.sql i command hm).2.2.2

/-- The same for the reference path: every command of a plan the actual `prepare` returned — the list over which
    `process_ok_iff` and `process_error_iff` state `Executes` and `ExecutesFailed` — has a text read by
    `PostgresSql.ReadUnreserved` (`prepare_sql_authorized`). -/
theorem prepare_readUnreserved (app : App) (shape : PostgresShape.Shape) (store : Store)
    (request : AuthenticatedRequest) (plan : Plan) (h : prepare app shape store request = .ok plan) :
    ∀ i command, (i, command) ∈ plan.commands → PostgresSql.ReadUnreserved command.sql :=
  fun i command hm =>
    PostgresSql.operation_readUnreserved _ _ _ (prepare_sql_authorized app shape store request plan h i command hm).2.2.2

/-! ## The trace predicates of a plan's execution over relations in place of the driver

`Checked`, `Unchecked`, `Executes` and `ExecutesFailed` describe the execution of a plan through equations of
`driver.read` and `driver.write`. Below, the same four predicates are written over two relations between a command, an
IO state and an outcome (`IOTrace.Answers`), one in place of `driver.read` and one in place of `driver.write`
(`CheckedOver`, `UncheckedOver`, `ExecutesOver`, `ExecutesFailedOver`); over the relations of the driver's own
equations (`IOTrace.Answers.of driver.read`, `IOTrace.Answers.of driver.write`) they are the predicates above. The
theorems state that a trace over the driver is a trace over those relations restricted to the one command the trace
is about (`Checked.listed`, `Unchecked.listed`) or to the commands of its list (`Executes.listed`,
`ExecutesFailed.listed`), and conversely: every equation of `driver.read` and `driver.write` the trace holds is on
such a command. These four predicates hold no equation of `driver.external`. `StagedRun` and `StagedFailure` are
written over relations in the next section: besides `Executes` / `ExecutesFailed` over the plan of each stage they
hold equations of `PostgresMaterials.load` applied to `driver.read` and of `sendExternal` applied to the driver, and
`StagedFailure` also holds `PostgresMaterials.LoadFailed` over `driver.read` (its `load` case) and one equation of
`driver.external` (its `send` case); nothing in this section is about those. -/

/-- `Checked` over relations `R` and `W` in place of `driver.read` and `driver.write`: where `Checked` holds
    `driver.read command w = .ok reader wm` this holds `R command w (.ok reader wm)`, and likewise `W` for
    `driver.write`. -/
def CheckedOver (schema : Authz.Schema) (R : IOTrace.Answers PostgresSql.Command PostgresResult.Reader)
    (W : IOTrace.Answers PostgresSql.Command PostgresWrite.Reader) (issued : Authz.Issued)
    (command : PostgresSql.Command) (w w' : Void IO.RealWorld) : Prop :=
  let expected := (issued.store.apply issued.op).2
  match issued.op with
  | .read _ _ => ∃ reader wm,
      R command w (.ok reader wm) ∧
      verifyRead schema issued.op expected reader wm = .ok () w'
  | _ => ∃ reader wm,
      W command w (.ok reader wm) ∧
      PostgresWrite.verify issued.op expected reader wm = .ok () w'

/-- `Unchecked` over relations `R` and `W` in place of `driver.read` and `driver.write`. -/
def UncheckedOver (schema : Authz.Schema) (R : IOTrace.Answers PostgresSql.Command PostgresResult.Reader)
    (W : IOTrace.Answers PostgresSql.Command PostgresWrite.Reader) (issued : Authz.Issued)
    (command : PostgresSql.Command) (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop :=
  let expected := (issued.store.apply issued.op).2
  match issued.op with
  | .read _ _ => R command w (.error e w') ∨ ∃ reader wm,
      R command w (.ok reader wm) ∧
      verifyRead schema issued.op expected reader wm = .error e w'
  | _ => W command w (.error e w') ∨ ∃ reader wm,
      W command w (.ok reader wm) ∧
      PostgresWrite.verify issued.op expected reader wm = .error e w'

/-- `Executes` over relations `R` and `W` in place of the driver, with `CheckedOver` where `Executes` has
    `Checked`. -/
inductive ExecutesOver (schema : Authz.Schema) (R : IOTrace.Answers PostgresSql.Command PostgresResult.Reader)
    (W : IOTrace.Answers PostgresSql.Command PostgresWrite.Reader) :
    List (Authz.Issued × PostgresSql.Command) → Void IO.RealWorld → Void IO.RealWorld → Prop where
  | nil (w) : ExecutesOver schema R W [] w w
  | cons {issued command commands w wm w'} :
      CheckedOver schema R W issued command w wm →
      ExecutesOver schema R W commands wm w' →
      ExecutesOver schema R W ((issued, command) :: commands) w w'

/-- `ExecutesFailed` over relations `R` and `W` in place of the driver, with `UncheckedOver` and `CheckedOver` where
    `ExecutesFailed` has `Unchecked` and `Checked`. -/
inductive ExecutesFailedOver (schema : Authz.Schema)
    (R : IOTrace.Answers PostgresSql.Command PostgresResult.Reader)
    (W : IOTrace.Answers PostgresSql.Command PostgresWrite.Reader) :
    List (Authz.Issued × PostgresSql.Command) → Void IO.RealWorld → IO.Error → Void IO.RealWorld → Prop where
  | here {issued command commands w e w'} :
      UncheckedOver schema R W issued command w e w' →
      ExecutesFailedOver schema R W ((issued, command) :: commands) w e w'
  | later {issued command commands w wm e w'} :
      CheckedOver schema R W issued command w wm →
      ExecutesFailedOver schema R W commands wm e w' →
      ExecutesFailedOver schema R W ((issued, command) :: commands) w e w'

private theorem checked_over {schema : Authz.Schema} {driver : Driver} {issued : Authz.Issued}
    {command : PostgresSql.Command} {w w' : Void IO.RealWorld} :
    Checked schema driver issued command w w' ↔
      CheckedOver schema (IOTrace.Answers.of driver.read) (IOTrace.Answers.of driver.write) issued command w w' := by
  cases hop : issued.op <;> simp only [Checked, CheckedOver, hop] <;> exact Iff.rfl

private theorem unchecked_over {schema : Authz.Schema} {driver : Driver} {issued : Authz.Issued}
    {command : PostgresSql.Command} {w w' : Void IO.RealWorld} {e : IO.Error} :
    Unchecked schema driver issued command w e w' ↔
      UncheckedOver schema (IOTrace.Answers.of driver.read) (IOTrace.Answers.of driver.write) issued command w e
        w' := by
  cases hop : issued.op <;> simp only [Unchecked, UncheckedOver, hop] <;> exact Iff.rfl

private theorem checkedOver_on {schema : Authz.Schema}
    {R : IOTrace.Answers PostgresSql.Command PostgresResult.Reader}
    {W : IOTrace.Answers PostgresSql.Command PostgresWrite.Reader} {P : PostgresSql.Command → Prop}
    {issued : Authz.Issued} {command : PostgresSql.Command} {w w' : Void IO.RealWorld} (hP : P command) :
    CheckedOver schema R W issued command w w' ↔ CheckedOver schema (R.on P) (W.on P) issued command w w' := by
  cases hop : issued.op <;> simp only [CheckedOver, hop]
  all_goals
    constructor
    · rintro ⟨reader, wm, hr, hv⟩
      exact ⟨reader, wm, ⟨hP, hr⟩, hv⟩
    · rintro ⟨reader, wm, hr, hv⟩
      exact ⟨reader, wm, hr.2, hv⟩

private theorem uncheckedOver_on {schema : Authz.Schema}
    {R : IOTrace.Answers PostgresSql.Command PostgresResult.Reader}
    {W : IOTrace.Answers PostgresSql.Command PostgresWrite.Reader} {P : PostgresSql.Command → Prop}
    {issued : Authz.Issued} {command : PostgresSql.Command} {w w' : Void IO.RealWorld} {e : IO.Error}
    (hP : P command) :
    UncheckedOver schema R W issued command w e w' ↔
      UncheckedOver schema (R.on P) (W.on P) issued command w e w' := by
  cases hop : issued.op <;> simp only [UncheckedOver, hop]
  all_goals
    constructor
    · rintro (hd | ⟨reader, wm, hr, hv⟩)
      · exact .inl ⟨hP, hd⟩
      · exact .inr ⟨reader, wm, ⟨hP, hr⟩, hv⟩
    · rintro (hd | ⟨reader, wm, hr, hv⟩)
      · exact .inl hd.2
      · exact .inr ⟨reader, wm, hr.2, hv⟩

private theorem executes_over {schema : Authz.Schema} {driver : Driver}
    {commands : List (Authz.Issued × PostgresSql.Command)} {w w' : Void IO.RealWorld} :
    Executes schema driver commands w w' ↔
      ExecutesOver schema (IOTrace.Answers.of driver.read) (IOTrace.Answers.of driver.write) commands w w' := by
  constructor
  · intro h
    induction h with
    | nil w => exact .nil w
    | cons hc _ ih => exact .cons (checked_over.mp hc) ih
  · intro h
    induction h with
    | nil w => exact .nil w
    | cons hc _ ih => exact .cons (checked_over.mpr hc) ih

private theorem executesFailed_over {schema : Authz.Schema} {driver : Driver}
    {commands : List (Authz.Issued × PostgresSql.Command)} {w w' : Void IO.RealWorld} {e : IO.Error} :
    ExecutesFailed schema driver commands w e w' ↔
      ExecutesFailedOver schema (IOTrace.Answers.of driver.read) (IOTrace.Answers.of driver.write) commands w e
        w' := by
  constructor
  · intro h
    induction h with
    | here hu => exact .here (unchecked_over.mp hu)
    | later hc _ ih => exact .later (checked_over.mp hc) ih
  · intro h
    induction h with
    | here hu => exact .here (unchecked_over.mpr hu)
    | later hc _ ih => exact .later (checked_over.mpr hc) ih

private theorem executesOver_on {schema : Authz.Schema}
    {R : IOTrace.Answers PostgresSql.Command PostgresResult.Reader}
    {W : IOTrace.Answers PostgresSql.Command PostgresWrite.Reader} {P : PostgresSql.Command → Prop}
    {commands : List (Authz.Issued × PostgresSql.Command)} {w w' : Void IO.RealWorld}
    (hP : ∀ p ∈ commands, P p.2) :
    ExecutesOver schema R W commands w w' ↔ ExecutesOver schema (R.on P) (W.on P) commands w w' := by
  constructor
  · intro h
    induction h with
    | nil w => exact .nil w
    | cons hc _ ih =>
      exact .cons ((checkedOver_on (hP _ (List.mem_cons.mpr (.inl rfl)))).mp hc)
        (ih (fun p hp => hP p (List.mem_cons.mpr (.inr hp))))
  · intro h
    induction h with
    | nil w => exact .nil w
    | cons hc _ ih =>
      exact .cons ((checkedOver_on (hP _ (List.mem_cons.mpr (.inl rfl)))).mpr hc)
        (ih (fun p hp => hP p (List.mem_cons.mpr (.inr hp))))

private theorem executesFailedOver_on {schema : Authz.Schema}
    {R : IOTrace.Answers PostgresSql.Command PostgresResult.Reader}
    {W : IOTrace.Answers PostgresSql.Command PostgresWrite.Reader} {P : PostgresSql.Command → Prop}
    {commands : List (Authz.Issued × PostgresSql.Command)} {w w' : Void IO.RealWorld} {e : IO.Error}
    (hP : ∀ p ∈ commands, P p.2) :
    ExecutesFailedOver schema R W commands w e w' ↔
      ExecutesFailedOver schema (R.on P) (W.on P) commands w e w' := by
  constructor
  · intro h
    induction h with
    | here hu => exact .here ((uncheckedOver_on (hP _ (List.mem_cons.mpr (.inl rfl)))).mp hu)
    | later hc _ ih =>
      exact .later ((checkedOver_on (hP _ (List.mem_cons.mpr (.inl rfl)))).mp hc)
        (ih (fun p hp => hP p (List.mem_cons.mpr (.inr hp))))
  · intro h
    induction h with
    | here hu => exact .here ((uncheckedOver_on (hP _ (List.mem_cons.mpr (.inl rfl)))).mpr hu)
    | later hc _ ih =>
      exact .later ((checkedOver_on (hP _ (List.mem_cons.mpr (.inl rfl)))).mpr hc)
        (ih (fun p hp => hP p (List.mem_cons.mpr (.inr hp))))

/-- A `Checked` over a driver is a `CheckedOver` over the relations of the driver's own equations restricted to any
    set of commands `P` that holds of the command, and conversely. So `Checked schema driver issued command w w'`
    holds exactly when it holds with the `driver.read command w = r` or `driver.write command w = r` it contains
    replaced by `P command ∧ driver.read command w = r` or `P command ∧ driver.write command w = r`. The premise is
    only `P command`. -/
theorem Checked.on {schema : Authz.Schema} {driver : Driver} {P : PostgresSql.Command → Prop}
    {issued : Authz.Issued} {command : PostgresSql.Command} {w w' : Void IO.RealWorld} (hP : P command) :
    Checked schema driver issued command w w' ↔
      CheckedOver schema ((IOTrace.Answers.of driver.read).on P) ((IOTrace.Answers.of driver.write).on P) issued
        command w w' :=
  checked_over.trans (checkedOver_on hP)

/-- The same for `Unchecked`. -/
theorem Unchecked.on {schema : Authz.Schema} {driver : Driver} {P : PostgresSql.Command → Prop}
    {issued : Authz.Issued} {command : PostgresSql.Command} {w w' : Void IO.RealWorld} {e : IO.Error}
    (hP : P command) :
    Unchecked schema driver issued command w e w' ↔
      UncheckedOver schema ((IOTrace.Answers.of driver.read).on P) ((IOTrace.Answers.of driver.write).on P) issued
        command w e w' :=
  unchecked_over.trans (uncheckedOver_on hP)

/-- The same for `Executes`, for any set of commands `P` that holds of every command of the list. -/
theorem Executes.on {schema : Authz.Schema} {driver : Driver} {P : PostgresSql.Command → Prop}
    {commands : List (Authz.Issued × PostgresSql.Command)} {w w' : Void IO.RealWorld}
    (hP : ∀ p ∈ commands, P p.2) :
    Executes schema driver commands w w' ↔
      ExecutesOver schema ((IOTrace.Answers.of driver.read).on P) ((IOTrace.Answers.of driver.write).on P) commands
        w w' :=
  executes_over.trans (executesOver_on hP)

/-- The same for `ExecutesFailed`, for any set of commands `P` that holds of every command of the list. -/
theorem ExecutesFailed.on {schema : Authz.Schema} {driver : Driver} {P : PostgresSql.Command → Prop}
    {commands : List (Authz.Issued × PostgresSql.Command)} {w w' : Void IO.RealWorld} {e : IO.Error}
    (hP : ∀ p ∈ commands, P p.2) :
    ExecutesFailed schema driver commands w e w' ↔
      ExecutesFailedOver schema ((IOTrace.Answers.of driver.read).on P) ((IOTrace.Answers.of driver.write).on P)
        commands w e w' :=
  executesFailed_over.trans (executesFailedOver_on hP)

/-- The equation of `driver.read` or `driver.write` that a `Checked` holds is on the one command it is given:
    `Checked` over the driver holds exactly when `CheckedOver` holds over the relations that relate a command, an IO
    state and an outcome exactly when the command is that one and `driver.read` (or `driver.write`) returns that outcome
    for it from that state. No premise. -/
theorem Checked.listed {schema : Authz.Schema} {driver : Driver} {issued : Authz.Issued}
    {command : PostgresSql.Command} {w w' : Void IO.RealWorld} :
    Checked schema driver issued command w w' ↔
      CheckedOver schema ((IOTrace.Answers.of driver.read).on (· = command))
        ((IOTrace.Answers.of driver.write).on (· = command)) issued command w w' :=
  Checked.on rfl

/-- The same for `Unchecked`: its equations of `driver.read` or `driver.write` are on the one command it is given.
    No premise. -/
theorem Unchecked.listed {schema : Authz.Schema} {driver : Driver} {issued : Authz.Issued}
    {command : PostgresSql.Command} {w w' : Void IO.RealWorld} {e : IO.Error} :
    Unchecked schema driver issued command w e w' ↔
      UncheckedOver schema ((IOTrace.Answers.of driver.read).on (· = command))
        ((IOTrace.Answers.of driver.write).on (· = command)) issued command w e w' :=
  Unchecked.on rfl

/-- Every equation of `driver.read` and `driver.write` that a trace `Executes` holds is on a command of its list:
    `Executes` over the driver holds exactly when `ExecutesOver` holds over the relations that relate a command, an
    IO state and an outcome exactly when the command is one of the list and `driver.read` (or `driver.write`) returns
    that outcome for it from that state. No premise. For `process` the list is the plan's (`process_ok_iff`), and
    the texts of its commands are read by `prepare_readUnreserved`. Not stated: anything about the text of a command,
    and what PostgreSQL does with it. -/
theorem Executes.listed {schema : Authz.Schema} {driver : Driver}
    {commands : List (Authz.Issued × PostgresSql.Command)} {w w' : Void IO.RealWorld} :
    Executes schema driver commands w w' ↔
      ExecutesOver schema
        ((IOTrace.Answers.of driver.read).on (fun command => ∃ issued, (issued, command) ∈ commands))
        ((IOTrace.Answers.of driver.write).on (fun command => ∃ issued, (issued, command) ∈ commands))
        commands w w' :=
  Executes.on (fun p hp => ⟨p.1, hp⟩)

/-- The same for `ExecutesFailed`: every equation of `driver.read` and `driver.write` it holds — for the commands
    that passed and for the one that did not — is on a command of its list. No premise. -/
theorem ExecutesFailed.listed {schema : Authz.Schema} {driver : Driver}
    {commands : List (Authz.Issued × PostgresSql.Command)} {w w' : Void IO.RealWorld} {e : IO.Error} :
    ExecutesFailed schema driver commands w e w' ↔
      ExecutesFailedOver schema
        ((IOTrace.Answers.of driver.read).on (fun command => ∃ issued, (issued, command) ∈ commands))
        ((IOTrace.Answers.of driver.write).on (fun command => ∃ issued, (issued, command) ∈ commands))
        commands w e w' :=
  ExecutesFailed.on (fun p hp => ⟨p.1, hp⟩)

/-! ## The records of a staged run over relations in place of the driver

`StagedRun` and `StagedFailure` describe a run of `runStaged` through equations of the three fields of the driver:
of `PostgresMaterials.load` applied to `driver.read` (the fetch of a stage; the `load` case of `StagedFailure` also
holds `PostgresMaterials.LoadFailed` over `driver.read`), of `driver.read` and `driver.write` through `Executes` /
`ExecutesFailed` (the plan of a stage), and of `driver.external` through `sendExternal` (the `send` case of
`StagedFailure` also holds one equation of `driver.external` itself). Below, the two records are written a second
time over four relations (`IOTrace.Answers`) and no driver (`StagedRunOver`, `StagedFailureOver`): `F` in place of
`driver.read` in the fetch, `R` and `W` in place of `driver.read` and `driver.write` in the execution of a plan, and
`X` in place of `driver.external`. They are definitions of their own, written beside the records; `runStaged`, the
records and their theorems are not changed. Where a record holds an equation of `load`, its form holds
`PostgresMaterials.LoadTraceOver` or `PostgresMaterials.LoadFailedOver` over `F`: this is not a replacement of an
equation of the driver by the relation at the same place, since `load` is a function applied to `driver.read`; it
rests on `PostgresMaterials.load_ok_iff_acquires` / `load_error_iff_acquires`, which state when the actual `load`
returns or fails by those two forms (and, for the `LoadFailed` of the `load` case, on
`PostgresMaterials.LoadFailed.acquires`). Where a record holds `Executes` / `ExecutesFailed`, its form holds
`ExecutesOver` / `ExecutesFailedOver` over `R` and `W`; where it holds an equation of `sendExternal`, its form holds
`SentOver` over `X`. The theorems state that a record over the driver holds exactly when its form holds over the
relations of the driver's own equations restricted to the commands of `PostgresMaterials.Acquires` (`F`), to the
commands of the record's list (`R`, `W`) and to the external-effect records of the record's list (`X`): every
equation of `driver.read` the record holds is on a command of `Acquires` or of its list, every equation of
`driver.write` on a command of its list, and every equation of `driver.external` on a record of its list
(`StagedRun.listed`, `StagedFailure.listed`). At the end, the actual `runStaged` is tied to the two forms
(`runStaged_ok_iff_listed`, `runStaged_error_iff_listed`). Not stated: which of the two restrictions an equation of
`driver.read` is under at a given place beyond what the forms themselves say (the fetch is over `F`, the plan over
`R`); anything about the text of a command (that is `StagedRun.readUnreserved`, `StagedFailure.readUnreserved` and
`PostgresMaterials.Acquires.readUnreserved`); that a command of the list is used at the stage whose plan holds it
(the restriction names the whole list); and what PostgreSQL or the outside does with a command or a record. -/

/-- `sendExternal` over a relation `X` in place of `driver.external`: with no record the outcome is the result
    `.none` at the same IO state; otherwise `X` relates the first record, the IO state and the outcome. Over the
    relation of the driver's own equations this is the equation `sendExternal driver externals w = r`
    (a private lemma below, by the definition of `sendExternal`; used in the proofs). -/
def SentOver (X : IOTrace.Answers Authz.External Authz.ExternalResult) (externals : List Authz.External)
    (w : Void IO.RealWorld) (r : EST.Out IO.Error IO.RealWorld Authz.ExternalResult) : Prop :=
  match externals with
  | [] => r = .ok .none w
  | x :: _ => X x w r

/-- `StagedRun` over relations in place of the driver: `F` in place of `driver.read` in the fetch of a stage
    (`PostgresMaterials.LoadTraceOver` where `StagedRun` has `load … driver.read … = .ok known w₁`), `R` and `W` in
    place of `driver.read` and `driver.write` in the execution of its plan (`ExecutesOver` where `StagedRun` has
    `Executes`), and `X` in place of `driver.external` (`SentOver` where `StagedRun` has the equation of
    `sendExternal`). By the definition, not by a theorem: the pure checks and the indices are those of
    `StagedRun`. -/
inductive StagedRunOver (app : App) (shape : PostgresShape.Shape) (F : PostgresMaterials.SelectAnswers)
    (R : IOTrace.Answers PostgresSql.Command PostgresResult.Reader)
    (W : IOTrace.Answers PostgresSql.Command PostgresWrite.Reader)
    (X : IOTrace.Answers Authz.External Authz.ExternalResult)
    (principal : Authz.Principal) (generated : Authz.Generated) :
    Handler Http.Response → List Known → List (Authz.Issued × PostgresSql.Command) → List Authz.External →
      List Authz.ExternalResult → Http.Response → Void IO.RealWorld → Void IO.RealWorld → Prop where
  | pure (a : Http.Response) (w : Void IO.RealWorld) :
      StagedRunOver app shape F R W X principal generated (.pure a) [] [] [] [] a w w
  | call {action : Cedar.Spec.EntityUID} {key : Key} {values : Row} {query : ListQuery}
      {k : Outcome → Handler Http.Response}
      {known : Known} {commands rest : List (Authz.Issued × PostgresSql.Command)} {knowns : List Known}
      {externals : List Authz.External} {ext : Authz.ExternalResult} {exts : List Authz.ExternalResult}
      {response : Http.Response} {w w₁ w₂ w₃ w' : Void IO.RealWorld} :
      PostgresMaterials.LoadTraceOver app.schema app.policies F principal generated action key values query w
        known w₁ →
      PostgresShape.validateStore shape known.rows = .ok () →
      Authz.coversStep app.schema app.policies known principal generated action key values query = true →
      Authz.coversFilters app.schema known action key values query = true →
      planCommands app.schema shape
        (Authz.step app.schema app.policies principal generated known.rows action key values query ext).issued
        = .ok commands →
      ExecutesOver app.schema R W commands w₁ w₂ →
      SentOver X
        (Authz.step app.schema app.policies principal generated known.rows action key values query ext).external w₂
        (.ok ext w₃) →
      StagedRunOver app shape F R W X principal generated
        (k (Authz.step app.schema app.policies principal generated known.rows action key values query ext).outcome)
        knowns rest externals exts response w₃ w' →
      StagedRunOver app shape F R W X principal generated (.call action key values query k) (known :: knowns)
        (commands ++ rest)
        ((Authz.step app.schema app.policies principal generated known.rows action key values query ext).external
          ++ externals)
        (ext :: exts) response w w'

/-- `StagedFailure` over relations in place of the driver, as `StagedRunOver` is of `StagedRun`. Its `load` case
    holds one `PostgresMaterials.LoadFailedOver` over `F` where the `load` case of `StagedFailure` holds two things,
    the failed equation of `load` and `PostgresMaterials.LoadFailed` (the actual `load` fails exactly when
    `LoadFailed` holds, `PostgresMaterials.load_error_iff_failed`). Its `send` case holds, over `X`, both things the
    `send` case of `StagedFailure` holds: the failed `SentOver` and that there was a first record to which `X`
    relates that error (the second follows from the first by the definition of `SentOver`, `.ok` and `.error`
    being distinct; it is kept because `StagedFailure` holds both). -/
inductive StagedFailureOver (app : App) (shape : PostgresShape.Shape) (F : PostgresMaterials.SelectAnswers)
    (R : IOTrace.Answers PostgresSql.Command PostgresResult.Reader)
    (W : IOTrace.Answers PostgresSql.Command PostgresWrite.Reader)
    (X : IOTrace.Answers Authz.External Authz.ExternalResult)
    (principal : Authz.Principal) (generated : Authz.Generated) :
    Handler Http.Response → List Known → List (Authz.Issued × PostgresSql.Command) → List Authz.External →
      List Authz.ExternalResult → IO.Error → Void IO.RealWorld → Void IO.RealWorld → Prop where
  | load {action : Cedar.Spec.EntityUID} {key : Key} {values : Row} {query : ListQuery}
      {k : Outcome → Handler Http.Response} {e : IO.Error} {w w' : Void IO.RealWorld} :
      PostgresMaterials.LoadFailedOver app.schema app.policies F principal generated action key values query
        w e w' →
      StagedFailureOver app shape F R W X principal generated (.call action key values query k) [] [] [] [] e w w'
  | check {action : Cedar.Spec.EntityUID} {key : Key} {values : Row} {query : ListQuery}
      {k : Outcome → Handler Http.Response} {known : Known} {w w' : Void IO.RealWorld} :
      PostgresMaterials.LoadTraceOver app.schema app.policies F principal generated action key values query w
        known w' →
      (PostgresShape.validateStore shape known.rows ≠ .ok () ∨
       Authz.coversStep app.schema app.policies known principal generated action key values query = false ∨
       Authz.coversFilters app.schema known action key values query = false ∨
       ∃ m, planCommands app.schema shape
         (Authz.step app.schema app.policies principal generated known.rows action key values query .none).issued
         = .error m) →
      StagedFailureOver app shape F R W X principal generated (.call action key values query k) [] [] [] []
        (IO.userError "PostgreSQL/model disagreement") w w'
  | execute {action : Cedar.Spec.EntityUID} {key : Key} {values : Row} {query : ListQuery}
      {k : Outcome → Handler Http.Response} {known : Known}
      {commands : List (Authz.Issued × PostgresSql.Command)} {e : IO.Error} {w w₁ w' : Void IO.RealWorld} :
      PostgresMaterials.LoadTraceOver app.schema app.policies F principal generated action key values query w
        known w₁ →
      PostgresShape.validateStore shape known.rows = .ok () →
      Authz.coversStep app.schema app.policies known principal generated action key values query = true →
      Authz.coversFilters app.schema known action key values query = true →
      planCommands app.schema shape
        (Authz.step app.schema app.policies principal generated known.rows action key values query .none).issued
        = .ok commands →
      ExecutesFailedOver app.schema R W commands w₁ e w' →
      StagedFailureOver app shape F R W X principal generated (.call action key values query k) [known] commands
        [] [] e w w'
  | send {action : Cedar.Spec.EntityUID} {key : Key} {values : Row} {query : ListQuery}
      {k : Outcome → Handler Http.Response} {known : Known}
      {commands : List (Authz.Issued × PostgresSql.Command)} {e : IO.Error} {w w₁ w₂ w' : Void IO.RealWorld} :
      PostgresMaterials.LoadTraceOver app.schema app.policies F principal generated action key values query w
        known w₁ →
      PostgresShape.validateStore shape known.rows = .ok () →
      Authz.coversStep app.schema app.policies known principal generated action key values query = true →
      Authz.coversFilters app.schema known action key values query = true →
      planCommands app.schema shape
        (Authz.step app.schema app.policies principal generated known.rows action key values query .none).issued
        = .ok commands →
      ExecutesOver app.schema R W commands w₁ w₂ →
      SentOver X
        (Authz.step app.schema app.policies principal generated known.rows action key values query .none).external w₂
        (.error e w') →
      (∃ x rest,
        (Authz.step app.schema app.policies principal generated known.rows action key values query .none).external
          = x :: rest ∧ X x w₂ (.error e w')) →
      StagedFailureOver app shape F R W X principal generated (.call action key values query k) [known] commands
        (Authz.step app.schema app.policies principal generated known.rows action key values query .none).external
        [] e w w'
  | next {action : Cedar.Spec.EntityUID} {key : Key} {values : Row} {query : ListQuery}
      {k : Outcome → Handler Http.Response}
      {known : Known} {commands rest : List (Authz.Issued × PostgresSql.Command)} {knowns : List Known}
      {externals : List Authz.External} {ext : Authz.ExternalResult} {exts : List Authz.ExternalResult}
      {e : IO.Error} {w w₁ w₂ w₃ w' : Void IO.RealWorld} :
      PostgresMaterials.LoadTraceOver app.schema app.policies F principal generated action key values query w
        known w₁ →
      PostgresShape.validateStore shape known.rows = .ok () →
      Authz.coversStep app.schema app.policies known principal generated action key values query = true →
      Authz.coversFilters app.schema known action key values query = true →
      planCommands app.schema shape
        (Authz.step app.schema app.policies principal generated known.rows action key values query ext).issued
        = .ok commands →
      ExecutesOver app.schema R W commands w₁ w₂ →
      SentOver X
        (Authz.step app.schema app.policies principal generated known.rows action key values query ext).external w₂
        (.ok ext w₃) →
      StagedFailureOver app shape F R W X principal generated
        (k (Authz.step app.schema app.policies principal generated known.rows action key values query ext).outcome)
        knowns rest externals exts e w₃ w' →
      StagedFailureOver app shape F R W X principal generated (.call action key values query k) (known :: knowns)
        (commands ++ rest)
        ((Authz.step app.schema app.policies principal generated known.rows action key values query ext).external
          ++ externals)
        (ext :: exts) e w w'

private theorem sendExternal_over {driver : Driver} {externals : List Authz.External} {w : Void IO.RealWorld}
    {r : EST.Out IO.Error IO.RealWorld Authz.ExternalResult} :
    sendExternal driver externals w = r ↔ SentOver (IOTrace.Answers.of driver.external) externals w r := by
  cases externals with
  | nil => exact eq_comm
  | cons x rest => exact Iff.rfl

private theorem sentOver_on {X : IOTrace.Answers Authz.External Authz.ExternalResult} {Q : Authz.External → Prop}
    {externals : List Authz.External} {w : Void IO.RealWorld}
    {r : EST.Out IO.Error IO.RealWorld Authz.ExternalResult} (hQ : ∀ x ∈ externals, Q x) :
    SentOver X externals w r ↔ SentOver (X.on Q) externals w r := by
  cases externals with
  | nil => exact Iff.rfl
  | cons x rest => exact ⟨fun h => ⟨hQ x (List.mem_cons.mpr (.inl rfl)), h⟩, fun h => h.2⟩

private theorem sent_on {driver : Driver} {Q : Authz.External → Prop} {externals : List Authz.External}
    {w : Void IO.RealWorld} {r : EST.Out IO.Error IO.RealWorld Authz.ExternalResult}
    (hQ : ∀ x ∈ externals, Q x) :
    sendExternal driver externals w = r ↔
      SentOver ((IOTrace.Answers.of driver.external).on Q) externals w r :=
  sendExternal_over.trans (sentOver_on hQ)

private theorem stagedRun_into {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {P : PostgresSql.Command → Prop} {Q : Authz.External → Prop}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response} {knowns : List Known}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {exts : List Authz.ExternalResult} {response : Http.Response} {w w' : Void IO.RealWorld}
    (hs : StagedRun app shape driver principal generated h knowns commands externals exts response w w') :
    (∀ p ∈ commands, P p.2) → (∀ x ∈ externals, Q x) →
      StagedRunOver app shape ((IOTrace.Answers.of driver.read).on (PostgresMaterials.Acquires app.schema))
        ((IOTrace.Answers.of driver.read).on P) ((IOTrace.Answers.of driver.write).on P)
        ((IOTrace.Answers.of driver.external).on Q) principal generated h knowns commands externals exts response
        w w' := by
  induction hs with
  | pure a w => exact fun _ _ => .pure a w
  | call hl hv hc hf hp he hx _ ih =>
    intro hP hQ
    exact .call ((PostgresMaterials.load_ok_iff_acquires _ _ _ _ _ _ _ _ _ _ _ _).mp hl) hv hc hf hp
      ((Executes.on (fun p hm => hP p (List.mem_append.mpr (.inl hm)))).mp he)
      ((sent_on (fun x hm => hQ x (List.mem_append.mpr (.inl hm)))).mp hx)
      (ih (fun p hm => hP p (List.mem_append.mpr (.inr hm))) (fun x hm => hQ x (List.mem_append.mpr (.inr hm))))

private theorem stagedRun_back {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {P : PostgresSql.Command → Prop} {Q : Authz.External → Prop}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response} {knowns : List Known}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {exts : List Authz.ExternalResult} {response : Http.Response} {w w' : Void IO.RealWorld}
    (hs : StagedRunOver app shape ((IOTrace.Answers.of driver.read).on (PostgresMaterials.Acquires app.schema))
      ((IOTrace.Answers.of driver.read).on P) ((IOTrace.Answers.of driver.write).on P)
      ((IOTrace.Answers.of driver.external).on Q) principal generated h knowns commands externals exts response
      w w') :
    (∀ p ∈ commands, P p.2) → (∀ x ∈ externals, Q x) →
      StagedRun app shape driver principal generated h knowns commands externals exts response w w' := by
  induction hs with
  | pure a w => exact fun _ _ => .pure a w
  | call hl hv hc hf hp he hx _ ih =>
    intro hP hQ
    exact .call ((PostgresMaterials.load_ok_iff_acquires _ _ _ _ _ _ _ _ _ _ _ _).mpr hl) hv hc hf hp
      ((Executes.on (fun p hm => hP p (List.mem_append.mpr (.inl hm)))).mpr he)
      ((sent_on (fun x hm => hQ x (List.mem_append.mpr (.inl hm)))).mpr hx)
      (ih (fun p hm => hP p (List.mem_append.mpr (.inr hm))) (fun x hm => hQ x (List.mem_append.mpr (.inr hm))))

private theorem stagedFailure_into {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {P : PostgresSql.Command → Prop} {Q : Authz.External → Prop}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response} {knowns : List Known}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {exts : List Authz.ExternalResult} {e : IO.Error} {w w' : Void IO.RealWorld}
    (hs : StagedFailure app shape driver principal generated h knowns commands externals exts e w w') :
    (∀ p ∈ commands, P p.2) → (∀ x ∈ externals, Q x) →
      StagedFailureOver app shape ((IOTrace.Answers.of driver.read).on (PostgresMaterials.Acquires app.schema))
        ((IOTrace.Answers.of driver.read).on P) ((IOTrace.Answers.of driver.write).on P)
        ((IOTrace.Answers.of driver.external).on Q) principal generated h knowns commands externals exts e
        w w' := by
  induction hs with
  | load hl _ =>
    exact fun _ _ => .load ((PostgresMaterials.load_error_iff_acquires _ _ _ _ _ _ _ _ _ _ _ _).mp hl)
  | check hl hc =>
    exact fun _ _ => .check ((PostgresMaterials.load_ok_iff_acquires _ _ _ _ _ _ _ _ _ _ _ _).mp hl) hc
  | execute hl hv hc hf hp he =>
    intro hP _
    exact .execute ((PostgresMaterials.load_ok_iff_acquires _ _ _ _ _ _ _ _ _ _ _ _).mp hl) hv hc hf hp
      ((ExecutesFailed.on hP).mp he)
  | send hl hv hc hf hp he hx hd =>
    intro hP hQ
    obtain ⟨x, rest, heq, hd⟩ := hd
    exact .send ((PostgresMaterials.load_ok_iff_acquires _ _ _ _ _ _ _ _ _ _ _ _).mp hl) hv hc hf hp
      ((Executes.on hP).mp he) ((sent_on hQ).mp hx)
      ⟨x, rest, heq, hQ x (by rw [heq]; exact List.mem_cons.mpr (.inl rfl)), hd⟩
  | next hl hv hc hf hp he hx _ ih =>
    intro hP hQ
    exact .next ((PostgresMaterials.load_ok_iff_acquires _ _ _ _ _ _ _ _ _ _ _ _).mp hl) hv hc hf hp
      ((Executes.on (fun p hm => hP p (List.mem_append.mpr (.inl hm)))).mp he)
      ((sent_on (fun x hm => hQ x (List.mem_append.mpr (.inl hm)))).mp hx)
      (ih (fun p hm => hP p (List.mem_append.mpr (.inr hm))) (fun x hm => hQ x (List.mem_append.mpr (.inr hm))))

private theorem stagedFailure_back {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {P : PostgresSql.Command → Prop} {Q : Authz.External → Prop}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response} {knowns : List Known}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {exts : List Authz.ExternalResult} {e : IO.Error} {w w' : Void IO.RealWorld}
    (hs : StagedFailureOver app shape
      ((IOTrace.Answers.of driver.read).on (PostgresMaterials.Acquires app.schema))
      ((IOTrace.Answers.of driver.read).on P) ((IOTrace.Answers.of driver.write).on P)
      ((IOTrace.Answers.of driver.external).on Q) principal generated h knowns commands externals exts e w w') :
    (∀ p ∈ commands, P p.2) → (∀ x ∈ externals, Q x) →
      StagedFailure app shape driver principal generated h knowns commands externals exts e w w' := by
  induction hs with
  | load hl =>
    exact fun _ _ => .load ((PostgresMaterials.load_error_iff_acquires _ _ _ _ _ _ _ _ _ _ _ _).mpr hl)
      (PostgresMaterials.LoadFailed.acquires.mpr hl)
  | check hl hc =>
    exact fun _ _ => .check ((PostgresMaterials.load_ok_iff_acquires _ _ _ _ _ _ _ _ _ _ _ _).mpr hl) hc
  | execute hl hv hc hf hp he =>
    intro hP _
    exact .execute ((PostgresMaterials.load_ok_iff_acquires _ _ _ _ _ _ _ _ _ _ _ _).mpr hl) hv hc hf hp
      ((ExecutesFailed.on hP).mpr he)
  | send hl hv hc hf hp he hx hd =>
    intro hP hQ
    obtain ⟨x, rest, heq, hd⟩ := hd
    exact .send ((PostgresMaterials.load_ok_iff_acquires _ _ _ _ _ _ _ _ _ _ _ _).mpr hl) hv hc hf hp
      ((Executes.on hP).mpr he) ((sent_on hQ).mpr hx) ⟨x, rest, heq, hd.2⟩
  | next hl hv hc hf hp he hx _ ih =>
    intro hP hQ
    exact .next ((PostgresMaterials.load_ok_iff_acquires _ _ _ _ _ _ _ _ _ _ _ _).mpr hl) hv hc hf hp
      ((Executes.on (fun p hm => hP p (List.mem_append.mpr (.inl hm)))).mpr he)
      ((sent_on (fun x hm => hQ x (List.mem_append.mpr (.inl hm)))).mpr hx)
      (ih (fun p hm => hP p (List.mem_append.mpr (.inr hm))) (fun x hm => hQ x (List.mem_append.mpr (.inr hm))))

/-- A record of a normal staged run over a driver is a `StagedRunOver` over the relations of the driver's own
    equations restricted — `driver.read` in the fetch of a stage to the commands of `PostgresMaterials.Acquires`,
    `driver.read` and `driver.write` in the execution of a plan to any set of commands `P` that holds of every
    command of the record's list, and `driver.external` to any set of external-effect records `Q` that holds of
    every record of the record's list — and conversely. The premises are only those two about `P` and `Q`. -/
theorem StagedRun.on {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {P : PostgresSql.Command → Prop} {Q : Authz.External → Prop}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response} {knowns : List Known}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {exts : List Authz.ExternalResult} {response : Http.Response} {w w' : Void IO.RealWorld}
    (hP : ∀ p ∈ commands, P p.2) (hQ : ∀ x ∈ externals, Q x) :
    StagedRun app shape driver principal generated h knowns commands externals exts response w w' ↔
      StagedRunOver app shape ((IOTrace.Answers.of driver.read).on (PostgresMaterials.Acquires app.schema))
        ((IOTrace.Answers.of driver.read).on P) ((IOTrace.Answers.of driver.write).on P)
        ((IOTrace.Answers.of driver.external).on Q) principal generated h knowns commands externals exts response
        w w' :=
  ⟨fun hs => stagedRun_into hs hP hQ, fun hs => stagedRun_back hs hP hQ⟩

/-- The same for a record of a staged execution that ended with an error. -/
theorem StagedFailure.on {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {P : PostgresSql.Command → Prop} {Q : Authz.External → Prop}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response} {knowns : List Known}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {exts : List Authz.ExternalResult} {e : IO.Error} {w w' : Void IO.RealWorld}
    (hP : ∀ p ∈ commands, P p.2) (hQ : ∀ x ∈ externals, Q x) :
    StagedFailure app shape driver principal generated h knowns commands externals exts e w w' ↔
      StagedFailureOver app shape ((IOTrace.Answers.of driver.read).on (PostgresMaterials.Acquires app.schema))
        ((IOTrace.Answers.of driver.read).on P) ((IOTrace.Answers.of driver.write).on P)
        ((IOTrace.Answers.of driver.external).on Q) principal generated h knowns commands externals exts e
        w w' :=
  ⟨fun hs => stagedFailure_into hs hP hQ, fun hs => stagedFailure_back hs hP hQ⟩

/-- Every equation of the driver that a record of a normal staged run holds is on a command of
    `PostgresMaterials.Acquires` (`driver.read` in the fetch of a stage: the record holds an equation of `load`
    applied to `driver.read`, and this is through `PostgresMaterials.load_ok_iff_acquires`), on a command of the
    record's list
    (`driver.read` and `driver.write` in the execution of a plan), or on an external-effect record of the record's
    list (`driver.external`): `StagedRun` over the driver holds exactly when `StagedRunOver` holds over the four
    relations that relate a query, an IO state and an outcome exactly when the query is of that set and the driver's
    field returns that outcome for it from that state. No premise. The form `StagedRunOver` takes no driver. Not
    stated: anything about the text of a command (`StagedRun.readUnreserved`,
    `PostgresMaterials.Acquires.readUnreserved`), at which stage a command or a record of the list is used, and what
    PostgreSQL or the outside does with it. -/
theorem StagedRun.listed {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response} {knowns : List Known}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {exts : List Authz.ExternalResult} {response : Http.Response} {w w' : Void IO.RealWorld} :
    StagedRun app shape driver principal generated h knowns commands externals exts response w w' ↔
      StagedRunOver app shape ((IOTrace.Answers.of driver.read).on (PostgresMaterials.Acquires app.schema))
        ((IOTrace.Answers.of driver.read).on (fun command => ∃ issued, (issued, command) ∈ commands))
        ((IOTrace.Answers.of driver.write).on (fun command => ∃ issued, (issued, command) ∈ commands))
        ((IOTrace.Answers.of driver.external).on (· ∈ externals))
        principal generated h knowns commands externals exts response w w' :=
  StagedRun.on (fun p hp => ⟨p.1, hp⟩) (fun _ hx => hx)

/-- The same for a record of a staged execution that ended with an error: every equation of the driver it holds —
    of the stages that completed and of the one that stopped, in its fetch, in its plan or in its send — is on a
    command of `PostgresMaterials.Acquires` (the fetch, through `PostgresMaterials.load_ok_iff_acquires`,
    `load_error_iff_acquires` and `LoadFailed.acquires`), on a command of the record's list (the plan) or on an
    external-effect record of the record's list. No premise. -/
theorem StagedFailure.listed {app : App} {shape : PostgresShape.Shape} {driver : Driver}
    {principal : Authz.Principal} {generated : Authz.Generated} {h : Handler Http.Response} {knowns : List Known}
    {commands : List (Authz.Issued × PostgresSql.Command)} {externals : List Authz.External}
    {exts : List Authz.ExternalResult} {e : IO.Error} {w w' : Void IO.RealWorld} :
    StagedFailure app shape driver principal generated h knowns commands externals exts e w w' ↔
      StagedFailureOver app shape ((IOTrace.Answers.of driver.read).on (PostgresMaterials.Acquires app.schema))
        ((IOTrace.Answers.of driver.read).on (fun command => ∃ issued, (issued, command) ∈ commands))
        ((IOTrace.Answers.of driver.write).on (fun command => ∃ issued, (issued, command) ∈ commands))
        ((IOTrace.Answers.of driver.external).on (· ∈ externals))
        principal generated h knowns commands externals exts e w w' :=
  StagedFailure.on (fun p hp => ⟨p.1, hp⟩) (fun _ hx => hx)

/-- The actual `runStaged` terminates normally with a response exactly when, for some lists, `StagedRunOver` holds
    over the driver's own equations restricted to the commands of `PostgresMaterials.Acquires`, to the commands of
    the list and to the external-effect records of the list: `runStaged_ok_iff` followed by `StagedRun.listed`. No
    premise. -/
theorem runStaged_ok_iff_listed (app : App) (shape : PostgresShape.Shape) (driver : Driver)
    (principal : Authz.Principal) (generated : Authz.Generated) (h : Handler Http.Response)
    (w w' : Void IO.RealWorld) (response : Http.Response) :
    runStaged app shape driver principal generated h w = .ok response w' ↔
      ∃ knowns commands externals exts,
        StagedRunOver app shape ((IOTrace.Answers.of driver.read).on (PostgresMaterials.Acquires app.schema))
          ((IOTrace.Answers.of driver.read).on (fun command => ∃ issued, (issued, command) ∈ commands))
          ((IOTrace.Answers.of driver.write).on (fun command => ∃ issued, (issued, command) ∈ commands))
          ((IOTrace.Answers.of driver.external).on (· ∈ externals))
          principal generated h knowns commands externals exts response w w' :=
  (runStaged_ok_iff app shape driver principal generated h w w' response).trans
    ⟨fun ⟨knowns, commands, externals, exts, hs⟩ => ⟨knowns, commands, externals, exts, StagedRun.listed.mp hs⟩,
      fun ⟨knowns, commands, externals, exts, hs⟩ => ⟨knowns, commands, externals, exts, StagedRun.listed.mpr hs⟩⟩

/-- The actual `runStaged` ends with an error exactly when, for some lists, `StagedFailureOver` holds over the
    driver's own equations restricted in the same way: `runStaged_error_iff` followed by `StagedFailure.listed`. No
    premise. -/
theorem runStaged_error_iff_listed (app : App) (shape : PostgresShape.Shape) (driver : Driver)
    (principal : Authz.Principal) (generated : Authz.Generated) (h : Handler Http.Response)
    (w w' : Void IO.RealWorld) (e : IO.Error) :
    runStaged app shape driver principal generated h w = .error e w' ↔
      ∃ knowns commands externals exts,
        StagedFailureOver app shape
          ((IOTrace.Answers.of driver.read).on (PostgresMaterials.Acquires app.schema))
          ((IOTrace.Answers.of driver.read).on (fun command => ∃ issued, (issued, command) ∈ commands))
          ((IOTrace.Answers.of driver.write).on (fun command => ∃ issued, (issued, command) ∈ commands))
          ((IOTrace.Answers.of driver.external).on (· ∈ externals))
          principal generated h knowns commands externals exts e w w' :=
  (runStaged_error_iff app shape driver principal generated h w w' e).trans
    ⟨fun ⟨knowns, commands, externals, exts, hs⟩ =>
        ⟨knowns, commands, externals, exts, StagedFailure.listed.mp hs⟩,
      fun ⟨knowns, commands, externals, exts, hs⟩ =>
        ⟨knowns, commands, externals, exts, StagedFailure.listed.mpr hs⟩⟩

/-! ## The notification's record over a relation in place of `Postgres.exec`, and the entry points' transactions with their command equations on the three texts

`receivedBody_ok_iff` and `receivedBody_error_iff` describe a run of the body of a notification's transaction through
equations of `Postgres.exec` on the connection, all on the record's statement. Below, the two right-hand sides are
written as separate definitions over a relation `X` between a statement (`Postgres.Statement`), an IO state and an
outcome, in place of `Postgres.exec conn` (`ReceivedBodyOver`, `ReceivedBodyErrorOver`); reading the tag and
`stagedBody` stay as they are. The `_listed` theorems state that a run of the actual `receivedBody` is described by
those forms over the relation of `exec`'s own equations (`Postgres.issued conn`) restricted to the statements whose
text is `recordText`, the text of `PostgresSql.recordReceived` (the same for every service and notification ID,
`PostgresSql.recordReceived_sql_eq`; it is the text whose names `PostgresSql.recordReceived_listed` reads — another
sense of "listed" than the restriction here); the `_on` theorems give the same for any set that holds of the statement
used. The text the forms pass to the relation is the one the definition of `receivedBody` passes to `Postgres.exec`,
so what a run did is the content of the two `_iff` theorems, and these add only that their `Postgres.exec` equations
are on that one text.

`StagedStopped`, `ReceivedStopped`, and the `_ok_iff` and `_error_iff` theorems of `handle` (directly, and inside
`Postgres.TransactionFailure` and `Postgres.RollbackAttempt`), `handleStaged` and `handleReceived` (through the two
predicates and through the equation of `Postgres.withTransaction` or `Postgres.withTransactionKeep` they hold), hold
equations of the production driver's `command`. `StagedStoppedOver` and
`ReceivedStoppedOver` are the two predicates over a relation in place of that `command` for each connection (they are
written with `Postgres.TransactionErrorOver` and `Postgres.KeepErrorOver`, whose definitions hold the same three
cases the predicates spell out). The `_listed` theorems of the three entry points state that a run of the actual
function is described with every such equation on one of the three texts of `Postgres.controlTexts`. The bodies
(`gated gate (stagedBody …)`, `gated gate (receivedBody …)`, collect followed by `process`) are the same arguments
on both sides: in these forms a
body appears through its own equation, which for `receivedBody` the theorems of the first paragraph describe, and no
single form holds the equations of a transaction and of the record together. Not written a second time: the one-way
statements of this file that spell out command equations of a transaction with literal texts
(`handle_cells_read_safety`, `handleStaged_success`, `handleReceived_success`, which also holds the record's
`Postgres.exec` equation, and, in `handleStaged_body_failed` and `handleReceived_body_failed`, the premises, and the
`Postgres.RollbackAttempt` of the conclusions, whose definition holds the literal `ROLLBACK`); `receivedBody_success` and `receivedBody_error`, whose conclusions are
the right-hand sides of `receivedBody_ok_iff` and `receivedBody_error_iff`; and the statements that hold
`StagedStopped` or `ReceivedStopped` as they are (`stagedStopped_of_error`, `stagedStopped_iff`, `handleStaged_error`,
`handleStaged_gateway`, `receivedStopped_of_error`, `receivedStopped_iff`, `handleReceived_error`,
`handleReceived_gateway`). `handle_ok_iff` keeps its literal texts. Nothing
here is about the parameters, about the statements the gate issues, about the statements a body issues through
`driver conn external` or
`PostgresLoad.driver conn`, about the status reads or `Postgres.connect`, or about what PostgreSQL does with a
statement. -/

/-- The text of the statement that records a notification — by the definition of `receivedBody`, not a theorem, the
    text it passes to `Postgres.exec` is `(PostgresSql.recordReceived service eventId).sql`, which is this text for
    every `service` and `eventId` (`PostgresSql.recordReceived_sql_eq`). -/
def recordText : String := (PostgresSql.recordReceived "" "").sql

/-- The set of statements whose text is `recordText`, whatever the parameters and the expected status. -/
def Recorded (statement : Postgres.Statement) : Prop := statement.1 = recordText

/-- The right-hand side of `receivedBody_ok_iff` over a relation `X` in place of `Postgres.exec conn`: where that
    holds `Postgres.exec conn sql parameters expected w = r`, this holds `X (sql, parameters, expected) w r`. -/
def ReceivedBodyOver (X : IOTrace.Answers Postgres.Statement LeanPq.Extern.PGresult) (app : App)
    (shape : PostgresShape.Shape) (external : ExternalSend.Config) (service eventId : String)
    (request : AuthenticatedRequest) (conn : LeanPq.Handle) (w : Void IO.RealWorld) (response : Http.Response)
    (w' : Void IO.RealWorld) : Prop :=
  ∃ result wx,
    X ((PostgresSql.recordReceived service eventId).sql, (PostgresSql.recordReceived service eventId).parameters,
      .commandOk) w (.ok result wx) ∧
    (((PostgresWrite.reader result).tag wx = .ok "INSERT 0 0" w' ∧ response = alreadyReceivedResponse) ∨
     (∃ wr, (PostgresWrite.reader result).tag wx = .ok "INSERT 0 1" wr ∧
      stagedBody app shape external request conn wr = .ok response w'))

/-- The right-hand side of `receivedBody_error_iff` over a relation `X` in place of `Postgres.exec conn`. -/
def ReceivedBodyErrorOver (X : IOTrace.Answers Postgres.Statement LeanPq.Extern.PGresult) (app : App)
    (shape : PostgresShape.Shape) (external : ExternalSend.Config) (service eventId : String)
    (request : AuthenticatedRequest) (conn : LeanPq.Handle) (w : Void IO.RealWorld) (e : IO.Error)
    (w' : Void IO.RealWorld) : Prop :=
  X ((PostgresSql.recordReceived service eventId).sql, (PostgresSql.recordReceived service eventId).parameters,
    .commandOk) w (.error e w') ∨
  ∃ result wx,
    X ((PostgresSql.recordReceived service eventId).sql, (PostgresSql.recordReceived service eventId).parameters,
      .commandOk) w (.ok result wx) ∧
    ((PostgresWrite.reader result).tag wx = .error e w' ∨
     (∃ tag, (PostgresWrite.reader result).tag wx = .ok tag w' ∧ tag ≠ "INSERT 0 0" ∧ tag ≠ "INSERT 0 1" ∧
        e = IO.userError "PostgreSQL/model disagreement") ∨
     (∃ wr, (PostgresWrite.reader result).tag wx = .ok "INSERT 0 1" wr ∧
        stagedBody app shape external request conn wr = .error e w'))

/-- The actual `receivedBody` returns exactly when `ReceivedBodyOver` holds over the relation of `exec`'s own
    equations on the connection restricted to any set of statements `Q` that holds of every statement with the text
    of this record: `receivedBody_ok_iff` with its `Postgres.exec conn sql parameters expected w = r` replaced by
    `Q (sql, parameters, expected) ∧ Postgres.exec conn sql parameters expected w = r`. -/
theorem receivedBody_ok_iff_on (app : App) (shape : PostgresShape.Shape) (external : ExternalSend.Config)
    (service eventId : String) (request : AuthenticatedRequest) (conn : LeanPq.Handle)
    (w w' : Void IO.RealWorld) (response : Http.Response) {Q : Postgres.Statement → Prop}
    (hq : ∀ parameters expected, Q ((PostgresSql.recordReceived service eventId).sql, parameters, expected)) :
    receivedBody app shape external service eventId request conn w = .ok response w' ↔
      ReceivedBodyOver ((Postgres.issued conn).on Q) app shape external service eventId request conn w response
        w' := by
  rw [receivedBody_ok_iff]
  unfold ReceivedBodyOver
  constructor
  · rintro ⟨result, wx, hx, h⟩
    exact ⟨result, wx, ⟨hq _ _, hx⟩, h⟩
  · rintro ⟨result, wx, hx, h⟩
    exact ⟨result, wx, hx.2, h⟩

/-- The same for a `receivedBody` that ended with an error (`receivedBody_error_iff`). -/
theorem receivedBody_error_iff_on (app : App) (shape : PostgresShape.Shape) (external : ExternalSend.Config)
    (service eventId : String) (request : AuthenticatedRequest) (conn : LeanPq.Handle)
    (w w' : Void IO.RealWorld) (e : IO.Error) {Q : Postgres.Statement → Prop}
    (hq : ∀ parameters expected, Q ((PostgresSql.recordReceived service eventId).sql, parameters, expected)) :
    receivedBody app shape external service eventId request conn w = .error e w' ↔
      ReceivedBodyErrorOver ((Postgres.issued conn).on Q) app shape external service eventId request conn w e
        w' := by
  rw [receivedBody_error_iff]
  unfold ReceivedBodyErrorOver
  constructor
  · rintro (hx | ⟨result, wx, hx, h⟩)
    · exact .inl ⟨hq _ _, hx⟩
    · exact .inr ⟨result, wx, ⟨hq _ _, hx⟩, h⟩
  · rintro (hx | ⟨result, wx, hx, h⟩)
    · exact .inl hx.2
    · exact .inr ⟨result, wx, hx.2, h⟩

/-- Every equation of `Postgres.exec` in the description of a `receivedBody` that returned (`receivedBody_ok_iff`)
    is on a statement whose text is `recordText`: the actual `receivedBody` returns exactly when `ReceivedBodyOver`
    holds over the relation that relates a statement, an IO state and an outcome exactly when the statement's text is
    `recordText` and `Postgres.exec` on that connection has that outcome for it from that state. No premise; the
    restriction holds because the text of `PostgresSql.recordReceived` does not depend on its arguments
    (`PostgresSql.recordReceived_sql_eq`). Not stated: anything about the parameters; anything about the statements
    `stagedBody` issues, whose equation is the same on both sides; what `Postgres.exec` does with a statement
    (`Postgres.exec_ok_iff`, `Postgres.exec_error_iff`); what PostgreSQL does with it. -/
theorem receivedBody_ok_iff_listed (app : App) (shape : PostgresShape.Shape) (external : ExternalSend.Config)
    (service eventId : String) (request : AuthenticatedRequest) (conn : LeanPq.Handle)
    (w w' : Void IO.RealWorld) (response : Http.Response) :
    receivedBody app shape external service eventId request conn w = .ok response w' ↔
      ReceivedBodyOver ((Postgres.issued conn).on Recorded) app shape external service eventId request conn w
        response w' :=
  receivedBody_ok_iff_on app shape external service eventId request conn w w' response
    (fun _ _ => (PostgresSql.recordReceived_sql_eq service eventId "" "").1)

/-- The same for a `receivedBody` that ended with an error (`receivedBody_error_iff`). No premise. The same things
    are not stated. -/
theorem receivedBody_error_iff_listed (app : App) (shape : PostgresShape.Shape) (external : ExternalSend.Config)
    (service eventId : String) (request : AuthenticatedRequest) (conn : LeanPq.Handle)
    (w w' : Void IO.RealWorld) (e : IO.Error) :
    receivedBody app shape external service eventId request conn w = .error e w' ↔
      ReceivedBodyErrorOver ((Postgres.issued conn).on Recorded) app shape external service eventId request conn w
        e w' :=
  receivedBody_error_iff_on app shape external service eventId request conn w w' e
    (fun _ _ => (PostgresSql.recordReceived_sql_eq service eventId "" "").1)

/-- `StagedStopped` over a relation `C conn` in place of `(Postgres.driver conn).command` for each connection;
    `st conn` is in the place of `(Postgres.driver conn).status`. Written with `Postgres.TransactionErrorOver`, whose
    definition is the three cases `StagedStopped` spells out after the connection opened. `Postgres.connect` and the
    body stay as they are. -/
def StagedStoppedOver (gate : Gate) (st : LeanPq.Handle → IO LeanPq.Extern.PGTransactionStatus)
    (C : LeanPq.Handle → IOTrace.Answers String String) (conninfo : String) (app : App)
    (shape : PostgresShape.Shape) (external : ExternalSend.Config) (request : AuthenticatedRequest)
    (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop :=
  Postgres.connect conninfo w = .error e w' ∨
  ∃ conn wc, Postgres.connect conninfo w = .ok conn wc ∧
    Postgres.TransactionErrorOver (st conn) (C conn) (gated gate (stagedBody app shape external request) conn) wc e w'

/-- `ReceivedStopped` over a relation `C conn` in place of `(Postgres.driver conn).command` for each connection, in
    the same way, with `Postgres.KeepErrorOver`. -/
def ReceivedStoppedOver (gate : Gate) (st : LeanPq.Handle → IO LeanPq.Extern.PGTransactionStatus)
    (C : LeanPq.Handle → IOTrace.Answers String String) (conninfo : String) (app : App)
    (shape : PostgresShape.Shape) (external : ExternalSend.Config) (service eventId : String)
    (request : AuthenticatedRequest) (w : Void IO.RealWorld) (e : IO.Error) (w' : Void IO.RealWorld) : Prop :=
  Postgres.connect conninfo w = .error e w' ∨
  ∃ conn wc, Postgres.connect conninfo w = .ok conn wc ∧
    Postgres.KeepErrorOver (st conn) (C conn) (fun response : Http.Response => response.status.isSuccess)
      (gated gate (receivedBody app shape external service eventId request) conn) wc e w'

/-- A `StagedStopped` is a `StagedStoppedOver` over, for each connection, the production driver's status reader and
    its own command equations restricted to any set of texts `P` that holds of the three command texts, and
    conversely: it holds exactly when it holds with every `(Postgres.driver conn).command sql w = r` it contains
    (those of `Postgres.TransactionFailure`, of the `Postgres.ControlFailed` inside it, and of the
    `Postgres.RollbackAttempt` and the `Postgres.ControlFailed` inside that) replaced by
    `P sql ∧ (Postgres.driver conn).command sql w = r`. -/
theorem StagedStopped.on {gate : Gate} {conninfo : String} {app : App} {shape : PostgresShape.Shape}
    {external : ExternalSend.Config} {request : AuthenticatedRequest} {w w' : Void IO.RealWorld} {e : IO.Error}
    {P : String → Prop} (hb : P "BEGIN ISOLATION LEVEL SERIALIZABLE") (hc : P "COMMIT") (hr : P "ROLLBACK") :
    StagedStopped gate conninfo app shape external request w e w' ↔
      StagedStoppedOver gate (fun conn => (Postgres.driver conn).status)
        (fun conn => (IOTrace.Answers.of (Postgres.driver conn).command).on P)
        conninfo app shape external request w e w' := by
  unfold StagedStopped StagedStoppedOver Postgres.TransactionErrorOver
  simp only [Postgres.TransactionFailure.on hb hc, Postgres.RollbackAttempt.on hr]

/-- The same for `ReceivedStopped` (the command equations of `Postgres.KeepFailure`, of the `Postgres.ControlFailed`
    inside it, and of the `Postgres.RollbackAttempt` and the `Postgres.ControlFailed` inside that). -/
theorem ReceivedStopped.on {gate : Gate} {conninfo : String} {app : App} {shape : PostgresShape.Shape}
    {external : ExternalSend.Config} {service eventId : String} {request : AuthenticatedRequest}
    {w w' : Void IO.RealWorld} {e : IO.Error}
    {P : String → Prop} (hb : P "BEGIN ISOLATION LEVEL SERIALIZABLE") (hc : P "COMMIT") (hr : P "ROLLBACK") :
    ReceivedStopped gate conninfo app shape external service eventId request w e w' ↔
      ReceivedStoppedOver gate (fun conn => (Postgres.driver conn).status)
        (fun conn => (IOTrace.Answers.of (Postgres.driver conn).command).on P)
        conninfo app shape external service eventId request w e w' := by
  unfold ReceivedStopped ReceivedStoppedOver Postgres.KeepErrorOver
  simp only [Postgres.KeepFailure.on hb hc hr, Postgres.RollbackAttempt.on hr]

/-- Every equation of the production driver's `command` a `StagedStopped` holds is on one of the three texts of
    `Postgres.controlTexts`: it holds exactly when `StagedStoppedOver` holds over, for each connection, the relation
    that relates a text, an IO state and an outcome exactly when the text is one of the three and the production
    driver's `command` on that connection returns that outcome for it from that state. No premise. Not stated:
    anything about the statements of the body, whose equation is the same on both sides; that each of the three texts
    was issued; what the production driver's `command` does with a text (`Postgres.driver_command_ok_iff`,
    `Postgres.driver_command_error_iff`); what PostgreSQL does with a command. -/
theorem StagedStopped.listed {gate : Gate} {conninfo : String} {app : App} {shape : PostgresShape.Shape}
    {external : ExternalSend.Config} {request : AuthenticatedRequest} {w w' : Void IO.RealWorld} {e : IO.Error} :
    StagedStopped gate conninfo app shape external request w e w' ↔
      StagedStoppedOver gate (fun conn => (Postgres.driver conn).status)
        (fun conn => (IOTrace.Answers.of (Postgres.driver conn).command).on (· ∈ Postgres.controlTexts))
        conninfo app shape external request w e w' :=
  StagedStopped.on (by simp [Postgres.controlTexts]) (by simp [Postgres.controlTexts])
    (by simp [Postgres.controlTexts])

/-- The same for `ReceivedStopped`. No premise. The same things are not stated; in particular nothing about the
    record's statement, which the body issues (`receivedBody_ok_iff_listed`, `receivedBody_error_iff_listed`). -/
theorem ReceivedStopped.listed {gate : Gate} {conninfo : String} {app : App} {shape : PostgresShape.Shape}
    {external : ExternalSend.Config} {service eventId : String} {request : AuthenticatedRequest}
    {w w' : Void IO.RealWorld} {e : IO.Error} :
    ReceivedStopped gate conninfo app shape external service eventId request w e w' ↔
      ReceivedStoppedOver gate (fun conn => (Postgres.driver conn).status)
        (fun conn => (IOTrace.Answers.of (Postgres.driver conn).command).on (· ∈ Postgres.controlTexts))
        conninfo app shape external service eventId request w e w' :=
  ReceivedStopped.on (by simp [Postgres.controlTexts]) (by simp [Postgres.controlTexts])
    (by simp [Postgres.controlTexts])

/-- `handleStaged_ok_iff` with every equation of the production driver's `command` on one of the three texts of
    `Postgres.controlTexts`: the actual `handleStaged` terminates normally with a response exactly when the
    model/shape consistency check succeeds and either the new connection opened and `Postgres.CommittedOver` holds
    for the body `gated gate (stagedBody …)` over the restricted relation of that connection
    (`Postgres.withTransaction_ok_iff_listed`), or the response is the fixed 502 and `StagedStoppedOver` holds over
    the restricted relations with an error for an external API response that did not match its declared type, or the
    response is `changedResponse` and `StagedStoppedOver` holds with an error for which `isChanged` holds
    (`StagedStopped.listed`). No premise. Not stated: anything about the statements of the gate or of `stagedBody`
    (`stagedBody_ok_iff`, `stagedBody_error_iff` and `runStaged_ok_iff_listed`, `runStaged_error_iff_listed` describe
    them through `driver conn external`), and what the theorems this one is composed of do not state. -/
theorem handleStaged_ok_iff_listed (gate : Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config) (request : AuthenticatedRequest) (w w' : Void IO.RealWorld)
    (response : Http.Response) :
    handleStaged gate conninfo app shape external request w = .ok response w' ↔
      PostgresShape.validateSchema shape app.schema = .ok () ∧
      ((∃ conn wc, Postgres.connect conninfo w = .ok conn wc ∧
          Postgres.CommittedOver (Postgres.driver conn).status
            ((IOTrace.Answers.of (Postgres.driver conn).command).on (· ∈ Postgres.controlTexts))
            (gated gate (stagedBody app shape external request) conn) wc response w') ∨
       (response = gatewayResponse ∧ ∃ e, CallSend.isInvalidResponse e = true ∧
         StagedStoppedOver gate (fun conn => (Postgres.driver conn).status)
           (fun conn => (IOTrace.Answers.of (Postgres.driver conn).command).on (· ∈ Postgres.controlTexts))
           conninfo app shape external request w e w') ∨
       (response = changedResponse ∧ ∃ e, isChanged e = true ∧
         StagedStoppedOver gate (fun conn => (Postgres.driver conn).status)
           (fun conn => (IOTrace.Answers.of (Postgres.driver conn).command).on (· ∈ Postgres.controlTexts))
           conninfo app shape external request w e w')) := by
  simp only [handleStaged_ok_iff, Postgres.withTransaction_ok_iff_listed, StagedStopped.listed]

/-- The same for a `handleStaged` that ended with an error (`handleStaged_error_iff`, `StagedStopped.listed`). No
    premise. -/
theorem handleStaged_error_iff_listed (gate : Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config) (request : AuthenticatedRequest) (w w' : Void IO.RealWorld) (e : IO.Error) :
    handleStaged gate conninfo app shape external request w = .error e w' ↔
      ((PostgresShape.validateSchema shape app.schema ≠ .ok () ∧
        e = IO.userError "PostgreSQL/model disagreement" ∧ w' = w) ∨
       (PostgresShape.validateSchema shape app.schema = .ok () ∧ CallSend.isInvalidResponse e = false ∧
        isChanged e = false ∧
        StagedStoppedOver gate (fun conn => (Postgres.driver conn).status)
          (fun conn => (IOTrace.Answers.of (Postgres.driver conn).command).on (· ∈ Postgres.controlTexts))
          conninfo app shape external request w e w')) := by
  simp only [handleStaged_error_iff, StagedStopped.listed]

/-- `handleReceived_ok_iff` with every equation of the production driver's `command` on one of the three texts of
    `Postgres.controlTexts`: the actual `handleReceived` terminates normally with a response exactly when the
    model/shape consistency check succeeds and either the new connection opened and `Postgres.KeptOver` holds for the
    body `gated gate (receivedBody …)`, kept only for a 2xx response, over the restricted relation of that connection
    (`Postgres.withTransactionKeep_ok_iff_listed`), or the response is the fixed 502 and `ReceivedStoppedOver` holds
    over the restricted relations with an error for an external API response that did not match its declared type, or
    the response is `changedResponse` and `ReceivedStoppedOver` holds with an error for which `isChanged` holds
    (`ReceivedStopped.listed`). No premise. Not stated: anything about the record's statement, which is inside the
    equation of `gated gate (receivedBody …)` these forms hold (split by `gated_ok_iff` / `gated_error_iff`;
    `receivedBody_ok_iff_listed`, `receivedBody_error_iff_listed`
    describe the equation of `receivedBody`; this theorem does not join them), about the statements of the gate or
    of `stagedBody`, and what the
    theorems this one is composed of do not state. -/
theorem handleReceived_ok_iff_listed (gate : Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config) (service eventId : String) (request : AuthenticatedRequest)
    (w w' : Void IO.RealWorld) (response : Http.Response) :
    handleReceived gate conninfo app shape external service eventId request w = .ok response w' ↔
      PostgresShape.validateSchema shape app.schema = .ok () ∧
      ((∃ conn wc, Postgres.connect conninfo w = .ok conn wc ∧
          Postgres.KeptOver (Postgres.driver conn).status
            ((IOTrace.Answers.of (Postgres.driver conn).command).on (· ∈ Postgres.controlTexts))
            (fun response : Http.Response => response.status.isSuccess)
            (gated gate (receivedBody app shape external service eventId request) conn) wc response w') ∨
       (response = gatewayResponse ∧ ∃ e, CallSend.isInvalidResponse e = true ∧
         ReceivedStoppedOver gate (fun conn => (Postgres.driver conn).status)
           (fun conn => (IOTrace.Answers.of (Postgres.driver conn).command).on (· ∈ Postgres.controlTexts))
           conninfo app shape external service eventId request w e w') ∨
       (response = changedResponse ∧ ∃ e, isChanged e = true ∧
         ReceivedStoppedOver gate (fun conn => (Postgres.driver conn).status)
           (fun conn => (IOTrace.Answers.of (Postgres.driver conn).command).on (· ∈ Postgres.controlTexts))
           conninfo app shape external service eventId request w e w')) := by
  simp only [handleReceived_ok_iff, Postgres.withTransactionKeep_ok_iff_listed, ReceivedStopped.listed]

/-- The same for a `handleReceived` that ended with an error (`handleReceived_error_iff`,
    `ReceivedStopped.listed`). No premise. -/
theorem handleReceived_error_iff_listed (gate : Gate) (conninfo : String) (app : App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config) (service eventId : String) (request : AuthenticatedRequest)
    (w w' : Void IO.RealWorld) (e : IO.Error) :
    handleReceived gate conninfo app shape external service eventId request w = .error e w' ↔
      ((PostgresShape.validateSchema shape app.schema ≠ .ok () ∧
        e = IO.userError "PostgreSQL/model disagreement" ∧ w' = w) ∨
       (PostgresShape.validateSchema shape app.schema = .ok () ∧ CallSend.isInvalidResponse e = false ∧
        isChanged e = false ∧
        ReceivedStoppedOver gate (fun conn => (Postgres.driver conn).status)
          (fun conn => (IOTrace.Answers.of (Postgres.driver conn).command).on (· ∈ Postgres.controlTexts))
          conninfo app shape external service eventId request w e w')) := by
  simp only [handleReceived_error_iff, ReceivedStopped.listed]

/-- The reference path: the actual `handle` terminates normally with a response exactly when the schema check passed,
    the new connection opened, and `Postgres.CommittedOver` holds, for the body collect followed by `process`, over
    the production driver's status reader and its own command equations restricted to the three texts of
    `Postgres.controlTexts` (`handle_valid`, `handle_invalid`, `PostgresLoad.withSnapshot_ok_iff_listed`). No
    premise. The body is one argument here; `handle_ok_iff` is the statement that opens it. Not stated: anything
    about the SELECTs of `collect` or the commands of `process`. -/
theorem handle_ok_iff_listed (conninfo : String) (app : App) (shape : PostgresShape.Shape)
    (request : AuthenticatedRequest) (w w' : Void IO.RealWorld) (response : Http.Response) :
    handle conninfo app shape request w = .ok response w' ↔
      PostgresShape.validateSchema shape app.schema = .ok () ∧
      ∃ conn wc, Postgres.connect conninfo w = .ok conn wc ∧
        Postgres.CommittedOver (Postgres.driver conn).status
          ((IOTrace.Answers.of (Postgres.driver conn).command).on (· ∈ Postgres.controlTexts))
          (PostgresLoad.collect app.schema (PostgresLoad.driver conn) >>= fun store =>
            process app shape store request (driver conn)) wc response w' := by
  cases hv : PostgresShape.validateSchema shape app.schema with
  | error reason =>
    rw [handle_invalid hv]
    constructor
    · intro h
      cases h
    · rintro ⟨h, -⟩
      cases h
  | ok u =>
    cases u
    rw [handle_valid hv, PostgresLoad.withSnapshot_ok_iff_listed]
    exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩

/-- The same for a `handle` that ended with an error: the schema check failed (the fixed error in the starting
    state), or it passed and the new connection did not open with that error, or it opened and
    `Postgres.TransactionErrorOver` holds for the same body over the same restricted relation (`handle_error_iff`,
    whose `Postgres.TransactionFailure` and `Postgres.RollbackAttempt` are the ones
    `Postgres.TransactionErrorOver` holds over the relation). No premise. -/
theorem handle_error_iff_listed (conninfo : String) (app : App) (shape : PostgresShape.Shape)
    (request : AuthenticatedRequest) (w w' : Void IO.RealWorld) (e : IO.Error) :
    handle conninfo app shape request w = .error e w' ↔
      (((∃ reason, PostgresShape.validateSchema shape app.schema = .error reason) ∧
          e = IO.userError "PostgreSQL/model disagreement" ∧ w' = w) ∨
       (PostgresShape.validateSchema shape app.schema = .ok () ∧
         (Postgres.connect conninfo w = .error e w' ∨
          ∃ conn wc, Postgres.connect conninfo w = .ok conn wc ∧
            Postgres.TransactionErrorOver (Postgres.driver conn).status
              ((IOTrace.Answers.of (Postgres.driver conn).command).on (· ∈ Postgres.controlTexts))
              (PostgresLoad.collect app.schema (PostgresLoad.driver conn) >>= fun store =>
                process app shape store request (driver conn)) wc e w'))) := by
  have hb : (· ∈ Postgres.controlTexts) "BEGIN ISOLATION LEVEL SERIALIZABLE" := by simp [Postgres.controlTexts]
  have hc : (· ∈ Postgres.controlTexts) "COMMIT" := by simp [Postgres.controlTexts]
  have hr : (· ∈ Postgres.controlTexts) "ROLLBACK" := by simp [Postgres.controlTexts]
  rw [handle_error_iff]
  unfold Postgres.TransactionErrorOver
  simp only [Postgres.TransactionFailure.on hb hc, Postgres.RollbackAttempt.on hr]

end Nyxis.Internal.PostgresRun
