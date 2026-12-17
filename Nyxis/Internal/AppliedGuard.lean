import Nyxis.Approved
import Nyxis.Internal.Migrate
import Nyxis.Internal.PostgresHttp
import Nyxis.Internal.Log

/-! A server serves only the sources it embeds (Assumption 1). The database reads and reference semantics are unproved;
`admit_changed`, `admit_checked_*` and `admit_unchecked_*` prove the decision control flow from concrete IO results;
`readiness_*` prove the readiness classification from concrete IO results;
`probe_result` and `wrap_ready` connect that classification and successful log computation to response construction;
`wrap_admit` proves continuation from the resulting IO state;
`wrap_changed` and `wrap_unavailable` prove the fixed-response branches after the decision returns;
`start_error` proves that every failed start is one of the three refusals after the history check, and `admit_ne_error`,
`readiness_ne_error` and `probe_ne_error` that the decision, the classification and the probe do not end with an error;
`start_ok_iff`, `start_error_iff`, `admit_ok_iff`, `readiness_ok_iff`, `probe_ok_iff` and `wrap_iff` state, from the
result of each actual function, which of its cases produced it (the reference operations appear as equations only).
The check reads only
nyxis's reserved table `_nyxis_applied` and the catalog entry of its name (`Migrate.checkCurrent`,
`Migrate.latestVersion`; the three statements of `Migrate.serverReads`, by their definitions; what PostgreSQL reads
for them is trusted), never a table of the sources.
The applied sources are the server's own when their recorded text parses (`Migrate.parse`, the build's parsers) to
exactly the declared schema and policies.

- At startup (`start`), the server refuses to start when the database's latest applied sources are other sources
  (older, newer, or differing only in the policies), when the database has no applied history, or when the applied
  history cannot be read. Only a database that cannot be connected to at all does not refuse the start: the sources are
  then checked before the first request that reaches the database.
- While running (`wrap`), before each request other than `GET /health` and `GET /health/ready` (OPTIONS is answered by the CORS layer outside),
  the server reads the latest applied version (when unchecked, the latest applied sources; nothing once it knows
  other sources were applied: `admit_changed`). When it is not the version the server checked, another set of
  sources has
  been applied: the request and every later one get the fixed 503 `applied sources changed` without calling the
  handler, the authorization layer or any other database operation (the server must be replaced by the new version).
  When the history cannot be read on a connection that opened, the request gets the fixed 503 `backend unavailable`.
  When no connection can be opened, the request continues to its own database work (which, if the database is still unreachable,
  fails there; not stated by a theorem).

- The readiness route `GET /health/ready` (`readiness`; no credential is read) answers the fixed classification of
  `Log.Readiness` and writes the same class to the log (`Log.Event.ready`): `ok` (200) when a connection opens and the
  latest applied sources are the server's own (and, once checked, the version it checked), `sources mismatch` (503)
  when the guard already knows that other sources were applied or the database has other sources or no applied
  history, and `database unreachable` (503) when no connection opens or the history cannot be read. It reads only
  `_nyxis_applied` and the catalog entry of its name (`Migrate.checkCurrent`) and does not change what the guard knows.

Inside each transaction (`pin`): `ApprovedServer.serve` passes `pin guard` as the gate (`PostgresRun.Gate`) of the
transaction of every request, received notification and scheduled-job run, so the first thing such a transaction does
after its checked `BEGIN` is the pin, on the transaction's connection (`PostgresRun.gated`; after `BEGIN` on the
same connection: `PostgresRun.handleStaged_success`, `handleReceived_success`, `handleStaged_body_failed`,
`handleReceived_body_failed`). The pin returns only when
the version it reads is the one the server checked (when unchecked: when the latest applied sources are the server's
own); otherwise it fails, with the fixed `changedError` (having recorded `changed` when its own read found other
sources), or with the error of a failed read, and the gated body ends with that error (`pin_ok_iff`, `pin_error_iff`;
`PostgresRun.gated_error_iff`).

- When the pin refused with `changedError` (a request or a received notification), the call (`handleStaged` /
  `handleReceived`, once its schema check passed) ends after one ROLLBACK attempt, without running the body, with the
  fixed response `PostgresRun.changedResponse`, the 503 `applied sources changed`, not with an error:
  `pin_request_changed`, `pin_received_changed` (the composition of `pin_error_iff` with
  `PostgresRun.handleStaged_gate_changed` / `handleReceived_gate_changed`). That response is the one `wrap` gives
  for the decision `changed`: `PostgresHttp.respond_changed_wire` (the two computations return the same status,
  headers and body bytes), and for the actual entry points the whole HTTP computation is that of `wrap`'s `changed`
  case, from the state after the ROLLBACK attempt: `pin_verified_changed` (`PostgresHttp.handleVerified` with the gate
  `pin guard`) and `pin_notified_changed` (`PostgresHttp.handleReceiving` with `handleReceived` behind `noting`), under
  the premises that the body read completed immediately and that authentication, `Generated.fresh`, `note`, the
  connection, the idle check and the checked `BEGIN` returned (and, for a notification, `Receive.verify` accepted).
  What the server library sends for the built response is not stated. The call ends with the error of a failed read as with any other failure (the fixed 503
  `backend unavailable` at the entry point), unless that error is one of the two fixed ones; that it is neither is not
  a theorem. The response is chosen from the exception value alone
  (`PostgresRun.isChanged`); that no other failure of a transaction carries the value
  `IO.userError "applied sources changed"` is not a theorem. `changedError_not_invalid` and
  `PostgresRun.invalidResponse_not_changed` say that the two fixed errors exclude each other.
- Scheduled jobs do not pass `wrap`; the pin is their only check; a job has no HTTP response, and a job run whose
  transaction the pin refused with `changedError` terminates normally with `PostgresRun.changedResponse`
  (`pin_request_changed`), which `Jobs.tick` discards as it discards every response and every failure.

Not stated by a theorem, trusted (PostgreSQL): that the pin's read and the
rest of the transaction see one snapshot, and how a transaction that overlaps a migration is ordered against it
(`docs/connection.md`). The outbox's internal loop is not pinned: the statements it issues name only `_nyxis_outbox`
(their definitions in `Outbox.lean`).
-/
namespace Nyxis.Internal.AppliedGuard
open Std.Async

/-- What the server knows about its sources in the database. -/
inductive Status where
  /-- Not checked yet (the database could not be connected to at startup). -/
  | unchecked
  /-- The latest applied sources were the server's own, applied as `version`. -/
  | checked (version : Nat)
  /-- Other sources have been applied (final: every later request gets the fixed 503; reference semantics, trusted:
      the `AppliedGuard.lean` inventory row). -/
  | changed
  deriving Repr, DecidableEq, Inhabited

/-- The guard of one running server. -/
structure Guard where
  conninfo : String
  declared : Approved
  status : IO.Ref Status

/-- Whether recorded sources are the declared ones: their text parses to exactly the declared schema and policies. -/
def own (declared : Approved) (recorded : Migrate.Sources) : Bool :=
  match Migrate.parse recorded with
  | .ok (schema, policies) => schema == declared.schema && policies == declared.policies
  | .error _ => false

/-- Startup: the database's latest applied sources must be the declared ones. Refuses to start (`Log.refuse`: a fixed class
    naming only the reason, never the connection or the sources) otherwise; starts unchecked only when no connection can be opened. -/
def start (conninfo : String) (declared : Approved) : IO Guard := do
  let status ← match ← (Postgres.connectQuietly conninfo).toBaseIO with
    | .error _ => pure Status.unchecked
    | .ok conn =>
      match ← (Migrate.checkCurrent conn (own declared)).toBaseIO with
      | .ok (.current version) => pure (Status.checked version)
      | .ok .noHistory => Log.refuse .noAppliedHistory
      | .ok (.other version) => Log.refuse (.sourcesMismatch version)
      | .error _ => Log.refuse .historyUnreadable
  return ⟨conninfo, declared, ← IO.mkRef status⟩

/-- A failed connection starts with an unchecked reference; reference allocation is left explicit. -/
theorem start_disconnected (conninfo : String) (declared : Approved)
    (w wc : Void IO.RealWorld) (error : IO.Error)
    (hc : Postgres.connectQuietly conninfo w = .error error wc) :
    start conninfo declared w =
      (do return ⟨conninfo, declared, ← IO.mkRef Status.unchecked⟩ : IO Guard) wc := by
  simp only [start, bind, instMonadEIO._aux_13, EST.bind]
  dsimp [liftM, monadLift, MonadLift.monadLift, BaseIO.toEIO, EIO.toBaseIO]
  rw [hc]
  rfl

/-- A matching history starts with the returned version; this does not prove reference allocation semantics. -/
theorem start_current (conninfo : String) (declared : Approved) (conn : LeanPq.Handle)
    (version : Nat) (w wc wl : Void IO.RealWorld)
    (hc : Postgres.connectQuietly conninfo w = .ok conn wc)
    (hl : Migrate.checkCurrent conn (own declared) wc = .ok (.current version) wl) :
    start conninfo declared w =
      (do return ⟨conninfo, declared, ← IO.mkRef (Status.checked version)⟩ : IO Guard) wl := by
  simp only [start, bind, instMonadEIO._aux_13, EST.bind]
  dsimp [liftM, monadLift, MonadLift.monadLift, BaseIO.toEIO, EIO.toBaseIO]
  rw [hc]
  dsimp [EST.bind, BaseIO.toEIO, EIO.toBaseIO]
  rw [hl]
  rfl

/-- The actual startup refuses this history result after `Log.emit` returns successfully. -/
theorem start_noHistory (conninfo : String) (declared : Approved) (conn : LeanPq.Handle)
    (w wc wl we : Void IO.RealWorld)
    (hc : Postgres.connectQuietly conninfo w = .ok conn wc)
    (hl : Migrate.checkCurrent conn (own declared) wc = .ok .noHistory wl)
    (he : Log.emit (.refused .noAppliedHistory) wl = .ok () we) :
    start conninfo declared w = .error (IO.userError (Log.Event.refused .noAppliedHistory).line) we := by
  simp only [start, bind, instMonadEIO._aux_13, EST.bind]
  dsimp [liftM, monadLift, MonadLift.monadLift, BaseIO.toEIO, EIO.toBaseIO]
  rw [hc]
  dsimp [EST.bind, BaseIO.toEIO, EIO.toBaseIO]
  rw [hl]
  simp only [Log.refuse, bind, instMonadEIO._aux_13, EST.bind, he]
  rfl

/-- The actual startup refuses this history result after `Log.emit` returns successfully. -/
theorem start_other (conninfo : String) (declared : Approved) (conn : LeanPq.Handle) (version : Nat)
    (w wc wl we : Void IO.RealWorld)
    (hc : Postgres.connectQuietly conninfo w = .ok conn wc)
    (hl : Migrate.checkCurrent conn (own declared) wc = .ok (.other version) wl)
    (he : Log.emit (.refused (.sourcesMismatch version)) wl = .ok () we) :
    start conninfo declared w = .error (IO.userError (Log.Event.refused (.sourcesMismatch version)).line) we := by
  simp only [start, bind, instMonadEIO._aux_13, EST.bind]
  dsimp [liftM, monadLift, MonadLift.monadLift, BaseIO.toEIO, EIO.toBaseIO]
  rw [hc]
  dsimp [EST.bind, BaseIO.toEIO, EIO.toBaseIO]
  rw [hl]
  simp only [Log.refuse, bind, instMonadEIO._aux_13, EST.bind, he]
  rfl

/-- The actual startup refuses this history result after `Log.emit` returns successfully. -/
theorem start_unavailable (conninfo : String) (declared : Approved) (conn : LeanPq.Handle) (error : IO.Error)
    (w wc wl we : Void IO.RealWorld)
    (hc : Postgres.connectQuietly conninfo w = .ok conn wc)
    (hl : Migrate.checkCurrent conn (own declared) wc = .error error wl)
    (he : Log.emit (.refused .historyUnreadable) wl = .ok () we) :
    start conninfo declared w = .error (IO.userError (Log.Event.refused .historyUnreadable).line) we := by
  simp only [start, bind, instMonadEIO._aux_13, EST.bind]
  dsimp [liftM, monadLift, MonadLift.monadLift, BaseIO.toEIO, EIO.toBaseIO]
  rw [hc]
  dsimp [EST.bind, BaseIO.toEIO, EIO.toBaseIO]
  rw [hl]
  simp only [Log.refuse, bind, instMonadEIO._aux_13, EST.bind, he]
  rfl

/-- Every failure of the actual `start` is a refusal: the connection opened, `Migrate.checkCurrent` ran on it from the
    state the opening left, and either it returned `noHistory`, or it returned `other version`, or it ended with an
    error (where it stopped: `Migrate.checkCurrent_error`); the error of `start` is then the fixed line of the refusal
    `noAppliedHistory`, `sourcesMismatch version` or `historyUnreadable`, and the only IO after the check is the one
    call of `Log.emit` for that refusal. A connection that did not open and a check that returned `current` do not
    fail the start: what remains then is the allocation of the reference, which does not end with an error
    (`IOTrace.baseIO_ne_error`). The error of a failed check is not part of the error of `start`. Says nothing about
    whether the line was delivered, nor that the answers of the check are the database's. -/
theorem start_error (conninfo : String) (declared : Approved) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : start conninfo declared w = .error e w') :
    ∃ conn wc wl, Postgres.connectQuietly conninfo w = .ok conn wc ∧
      ((Migrate.checkCurrent conn (own declared) wc = .ok .noHistory wl ∧
          e = IO.userError (Log.Event.refused .noAppliedHistory).line ∧
          Log.emit (.refused .noAppliedHistory) wl = .ok () w') ∨
        (∃ version, Migrate.checkCurrent conn (own declared) wc = .ok (.other version) wl ∧
          e = IO.userError (Log.Event.refused (.sourcesMismatch version)).line ∧
          Log.emit (.refused (.sourcesMismatch version)) wl = .ok () w') ∨
        (∃ error, Migrate.checkCurrent conn (own declared) wc = .error error wl ∧
          e = IO.userError (Log.Event.refused .historyUnreadable).line ∧
          Log.emit (.refused .historyUnreadable) wl = .ok () w')) := by
  cases hc : Postgres.connectQuietly conninfo w with
  | error error wc =>
    rw [start_disconnected conninfo declared w wc error hc] at h
    obtain ⟨_, _, _, hp⟩ := IOTrace.baseIO_bind_error h
    cases hp
  | ok conn wc =>
    cases hl : Migrate.checkCurrent conn (own declared) wc with
    | error error wl =>
      obtain ⟨we, he⟩ := Log.emit_success (.refused .historyUnreadable) wl
      rw [start_unavailable conninfo declared conn error w wc wl we hc hl he] at h
      cases h
      exact ⟨conn, wc, wl, rfl, .inr (.inr ⟨error, hl, rfl, he⟩)⟩
    | ok current wl =>
      cases current with
      | current version =>
        rw [start_current conninfo declared conn version w wc wl hc hl] at h
        obtain ⟨_, _, _, hp⟩ := IOTrace.baseIO_bind_error h
        cases hp
      | noHistory =>
        obtain ⟨we, he⟩ := Log.emit_success (.refused .noAppliedHistory) wl
        rw [start_noHistory conninfo declared conn w wc wl we hc hl he] at h
        cases h
        exact ⟨conn, wc, wl, rfl, .inl ⟨hl, rfl, he⟩⟩
      | other version =>
        obtain ⟨we, he⟩ := Log.emit_success (.refused (.sourcesMismatch version)) wl
        rw [start_other conninfo declared conn version w wc wl we hc hl he] at h
        cases h
        exact ⟨conn, wc, wl, rfl, .inr (.inl ⟨version, hl, rfl, he⟩)⟩

/-- What the guard decides for one request. -/
inductive Decision where
  /-- The request goes on. -/
  | admit
  /-- Other sources have been applied: the fixed 503 `applied sources changed`. -/
  | changed
  /-- The applied history cannot be read: the fixed 503 `backend unavailable`. -/
  | unavailable
  deriving Repr, DecidableEq

/-- Records that other sources have been applied (never undone). -/
private def latch (guard : Guard) : IO Decision := do
  guard.status.set .changed
  return .changed

/-- The decision for one request. Never fails. `changed` is final: a concurrent request that checked earlier never
    overwrites it (`IO.Ref.modify` keeps `changed`). -/
def admit (guard : Guard) : IO Decision := do
  match ← guard.status.get with
  | .changed => return .changed
  | .checked version =>
    let .ok conn ← (Postgres.connectQuietly guard.conninfo).toBaseIO | return .admit
    match ← (Migrate.latestVersion conn).toBaseIO with
    | .ok (some latest) => if latest == version then return .admit else latch guard
    | .ok none => latch guard
    | .error _ => return .unavailable
  | .unchecked =>
    let .ok conn ← (Postgres.connectQuietly guard.conninfo).toBaseIO | return .admit
    match ← (Migrate.checkCurrent conn (own guard.declared)).toBaseIO with
    | .ok (.current version) =>
      guard.status.modify fun s => if s == .changed then s else .checked version
      return if (← guard.status.get) == .changed then .changed else .admit
    | .ok _ => latch guard
    | .error _ => return .unavailable


/-- Once the reference read returns `changed`, admission returns `changed` immediately, with no further IO. -/
theorem admit_changed (guard : Guard) (w ws : Void IO.RealWorld)
    (hs : (guard.status.get : IO Status) w = .ok .changed ws) :
    admit guard w = .ok .changed ws := by
  simp only [admit, bind, instMonadEIO._aux_13, EST.bind, hs]
  rfl

/-- A checked guard admits when opening the connection fails; the request performs its own database work. -/
theorem admit_checked_disconnected (guard : Guard) (version : Nat)
    (w ws wc : Void IO.RealWorld) (error : IO.Error)
    (hs : (guard.status.get : IO Status) w = .ok (.checked version) ws)
    (hc : Postgres.connectQuietly guard.conninfo ws = .error error wc) :
    admit guard w = .ok .admit wc := by
  simp only [admit, bind, instMonadEIO._aux_13, EST.bind, hs]
  dsimp [liftM, monadLift, MonadLift.monadLift, BaseIO.toEIO, EIO.toBaseIO]
  rw [hc]
  rfl

/-- For a checked guard, a failed history read returns `unavailable`, preserving the resulting IO state. -/
theorem admit_checked_unavailable (guard : Guard) (version : Nat) (conn : LeanPq.Handle)
    (w ws wc wl : Void IO.RealWorld) (error : IO.Error)
    (hs : (guard.status.get : IO Status) w = .ok (.checked version) ws)
    (hc : Postgres.connectQuietly guard.conninfo ws = .ok conn wc)
    (hl : Migrate.latestVersion conn wc = .error error wl) :
    admit guard w = .ok .unavailable wl := by
  simp only [admit, bind, instMonadEIO._aux_13, EST.bind, hs]
  dsimp [liftM, monadLift, MonadLift.monadLift, BaseIO.toEIO, EIO.toBaseIO]
  rw [hc]
  dsimp [EST.bind, BaseIO.toEIO, EIO.toBaseIO]
  rw [hl]
  rfl

/-- The actual checked branch admits exactly on the recorded version; missing or different versions execute
    the reference write of `changed`. The result of that write is not assumed, and its external meaning is not proved. -/
theorem admit_checked_latest (guard : Guard) (version : Nat) (conn : LeanPq.Handle)
    (latest : Option Nat) (w ws wc wl : Void IO.RealWorld)
    (hs : (guard.status.get : IO Status) w = .ok (.checked version) ws)
    (hc : Postgres.connectQuietly guard.conninfo ws = .ok conn wc)
    (hl : Migrate.latestVersion conn wc = .ok latest wl) :
    admit guard w =
      if latest = some version then .ok .admit wl
      else (do guard.status.set .changed; return Decision.changed : IO Decision) wl := by
  simp only [admit, bind, instMonadEIO._aux_13, EST.bind, hs]
  dsimp [liftM, monadLift, MonadLift.monadLift, BaseIO.toEIO, EIO.toBaseIO]
  rw [hc]
  dsimp [EST.bind, BaseIO.toEIO, EIO.toBaseIO]
  rw [hl]
  cases latest with
  | none => rfl
  | some latest =>
    by_cases h : latest = version
    · subst latest; simp; rfl
    · simp [h, latch]; rfl

/-- An unchecked guard admits when opening the connection fails. -/
theorem admit_unchecked_disconnected (guard : Guard)
    (w ws wc : Void IO.RealWorld) (error : IO.Error)
    (hs : (guard.status.get : IO Status) w = .ok .unchecked ws)
    (hc : Postgres.connectQuietly guard.conninfo ws = .error error wc) :
    admit guard w = .ok .admit wc := by
  simp only [admit, bind, instMonadEIO._aux_13, EST.bind, hs]
  dsimp [liftM, monadLift, MonadLift.monadLift, BaseIO.toEIO, EIO.toBaseIO]
  rw [hc]
  rfl

/-- A failed current-sources check returns unavailable, without a status update. -/
theorem admit_unchecked_unavailable (guard : Guard) (conn : LeanPq.Handle)
    (w ws wc wl : Void IO.RealWorld) (error : IO.Error)
    (hs : (guard.status.get : IO Status) w = .ok .unchecked ws)
    (hc : Postgres.connectQuietly guard.conninfo ws = .ok conn wc)
    (hl : Migrate.checkCurrent conn (own guard.declared) wc = .error error wl) :
    admit guard w = .ok .unavailable wl := by
  simp only [admit, bind, instMonadEIO._aux_13, EST.bind, hs]
  dsimp [liftM, monadLift, MonadLift.monadLift, BaseIO.toEIO, EIO.toBaseIO]
  rw [hc]
  dsimp [EST.bind, BaseIO.toEIO, EIO.toBaseIO]
  rw [hl]
  rfl

/-- No history or other sources execute the changed write; its success is not assumed. -/
theorem admit_unchecked_mismatch (guard : Guard) (conn : LeanPq.Handle)
    (current : Migrate.Current) (hcurrent : ∀ version, current ≠ .current version)
    (w ws wc wl : Void IO.RealWorld)
    (hs : (guard.status.get : IO Status) w = .ok .unchecked ws)
    (hc : Postgres.connectQuietly guard.conninfo ws = .ok conn wc)
    (hl : Migrate.checkCurrent conn (own guard.declared) wc = .ok current wl) :
    admit guard w =
      (do guard.status.set .changed; return Decision.changed : IO Decision) wl := by
  simp only [admit, bind, instMonadEIO._aux_13, EST.bind, hs]
  dsimp [liftM, monadLift, MonadLift.monadLift, BaseIO.toEIO, EIO.toBaseIO]
  rw [hc]
  dsimp [EST.bind, BaseIO.toEIO, EIO.toBaseIO]
  rw [hl]
  cases current with
  | noHistory => rfl
  | other version => rfl
  | current version => exact False.elim (hcurrent version rfl)

/-- After a current-sources check and successful status modification, the final reference read decides admission.
    The IO premises do not assert atomicity or permanence of the changed status under concurrency. -/
theorem admit_unchecked_current (guard : Guard) (conn : LeanPq.Handle) (version : Nat)
    (status : Status) (w ws wc wl wm wr : Void IO.RealWorld)
    (hs : (guard.status.get : IO Status) w = .ok .unchecked ws)
    (hc : Postgres.connectQuietly guard.conninfo ws = .ok conn wc)
    (hl : Migrate.checkCurrent conn (own guard.declared) wc = .ok (.current version) wl)
    (hm : (guard.status.modify (fun s => if s == .changed then s else .checked version) : IO Unit)
      wl = .ok () wm)
    (hr : (guard.status.get : IO Status) wm = .ok status wr) :
    admit guard w = .ok (if status == .changed then .changed else .admit) wr := by
  simp only [admit, bind, instMonadEIO._aux_13, EST.bind, hs]
  dsimp [liftM, monadLift, MonadLift.monadLift, BaseIO.toEIO, EIO.toBaseIO]
  rw [hc]
  dsimp [EST.bind, BaseIO.toEIO, EIO.toBaseIO]
  rw [hl]
  change (match (guard.status.modify (fun s => if s == .changed then s else .checked version) : IO Unit) wl with
    | .ok _ wm => (do
        return if (← guard.status.get) == Status.changed then Decision.changed else .admit : IO Decision) wm
    | .error e wm => EST.Out.error e wm) = _
  rw [hm]
  simp only [bind, instMonadEIO._aux_13, EST.bind, hr]
  rfl

/-- The actual `latch` does not end with an error: its one reference write is an action of `BaseIO`. -/
private theorem latch_ne_error (guard : Guard) (w w' : Void IO.RealWorld) (e : IO.Error) :
    latch guard w ≠ .error e w' := by
  intro h
  unfold latch at h
  obtain ⟨_, _, _, h⟩ := IOTrace.baseIO_bind_error h
  cases h

/-- The actual `admit` does not end with an error, whatever the reference, the connection and the history read do:
    a connection that does not open and a history read that fails are results it branches on (`admit_*` above), and
    its reference reads and writes are actions of `BaseIO`. So the decision the wrapper branches on always exists
    when `admit` terminates. Says nothing about which decision it is, nor about termination. -/
theorem admit_ne_error (guard : Guard) (w w' : Void IO.RealWorld) (e : IO.Error) :
    admit guard w ≠ .error e w' := by
  intro h
  unfold admit at h
  obtain ⟨status, ws, _, h⟩ := IOTrace.baseIO_bind_error h
  cases status with
  | changed => cases h
  | checked version =>
    dsimp only at h
    obtain ⟨opened, wc, _, h⟩ := IOTrace.baseIO_bind_error h
    cases opened with
    | error _ => cases h
    | ok conn =>
      dsimp only at h
      obtain ⟨read, wl, _, h⟩ := IOTrace.baseIO_bind_error h
      cases read with
      | error _ => cases h
      | ok latest =>
        cases latest with
        | none => exact latch_ne_error guard wl w' e h
        | some latest =>
          dsimp only at h
          by_cases hv : (latest == version) = true
          · simp only [hv, ↓reduceIte] at h
            cases h
          · simp only [hv] at h
            exact latch_ne_error guard wl w' e h
  | unchecked =>
    dsimp only at h
    obtain ⟨opened, wc, _, h⟩ := IOTrace.baseIO_bind_error h
    cases opened with
    | error _ => cases h
    | ok conn =>
      dsimp only at h
      obtain ⟨read, wl, _, h⟩ := IOTrace.baseIO_bind_error h
      cases read with
      | error _ => cases h
      | ok current =>
        cases current with
        | noHistory => exact latch_ne_error guard wl w' e h
        | other version => exact latch_ne_error guard wl w' e h
        | current version =>
          dsimp only at h
          obtain ⟨_, wm, _, h⟩ := IOTrace.baseIO_bind_error h
          obtain ⟨_, _, _, h⟩ := IOTrace.baseIO_bind_error h
          cases h

/-- The fixed body of a server whose sources are no longer the applied ones: `PostgresRun.changedBody` (one definition,
    so that the answer of `wrap` and the answer to a request stopped by the gate cannot drift apart). -/
abbrev changedBody : String := PostgresRun.changedBody

/-- The fixed error of a transaction that found other applied sources than the server's: `PostgresRun.changedError`,
    the error `PostgresRun.handleStaged` / `handleReceived` turn into `PostgresRun.changedResponse`. -/
abbrev changedError : IO.Error := PostgresRun.changedError

/-- `changedError` is not the external-response error (`CallSend.invalidResponse`): `CallSend.isInvalidResponse` is
    false of it (`PostgresRun.changedError_not_invalid`). -/
theorem changedError_not_invalid : CallSend.isInvalidResponse changedError = false :=
  PostgresRun.changedError_not_invalid

/-- Records that other sources have been applied (never undone) and fails with the fixed error. -/
private def refuse (guard : Guard) : IO Unit := do
  guard.status.set .changed
  throw changedError

/-- The gate of a request's transaction (`PostgresRun.Gate`). It runs on the connection `conn` it is given (it opens
    none). With a checked version it reads the latest applied version (`Migrate.latestVersion`) and returns only when
    it is that version; with no checked version yet it reads the latest applied sources (`Migrate.checkCurrent`) and
    returns only when they are the server's own, recording the version; when it reads another version, no version,
    other sources or no history it records `changed` and fails with `changedError`; when the reference already
    holds `changed` (before its read, or when read again after recording the version) it fails with `changedError`
    (without a write when its first read returned `changed`; after the modification that records the version when
    the second read returns it); a failed read fails with that read's error. -/
def pin (guard : Guard) (conn : LeanPq.Handle) : IO Unit := do
  match ← guard.status.get with
  | .changed => throw changedError
  | .checked version =>
    match ← Migrate.latestVersion conn with
    | some latest => if latest == version then pure () else refuse guard
    | none => refuse guard
  | .unchecked =>
    match ← Migrate.checkCurrent conn (own guard.declared) with
    | .current version =>
      guard.status.modify fun s => if s == .changed then s else .checked version
      if (← guard.status.get) == .changed then throw changedError else pure ()
    | _ => refuse guard

/-- The path of the readiness route (unauthenticated; reads only the reserved table `_nyxis_applied` and the catalog
    entry of its name). -/
def readyPath : String := "/health/ready"

/-- The readiness of the server for the readiness route. Never fails (`readiness_ne_error`), and does not write the
    guard's reference (no case of `Classified` holds a write of it; what its statements do in PostgreSQL is not
    stated): it opens at most one connection (none when the guard's status is `changed`, `readiness_changed`) and
    reads only `_nyxis_applied` and the catalog entry of its name (`Migrate.checkCurrent`). -/
def readiness (guard : Guard) : IO Log.Readiness := do
  if (← guard.status.get) == .changed then return .sourcesMismatch
  let .ok conn ← (Postgres.connectQuietly guard.conninfo).toBaseIO | return .databaseUnreachable
  match ← (Migrate.checkCurrent conn (own guard.declared)).toBaseIO with
  | .error _ => return .databaseUnreachable
  | .ok (.current version) =>
    match ← guard.status.get with
    | .checked checked => return if checked == version then .ok else .sourcesMismatch
    | .unchecked => return .ok
    | .changed => return .sourcesMismatch
  | .ok _ => return .sourcesMismatch

/-- A changed reference short-circuits readiness before any connection is opened. -/
theorem readiness_changed (guard : Guard) (w ws : Void IO.RealWorld)
    (hs : (guard.status.get : IO Status) w = .ok .changed ws) :
    readiness guard w = .ok .sourcesMismatch ws := by
  simp only [readiness, bind, instMonadEIO._aux_13, EST.bind, hs]
  rfl

/-- A failed connection is classified as unreachable after a non-changed reference read. -/
theorem readiness_disconnected (guard : Guard) (status : Status) (hn : status ≠ .changed)
    (w ws wc : Void IO.RealWorld) (error : IO.Error)
    (hs : (guard.status.get : IO Status) w = .ok status ws)
    (hc : Postgres.connectQuietly guard.conninfo ws = .error error wc) :
    readiness guard w = .ok .databaseUnreachable wc := by
  simp only [readiness, bind, instMonadEIO._aux_13, EST.bind, hs]
  simp only [beq_iff_eq, hn, ↓reduceIte]
  dsimp [EST.bind, liftM, monadLift, MonadLift.monadLift, BaseIO.toEIO, EIO.toBaseIO]
  rw [hc]
  rfl

/-- A failed history read is classified as unreachable, without a reference update. -/
theorem readiness_unavailable (guard : Guard) (status : Status) (hn : status ≠ .changed)
    (conn : LeanPq.Handle) (w ws wc wl : Void IO.RealWorld) (error : IO.Error)
    (hs : (guard.status.get : IO Status) w = .ok status ws)
    (hc : Postgres.connectQuietly guard.conninfo ws = .ok conn wc)
    (hl : Migrate.checkCurrent conn (own guard.declared) wc = .error error wl) :
    readiness guard w = .ok .databaseUnreachable wl := by
  simp only [readiness, bind, instMonadEIO._aux_13, EST.bind, hs]
  simp only [beq_iff_eq, hn, ↓reduceIte]
  dsimp [EST.bind, liftM, monadLift, MonadLift.monadLift, BaseIO.toEIO, EIO.toBaseIO]
  rw [hc]
  dsimp [EST.bind, BaseIO.toEIO, EIO.toBaseIO]
  rw [hl]
  rfl

/-- Missing history and other sources are mismatches; no second reference read follows. -/
theorem readiness_mismatch (guard : Guard) (status : Status) (hn : status ≠ .changed)
    (conn : LeanPq.Handle) (current : Migrate.Current)
    (hcurrent : ∀ version, current ≠ .current version) (w ws wc wl : Void IO.RealWorld)
    (hs : (guard.status.get : IO Status) w = .ok status ws)
    (hc : Postgres.connectQuietly guard.conninfo ws = .ok conn wc)
    (hl : Migrate.checkCurrent conn (own guard.declared) wc = .ok current wl) :
    readiness guard w = .ok .sourcesMismatch wl := by
  simp only [readiness, bind, instMonadEIO._aux_13, EST.bind, hs]
  simp only [beq_iff_eq, hn, ↓reduceIte]
  dsimp [EST.bind, liftM, monadLift, MonadLift.monadLift, BaseIO.toEIO, EIO.toBaseIO]
  rw [hc]
  dsimp [EST.bind, BaseIO.toEIO, EIO.toBaseIO]
  rw [hl]
  cases current with
  | noHistory => rfl
  | other version => rfl
  | current version => exact False.elim (hcurrent version rfl)

/-- On current sources, the second reference read determines the classification. Its value is an independent
    IO premise: no stability of the reference between reads is assumed or proved. -/
theorem readiness_current (guard : Guard) (status finalStatus : Status) (hn : status ≠ .changed)
    (conn : LeanPq.Handle) (version : Nat) (w ws wc wl wr : Void IO.RealWorld)
    (hs : (guard.status.get : IO Status) w = .ok status ws)
    (hc : Postgres.connectQuietly guard.conninfo ws = .ok conn wc)
    (hl : Migrate.checkCurrent conn (own guard.declared) wc = .ok (.current version) wl)
    (hr : (guard.status.get : IO Status) wl = .ok finalStatus wr) :
    readiness guard w = .ok (match finalStatus with
      | .checked checked => if checked == version then .ok else .sourcesMismatch
      | .unchecked => .ok
      | .changed => .sourcesMismatch) wr := by
  simp only [readiness, bind, instMonadEIO._aux_13, EST.bind, hs]
  simp only [beq_iff_eq, hn, ↓reduceIte]
  dsimp [EST.bind, liftM, monadLift, MonadLift.monadLift, BaseIO.toEIO, EIO.toBaseIO]
  rw [hc]
  dsimp [EST.bind, BaseIO.toEIO, EIO.toBaseIO]
  rw [hl]
  dsimp [EST.bind]
  cases finalStatus <;> simp only [hr] <;> rfl

/-- The actual `readiness` does not end with an error, whatever the reference, the connection and the history read
    do: a connection that does not open and a history read that fails are results it classifies (`readiness_*`
    above). Says nothing about which class it returns, nor about termination. -/
theorem readiness_ne_error (guard : Guard) (w w' : Void IO.RealWorld) (e : IO.Error) :
    readiness guard w ≠ .error e w' := by
  intro h
  unfold readiness at h
  obtain ⟨status, ws, _, h⟩ := IOTrace.baseIO_bind_error h
  by_cases hs : (status == Status.changed) = true
  · simp only [hs, ↓reduceIte] at h
    cases h
  · simp only [hs] at h
    obtain ⟨opened, wc, _, h⟩ := IOTrace.baseIO_bind_error h
    cases opened with
    | error _ => cases h
    | ok conn =>
      dsimp only at h
      obtain ⟨read, wl, _, h⟩ := IOTrace.baseIO_bind_error h
      cases read with
      | error _ => cases h
      | ok current =>
        cases current with
        | noHistory => cases h
        | other version => cases h
        | current version =>
          dsimp only at h
          obtain ⟨final, _, _, h⟩ := IOTrace.baseIO_bind_error h
          cases final <;> cases h

/-- One readiness probe: the class, written to the log as well. -/
def probe (guard : Guard) : IO Log.Readiness := do
  let r ← readiness guard
  Log.emit (.ready r)
  return r

/-- A successful log computation preserves the readiness class; this does not assert delivery to stderr. -/
theorem probe_result (guard : Guard) (r : Log.Readiness) (w wr we : Void IO.RealWorld)
    (hr : readiness guard w = .ok r wr)
    (he : Log.emit (.ready r) wr = .ok () we) :
    probe guard w = .ok r we := by
  simp only [probe, bind, instMonadEIO._aux_13, EST.bind, hr, he]
  rfl

/-- The actual `probe` does not end with an error: `readiness` does not (`readiness_ne_error`), and the one call of
    `Log.emit` after it always returns (`Log.emit_success`). So the readiness route always has a class to answer with
    when `probe` terminates. Says nothing about whether the line was delivered. -/
theorem probe_ne_error (guard : Guard) (w w' : Void IO.RealWorld) (e : IO.Error) :
    probe guard w ≠ .error e w' := by
  intro h
  unfold probe at h
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with hr | ⟨r, wr, _, h⟩
  · exact readiness_ne_error guard w w' e hr
  obtain ⟨we, he⟩ := Log.emit_success (.ready r) wr
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with hm | ⟨_, _, _, h⟩
  · rw [he] at hm
    cases hm
  · cases h

/-- Puts the guard in front of `next` (inside the CORS layer). `GET /health` goes to `next` unchecked; the readiness
    route `GET /health/ready` is answered here (`probe`) and never reaches `next`. -/
def wrap (guard : Guard)
    (next : Std.Http.Request Std.Http.Body.Stream → ContextAsync (Std.Http.Response Std.Http.Body.Any))
    (req : Std.Http.Request Std.Http.Body.Stream) : ContextAsync (Std.Http.Response Std.Http.Body.Any) := do
  if req.line.method == .get && Http.pathOf req.line.uri == "/health" then
    return ← next req
  if req.line.method == .get && Http.pathOf req.line.uri == readyPath then
    let r ← PostgresHttp.immediateIO (probe guard)
    return ← if r == .ok then Std.Http.Response.ok.text r.label
      else Std.Http.Response.serviceUnavailable.text r.label
  match ← PostgresHttp.immediateIO (admit guard) with
  | .admit => next req
  | .changed => return ← Std.Http.Response.serviceUnavailable.text changedBody
  | .unavailable => return ← Std.Http.Response.serviceUnavailable.text "backend unavailable"

/-- `GET /health` is exactly `next` (no check, no database work). -/
theorem wrap_health (guard : Guard) (next) (req : Std.Http.Request Std.Http.Body.Stream)
    (hm : req.line.method = .get) (hp : Http.pathOf req.line.uri = "/health") :
    wrap guard next req = next req := by
  simp only [wrap, hm, hp]
  rfl

/-- The readiness route constructs the fixed response for the class returned after logging.
The equality preserves the response task and IO state, without assuming successful response construction or delivery. -/
theorem wrap_ready (guard : Guard) (next)
    (req : Std.Http.Request Std.Http.Body.Stream)
    (hm : req.line.method = .get) (hp : Http.pathOf req.line.uri = readyPath)
    (r : Log.Readiness) (ctx : Std.CancellationContext) (w wr we : Void IO.RealWorld)
    (hr : readiness guard w = .ok r wr)
    (he : Log.emit (.ready r) wr = .ok () we) :
    (wrap guard next req ctx).toRawBaseIO w =
      ((do
        return ← if r == .ok then Std.Http.Response.ok.text r.label
          else Std.Http.Response.serviceUnavailable.text r.label :
          ContextAsync (Std.Http.Response Std.Http.Body.Any)) ctx).toRawBaseIO we := by
  simp only [wrap, hm, hp, readyPath, BEq.beq, decide_true, String.reduceEq]
  change (EAsync.bind (EAsync.lift (probe guard)) _).toRawBaseIO w = _
  have hl : (EAsync.lift (probe guard)).toRawBaseIO w =
      .mk (.pure (.ok r)) we := by
    change (match (probe guard).toBaseIO w with
      | .mk a wa => ST.Out.mk (MaybeTask.pure a) wa) = _
    simp only [EIO.toBaseIO, probe_result guard r w wr we hr he]
  simp only [EAsync.bind, BaseAsync.bind, BaseAsync.mk, BaseAsync.toRawBaseIO]
  simp only [bind, instMonadBaseIO._aux_13, ST.bind]
  change EAsync.lift (probe guard) w = _ at hl
  rw [hl]
  rfl

/-- Outside the two health routes, the actual wrapper runs `admit` and branches only on its decision. -/
theorem wrap_decision (guard : Guard) (next)
    (req : Std.Http.Request Std.Http.Body.Stream)
    (hh : (req.line.method == .get && Http.pathOf req.line.uri == "/health") = false)
    (hr : (req.line.method == .get && Http.pathOf req.line.uri == readyPath) = false) :
    wrap guard next req = (do
      match ← PostgresHttp.immediateIO (admit guard) with
      | .admit => next req
      | .changed => return ← Std.Http.Response.serviceUnavailable.text changedBody
      | .unavailable => return ← Std.Http.Response.serviceUnavailable.text "backend unavailable") := by
  simp only [wrap, hh, hr, Bool.false_eq_true, ↓reduceIte]
/-- Admission passes the same request and cancellation context to `next`, from the state after the
    decision. The equality includes arbitrary success, error or pending tasks returned by `next`. -/
theorem wrap_admit (guard : Guard) (next)
    (req : Std.Http.Request Std.Http.Body.Stream)
    (hh : (req.line.method == .get && Http.pathOf req.line.uri == "/health") = false)
    (hr : (req.line.method == .get && Http.pathOf req.line.uri == readyPath) = false)
    (ctx : Std.CancellationContext) (w wa : Void IO.RealWorld)
    (ha : admit guard w = .ok .admit wa) :
    (wrap guard next req ctx).toRawBaseIO w = (next req ctx).toRawBaseIO wa := by
  rw [wrap_decision guard next req hh hr]
  change (EAsync.bind (EAsync.lift (admit guard)) _).toRawBaseIO w = _
  have hl : (EAsync.lift (admit guard)).toRawBaseIO w =
      .mk (.pure (.ok .admit)) wa := by
    change (match (admit guard).toBaseIO w with
      | .mk a wa => ST.Out.mk (MaybeTask.pure a) wa) = _
    simp only [EIO.toBaseIO, ha]
  simp only [EAsync.bind, BaseAsync.bind, BaseAsync.mk, BaseAsync.toRawBaseIO]
  simp only [bind, instMonadBaseIO._aux_13, ST.bind]
  change EAsync.lift (admit guard) w = _ at hl
  rw [hl]
  rfl

/-- If the guard's IO returns `changed`, the wrapper from that same IO state is exactly the fixed 503
response computation from the resulting state. It does not use `next`. This does not assume successful response
construction and does not prove that the database history was read or classified correctly. -/
theorem wrap_changed (guard : Guard) (next)
    (req : Std.Http.Request Std.Http.Body.Stream)
    (hh : (req.line.method == .get && Http.pathOf req.line.uri == "/health") = false)
    (hr : (req.line.method == .get && Http.pathOf req.line.uri == readyPath) = false)
    (ctx : Std.CancellationContext) (w wa : Void IO.RealWorld)
    (ha : admit guard w = .ok .changed wa) :
    (wrap guard next req ctx).toRawBaseIO w =
      ((do return ← Std.Http.Response.serviceUnavailable.text changedBody : ContextAsync (Std.Http.Response Std.Http.Body.Any)) ctx).toRawBaseIO wa := by
  rw [wrap_decision guard next req hh hr]
  change (EAsync.bind (EAsync.lift (admit guard)) _).toRawBaseIO w = _
  have hl : (EAsync.lift (admit guard)).toRawBaseIO w =
      .mk (.pure (.ok .changed)) wa := by
    change (match (admit guard).toBaseIO w with
      | .mk a wa => ST.Out.mk (MaybeTask.pure a) wa) = _
    simp only [EIO.toBaseIO, ha]
  simp only [EAsync.bind, BaseAsync.bind, BaseAsync.mk, BaseAsync.toRawBaseIO]
  simp only [bind, instMonadBaseIO._aux_13, ST.bind]
  change EAsync.lift (admit guard) w = _ at hl
  rw [hl]
  rfl

/-- If the guard's IO returns `unavailable`, the wrapper from that same IO state is exactly the fixed 503
response computation from the resulting state. It does not use `next`. This does not assume successful response
construction and does not prove that the database history was read or classified correctly. -/
theorem wrap_unavailable (guard : Guard) (next)
    (req : Std.Http.Request Std.Http.Body.Stream)
    (hh : (req.line.method == .get && Http.pathOf req.line.uri == "/health") = false)
    (hr : (req.line.method == .get && Http.pathOf req.line.uri == readyPath) = false)
    (ctx : Std.CancellationContext) (w wa : Void IO.RealWorld)
    (ha : admit guard w = .ok .unavailable wa) :
    (wrap guard next req ctx).toRawBaseIO w =
      ((do return ← Std.Http.Response.serviceUnavailable.text "backend unavailable" : ContextAsync (Std.Http.Response Std.Http.Body.Any)) ctx).toRawBaseIO wa := by
  rw [wrap_decision guard next req hh hr]
  change (EAsync.bind (EAsync.lift (admit guard)) _).toRawBaseIO w = _
  have hl : (EAsync.lift (admit guard)).toRawBaseIO w =
      .mk (.pure (.ok .unavailable)) wa := by
    change (match (admit guard).toBaseIO w with
      | .mk a wa => ST.Out.mk (MaybeTask.pure a) wa) = _
    simp only [EIO.toBaseIO, ha]
  simp only [EAsync.bind, BaseAsync.bind, BaseAsync.mk, BaseAsync.toRawBaseIO]
  simp only [bind, instMonadBaseIO._aux_13, ST.bind]
  change EAsync.lift (admit guard) w = _ at hl
  rw [hl]
  rfl

/-- The guard does not turn a request into a failure. If the next step, whenever it returns, returns a ready response
(never a failure value), then so does the actual `wrap`. `GET /health` is the next step. The readiness route is one of
the two fixed responses, after a `probe` that does not end with an error (`probe_ne_error`). Every other request runs
`admit`, which does not end with an error (`admit_ne_error`), and is then the next step from the state the decision
left, or one of the two fixed 503. Says nothing about whether `probe`, `admit`, the next step and the conversion
return. -/
theorem wrap_ne_error (guard : Guard)
    (next : Std.Http.Request Std.Http.Body.Stream → ContextAsync (Std.Http.Response Std.Http.Body.Any))
    (req : Std.Http.Request Std.Http.Body.Stream) (ctx : Std.CancellationContext)
    (hnext : ∀ (w₀ w₁ : Void IO.RealWorld)
      (p : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any))),
      (next req ctx).toRawBaseIO w₀ = .mk p w₁ →
        (∃ response, p = .pure (.ok response)) ∧ ∀ e, p.get ≠ .error e)
    (w w' : Void IO.RealWorld)
    (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any)))
    (h : (wrap guard next req ctx).toRawBaseIO w = .mk pending w') :
    (∃ response, pending = .pure (.ok response)) ∧ ∀ e, pending.get ≠ .error e := by
  cases hh : (req.line.method == .get && Http.pathOf req.line.uri == "/health") with
  | true =>
    have hw : wrap guard next req = next req := by
      simp only [wrap, hh, ↓reduceIte]
    rw [hw] at h
    exact hnext w w' pending h
  | false =>
    cases hr : (req.line.method == .get && Http.pathOf req.line.uri == readyPath) with
    | true =>
      simp only [wrap, hh, hr, Bool.false_eq_true, ↓reduceIte] at h
      rcases PostgresHttp.immediateIO_bind_result (probe guard)
        (fun r => (do
          return ← if r == .ok then Std.Http.Response.ok.text r.label
            else Std.Http.Response.serviceUnavailable.text r.label :
            ContextAsync (Std.Http.Response Std.Http.Body.Any)))
        ctx w w' pending h with ⟨e, hp, _⟩ | ⟨r, wr, _, h2⟩
      · exact absurd hp (probe_ne_error guard w w' e)
      · cases r <;> first
          | exact HttpResponse.text_any_ne_error Std.Http.Response.ok _ ctx wr w' pending h2
          | exact HttpResponse.text_any_ne_error Std.Http.Response.serviceUnavailable _ ctx wr w' pending h2
    | false =>
      cases ha : admit guard w with
      | error e wa => exact absurd ha (admit_ne_error guard w wa e)
      | ok d wa =>
        cases d with
        | admit =>
          rw [wrap_admit guard next req hh hr ctx w wa ha] at h
          exact hnext wa w' pending h
        | changed =>
          rw [wrap_changed guard next req hh hr ctx w wa ha] at h
          exact HttpResponse.text_any_ne_error Std.Http.Response.serviceUnavailable changedBody ctx wa w' pending h
        | unavailable =>
          rw [wrap_unavailable guard next req hh hr ctx w wa ha] at h
          exact HttpResponse.text_any_ne_error Std.Http.Response.serviceUnavailable "backend unavailable"
            ctx wa w' pending h

/-- The guard adds no CORS header of its own. If the next step, whenever it returns, returns a ready response that
carries none of the five names the CORS decoration uses (`Cors.ReturnsFresh`), then so does the actual `wrap`: its own
responses are fixed text replies. The same case analysis as `wrap_ne_error`. -/
theorem wrap_fresh (guard : Guard)
    (next : Std.Http.Request Std.Http.Body.Stream → ContextAsync (Std.Http.Response Std.Http.Body.Any))
    (req : Std.Http.Request Std.Http.Body.Stream) (ctx : Std.CancellationContext)
    (hnext : ∀ (w₀ w₁ : Void IO.RealWorld)
      (p : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any))),
      (next req ctx).toRawBaseIO w₀ = .mk p w₁ → Cors.ReturnsFresh p)
    (w w' : Void IO.RealWorld)
    (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any)))
    (h : (wrap guard next req ctx).toRawBaseIO w = .mk pending w') :
    Cors.ReturnsFresh pending := by
  cases hh : (req.line.method == .get && Http.pathOf req.line.uri == "/health") with
  | true =>
    have hw : wrap guard next req = next req := by
      simp only [wrap, hh, ↓reduceIte]
    rw [hw] at h
    exact hnext w w' pending h
  | false =>
    cases hr : (req.line.method == .get && Http.pathOf req.line.uri == readyPath) with
    | true =>
      simp only [wrap, hh, hr, Bool.false_eq_true, ↓reduceIte] at h
      rcases PostgresHttp.immediateIO_bind_result (probe guard)
        (fun r => (do
          return ← if r == .ok then Std.Http.Response.ok.text r.label
            else Std.Http.Response.serviceUnavailable.text r.label :
            ContextAsync (Std.Http.Response Std.Http.Body.Any)))
        ctx w w' pending h with ⟨e, hp, _⟩ | ⟨r, wr, _, h2⟩
      · exact absurd hp (probe_ne_error guard w w' e)
      · cases r <;> first
          | exact Cors.text_any_fresh .ok _ ctx wr w' pending h2
          | exact Cors.text_any_fresh .serviceUnavailable _ ctx wr w' pending h2
    | false =>
      cases ha : admit guard w with
      | error e wa => exact absurd ha (admit_ne_error guard w wa e)
      | ok d wa =>
        cases d with
        | admit =>
          rw [wrap_admit guard next req hh hr ctx w wa ha] at h
          exact hnext wa w' pending h
        | changed =>
          rw [wrap_changed guard next req hh hr ctx w wa ha] at h
          exact Cors.text_any_fresh .serviceUnavailable changedBody ctx wa w' pending h
        | unavailable =>
          rw [wrap_unavailable guard next req hh hr ctx w wa ha] at h
          exact Cors.text_any_fresh .serviceUnavailable "backend unavailable" ctx wa w' pending h

/-- How the actual `start` gets the status it starts with, as equations of its calls: no connection opened (the
    status is `unchecked`), or the connection opened and `Migrate.checkCurrent`, from the state the opening left,
    returned `current version` (the status is `checked version`). The last argument is the IO state after these
    calls. -/
inductive Started (conninfo : String) (declared : Approved) (w : Void IO.RealWorld) :
    Status → Void IO.RealWorld → Prop where
  | disconnected (error : IO.Error) (wc : Void IO.RealWorld)
      (hc : Postgres.connectQuietly conninfo w = .error error wc) : Started conninfo declared w .unchecked wc
  | current (conn : LeanPq.Handle) (version : Nat) (wc wl : Void IO.RealWorld)
      (hc : Postgres.connectQuietly conninfo w = .ok conn wc)
      (hl : Migrate.checkCurrent conn (own declared) wc = .ok (.current version) wl) :
      Started conninfo declared w (.checked version) wl

/-- A normally terminating `start`, as an equivalence for the actual function: `start` returned a guard exactly when
    it got a status in one of the two ways of `Started`, the one call of `IO.mkRef` with that status, from the state
    those calls left, returned a reference, and the guard is the given connection string and sources with that
    reference. The call of `IO.mkRef` is named as an equation only: this says nothing about the reference (what a
    later read of it returns), nor that the answer of the check is the database's. -/
theorem start_ok_iff (conninfo : String) (declared : Approved) (w w' : Void IO.RealWorld) (guard : Guard) :
    start conninfo declared w = .ok guard w' ↔
      ∃ status wm reference, Started conninfo declared w status wm ∧
        (IO.mkRef status : IO (IO.Ref Status)) wm = .ok reference w' ∧ guard = ⟨conninfo, declared, reference⟩ := by
  constructor
  · intro h
    cases hc : Postgres.connectQuietly conninfo w with
    | error error wc =>
      rw [start_disconnected conninfo declared w wc error hc] at h
      obtain ⟨reference, wm, hm, hp⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
      cases hp
      exact ⟨_, _, reference, .disconnected error wc hc, hm, rfl⟩
    | ok conn wc =>
      cases hl : Migrate.checkCurrent conn (own declared) wc with
      | error error wl =>
        obtain ⟨we, he⟩ := Log.emit_success (.refused .historyUnreadable) wl
        rw [start_unavailable conninfo declared conn error w wc wl we hc hl he] at h
        cases h
      | ok current wl =>
        cases current with
        | current version =>
          rw [start_current conninfo declared conn version w wc wl hc hl] at h
          obtain ⟨reference, wm, hm, hp⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
          cases hp
          exact ⟨_, _, reference, .current conn version wc wl hc hl, hm, rfl⟩
        | noHistory =>
          obtain ⟨we, he⟩ := Log.emit_success (.refused .noAppliedHistory) wl
          rw [start_noHistory conninfo declared conn w wc wl we hc hl he] at h
          cases h
        | other version =>
          obtain ⟨we, he⟩ := Log.emit_success (.refused (.sourcesMismatch version)) wl
          rw [start_other conninfo declared conn version w wc wl we hc hl he] at h
          cases h
  · rintro ⟨status, wm, reference, hst, hm, rfl⟩
    cases hst with
    | disconnected error wc hc =>
      rw [start_disconnected conninfo declared w wm error hc]
      exact (IOTrace.bind_of_ok hm).trans rfl
    | current conn version wc wl hc hl =>
      rw [start_current conninfo declared conn version w wc wm hc hl]
      exact (IOTrace.bind_of_ok hm).trans rfl

/-- `start_error` with the other direction: `start` ends with an error exactly in the three refusals after the
    history check, with the fixed line of the refusal as the error and the one call of `Log.emit` for it as the only
    IO after the check. -/
theorem start_error_iff (conninfo : String) (declared : Approved) (w w' : Void IO.RealWorld) (e : IO.Error) :
    start conninfo declared w = .error e w' ↔
      ∃ conn wc wl, Postgres.connectQuietly conninfo w = .ok conn wc ∧
        ((Migrate.checkCurrent conn (own declared) wc = .ok .noHistory wl ∧
            e = IO.userError (Log.Event.refused .noAppliedHistory).line ∧
            Log.emit (.refused .noAppliedHistory) wl = .ok () w') ∨
          (∃ version, Migrate.checkCurrent conn (own declared) wc = .ok (.other version) wl ∧
            e = IO.userError (Log.Event.refused (.sourcesMismatch version)).line ∧
            Log.emit (.refused (.sourcesMismatch version)) wl = .ok () w') ∨
          (∃ error, Migrate.checkCurrent conn (own declared) wc = .error error wl ∧
            e = IO.userError (Log.Event.refused .historyUnreadable).line ∧
            Log.emit (.refused .historyUnreadable) wl = .ok () w')) := by
  refine ⟨start_error conninfo declared w w' e, ?_⟩
  rintro ⟨conn, wc, wl, hc, ⟨hl, rfl, he⟩ | ⟨version, hl, rfl, he⟩ | ⟨error, hl, rfl, he⟩⟩
  · exact start_noHistory conninfo declared conn w wc wl w' hc hl he
  · exact start_other conninfo declared conn version w wc wl w' hc hl he
  · exact start_unavailable conninfo declared conn error w wc wl w' hc hl he

/-- The cases of the actual `admit`, as equations of its calls, each from the state the one before left, with the
    decision and the final IO state. The reference read `changed`; or it read `checked version`, and then the
    connection did not open (`admit`), the read of the latest version failed (`unavailable`), the latest version is
    `version` (`admit`), or it is missing or another one and the write of `changed` returned (`changed`); or it read
    `unchecked`, and then the connection did not open (`admit`), the check failed (`unavailable`), the check returned
    no history or other sources and the write of `changed` returned (`changed`), or the check returned `current`,
    the modification of the reference returned, and the second read decides (`changed` if it read `changed`,
    `admit` otherwise). The reads and writes of the reference are named as equations only: nothing is said about
    what the reference holds between them. -/
inductive Admitted (guard : Guard) (w : Void IO.RealWorld) : Decision → Void IO.RealWorld → Prop where
  | changed (ws : Void IO.RealWorld)
      (hs : (guard.status.get : IO Status) w = .ok .changed ws) : Admitted guard w .changed ws
  | checkedDisconnected (version : Nat) (error : IO.Error) (ws wc : Void IO.RealWorld)
      (hs : (guard.status.get : IO Status) w = .ok (.checked version) ws)
      (hc : Postgres.connectQuietly guard.conninfo ws = .error error wc) : Admitted guard w .admit wc
  | checkedUnavailable (version : Nat) (conn : LeanPq.Handle) (error : IO.Error) (ws wc wl : Void IO.RealWorld)
      (hs : (guard.status.get : IO Status) w = .ok (.checked version) ws)
      (hc : Postgres.connectQuietly guard.conninfo ws = .ok conn wc)
      (hl : Migrate.latestVersion conn wc = .error error wl) : Admitted guard w .unavailable wl
  | checkedLatest (version : Nat) (conn : LeanPq.Handle) (ws wc wl : Void IO.RealWorld)
      (hs : (guard.status.get : IO Status) w = .ok (.checked version) ws)
      (hc : Postgres.connectQuietly guard.conninfo ws = .ok conn wc)
      (hl : Migrate.latestVersion conn wc = .ok (some version) wl) : Admitted guard w .admit wl
  | checkedLatched (version : Nat) (conn : LeanPq.Handle) (latest : Option Nat) (ws wc wl w' : Void IO.RealWorld)
      (hs : (guard.status.get : IO Status) w = .ok (.checked version) ws)
      (hc : Postgres.connectQuietly guard.conninfo ws = .ok conn wc)
      (hl : Migrate.latestVersion conn wc = .ok latest wl) (hv : latest ≠ some version)
      (hw : (guard.status.set .changed : IO Unit) wl = .ok () w') : Admitted guard w .changed w'
  | uncheckedDisconnected (error : IO.Error) (ws wc : Void IO.RealWorld)
      (hs : (guard.status.get : IO Status) w = .ok .unchecked ws)
      (hc : Postgres.connectQuietly guard.conninfo ws = .error error wc) : Admitted guard w .admit wc
  | uncheckedUnavailable (conn : LeanPq.Handle) (error : IO.Error) (ws wc wl : Void IO.RealWorld)
      (hs : (guard.status.get : IO Status) w = .ok .unchecked ws)
      (hc : Postgres.connectQuietly guard.conninfo ws = .ok conn wc)
      (hl : Migrate.checkCurrent conn (own guard.declared) wc = .error error wl) : Admitted guard w .unavailable wl
  | uncheckedLatched (conn : LeanPq.Handle) (current : Migrate.Current) (ws wc wl w' : Void IO.RealWorld)
      (hs : (guard.status.get : IO Status) w = .ok .unchecked ws)
      (hc : Postgres.connectQuietly guard.conninfo ws = .ok conn wc)
      (hl : Migrate.checkCurrent conn (own guard.declared) wc = .ok current wl)
      (hv : ∀ version, current ≠ .current version)
      (hw : (guard.status.set .changed : IO Unit) wl = .ok () w') : Admitted guard w .changed w'
  | uncheckedCurrent (conn : LeanPq.Handle) (version : Nat) (status : Status) (ws wc wl wm wr : Void IO.RealWorld)
      (hs : (guard.status.get : IO Status) w = .ok .unchecked ws)
      (hc : Postgres.connectQuietly guard.conninfo ws = .ok conn wc)
      (hl : Migrate.checkCurrent conn (own guard.declared) wc = .ok (.current version) wl)
      (hm : (guard.status.modify (fun s => if s == .changed then s else .checked version) : IO Unit) wl = .ok () wm)
      (hr : (guard.status.get : IO Status) wm = .ok status wr) :
      Admitted guard w (if status == .changed then .changed else .admit) wr

/-- The write of `changed` followed by the fixed decision returns only that decision, after the write returned. -/
private theorem latched_ok {guard : Guard} {wl w' : Void IO.RealWorld} {d : Decision}
    (h : (do guard.status.set .changed; return Decision.changed : IO Decision) wl = .ok d w') :
    d = .changed ∧ (guard.status.set .changed : IO Unit) wl = .ok () w' := by
  obtain ⟨u, wm, hw, hp⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  cases hp
  exact ⟨rfl, hw⟩

/-- The actual `admit` returned a decision exactly in one of the cases of `Admitted`. With `admit_ne_error` (it
    does not end with an error) this describes every result of `admit`. Says nothing about termination of the calls,
    nor that the answers of the history reads are the database's, nor about the reference under concurrency. -/
theorem admit_ok_iff (guard : Guard) (w w' : Void IO.RealWorld) (d : Decision) :
    admit guard w = .ok d w' ↔ Admitted guard w d w' := by
  constructor
  · intro h
    cases hs : (guard.status.get : IO Status) w with
    | error e ws => exact absurd hs (IOTrace.baseIO_ne_error _ _ _ _)
    | ok status ws =>
      cases status with
      | changed =>
        rw [admit_changed guard w ws hs] at h
        cases h
        exact .changed _ hs
      | checked version =>
        cases hc : Postgres.connectQuietly guard.conninfo ws with
        | error error wc =>
          rw [admit_checked_disconnected guard version w ws wc error hs hc] at h
          cases h
          exact .checkedDisconnected version error ws _ hs hc
        | ok conn wc =>
          cases hl : Migrate.latestVersion conn wc with
          | error error wl =>
            rw [admit_checked_unavailable guard version conn w ws wc wl error hs hc hl] at h
            cases h
            exact .checkedUnavailable version conn error ws wc _ hs hc hl
          | ok latest wl =>
            rw [admit_checked_latest guard version conn latest w ws wc wl hs hc hl] at h
            by_cases hv : latest = some version
            · simp only [hv, ↓reduceIte] at h
              cases h
              subst hv
              exact .checkedLatest version conn ws wc _ hs hc hl
            · simp only [hv, ↓reduceIte] at h
              obtain ⟨rfl, hw⟩ := latched_ok h
              exact .checkedLatched version conn latest ws wc wl w' hs hc hl hv hw
      | unchecked =>
        cases hc : Postgres.connectQuietly guard.conninfo ws with
        | error error wc =>
          rw [admit_unchecked_disconnected guard w ws wc error hs hc] at h
          cases h
          exact .uncheckedDisconnected error ws _ hs hc
        | ok conn wc =>
          cases hl : Migrate.checkCurrent conn (own guard.declared) wc with
          | error error wl =>
            rw [admit_unchecked_unavailable guard conn w ws wc wl error hs hc hl] at h
            cases h
            exact .uncheckedUnavailable conn error ws wc _ hs hc hl
          | ok current wl =>
            by_cases hv : ∀ version, current ≠ .current version
            · rw [admit_unchecked_mismatch guard conn current hv w ws wc wl hs hc hl] at h
              obtain ⟨rfl, hw⟩ := latched_ok h
              exact .uncheckedLatched conn current ws wc wl w' hs hc hl hv hw
            · have hex : ∃ version, current = .current version := by
                cases current with
                | current version => exact ⟨version, rfl⟩
                | noHistory => exact absurd (fun _ hx => by cases hx) hv
                | other version => exact absurd (fun _ hx => by cases hx) hv
              obtain ⟨version, rfl⟩ := hex
              cases hm : (guard.status.modify (fun s => if s == .changed then s else .checked version) : IO Unit)
                  wl with
              | error e wm => exact absurd hm (IOTrace.baseIO_ne_error _ _ _ _)
              | ok u wm =>
                cases hr : (guard.status.get : IO Status) wm with
                | error e wr => exact absurd hr (IOTrace.baseIO_ne_error _ _ _ _)
                | ok status wr =>
                  rw [admit_unchecked_current guard conn version status w ws wc wl wm wr hs hc hl hm hr] at h
                  cases h
                  exact .uncheckedCurrent conn version status ws wc wl wm w' hs hc hl hm hr
  · intro h
    cases h with
    | changed ws hs => exact admit_changed guard w w' hs
    | checkedDisconnected version error ws wc hs hc =>
      exact admit_checked_disconnected guard version w ws w' error hs hc
    | checkedUnavailable version conn error ws wc wl hs hc hl =>
      exact admit_checked_unavailable guard version conn w ws wc w' error hs hc hl
    | checkedLatest version conn ws wc wl hs hc hl =>
      rw [admit_checked_latest guard version conn (some version) w ws wc w' hs hc hl]
      simp only [↓reduceIte]
    | checkedLatched version conn latest ws wc wl w' hs hc hl hv hw =>
      rw [admit_checked_latest guard version conn latest w ws wc wl hs hc hl]
      simp only [hv, ↓reduceIte]
      exact (IOTrace.bind_of_ok hw).trans rfl
    | uncheckedDisconnected error ws wc hs hc => exact admit_unchecked_disconnected guard w ws w' error hs hc
    | uncheckedUnavailable conn error ws wc wl hs hc hl =>
      exact admit_unchecked_unavailable guard conn w ws wc w' error hs hc hl
    | uncheckedLatched conn current ws wc wl w' hs hc hl hv hw =>
      rw [admit_unchecked_mismatch guard conn current hv w ws wc wl hs hc hl]
      exact (IOTrace.bind_of_ok hw).trans rfl
    | uncheckedCurrent conn version status ws wc wl wm wr hs hc hl hm hr =>
      exact admit_unchecked_current guard conn version status w ws wc wl wm w' hs hc hl hm hr

/-- The cases of the actual `pin`, as equations of its calls, each from the state the one before left, with the final
    IO state. The reference read `checked version`, and then the read of the latest version returned `some version`;
    or it read `unchecked`, the check of the current sources returned `current version`, the modification of the
    reference returned, and the second read returned a status other than `changed`. The reads and writes of the
    reference are named as equations only: nothing is said about what the reference holds between them. -/
inductive Pinned (guard : Guard) (conn : LeanPq.Handle) (w : Void IO.RealWorld) : Void IO.RealWorld → Prop where
  | checked (version : Nat) (ws w' : Void IO.RealWorld)
      (hs : (guard.status.get : IO Status) w = .ok (.checked version) ws)
      (hl : Migrate.latestVersion conn ws = .ok (some version) w') : Pinned guard conn w w'
  | unchecked (version : Nat) (status : Status) (ws wl wm w' : Void IO.RealWorld)
      (hs : (guard.status.get : IO Status) w = .ok .unchecked ws)
      (hl : Migrate.checkCurrent conn (own guard.declared) ws = .ok (.current version) wl)
      (hm : (guard.status.modify (fun s => if s == .changed then s else .checked version) : IO Unit) wl = .ok () wm)
      (hr : (guard.status.get : IO Status) wm = .ok status w') (hn : status ≠ .changed) : Pinned guard conn w w'

/-- The ways the actual `pin` ends with an error, as equations of its calls, each from the state the one before left,
    with the error and the final IO state. The reference read `changed` (the error `changedError`); or it read
    `checked version`, and then the read of the latest version failed with `e`, or returned a value other than
    `some version` and the write of `changed` returned (the error `changedError`); or it read `unchecked`, and then
    the check of the current sources failed with `e`, or returned something that is not `current _` and the write of
    `changed` returned (the error `changedError`), or returned `current version`, the modification of the reference
    returned, and the second read returned `changed` (the error `changedError`). The reads and writes of the
    reference are named as equations only. -/
inductive PinRefused (guard : Guard) (conn : LeanPq.Handle) (w : Void IO.RealWorld) :
    IO.Error → Void IO.RealWorld → Prop where
  | changed (ws : Void IO.RealWorld)
      (hs : (guard.status.get : IO Status) w = .ok .changed ws) : PinRefused guard conn w changedError ws
  | checkedFailed (version : Nat) (e : IO.Error) (ws w' : Void IO.RealWorld)
      (hs : (guard.status.get : IO Status) w = .ok (.checked version) ws)
      (hl : Migrate.latestVersion conn ws = .error e w') : PinRefused guard conn w e w'
  | checkedLatched (version : Nat) (latest : Option Nat) (ws wl w' : Void IO.RealWorld)
      (hs : (guard.status.get : IO Status) w = .ok (.checked version) ws)
      (hl : Migrate.latestVersion conn ws = .ok latest wl) (hv : latest ≠ some version)
      (hw : (guard.status.set .changed : IO Unit) wl = .ok () w') : PinRefused guard conn w changedError w'
  | uncheckedFailed (e : IO.Error) (ws w' : Void IO.RealWorld)
      (hs : (guard.status.get : IO Status) w = .ok .unchecked ws)
      (hl : Migrate.checkCurrent conn (own guard.declared) ws = .error e w') : PinRefused guard conn w e w'
  | uncheckedLatched (current : Migrate.Current) (ws wl w' : Void IO.RealWorld)
      (hs : (guard.status.get : IO Status) w = .ok .unchecked ws)
      (hl : Migrate.checkCurrent conn (own guard.declared) ws = .ok current wl)
      (hv : ∀ version, current ≠ .current version)
      (hw : (guard.status.set .changed : IO Unit) wl = .ok () w') : PinRefused guard conn w changedError w'
  | uncheckedChanged (version : Nat) (ws wl wm w' : Void IO.RealWorld)
      (hs : (guard.status.get : IO Status) w = .ok .unchecked ws)
      (hl : Migrate.checkCurrent conn (own guard.declared) ws = .ok (.current version) wl)
      (hm : (guard.status.modify (fun s => if s == .changed then s else .checked version) : IO Unit) wl = .ok () wm)
      (hr : (guard.status.get : IO Status) wm = .ok .changed w') : PinRefused guard conn w changedError w'

/-- A `throw` does not complete successfully. -/
private theorem throw_ne_ok {α : Type} (e : IO.Error) (w w' : Void IO.RealWorld) (a : α) :
    (throw e : IO α) w ≠ .ok a w' := by
  intro h
  change EST.Out.error e w = EST.Out.ok a w' at h
  cases h

/-- The actual `refuse` ends with an error exactly when its one reference write returned; the error is
    `changedError`. -/
private theorem refuse_error_iff (guard : Guard) (w w' : Void IO.RealWorld) (e : IO.Error) :
    refuse guard w = .error e w' ↔ e = changedError ∧ (guard.status.set .changed : IO Unit) w = .ok () w' := by
  unfold refuse
  rw [IOTrace.bind_error]
  constructor
  · rintro (h | ⟨a, wm, hw, h⟩)
    · exact absurd h (IOTrace.baseIO_ne_error _ _ _ _)
    · obtain ⟨he, rfl⟩ := IOTrace.throw_error h
      exact ⟨he, hw⟩
  · rintro ⟨rfl, hw⟩
    exact .inr ⟨(), w', hw, rfl⟩

/-- The actual `refuse` does not complete successfully. -/
private theorem refuse_ne_ok (guard : Guard) (w w' : Void IO.RealWorld) :
    refuse guard w ≠ .ok () w' := by
  intro h
  unfold refuse at h
  obtain ⟨_, wm, _, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  exact throw_ne_ok _ _ _ _ h

/-- The actual `pin` returned exactly in one of the two cases of `Pinned`; the reads of the history appear as
    equations only. Says nothing about termination of the
    calls, nor that the answers of the history reads are the database's, nor about the reference under concurrency,
    nor about the database. -/
theorem pin_ok_iff (guard : Guard) (conn : LeanPq.Handle) (w w' : Void IO.RealWorld) :
    pin guard conn w = .ok () w' ↔ Pinned guard conn w w' := by
  constructor
  · intro h
    unfold pin at h
    obtain ⟨status, ws, hs, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
    cases status with
    | changed => exact absurd h (throw_ne_ok _ _ _ _)
    | checked version =>
      dsimp only at h
      obtain ⟨read, wl, hl, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
      cases read with
      | none => exact absurd h (refuse_ne_ok _ _ _)
      | some latest =>
        dsimp only at h
        by_cases hv : (latest == version) = true
        · simp only [hv, ↓reduceIte] at h
          obtain ⟨-, rfl⟩ := (IOTrace.pure_ok_iff _ _ _ _).mp h
          have := beq_iff_eq.mp hv
          subst this
          exact .checked latest ws _ hs hl
        · simp only [hv] at h
          exact absurd h (refuse_ne_ok _ _ _)
    | unchecked =>
      dsimp only at h
      obtain ⟨read, wl, hl, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
      cases read with
      | noHistory => exact absurd h (refuse_ne_ok _ _ _)
      | other version => exact absurd h (refuse_ne_ok _ _ _)
      | current version =>
        dsimp only at h
        obtain ⟨_, wm, hm, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
        obtain ⟨status, wr, hr, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
        by_cases hc : (status == .changed) = true
        · simp only [hc, ↓reduceIte] at h
          exact absurd h (throw_ne_ok _ _ _ _)
        · simp only [hc] at h
          obtain ⟨-, rfl⟩ := (IOTrace.pure_ok_iff _ _ _ _).mp h
          exact .unchecked version status ws wl wm _ hs hl hm hr (fun he => hc (by simp [he]))
  · intro h
    unfold pin
    cases h with
    | checked version ws w' hs hl =>
      refine (IOTrace.bind_ok _ _ _ _ _).mpr ⟨.checked version, ws, hs, ?_⟩
      dsimp only
      refine (IOTrace.bind_ok _ _ _ _ _).mpr ⟨some version, w', hl, ?_⟩
      simp only [beq_self_eq_true, ↓reduceIte]
      rfl
    | unchecked version status ws wl wm w' hs hl hm hr hn =>
      refine (IOTrace.bind_ok _ _ _ _ _).mpr ⟨.unchecked, ws, hs, ?_⟩
      dsimp only
      refine (IOTrace.bind_ok _ _ _ _ _).mpr ⟨.current version, wl, hl, ?_⟩
      dsimp only
      refine (IOTrace.bind_ok _ _ _ _ _).mpr ⟨(), wm, hm, ?_⟩
      refine (IOTrace.bind_ok _ _ _ _ _).mpr ⟨status, w', hr, ?_⟩
      have hc : (status == .changed) = false := by simpa using hn
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rfl

/-- The actual `pin` ended with an error exactly in one of the cases of `PinRefused`; the reads of the history
    appear as equations only. With `pin_ok_iff` this describes every result of `pin`. Says nothing about termination of the calls, nor that the answers of the history
    reads are the database's, nor about the reference under concurrency, nor about the database. -/
theorem pin_error_iff (guard : Guard) (conn : LeanPq.Handle) (w w' : Void IO.RealWorld) (e : IO.Error) :
    pin guard conn w = .error e w' ↔ PinRefused guard conn w e w' := by
  constructor
  · intro h
    unfold pin at h
    obtain hs | ⟨status, ws, hs, h⟩ := (IOTrace.bind_error _ _ _ _ _).mp h
    · exact absurd hs (IOTrace.baseIO_ne_error _ _ _ _)
    cases status with
    | changed =>
      obtain ⟨rfl, rfl⟩ := IOTrace.throw_error h
      exact .changed _ hs
    | checked version =>
      dsimp only at h
      obtain hl | ⟨read, wl, hl, h⟩ := (IOTrace.bind_error _ _ _ _ _).mp h
      · exact .checkedFailed version e ws w' hs hl
      cases read with
      | none =>
        obtain ⟨rfl, hw⟩ := (refuse_error_iff _ _ _ _).mp h
        exact .checkedLatched version none ws wl w' hs hl (by simp) hw
      | some latest =>
        dsimp only at h
        by_cases hv : (latest == version) = true
        · simp only [hv, ↓reduceIte] at h
          exact absurd h (IOTrace.pure_ne_error _ _ _ _)
        · simp only [hv] at h
          obtain ⟨rfl, hw⟩ := (refuse_error_iff _ _ _ _).mp h
          refine .checkedLatched version (some latest) ws wl w' hs hl ?_ hw
          intro he
          exact hv (by simp [Option.some.inj he])
    | unchecked =>
      dsimp only at h
      obtain hl | ⟨read, wl, hl, h⟩ := (IOTrace.bind_error _ _ _ _ _).mp h
      · exact .uncheckedFailed e ws w' hs hl
      cases read with
      | noHistory =>
        obtain ⟨rfl, hw⟩ := (refuse_error_iff _ _ _ _).mp h
        exact .uncheckedLatched .noHistory ws wl w' hs hl (fun _ he => by cases he) hw
      | other version =>
        obtain ⟨rfl, hw⟩ := (refuse_error_iff _ _ _ _).mp h
        exact .uncheckedLatched (.other version) ws wl w' hs hl (fun _ he => by cases he) hw
      | current version =>
        dsimp only at h
        obtain hm | ⟨_, wm, hm, h⟩ := (IOTrace.bind_error _ _ _ _ _).mp h
        · exact absurd hm (IOTrace.baseIO_ne_error _ _ _ _)
        obtain hr | ⟨status, wr, hr, h⟩ := (IOTrace.bind_error _ _ _ _ _).mp h
        · exact absurd hr (IOTrace.baseIO_ne_error _ _ _ _)
        by_cases hc : (status == .changed) = true
        · simp only [hc, ↓reduceIte] at h
          obtain ⟨rfl, rfl⟩ := IOTrace.throw_error h
          have hst : status = .changed := by simpa using hc
          subst hst
          exact .uncheckedChanged version ws wl wm _ hs hl hm hr
        · simp only [hc] at h
          exact absurd h (IOTrace.pure_ne_error _ _ _ _)
  · intro h
    unfold pin
    cases h with
    | changed _ hs =>
      refine (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨.changed, _, hs, ?_⟩)
      rfl
    | checkedFailed version e ws w' hs hl =>
      refine (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨.checked version, ws, hs, ?_⟩)
      dsimp only
      exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hl)
    | checkedLatched version latest ws wl w' hs hl hv hw =>
      refine (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨.checked version, ws, hs, ?_⟩)
      dsimp only
      refine (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨latest, wl, hl, ?_⟩)
      cases latest with
      | none => exact (refuse_error_iff _ _ _ _).mpr ⟨rfl, hw⟩
      | some latest =>
        dsimp only
        have hv' : ¬ (latest == version) = true := by
          intro hb
          exact hv (by rw [beq_iff_eq.mp hb])
        simp only [hv']
        exact (refuse_error_iff _ _ _ _).mpr ⟨rfl, hw⟩
    | uncheckedFailed e ws w' hs hl =>
      refine (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨.unchecked, ws, hs, ?_⟩)
      dsimp only
      exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hl)
    | uncheckedLatched current ws wl w' hs hl hv hw =>
      refine (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨.unchecked, ws, hs, ?_⟩)
      dsimp only
      refine (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨current, wl, hl, ?_⟩)
      cases current with
      | noHistory => exact (refuse_error_iff _ _ _ _).mpr ⟨rfl, hw⟩
      | other version => exact (refuse_error_iff _ _ _ _).mpr ⟨rfl, hw⟩
      | current version => exact absurd rfl (hv version)
    | uncheckedChanged version ws wl wm w' hs hl hm hr =>
      refine (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨.unchecked, ws, hs, ?_⟩)
      dsimp only
      refine (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨.current version, wl, hl, ?_⟩)
      dsimp only
      refine (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨(), wm, hm, ?_⟩)
      refine (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨.changed, w', hr, ?_⟩)
      simp only [beq_self_eq_true, ↓reduceIte]
      rfl

/-- The cases of the actual `readiness`, as equations of its calls, each from the state the one before left, with
    the class and the final IO state. The reference read `changed` (`sourcesMismatch`, nothing else is called); or
    it read another status, and then the connection did not open or the check failed (`databaseUnreachable`), the
    check returned no history or other sources (`sourcesMismatch`), or the check returned `current version` and the
    second read of the reference decides: `ok` when it reads `unchecked` or `checked version`, `sourcesMismatch`
    when it reads `changed` or another checked version. No case writes the reference. -/
inductive Classified (guard : Guard) (w : Void IO.RealWorld) : Log.Readiness → Void IO.RealWorld → Prop where
  | changed (ws : Void IO.RealWorld)
      (hs : (guard.status.get : IO Status) w = .ok .changed ws) : Classified guard w .sourcesMismatch ws
  | disconnected (status : Status) (hn : status ≠ .changed) (error : IO.Error) (ws wc : Void IO.RealWorld)
      (hs : (guard.status.get : IO Status) w = .ok status ws)
      (hc : Postgres.connectQuietly guard.conninfo ws = .error error wc) : Classified guard w .databaseUnreachable wc
  | unavailable (status : Status) (hn : status ≠ .changed) (conn : LeanPq.Handle) (error : IO.Error)
      (ws wc wl : Void IO.RealWorld)
      (hs : (guard.status.get : IO Status) w = .ok status ws)
      (hc : Postgres.connectQuietly guard.conninfo ws = .ok conn wc)
      (hl : Migrate.checkCurrent conn (own guard.declared) wc = .error error wl) :
      Classified guard w .databaseUnreachable wl
  | mismatch (status : Status) (hn : status ≠ .changed) (conn : LeanPq.Handle) (current : Migrate.Current)
      (ws wc wl : Void IO.RealWorld)
      (hs : (guard.status.get : IO Status) w = .ok status ws)
      (hc : Postgres.connectQuietly guard.conninfo ws = .ok conn wc)
      (hl : Migrate.checkCurrent conn (own guard.declared) wc = .ok current wl)
      (hv : ∀ version, current ≠ .current version) : Classified guard w .sourcesMismatch wl
  | current (status final : Status) (hn : status ≠ .changed) (conn : LeanPq.Handle) (version : Nat)
      (ws wc wl wr : Void IO.RealWorld)
      (hs : (guard.status.get : IO Status) w = .ok status ws)
      (hc : Postgres.connectQuietly guard.conninfo ws = .ok conn wc)
      (hl : Migrate.checkCurrent conn (own guard.declared) wc = .ok (.current version) wl)
      (hr : (guard.status.get : IO Status) wl = .ok final wr) :
      Classified guard w (match final with
        | .checked checked => if checked == version then .ok else .sourcesMismatch
        | .unchecked => .ok
        | .changed => .sourcesMismatch) wr

/-- The actual `readiness` returned a class exactly in one of the cases of `Classified`. With `readiness_ne_error`
    this describes every result of `readiness`. Says nothing about termination of the calls, nor that the answer of
    the check is the database's. -/
theorem readiness_ok_iff (guard : Guard) (w w' : Void IO.RealWorld) (r : Log.Readiness) :
    readiness guard w = .ok r w' ↔ Classified guard w r w' := by
  constructor
  · intro h
    cases hs : (guard.status.get : IO Status) w with
    | error e ws => exact absurd hs (IOTrace.baseIO_ne_error _ _ _ _)
    | ok status ws =>
      by_cases hn : status = .changed
      · subst hn
        rw [readiness_changed guard w ws hs] at h
        cases h
        exact .changed _ hs
      · cases hc : Postgres.connectQuietly guard.conninfo ws with
        | error error wc =>
          rw [readiness_disconnected guard status hn w ws wc error hs hc] at h
          cases h
          exact .disconnected status hn error ws _ hs hc
        | ok conn wc =>
          cases hl : Migrate.checkCurrent conn (own guard.declared) wc with
          | error error wl =>
            rw [readiness_unavailable guard status hn conn w ws wc wl error hs hc hl] at h
            cases h
            exact .unavailable status hn conn error ws wc _ hs hc hl
          | ok current wl =>
            by_cases hv : ∀ version, current ≠ .current version
            · rw [readiness_mismatch guard status hn conn current hv w ws wc wl hs hc hl] at h
              cases h
              exact .mismatch status hn conn current ws wc _ hs hc hl hv
            · have hex : ∃ version, current = .current version := by
                cases current with
                | current version => exact ⟨version, rfl⟩
                | noHistory => exact absurd (fun _ hx => by cases hx) hv
                | other version => exact absurd (fun _ hx => by cases hx) hv
              obtain ⟨version, rfl⟩ := hex
              cases hr : (guard.status.get : IO Status) wl with
              | error e wr => exact absurd hr (IOTrace.baseIO_ne_error _ _ _ _)
              | ok final wr =>
                rw [readiness_current guard status final hn conn version w ws wc wl wr hs hc hl hr] at h
                cases h
                exact .current status final hn conn version ws wc wl w' hs hc hl hr
  · intro h
    cases h with
    | changed ws hs => exact readiness_changed guard w w' hs
    | disconnected status hn error ws wc hs hc => exact readiness_disconnected guard status hn w ws w' error hs hc
    | unavailable status hn conn error ws wc wl hs hc hl =>
      exact readiness_unavailable guard status hn conn w ws wc w' error hs hc hl
    | mismatch status hn conn current ws wc wl hs hc hl hv =>
      exact readiness_mismatch guard status hn conn current hv w ws wc w' hs hc hl
    | current status final hn conn version ws wc wl wr hs hc hl hr =>
      exact readiness_current guard status final hn conn version w ws wc wl w' hs hc hl hr

/-- The actual `probe` returned a class exactly when `readiness` returned that class and the one call of `Log.emit`
    for it, from the state `readiness` left, returned. With `probe_ne_error` this describes every result of `probe`.
    Says nothing about whether the line was delivered. -/
theorem probe_ok_iff (guard : Guard) (w w' : Void IO.RealWorld) (r : Log.Readiness) :
    probe guard w = .ok r w' ↔ ∃ wr, readiness guard w = .ok r wr ∧ Log.emit (.ready r) wr = .ok () w' := by
  refine ⟨fun h => ?_, fun ⟨wr, hr, he⟩ => probe_result guard r w wr w' hr he⟩
  unfold probe at h
  obtain ⟨r', wr, hr, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  obtain ⟨u, we, he, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  cases h
  exact ⟨wr, hr, he⟩

/-- When the IO terminates normally, the composition of its immediate lift and a continuation is the continuation
    from that value and the state right after (the other direction of `PostgresHttp.immediateIO_bind_result`). -/
private theorem immediateIO_bind_of_ok {α β : Type} (action : IO α) (next : α → ContextAsync β)
    (ctx : Std.CancellationContext) (w wa : Void IO.RealWorld) (a : α) (ha : action w = .ok a wa) :
    ((PostgresHttp.immediateIO action >>= next) ctx).toRawBaseIO w = (next a ctx).toRawBaseIO wa := by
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

/-- A request whose transaction the pin refused with `changedError` is answered with the fixed 503
    `PostgresRun.changedResponse`. When the model/shape consistency check succeeds, the new connection opened, the idle
    check and the checked `BEGIN` succeeded and `pin guard` ended on the connection with `changedError` (one of the
    cases of `PinRefused`; `pin_error_iff`) at `w₃`, then from that state exactly one ROLLBACK attempt follows, none
    of the body `stagedBody …` was run (`PostgresRun.gated_error_iff`), no `COMMIT` was issued, and the real
    `PostgresRun.handleStaged` with this gate terminates normally with `PostgresRun.changedResponse` from the state
    that attempt left. `PostgresHttp.respond_changed_wire` says that response is built as `wrap` builds the one for the
    decision `changed`. What PostgreSQL undid is not stated. -/
theorem pin_request_changed (guard : Guard) (conninfo : String) (app : Runtime.App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config) (request : Runtime.AuthenticatedRequest) (conn : LeanPq.Handle)
    (w wc w₀ w₁ w₂ w₃ : Void IO.RealWorld)
    (hv : PostgresShape.validateSchema shape app.schema = .ok ())
    (hc : Postgres.connect conninfo w = .ok conn wc)
    (hs : (Postgres.driver conn).status wc = .ok .idle w₀)
    (hb : (Postgres.driver conn).command "BEGIN ISOLATION LEVEL SERIALIZABLE" w₀ = .ok "BEGIN" w₁)
    (ht : (Postgres.driver conn).status w₁ = .ok .inTransaction w₂)
    (hp : PinRefused guard conn w₂ changedError w₃) :
    ∃ w', Postgres.RollbackAttempt (Postgres.driver conn) w₃ w' ∧
      PostgresRun.handleStaged (pin guard) conninfo app shape external request w = .ok PostgresRun.changedResponse w' :=
  PostgresRun.handleStaged_gate_changed (pin guard) conninfo app shape external request conn w wc w₀ w₁ w₂ w₃
    hv hc hs hb ht ((pin_error_iff guard conn w₂ w₃ changedError).mpr hp)

/-- `pin_request_changed` for a received notification: the record's INSERT and the handler are not run, and the real
    `PostgresRun.handleReceived` with this gate terminates normally with `PostgresRun.changedResponse`. -/
theorem pin_received_changed (guard : Guard) (conninfo : String) (app : Runtime.App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config) (service eventId : String) (request : Runtime.AuthenticatedRequest)
    (conn : LeanPq.Handle) (w wc w₀ w₁ w₂ w₃ : Void IO.RealWorld)
    (hv : PostgresShape.validateSchema shape app.schema = .ok ())
    (hc : Postgres.connect conninfo w = .ok conn wc)
    (hs : (Postgres.driver conn).status wc = .ok .idle w₀)
    (hb : (Postgres.driver conn).command "BEGIN ISOLATION LEVEL SERIALIZABLE" w₀ = .ok "BEGIN" w₁)
    (ht : (Postgres.driver conn).status w₁ = .ok .inTransaction w₂)
    (hp : PinRefused guard conn w₂ changedError w₃) :
    ∃ w', Postgres.RollbackAttempt (Postgres.driver conn) w₃ w' ∧
      PostgresRun.handleReceived (pin guard) conninfo app shape external service eventId request w =
        .ok PostgresRun.changedResponse w' :=
  PostgresRun.handleReceived_gate_changed (pin guard) conninfo app shape external service eventId request conn w wc
    w₀ w₁ w₂ w₃ hv hc hs hb ht ((pin_error_iff guard conn w₂ w₃ changedError).mpr hp)

/-- The HTTP response of a request whose transaction the pin refused is the one `wrap` builds for the decision `changed`,
    for the real entry point `PostgresHttp.handleVerified` with the gate `pin guard` (as `ApprovedServer.serve` mounts it).
    Premises: the request is not `GET /health`, the standard readAll completed immediately with `body`; authentication
    returned `principal` (or threw, and `principal` is anonymous); `Generated.fresh` returned `generated`; `note` returned
    on the request's action name (`authenticated` is the request those make); the model/shape check succeeds, the new
    connection opened, the idle check and the checked `BEGIN` succeeded (`hc`, `hs`, `hb`, `ht`, at the state `note`
    left) and `pin guard` ended on that connection with `changedError` (`PinRefused`; `pin_error_iff`). Conclusion: one
    ROLLBACK attempt follows from the state the pin left, and from the state it left `handleVerified` is the
    computation `Std.Http.Response.serviceUnavailable.text changedBody` (followed by the Full→Any `return`), the one
    in `wrap`'s `changed` case (`Wrapped.changed`, `wrap_changed`): the same task at the same state. Composition of
    `pin_request_changed`, `PostgresHttp.handleVerified_readAll_changed` and `PostgresHttp.respond_changed_wire`.
    Not stated: what the server library sends for that response, and that no other failure of a transaction carries the
    value of `changedError`. -/
theorem pin_verified_changed (guard : Guard) (conninfo : String) (app : Runtime.App) (shape : PostgresShape.Shape)
    (external : ExternalSend.Config) (userType : Cedar.Spec.EntityType) (verify : String → IO (Option String))
    (note : Option String → IO Unit) (req : Std.Http.Request Std.Http.Body.Stream)
    (hn : (req.line.method == .get && Http.pathOf req.line.uri == "/health") = false)
    (ctx : Std.CancellationContext) (w wb : Void IO.RealWorld) (body : String)
    (hr : ((Std.Http.Body.Stream.readAll req.body (maximumSize := some Http.maxBodyBytes) :
      ContextAsync String) ctx).toRawBaseIO w = .mk (.pure (.ok body)) wb)
    (principal : Authz.Principal) (wa : Void IO.RealWorld)
    (hp : HttpAuth.principalOf userType verify req.line.headers wb = .ok principal wa ∨
      (principal = .anonymous ∧ ∃ e, HttpAuth.principalOf userType verify req.line.headers wb = .error e wa))
    (generated : Authz.Generated) (wg wn : Void IO.RealWorld)
    (hg : Generated.fresh wa = .ok generated wg)
    (authenticated : Runtime.AuthenticatedRequest)
    (hauth : authenticated = { principal, generated, request :=
      { method := req.line.method, path := Http.pathOf req.line.uri, body, query := Http.queryOf req.line.uri,
        headers := Http.selectHeaders req.line.headers } })
    (hnote : note (PostgresHttp.actionName app authenticated) wg = .ok () wn)
    (conn : LeanPq.Handle) (wc w₀ w₁ w₂ w₃ : Void IO.RealWorld)
    (hv : PostgresShape.validateSchema shape app.schema = .ok ())
    (hc : Postgres.connect conninfo wn = .ok conn wc)
    (hs : (Postgres.driver conn).status wc = .ok .idle w₀)
    (hb : (Postgres.driver conn).command "BEGIN ISOLATION LEVEL SERIALIZABLE" w₀ = .ok "BEGIN" w₁)
    (ht : (Postgres.driver conn).status w₁ = .ok .inTransaction w₂)
    (hp' : PinRefused guard conn w₂ changedError w₃) :
    ∃ w', Postgres.RollbackAttempt (Postgres.driver conn) w₃ w' ∧
      (PostgresHttp.handleVerified (pin guard) conninfo app shape external userType verify note req ctx).toRawBaseIO w =
        (((do return ← Std.Http.Response.serviceUnavailable.text changedBody) :
          ContextAsync (Std.Http.Response Std.Http.Body.Any)) ctx).toRawBaseIO w' := by
  obtain ⟨w', hattempt, hstaged⟩ := pin_request_changed guard conninfo app shape external authenticated conn
    wn wc w₀ w₁ w₂ w₃ hv hc hs hb ht hp'
  exact ⟨w', hattempt, PostgresHttp.handleVerified_readAll_changed (pin guard) conninfo app shape external userType
    verify note req hn ctx w wb body hr principal wa hp generated wg wn w' hg authenticated hauth hnote hstaged⟩

/-- The same for an accepted notification: for the real `PostgresHttp.handleReceiving` with the backend the server
    mounts (`PostgresRun.handleReceived` with the gate `pin guard`, for the route's service and the verified
    notification ID, behind `PostgresHttp.noting`). Premises: the path selects `route`, the standard readAll completed
    immediately with `text`, `Receive.verify` returned `.accepted eventId`, `Generated.fresh` returned `generated`,
    `note` returned on the action name of `authenticated` (the request with the route's principal), the model/shape
    check succeeds, the connection opened, the idle check and the checked `BEGIN` succeeded and `pin guard` ended with
    `changedError`. Conclusion: one ROLLBACK attempt follows, and `handleReceiving` is, from the state it left, the
    computation of `wrap`'s `changed` case. Composition of `pin_received_changed`,
    `PostgresHttp.handleReceiving_changed` and `PostgresHttp.respond_changed_wire`; the same things are not stated. -/
theorem pin_notified_changed (guard : Guard) (receive : Receive.Config) (conninfo : String) (app : Runtime.App)
    (shape : PostgresShape.Shape) (external : ExternalSend.Config) (note : Option String → IO Unit)
    (inner : Std.Http.Request Std.Http.Body.Stream → ContextAsync (Std.Http.Response Std.Http.Body.Any))
    (req : Std.Http.Request Std.Http.Body.Stream) (route : Receive.Route)
    (hroute : receive.routeOf (Http.pathOf req.line.uri) = some route)
    (ctx : Std.CancellationContext) (w wb : Void IO.RealWorld) (text : String)
    (hr : ((Std.Http.Body.Stream.readAll req.body (maximumSize := some Http.maxBodyBytes) :
      ContextAsync String) ctx).toRawBaseIO w = .mk (.pure (.ok text)) wb)
    (eventId : String) (wv : Void IO.RealWorld)
    (hver : Receive.verify route receive.tolerance req.line.method req.line.headers text wb =
      .ok (.accepted eventId) wv)
    (generated : Authz.Generated) (wg wn : Void IO.RealWorld)
    (hg : Generated.fresh wv = .ok generated wg)
    (authenticated : Runtime.AuthenticatedRequest)
    (hauth : authenticated = { principal := route.principal, generated, request :=
      { method := req.line.method, path := Http.pathOf req.line.uri, body := text,
        query := Http.queryOf req.line.uri, headers := Http.selectHeaders req.line.headers } })
    (hnote : note (PostgresHttp.actionName app authenticated) wg = .ok () wn)
    (conn : LeanPq.Handle) (wc w₀ w₁ w₂ w₃ : Void IO.RealWorld)
    (hv : PostgresShape.validateSchema shape app.schema = .ok ())
    (hc : Postgres.connect conninfo wn = .ok conn wc)
    (hs : (Postgres.driver conn).status wc = .ok .idle w₀)
    (hb : (Postgres.driver conn).command "BEGIN ISOLATION LEVEL SERIALIZABLE" w₀ = .ok "BEGIN" w₁)
    (ht : (Postgres.driver conn).status w₁ = .ok .inTransaction w₂)
    (hp' : PinRefused guard conn w₂ changedError w₃) :
    ∃ w', Postgres.RollbackAttempt (Postgres.driver conn) w₃ w' ∧
      (PostgresHttp.handleReceiving receive Generated.fresh
        (fun service eventId => PostgresHttp.noting note app
          (PostgresRun.handleReceived (pin guard) conninfo app shape external service eventId))
        inner req ctx).toRawBaseIO w =
        (((do return ← Std.Http.Response.serviceUnavailable.text changedBody) :
          ContextAsync (Std.Http.Response Std.Http.Body.Any)) ctx).toRawBaseIO w' := by
  obtain ⟨w', hattempt, hrecv⟩ := pin_received_changed guard conninfo app shape external route.name eventId
    authenticated conn wn wc w₀ w₁ w₂ w₃ hv hc hs hb ht hp'
  exact ⟨w', hattempt, PostgresHttp.handleReceiving_changed receive (pin guard) conninfo app shape external note
    inner req route hroute ctx w wb text hr eventId wv hver generated wg wn w' hg authenticated hauth hnote hrecv⟩

/-- The cases of the actual `wrap` for one request, cancellation context and IO state, with what it returns (the
    task and the final state). `GET /health`: what the next step returns from the same state. `GET /health/ready`:
    `probe` returned a class, and the result is the fixed response for that class (200 for `ok`, 503 otherwise, with
    the class's label) built from the state `probe` left. Any other request: `admit` returned a decision, and the
    result is what the next step returns from the state the decision left (`admit`), or the fixed 503 built from
    that state (`changed`, `unavailable`). The construction of the fixed responses is named as an equation only. -/
inductive Wrapped (guard : Guard)
    (next : Std.Http.Request Std.Http.Body.Stream → ContextAsync (Std.Http.Response Std.Http.Body.Any))
    (req : Std.Http.Request Std.Http.Body.Stream) (ctx : Std.CancellationContext) (w : Void IO.RealWorld)
    (out : ST.Out IO.RealWorld (MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any)))) : Prop where
  | health (hh : (req.line.method == .get && Http.pathOf req.line.uri == "/health") = true)
      (hn : (next req ctx).toRawBaseIO w = out) : Wrapped guard next req ctx w out
  | ready (r : Log.Readiness) (wr : Void IO.RealWorld)
      (hh : (req.line.method == .get && Http.pathOf req.line.uri == "/health") = false)
      (hr : (req.line.method == .get && Http.pathOf req.line.uri == readyPath) = true)
      (hp : probe guard w = .ok r wr)
      (ho : ((do
          return ← if r == .ok then Std.Http.Response.ok.text r.label
            else Std.Http.Response.serviceUnavailable.text r.label :
          ContextAsync (Std.Http.Response Std.Http.Body.Any)) ctx).toRawBaseIO wr = out) :
      Wrapped guard next req ctx w out
  | admit (wa : Void IO.RealWorld)
      (hh : (req.line.method == .get && Http.pathOf req.line.uri == "/health") = false)
      (hr : (req.line.method == .get && Http.pathOf req.line.uri == readyPath) = false)
      (ha : AppliedGuard.admit guard w = .ok .admit wa)
      (hn : (next req ctx).toRawBaseIO wa = out) : Wrapped guard next req ctx w out
  | changed (wa : Void IO.RealWorld)
      (hh : (req.line.method == .get && Http.pathOf req.line.uri == "/health") = false)
      (hr : (req.line.method == .get && Http.pathOf req.line.uri == readyPath) = false)
      (ha : AppliedGuard.admit guard w = .ok .changed wa)
      (ho : ((do return ← Std.Http.Response.serviceUnavailable.text changedBody :
          ContextAsync (Std.Http.Response Std.Http.Body.Any)) ctx).toRawBaseIO wa = out) :
      Wrapped guard next req ctx w out
  | unavailable (wa : Void IO.RealWorld)
      (hh : (req.line.method == .get && Http.pathOf req.line.uri == "/health") = false)
      (hr : (req.line.method == .get && Http.pathOf req.line.uri == readyPath) = false)
      (ha : AppliedGuard.admit guard w = .ok .unavailable wa)
      (ho : ((do return ← Std.Http.Response.serviceUnavailable.text "backend unavailable" :
          ContextAsync (Std.Http.Response Std.Http.Body.Any)) ctx).toRawBaseIO wa = out) :
      Wrapped guard next req ctx w out

/-- On the readiness route, the wrapper is the fixed response for the class `probe` returned, from the state it
    left. -/
private theorem wrap_probe (guard : Guard) (next) (req : Std.Http.Request Std.Http.Body.Stream)
    (hh : (req.line.method == .get && Http.pathOf req.line.uri == "/health") = false)
    (hr : (req.line.method == .get && Http.pathOf req.line.uri == readyPath) = true)
    (ctx : Std.CancellationContext) (w wr : Void IO.RealWorld) (r : Log.Readiness)
    (hp : probe guard w = .ok r wr) :
    (wrap guard next req ctx).toRawBaseIO w =
      ((do
          return ← if r == .ok then Std.Http.Response.ok.text r.label
            else Std.Http.Response.serviceUnavailable.text r.label :
          ContextAsync (Std.Http.Response Std.Http.Body.Any)) ctx).toRawBaseIO wr := by
  simp only [wrap, hh, hr, Bool.false_eq_true, ↓reduceIte]
  exact immediateIO_bind_of_ok (probe guard) _ ctx w wr r hp

/-- The actual `wrap` returns a task and a final state exactly in one of the cases of `Wrapped`. There is no other
    case: `probe` and `admit` do not end with an error (`probe_ne_error`, `admit_ne_error`). So the next step runs
    only for `GET /health` and after a decision `admit`, with the same request and cancellation context. Says nothing
    about what the next step or the response construction returns, nor about termination. -/
theorem wrap_iff (guard : Guard)
    (next : Std.Http.Request Std.Http.Body.Stream → ContextAsync (Std.Http.Response Std.Http.Body.Any))
    (req : Std.Http.Request Std.Http.Body.Stream) (ctx : Std.CancellationContext) (w : Void IO.RealWorld)
    (out : ST.Out IO.RealWorld (MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any)))) :
    (wrap guard next req ctx).toRawBaseIO w = out ↔ Wrapped guard next req ctx w out := by
  constructor
  · intro h
    cases hh : (req.line.method == .get && Http.pathOf req.line.uri == "/health") with
    | true =>
      have hw : wrap guard next req = next req := by
        simp only [wrap, hh, ↓reduceIte]
      rw [hw] at h
      exact .health hh h
    | false =>
      cases hr : (req.line.method == .get && Http.pathOf req.line.uri == readyPath) with
      | true =>
        cases hp : probe guard w with
        | error e wr => exact absurd hp (probe_ne_error guard w wr e)
        | ok r wr =>
          rw [wrap_probe guard next req hh hr ctx w wr r hp] at h
          exact .ready r wr hh hr hp h
      | false =>
        cases ha : AppliedGuard.admit guard w with
        | error e wa => exact absurd ha (admit_ne_error guard w wa e)
        | ok d wa =>
          cases d with
          | admit =>
            rw [wrap_admit guard next req hh hr ctx w wa ha] at h
            exact .admit wa hh hr ha h
          | changed =>
            rw [wrap_changed guard next req hh hr ctx w wa ha] at h
            exact .changed wa hh hr ha h
          | unavailable =>
            rw [wrap_unavailable guard next req hh hr ctx w wa ha] at h
            exact .unavailable wa hh hr ha h
  · intro h
    cases h with
    | health hh hn =>
      have hw : wrap guard next req = next req := by
        simp only [wrap, hh, ↓reduceIte]
      rw [hw]
      exact hn
    | ready r wr hh hr hp ho => rw [wrap_probe guard next req hh hr ctx w wr r hp]; exact ho
    | admit wa hh hr ha hn => rw [wrap_admit guard next req hh hr ctx w wa ha]; exact hn
    | changed wa hh hr ha ho => rw [wrap_changed guard next req hh hr ctx w wa ha]; exact ho
    | unavailable wa hh hr ha ho => rw [wrap_unavailable guard next req hh hr ctx w wa ha]; exact ho

end Nyxis.Internal.AppliedGuard
