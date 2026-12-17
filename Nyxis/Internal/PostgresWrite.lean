import Nyxis.Internal.Postgres
import Nyxis.Internal.PostgresSql
import Nyxis.Internal.IOTrace

/-! Internal matching of write results (Assumption 1; the conditions for normal termination in Lean, and what a
failure is, are proved below, with the converses and the uniqueness of the stopping place). This is not
authorization. The correspondence between the FFI and the external DB is trusted. The callers match only the
operations of the
plan (`PostgresRun.process` and `PostgresRun.runStaged`, over the commands `planCommands` returned;
`PostgresRun.Checked` names the call); `reader` is also used by
`PostgresRun.receivedBody` for the tag of the insert into `_nyxis_received`. This runs inside the request's
transaction. When `verify` fails, the body of the
transaction fails; for a failed body the callers in `PostgresRun.lean` send no `COMMIT`, make one ROLLBACK attempt and
do not return the planned response (`PostgresRun.handle_error_iff`, `PostgresRun.handleStaged_body_failed`,
`PostgresRun.handleReceived_body_failed`). What PostgreSQL keeps of the transaction is not stated (Assumption 2).
-/
namespace Nyxis.Internal.PostgresWrite
open Nyxis Db LeanPq.Extern
open Nyxis.Internal.IOTrace (bind_ok bind_error)

private def invalid : IO α := throw (IO.userError "Invalid PostgreSQL write result")

structure Reader where
  status : IO ExecStatus
  tag : IO String
  affected : IO String
  rows : IO Int
  columns : IO Int

private def native (action : EIO LeanPq.Error α) : IO α :=
  Internal.native "Invalid PostgreSQL write result" action

def reader (result : PGresult) : Reader where
  status := native (PqResultStatus result)
  tag := native (PqCmdStatus result)
  affected := native (PqCmdTuples result)
  rows := native (PqNtuples result)
  columns := native (PqNfields result)

/-! Each field of the production `reader` is one libpq call on that result with its failure replaced by the fixed
message (`Internal.Wraps`): it returns exactly what the call returned and ends with the fixed error exactly when the
call failed. What libpq returned for the result is not stated. -/

theorem reader_status (result : PGresult) :
    Internal.Wraps "Invalid PostgreSQL write result" (PqResultStatus result) (reader result).status :=
  Internal.native_wraps _ _

theorem reader_tag (result : PGresult) :
    Internal.Wraps "Invalid PostgreSQL write result" (PqCmdStatus result) (reader result).tag :=
  Internal.native_wraps _ _

theorem reader_affected (result : PGresult) :
    Internal.Wraps "Invalid PostgreSQL write result" (PqCmdTuples result) (reader result).affected :=
  Internal.native_wraps _ _

theorem reader_rows (result : PGresult) :
    Internal.Wraps "Invalid PostgreSQL write result" (PqNtuples result) (reader result).rows :=
  Internal.native_wraps _ _

theorem reader_columns (result : PGresult) :
    Internal.Wraps "Invalid PostgreSQL write result" (PqNfields result) (reader result).columns :=
  Internal.native_wraps _ _

/-- Only writes whose result is commandOk with no rows and no columns and an affected count of 0 or 1 are accepted (the
generated SQL is primary-key writes without RETURNING; see `PostgresSql`). Requires the canonical count
notation and an exactly matching command tag (including OID 0 for INSERT). An insert of 0 rows is a conflict; an update
or delete of 0 rows is absent. Writes return no rows.
-/
def extract (op : Operation) (r : Reader) : IO Outcome := do
  let tagPrefix ← match op with
    | .insert _ _ _ => pure "INSERT 0 "
    | .update _ _ _ => pure "UPDATE "
    | .delete _ _ => pure "DELETE "
    | .read _ _ => invalid
  unless (← r.status) == .commandOk do invalid
  unless (← r.rows) == 0 && (← r.columns) == 0 do invalid
  let count ← r.affected
  unless count == "0" || count == "1" do invalid
  unless (← r.tag) == tagPrefix ++ count do invalid
  if count == "1" then return .ok none
  match op with
  | .insert _ _ _ => return .conflict
  | .update _ _ _ | .delete _ _ => return .notFound
  | .read _ _ => invalid

/-- If the real extract terminates normally, the operation is not a read, and fetching the status, row count, column
count, affected count and tag succeeded in consecutive IO states. commandOk, zero rows and columns, a canonical count of
0/1 and the tag corresponding to the operation are checked; 1 becomes success without rows, and 0 becomes a conflict for
an insert or absent for an update/delete. Agreement between the FFI return values and the real DB is not claimed. -/
theorem extract_success (op : Operation) (r : Reader) (actual : Outcome)
    (w w' : Void IO.RealWorld) (h : extract op r w = .ok actual w') :
    ∃ tagStart count w1 w2 w3 w4,
      (match op with
        | .insert _ _ _ => tagStart = "INSERT 0 "
        | .update _ _ _ => tagStart = "UPDATE "
        | .delete _ _ => tagStart = "DELETE "
        | .read _ _ => False) ∧
      r.status w = .ok .commandOk w1 ∧
      r.rows w1 = .ok 0 w2 ∧ r.columns w2 = .ok 0 w3 ∧
      r.affected w3 = .ok count w4 ∧
      r.tag w4 = .ok (tagStart ++ count) w' ∧
      (count = "0" ∨ count = "1") ∧
      actual = (if count = "1" then .ok none else
        match op with
        | .insert _ _ _ => .conflict
        | .update _ _ _ | .delete _ _ | .read _ _ => .notFound) := by
  cases op <;> unfold extract at h
  all_goals replace h := (bind_ok _ _ _ _ _).mp h
  all_goals rcases h with ⟨tagStart, wp, hp, h⟩
  all_goals try { cases hp }
  all_goals cases hp
  all_goals replace h := (bind_ok _ _ _ _ _).mp h
  all_goals rcases h with ⟨status, w1, hs, h⟩
  all_goals by_cases ht : status == .commandOk
  all_goals simp only [ht, ite_true, Bool.false_eq_true, ite_false] at h
  all_goals try { obtain ⟨_, _, hf, _⟩ := (bind_ok _ _ _ _ _).mp h; cases hf }
  all_goals replace h := (bind_ok _ _ _ _ _).mp h
  all_goals rcases h with ⟨rows, w2, hr, h⟩
  all_goals replace h := (bind_ok _ _ _ _ _).mp h
  all_goals rcases h with ⟨columns, w3, hc, h⟩
  all_goals by_cases hd : rows == 0 && columns == 0
  all_goals simp only [hd, ite_true, Bool.false_eq_true, ite_false] at h
  all_goals try { obtain ⟨_, _, hf, _⟩ := (bind_ok _ _ _ _ _).mp h; cases hf }
  all_goals replace h := (bind_ok _ _ _ _ _).mp h
  all_goals rcases h with ⟨count, w4, hn, h⟩
  all_goals by_cases hn' : count == "0" || count == "1"
  all_goals simp only [hn', ite_true, Bool.false_eq_true, ite_false] at h
  all_goals try { obtain ⟨_, _, hf, _⟩ := (bind_ok _ _ _ _ _).mp h; cases hf }
  all_goals replace h := (bind_ok _ _ _ _ _).mp h
  all_goals rcases h with ⟨tag, w5, htag, h⟩
  all_goals split at h
  all_goals try { obtain ⟨_, _, hf, _⟩ := (bind_ok _ _ _ _ _).mp h; cases hf }
  all_goals rename_i htag'
  all_goals have hs' : status = .commandOk := by { cases status <;> first | rfl | cases ht }
  all_goals have hd' : rows = 0 ∧ columns = 0 := by simpa using hd
  all_goals have hn'' : count = "0" ∨ count = "1" := by simpa using hn'
  all_goals subst status
  all_goals obtain ⟨rfl, rfl⟩ := hd'
  all_goals have htag'' := eq_of_beq htag'
  all_goals subst tag
  all_goals by_cases hone : count = "1"
  all_goals simp only [beq_iff_eq, hone, ite_true, ite_false] at h
  all_goals injection h with hv hw
  all_goals subst actual
  all_goals subst w'
  all_goals exact ⟨_, count, w1, w2, w3, w4, rfl, hs, hr, hc, hn, htag, hn'', by simp [hone]⟩

private theorem invalid_error {α : Type} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : (invalid : IO α) w = .error e w') :
    e = IO.userError "Invalid PostgreSQL write result" ∧ w' = w := by
  change EST.Out.error _ _ = EST.Out.error _ _ at h
  cases h
  exact ⟨rfl, rfl⟩

private theorem invalid_bind_error {α β : Type} {f : α → IO β} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : ((invalid : IO α) >>= f) w = .error e w') :
    e = IO.userError "Invalid PostgreSQL write result" ∧ w' = w := by
  rcases (bind_error _ _ _ _ _).mp h with hf | ⟨_, _, hf, _⟩
  · exact invalid_error hf
  · change EST.Out.error _ _ = EST.Out.ok _ _ at hf
    cases hf

/-- Where an `extract` that ended with the error `e` stopped, from the state `w` to the state `w'`. Exactly one of the
    Reader calls failed with that error (`statusFailed`, `rowsFailed`, `columnsFailed`, `affectedFailed`, `tagFailed`),
    or a check refused what the calls before it returned, with the fixed error and without any further IO: the operation
    is a read (`read`: no Reader call at all), the status is not commandOk (`status`), the row count or the column
    count is not zero (`shape`), the affected count is neither `"0"` nor `"1"` (`count`), or the command tag is not the
    operation's tag followed by that count (`tag`). In every case the calls before the stopping point succeeded in
    consecutive IO states, in the order status → row count → column count → affected count → tag, and the calls after
    it were not made. -/
inductive ExtractFailed (op : Operation) (r : Reader) (w : Void IO.RealWorld) (e : IO.Error)
    (w' : Void IO.RealWorld) : Prop where
  | read (table key) :
      op = .read table key → e = IO.userError "Invalid PostgreSQL write result" → w' = w →
      ExtractFailed op r w e w'
  | statusFailed :
      (∀ table key, op ≠ .read table key) → r.status w = .error e w' → ExtractFailed op r w e w'
  | status (status) :
      (∀ table key, op ≠ .read table key) → r.status w = .ok status w' → status ≠ .commandOk →
      e = IO.userError "Invalid PostgreSQL write result" → ExtractFailed op r w e w'
  | rowsFailed (w1) :
      (∀ table key, op ≠ .read table key) → r.status w = .ok .commandOk w1 → r.rows w1 = .error e w' →
      ExtractFailed op r w e w'
  | columnsFailed (rows w1 w2) :
      (∀ table key, op ≠ .read table key) → r.status w = .ok .commandOk w1 → r.rows w1 = .ok rows w2 →
      r.columns w2 = .error e w' → ExtractFailed op r w e w'
  | shape (rows columns w1 w2) :
      (∀ table key, op ≠ .read table key) → r.status w = .ok .commandOk w1 → r.rows w1 = .ok rows w2 →
      r.columns w2 = .ok columns w' → ¬(rows = 0 ∧ columns = 0) →
      e = IO.userError "Invalid PostgreSQL write result" → ExtractFailed op r w e w'
  | affectedFailed (w1 w2 w3) :
      (∀ table key, op ≠ .read table key) → r.status w = .ok .commandOk w1 → r.rows w1 = .ok 0 w2 →
      r.columns w2 = .ok 0 w3 → r.affected w3 = .error e w' → ExtractFailed op r w e w'
  | count (count w1 w2 w3) :
      (∀ table key, op ≠ .read table key) → r.status w = .ok .commandOk w1 → r.rows w1 = .ok 0 w2 →
      r.columns w2 = .ok 0 w3 → r.affected w3 = .ok count w' → count ≠ "0" → count ≠ "1" →
      e = IO.userError "Invalid PostgreSQL write result" → ExtractFailed op r w e w'
  | tagFailed (count w1 w2 w3 w4) :
      (∀ table key, op ≠ .read table key) → r.status w = .ok .commandOk w1 → r.rows w1 = .ok 0 w2 →
      r.columns w2 = .ok 0 w3 → r.affected w3 = .ok count w4 → (count = "0" ∨ count = "1") →
      r.tag w4 = .error e w' → ExtractFailed op r w e w'
  | tag (count tag tagStart w1 w2 w3 w4) :
      (match op with
        | .insert _ _ _ => tagStart = "INSERT 0 "
        | .update _ _ _ => tagStart = "UPDATE "
        | .delete _ _ => tagStart = "DELETE "
        | .read _ _ => False) →
      r.status w = .ok .commandOk w1 → r.rows w1 = .ok 0 w2 →
      r.columns w2 = .ok 0 w3 → r.affected w3 = .ok count w4 → (count = "0" ∨ count = "1") →
      r.tag w4 = .ok tag w' → tag ≠ tagStart ++ count →
      e = IO.userError "Invalid PostgreSQL write result" → ExtractFailed op r w e w'

/-- If the real extract ends with an error, it stopped at exactly one place of `ExtractFailed`: one Reader call failed
    with that error, or one check refused with the fixed error right after the call whose value it checks (for a read,
    before any call). Once all five calls returned and all checks passed, extract does not fail. That the cases are
    exclusive is `ExtractFailed.unique` below, and the converse is `extract_error_iff`. What the FFI behind the Reader
    does is not stated. -/
theorem extract_error (op : Operation) (r : Reader) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : extract op r w = .error e w') : ExtractFailed op r w e w' := by
  cases op <;> unfold extract at h
  case read table key =>
    obtain ⟨rfl, rfl⟩ := invalid_bind_error h
    exact .read table key rfl rfl rfl
  all_goals (
    rcases (bind_error _ _ _ _ _).mp h with hp | ⟨tagStart, wp, hp, h1⟩
    · cases hp
    · cases hp
      rcases (bind_error _ _ _ _ _).mp h1 with hs | ⟨status, w1, hs, h2⟩
      · exact .statusFailed (by intro _ _ hh; cases hh) hs
      · by_cases ht : status == .commandOk
        · simp only [ht, ite_true] at h2
          have hs' : status = .commandOk := by cases status <;> first | rfl | cases ht
          rw [hs'] at hs
          rcases (bind_error _ _ _ _ _).mp h2 with hr | ⟨rows, w2, hr, h3⟩
          · exact .rowsFailed w1 (by intro _ _ hh; cases hh) hs hr
          · rcases (bind_error _ _ _ _ _).mp h3 with hc | ⟨columns, w3, hc, h4⟩
            · exact .columnsFailed rows w1 w2 (by intro _ _ hh; cases hh) hs hr hc
            · by_cases hd : rows == 0 && columns == 0
              · simp only [hd, ite_true] at h4
                have hd' : rows = 0 ∧ columns = 0 := by simpa using hd
                rw [hd'.1] at hr
                rw [hd'.2] at hc
                rcases (bind_error _ _ _ _ _).mp h4 with hn | ⟨count, w4, hn, h5⟩
                · exact .affectedFailed w1 w2 w3 (by intro _ _ hh; cases hh) hs hr hc hn
                · by_cases hn' : count == "0" || count == "1"
                  · simp only [hn', ite_true] at h5
                    have hn'' : count = "0" ∨ count = "1" := by simpa using hn'
                    rcases (bind_error _ _ _ _ _).mp h5 with htag | ⟨tag, w5, htag, h6⟩
                    · exact .tagFailed count w1 w2 w3 w4 (by intro _ _ hh; cases hh) hs hr hc hn hn'' htag
                    · split at h6
                      · by_cases hone : count = "1"
                        all_goals simp only [beq_iff_eq, hone, ite_true, ite_false] at h6
                        all_goals cases h6
                      · rename_i htag'
                        obtain ⟨he, hw⟩ := invalid_bind_error h6
                        rw [hw]
                        exact .tag count tag _ w1 w2 w3 w4 rfl hs hr hc hn hn'' htag
                          (by intro heq; exact htag' (by rw [heq]; exact beq_self_eq_true _)) he
                  · simp only [hn', Bool.false_eq_true, ite_false] at h5
                    obtain ⟨he, hw⟩ := invalid_bind_error h5
                    rw [hw]
                    have hn'' : ¬(count = "0" ∨ count = "1") := by simpa using hn'
                    exact .count count w1 w2 w3 (by intro _ _ hh; cases hh) hs hr hc hn
                      (fun h0 => hn'' (.inl h0)) (fun h1 => hn'' (.inr h1)) he
              · simp only [hd, Bool.false_eq_true, ite_false] at h4
                obtain ⟨he, hw⟩ := invalid_bind_error h4
                rw [hw]
                exact .shape rows columns w1 w2 (by intro _ _ hh; cases hh) hs hr hc (by simpa using hd) he
        · simp only [ht, Bool.false_eq_true, ite_false] at h2
          obtain ⟨he, hw⟩ := invalid_bind_error h2
          rw [hw]
          exact .status status (by intro _ _ hh; cases hh) hs
            (by intro heq; exact ht (by rw [heq]; rfl)) he)

/-- Matches the result against `expected` (the callers in `PostgresRun.lean` pass the result of `Store.apply` on the
issued operation's store). Even a valid SQL result is refused with the fixed error when it does not match
(`verify_refused`); what the callers do then is in the header comment of this file.
-/
def verify (op : Operation) (expected : Outcome) (r : Reader) : IO Unit := do
  let actual ← extract op r
  match actual, expected with
  | .ok none, .ok none | .conflict, .conflict | .notFound, .notFound => pure ()
  | _, _ => invalid

/-- If write matching terminates normally, extract from the same starting IO state returns exactly the expected value,
which is one of: success without rows, conflict, or absent. The matching itself does not change the IO state after
extraction. Agreement between the FFI and the external DB is not claimed. -/
theorem verify_success (op : Operation) (expected : Outcome) (r : Reader)
    (w w' : Void IO.RealWorld)
    (h : verify op expected r w = .ok () w') :
    extract op r w = .ok expected w' ∧
      (expected = .ok none ∨ expected = .conflict ∨ expected = .notFound) := by
  unfold verify at h
  change EST.bind _ _ w = .ok () w' at h
  unfold EST.bind at h
  split at h
  · rename_i actual wm he
    cases actual <;> cases expected <;> simp only at h
    all_goals try { change EST.Out.error _ _ = EST.Out.ok _ _ at h; cases h }
    all_goals try { cases h; exact ⟨he, by simp⟩ }
    rename_i actualRow expectedRow
    cases actualRow <;> cases expectedRow <;> simp only at h
    all_goals try { change EST.Out.error _ _ = EST.Out.ok _ _ at h; cases h }
    cases h
    exact ⟨he, Or.inl rfl⟩
  · cases h

/-- If write matching ends with an error, either extract from the same starting IO state ended with that error (where
    it stopped is `extract_error`), or extract returned a value and matching refused it with the fixed error without
    any further IO — and that value is then not an expected success without rows, conflict or absence. With
    `verify_success`: once extract has returned, matching passes exactly when the returned value is the expected one
    and is one of those three. The converse is `verify_error_iff` below. Agreement between the FFI and the external DB
    is not claimed. -/
theorem verify_error (op : Operation) (expected : Outcome) (r : Reader)
    (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : verify op expected r w = .error e w') :
    extract op r w = .error e w' ∨
      ∃ actual, extract op r w = .ok actual w' ∧
        e = IO.userError "Invalid PostgreSQL write result" ∧
        ¬(actual = expected ∧ (expected = .ok none ∨ expected = .conflict ∨ expected = .notFound)) := by
  unfold verify at h
  rcases (bind_error _ _ _ _ _).mp h with he | ⟨actual, wm, he, h1⟩
  · exact .inl he
  · have key : (e = IO.userError "Invalid PostgreSQL write result" ∧ w' = wm) ∧
        ¬(actual = expected ∧ (expected = .ok none ∨ expected = .conflict ∨ expected = .notFound)) := by
      rcases actual with _ | _ | _ | (_ | _) | _ <;> rcases expected with _ | _ | _ | (_ | _) | _
      all_goals first
        | (change EST.Out.ok _ _ = EST.Out.error _ _ at h1; cases h1)
        | exact ⟨invalid_error h1, by simp⟩
    obtain ⟨⟨rfl, rfl⟩, hn⟩ := key
    exact .inr ⟨actual, he, rfl, hn⟩

/-! ### Named forms of the failures of `extract` and `verify`: the stopping place is unique, and the converses

`extract_success`, `extract_error`, `verify_success` and `verify_error` above each read one direction: from what the
actual function returned to what the Reader calls (for `verify`: `extract`) returned. This section adds the other
direction and the uniqueness, for the actual `extract` and `verify`: `extract_ok_iff`, `extract_error_iff`,
`verify_ok_iff` and `verify_error_iff` are equivalences, and `ExtractFailed.At.unique` / `VerifyFailed.At.unique` say
that at most one named place holds from one starting state. Every Reader call is a function of the IO state it starts
from; nothing here says what the FFI behind the Reader does. -/

/-- What `extract_success` concludes, as one named proposition: the operation is not a read, the five Reader calls
    succeeded in consecutive IO states from `w` to `w'` in the order status → row count → column count → affected
    count → tag, with commandOk, zero rows and columns, a count of `"0"` or `"1"` and the operation's tag followed by
    that count, and `actual` is the value read off the count and the operation. -/
def Extracted (op : Operation) (r : Reader) (actual : Outcome) (w w' : Void IO.RealWorld) : Prop :=
  ∃ tagStart count w1 w2 w3 w4,
    (match op with
      | .insert _ _ _ => tagStart = "INSERT 0 "
      | .update _ _ _ => tagStart = "UPDATE "
      | .delete _ _ => tagStart = "DELETE "
      | .read _ _ => False) ∧
    r.status w = .ok .commandOk w1 ∧
    r.rows w1 = .ok 0 w2 ∧ r.columns w2 = .ok 0 w3 ∧
    r.affected w3 = .ok count w4 ∧
    r.tag w4 = .ok (tagStart ++ count) w' ∧
    (count = "0" ∨ count = "1") ∧
    actual = (if count = "1" then .ok none else
      match op with
      | .insert _ _ _ => .conflict
      | .update _ _ _ | .delete _ _ | .read _ _ => .notFound)

/-- `extract_success`, with its conclusion named. -/
theorem extract_extracted {op : Operation} {r : Reader} {actual : Outcome} {w w' : Void IO.RealWorld}
    (h : extract op r w = .ok actual w') : Extracted op r actual w w' := by
  obtain ⟨t, c, w1, w2, w3, w4, hm, hs, hr, hc, hn, ht, hcnt, ha⟩ := extract_success op r actual w w' h
  refine ⟨t, c, w1, w2, w3, w4, hm, hs, hr, hc, hn, ht, hcnt, ?_⟩
  cases op <;> exact ha

/-- From one starting state, the Reader calls that `Extracted` describes determine the value and the final state. -/
theorem Extracted.unique {op : Operation} {r : Reader} {actual actual₂ : Outcome} {w w' w₂ : Void IO.RealWorld}
    (h : Extracted op r actual w w') (h₂ : Extracted op r actual₂ w w₂) : actual = actual₂ ∧ w' = w₂ := by
  obtain ⟨t, c, w1, w2, w3, w4, hm, hs, hr, hc, hn, ht, -, ha⟩ := h
  obtain ⟨t₂, c₂, v1, v2, v3, v4, hm₂, hs₂, hr₂, hc₂, hn₂, ht₂, -, ha₂⟩ := h₂
  rw [hs] at hs₂; cases hs₂
  rw [hr] at hr₂; cases hr₂
  rw [hc] at hc₂; cases hc₂
  rw [hn] at hn₂; cases hn₂
  have hw : w' = w₂ := by
    have := ht.symm.trans ht₂
    injection this
  exact ⟨ha.trans ha₂.symm, hw⟩

/-- The places at which `extract` can stop, in the order of `ExtractFailed`'s constructors. -/
inductive ExtractStop where
  | read | statusFailed | status | rowsFailed | columnsFailed | shape | affectedFailed | count | tagFailed | tag
  deriving DecidableEq, Repr

/-- `ExtractFailed` with the place named: each case holds exactly the premises of the constructor of the same name. -/
def ExtractFailed.At (op : Operation) (r : Reader) (w : Void IO.RealWorld) (e : IO.Error)
    (w' : Void IO.RealWorld) : ExtractStop → Prop
  | .read => (∃ table key, op = .read table key) ∧ e = IO.userError "Invalid PostgreSQL write result" ∧ w' = w
  | .statusFailed => (∀ table key, op ≠ .read table key) ∧ r.status w = .error e w'
  | .status => (∀ table key, op ≠ .read table key) ∧ ∃ status, r.status w = .ok status w' ∧ status ≠ .commandOk ∧
      e = IO.userError "Invalid PostgreSQL write result"
  | .rowsFailed => (∀ table key, op ≠ .read table key) ∧ ∃ w1, r.status w = .ok .commandOk w1 ∧
      r.rows w1 = .error e w'
  | .columnsFailed => (∀ table key, op ≠ .read table key) ∧ ∃ rows w1 w2, r.status w = .ok .commandOk w1 ∧
      r.rows w1 = .ok rows w2 ∧ r.columns w2 = .error e w'
  | .shape => (∀ table key, op ≠ .read table key) ∧ ∃ rows columns w1 w2, r.status w = .ok .commandOk w1 ∧
      r.rows w1 = .ok rows w2 ∧ r.columns w2 = .ok columns w' ∧ ¬(rows = 0 ∧ columns = 0) ∧
      e = IO.userError "Invalid PostgreSQL write result"
  | .affectedFailed => (∀ table key, op ≠ .read table key) ∧ ∃ w1 w2 w3, r.status w = .ok .commandOk w1 ∧
      r.rows w1 = .ok 0 w2 ∧ r.columns w2 = .ok 0 w3 ∧ r.affected w3 = .error e w'
  | .count => (∀ table key, op ≠ .read table key) ∧ ∃ count w1 w2 w3, r.status w = .ok .commandOk w1 ∧
      r.rows w1 = .ok 0 w2 ∧ r.columns w2 = .ok 0 w3 ∧ r.affected w3 = .ok count w' ∧ count ≠ "0" ∧ count ≠ "1" ∧
      e = IO.userError "Invalid PostgreSQL write result"
  | .tagFailed => (∀ table key, op ≠ .read table key) ∧ ∃ count w1 w2 w3 w4, r.status w = .ok .commandOk w1 ∧
      r.rows w1 = .ok 0 w2 ∧ r.columns w2 = .ok 0 w3 ∧ r.affected w3 = .ok count w4 ∧ (count = "0" ∨ count = "1") ∧
      r.tag w4 = .error e w'
  | .tag => ∃ count tag tagStart w1 w2 w3 w4,
      (match op with
        | .insert _ _ _ => tagStart = "INSERT 0 "
        | .update _ _ _ => tagStart = "UPDATE "
        | .delete _ _ => tagStart = "DELETE "
        | .read _ _ => False) ∧
      r.status w = .ok .commandOk w1 ∧ r.rows w1 = .ok 0 w2 ∧ r.columns w2 = .ok 0 w3 ∧
      r.affected w3 = .ok count w4 ∧ (count = "0" ∨ count = "1") ∧ r.tag w4 = .ok tag w' ∧
      tag ≠ tagStart ++ count ∧ e = IO.userError "Invalid PostgreSQL write result"

/-- `ExtractFailed` holds exactly when one of its ten named cases does. -/
theorem ExtractFailed.iff_at {op : Operation} {r : Reader} {w w' : Void IO.RealWorld} {e : IO.Error} :
    ExtractFailed op r w e w' ↔ ∃ stop, ExtractFailed.At op r w e w' stop := by
  constructor
  · intro h
    cases h with
    | read t k ho he hw => exact ⟨.read, ⟨t, k, ho⟩, he, hw⟩
    | statusFailed ho hs => exact ⟨.statusFailed, ho, hs⟩
    | status s ho hs hne he => exact ⟨.status, ho, s, hs, hne, he⟩
    | rowsFailed w1 ho hs hr => exact ⟨.rowsFailed, ho, w1, hs, hr⟩
    | columnsFailed rows w1 w2 ho hs hr hc => exact ⟨.columnsFailed, ho, rows, w1, w2, hs, hr, hc⟩
    | shape rows cols w1 w2 ho hs hr hc hd he => exact ⟨.shape, ho, rows, cols, w1, w2, hs, hr, hc, hd, he⟩
    | affectedFailed w1 w2 w3 ho hs hr hc hn => exact ⟨.affectedFailed, ho, w1, w2, w3, hs, hr, hc, hn⟩
    | count c w1 w2 w3 ho hs hr hc hn h0 h1 he => exact ⟨.count, ho, c, w1, w2, w3, hs, hr, hc, hn, h0, h1, he⟩
    | tagFailed c w1 w2 w3 w4 ho hs hr hc hn hcnt ht =>
      exact ⟨.tagFailed, ho, c, w1, w2, w3, w4, hs, hr, hc, hn, hcnt, ht⟩
    | tag c t ts w1 w2 w3 w4 hm hs hr hc hn hcnt ht hne he =>
      exact ⟨.tag, c, t, ts, w1, w2, w3, w4, hm, hs, hr, hc, hn, hcnt, ht, hne, he⟩
  · rintro ⟨stop, h⟩
    cases stop with
    | read => obtain ⟨⟨t, k, ho⟩, he, hw⟩ := h; exact .read t k ho he hw
    | statusFailed => obtain ⟨ho, hs⟩ := h; exact .statusFailed ho hs
    | status => obtain ⟨ho, s, hs, hne, he⟩ := h; exact .status s ho hs hne he
    | rowsFailed => obtain ⟨ho, w1, hs, hr⟩ := h; exact .rowsFailed w1 ho hs hr
    | columnsFailed => obtain ⟨ho, rows, w1, w2, hs, hr, hc⟩ := h; exact .columnsFailed rows w1 w2 ho hs hr hc
    | shape => obtain ⟨ho, rows, cols, w1, w2, hs, hr, hc, hd, he⟩ := h; exact .shape rows cols w1 w2 ho hs hr hc hd he
    | affectedFailed => obtain ⟨ho, w1, w2, w3, hs, hr, hc, hn⟩ := h; exact .affectedFailed w1 w2 w3 ho hs hr hc hn
    | count =>
      obtain ⟨ho, c, w1, w2, w3, hs, hr, hc, hn, h0, h1, he⟩ := h
      exact .count c w1 w2 w3 ho hs hr hc hn h0 h1 he
    | tagFailed =>
      obtain ⟨ho, c, w1, w2, w3, w4, hs, hr, hc, hn, hcnt, ht⟩ := h
      exact .tagFailed c w1 w2 w3 w4 ho hs hr hc hn hcnt ht
    | tag =>
      obtain ⟨c, t, ts, w1, w2, w3, w4, hm, hs, hr, hc, hn, hcnt, ht, hne, he⟩ := h
      exact .tag c t ts w1 w2 w3 w4 hm hs hr hc hn hcnt ht hne he

/-- The ten named cases are exclusive: for one operation, Reader and starting state at most one of them holds, and
    the error and the final state are determined by the starting state. -/
theorem ExtractFailed.At.unique {op : Operation} {r : Reader} {w w' w₂ : Void IO.RealWorld} {e e₂ : IO.Error}
    {stop stop₂ : ExtractStop}
    (h : ExtractFailed.At op r w e w' stop) (h₂ : ExtractFailed.At op r w e₂ w₂ stop₂) :
    stop = stop₂ ∧ e = e₂ ∧ w' = w₂ := by
  cases op <;> cases stop <;> cases stop₂ <;> simp only [ExtractFailed.At] at h h₂ <;> grind

/-- The cases of `ExtractFailed` are exclusive as written: two proofs of it from one starting state name the same
    place, the same error and the same final state. -/
theorem ExtractFailed.unique {op : Operation} {r : Reader} {w w' w₂ : Void IO.RealWorld} {e e₂ : IO.Error}
    (h : ExtractFailed op r w e w') (h₂ : ExtractFailed op r w e₂ w₂) :
    e = e₂ ∧ w' = w₂ ∧ ∃ stop, ExtractFailed.At op r w e w' stop ∧
      ∀ stop₂, ExtractFailed.At op r w e₂ w₂ stop₂ → stop₂ = stop := by
  obtain ⟨stop, hs⟩ := ExtractFailed.iff_at.mp h
  obtain ⟨stop₂, hs₂⟩ := ExtractFailed.iff_at.mp h₂
  obtain ⟨rfl, rfl, rfl⟩ := hs.unique hs₂
  exact ⟨rfl, rfl, stop, hs, fun s hs' => (hs.unique hs').1.symm⟩

/-- A named failure and the Reader calls of a successful extraction do not both hold from one starting state. -/
theorem ExtractFailed.At.not_extracted {op : Operation} {r : Reader} {w w' w₂ : Void IO.RealWorld} {e : IO.Error}
    {stop : ExtractStop} {actual : Outcome}
    (h : ExtractFailed.At op r w e w' stop) : ¬Extracted op r actual w w₂ := by
  rintro ⟨t, c, w1, w2, w3, w4, hm, hs, hr, hc, hn, ht, hcnt, -⟩
  cases op <;> cases stop <;> simp only [ExtractFailed.At] at h hm <;> grind

/-- The Reader calls of `Extracted` make the actual `extract` return that value in that state: the converse of
    `extract_success`. -/
theorem Extracted.extract_ok {op : Operation} {r : Reader} {actual : Outcome} {w w' : Void IO.RealWorld}
    (h : Extracted op r actual w w') : extract op r w = .ok actual w' := by
  cases hx : extract op r w with
  | ok a wa =>
    obtain ⟨rfl, rfl⟩ := h.unique (extract_extracted hx)
    rfl
  | error e we =>
    obtain ⟨stop, hs⟩ := ExtractFailed.iff_at.mp (extract_error op r w we e hx)
    exact absurd h hs.not_extracted

/-- The actual `extract` returns a value exactly when the Reader calls are those of `Extracted`. -/
theorem extract_ok_iff (op : Operation) (r : Reader) (actual : Outcome) (w w' : Void IO.RealWorld) :
    extract op r w = .ok actual w' ↔ Extracted op r actual w w' :=
  ⟨extract_extracted, Extracted.extract_ok⟩

/-- A Reader that behaves as a case of `ExtractFailed` says makes the actual `extract` end with that error in that
    state: the converse of `extract_error`. -/
theorem ExtractFailed.extract_fails {op : Operation} {r : Reader} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : ExtractFailed op r w e w') : extract op r w = .error e w' := by
  cases hx : extract op r w with
  | ok a wa =>
    obtain ⟨stop, hs⟩ := ExtractFailed.iff_at.mp h
    exact absurd (extract_extracted hx) hs.not_extracted
  | error e₂ w₂ =>
    obtain ⟨rfl, rfl, -⟩ := h.unique (extract_error op r w w₂ e₂ hx)
    rfl

/-- The actual `extract` ends with an error exactly when a case of `ExtractFailed` holds. -/
theorem extract_error_iff (op : Operation) (r : Reader) (w w' : Void IO.RealWorld) (e : IO.Error) :
    extract op r w = .error e w' ↔ ExtractFailed op r w e w' :=
  ⟨extract_error op r w w' e, ExtractFailed.extract_fails⟩

/-- The place at which a failed `extract` stopped is unique: one named case holds, and no other named case holds
    for the same operation, Reader and starting state, with any error or final state. -/
theorem extract_error_unique (op : Operation) (r : Reader) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : extract op r w = .error e w') :
    ∃ stop, ExtractFailed.At op r w e w' stop ∧
      ∀ stop₂ e₂ w₂, ExtractFailed.At op r w e₂ w₂ stop₂ → stop₂ = stop ∧ e₂ = e ∧ w₂ = w' := by
  obtain ⟨stop, hs⟩ := ExtractFailed.iff_at.mp (extract_error op r w w' e h)
  refine ⟨stop, hs, fun stop₂ e₂ w₂ h₂ => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := hs.unique h₂
  exact ⟨rfl, rfl, rfl⟩

/-- An `extract` that returned the expected value, one of the three that matching accepts, makes the actual `verify`
    terminate normally in the same state: the converse of `verify_success`. -/
theorem verify_ok {op : Operation} {expected : Outcome} {r : Reader} {w w' : Void IO.RealWorld}
    (hx : extract op r w = .ok expected w')
    (ha : expected = .ok none ∨ expected = .conflict ∨ expected = .notFound) :
    verify op expected r w = .ok () w' := by
  cases hv : verify op expected r w with
  | ok u wu =>
    obtain ⟨hx₂, -⟩ := verify_success op expected r w wu hv
    rw [hx] at hx₂; cases hx₂
    rfl
  | error e we =>
    rcases verify_error op expected r w we e hv with hx₂ | ⟨actual, hx₂, -, hn⟩
    · rw [hx] at hx₂; cases hx₂
    · rw [hx] at hx₂; cases hx₂
      exact absurd ⟨rfl, ha⟩ hn

/-- The actual `verify` terminates normally exactly when `extract` from the same starting state returns the expected
    value in the same final state and that value is a success without a row, a conflict or an absence. -/
theorem verify_ok_iff (op : Operation) (expected : Outcome) (r : Reader) (w w' : Void IO.RealWorld) :
    verify op expected r w = .ok () w' ↔
      extract op r w = .ok expected w' ∧
        (expected = .ok none ∨ expected = .conflict ∨ expected = .notFound) :=
  ⟨verify_success op expected r w w', fun h => verify_ok h.1 h.2⟩

/-- An `extract` that ended with an error makes the actual `verify` end with that error in that state. -/
theorem verify_extract_error {op : Operation} {expected : Outcome} {r : Reader} {w w' : Void IO.RealWorld}
    {e : IO.Error} (hx : extract op r w = .error e w') : verify op expected r w = .error e w' := by
  cases hv : verify op expected r w with
  | ok u wu =>
    obtain ⟨hx₂, -⟩ := verify_success op expected r w wu hv
    rw [hx] at hx₂; cases hx₂
  | error e₂ w₂ =>
    rcases verify_error op expected r w w₂ e₂ hv with hx₂ | ⟨actual, hx₂, -, -⟩
    · rw [hx] at hx₂; cases hx₂
      rfl
    · rw [hx] at hx₂; cases hx₂

/-- An `extract` that returned a value which is not the expected one, or with an expected value that is none of the
    three that matching accepts, makes the actual `verify` end with the fixed error in the state `extract` left. -/
theorem verify_refused {op : Operation} {expected actual : Outcome} {r : Reader} {w w' : Void IO.RealWorld}
    (hx : extract op r w = .ok actual w')
    (hn : ¬(actual = expected ∧ (expected = .ok none ∨ expected = .conflict ∨ expected = .notFound))) :
    verify op expected r w = .error (IO.userError "Invalid PostgreSQL write result") w' := by
  cases hv : verify op expected r w with
  | ok u wu =>
    obtain ⟨hx₂, ha⟩ := verify_success op expected r w wu hv
    rw [hx] at hx₂; cases hx₂
    exact absurd ⟨rfl, ha⟩ hn
  | error e₂ w₂ =>
    rcases verify_error op expected r w w₂ e₂ hv with hx₂ | ⟨actual₂, hx₂, rfl, -⟩
    · rw [hx] at hx₂; cases hx₂
    · rw [hx] at hx₂; cases hx₂
      rfl

/-- The places at which `verify` can stop: at a named place of `extract`, or at the refusal of the value that
    `extract` returned. -/
inductive VerifyStop where
  | extract (stop : ExtractStop) | refused
  deriving DecidableEq, Repr

/-- Where a `verify` that ended with the error `e` stopped, from the state `w` to the state `w'`, with the place
    named: `extract` stopped at the named place of `ExtractFailed.At` with that error, or `extract` returned a value
    in the state `w'` and matching refused it with the fixed error — the value is not the expected one, or the
    expected value is none of a success without a row, a conflict and an absence. -/
def VerifyFailed.At (op : Operation) (expected : Outcome) (r : Reader) (w : Void IO.RealWorld) (e : IO.Error)
    (w' : Void IO.RealWorld) : VerifyStop → Prop
  | .extract stop => ExtractFailed.At op r w e w' stop
  | .refused => ∃ actual, extract op r w = .ok actual w' ∧ e = IO.userError "Invalid PostgreSQL write result" ∧
      ¬(actual = expected ∧ (expected = .ok none ∨ expected = .conflict ∨ expected = .notFound))

/-- The actual `verify` ends with an error exactly in the two cases of `verify_error`: `extract` ended with that
    error, or `extract` returned a value that matching refused with the fixed error. -/
theorem verify_error_iff (op : Operation) (expected : Outcome) (r : Reader) (w w' : Void IO.RealWorld)
    (e : IO.Error) :
    verify op expected r w = .error e w' ↔
      (extract op r w = .error e w' ∨
        ∃ actual, extract op r w = .ok actual w' ∧
          e = IO.userError "Invalid PostgreSQL write result" ∧
          ¬(actual = expected ∧ (expected = .ok none ∨ expected = .conflict ∨ expected = .notFound))) := by
  constructor
  · exact verify_error op expected r w w' e
  · rintro (hx | ⟨actual, hx, rfl, hn⟩)
    · exact verify_extract_error hx
    · exact verify_refused hx hn

/-- The actual `verify` ends with an error exactly when one named place of `VerifyFailed.At` holds. -/
theorem verify_error_iff_at (op : Operation) (expected : Outcome) (r : Reader) (w w' : Void IO.RealWorld)
    (e : IO.Error) :
    verify op expected r w = .error e w' ↔ ∃ stop, VerifyFailed.At op expected r w e w' stop := by
  rw [verify_error_iff]
  constructor
  · rintro (hx | h)
    · obtain ⟨stop, hs⟩ := ExtractFailed.iff_at.mp (extract_error op r w w' e hx)
      exact ⟨.extract stop, hs⟩
    · exact ⟨.refused, h⟩
  · rintro ⟨stop, h⟩
    cases stop with
    | extract stop => exact .inl (ExtractFailed.iff_at.mpr ⟨stop, h⟩).extract_fails
    | refused => exact .inr h

/-- The named places of a failed `verify` are exclusive: for one operation, expected value, Reader and starting
    state at most one of them holds — including the place inside `extract` — and the error and the final state are
    determined by the starting state. -/
theorem VerifyFailed.At.unique {op : Operation} {expected : Outcome} {r : Reader} {w w' w₂ : Void IO.RealWorld}
    {e e₂ : IO.Error} {stop stop₂ : VerifyStop}
    (h : VerifyFailed.At op expected r w e w' stop) (h₂ : VerifyFailed.At op expected r w e₂ w₂ stop₂) :
    stop = stop₂ ∧ e = e₂ ∧ w' = w₂ := by
  cases stop with
  | extract s =>
    cases stop₂ with
    | extract s₂ =>
      obtain ⟨rfl, rfl, rfl⟩ := ExtractFailed.At.unique h h₂
      exact ⟨rfl, rfl, rfl⟩
    | refused =>
      obtain ⟨actual, hx, -, -⟩ := h₂
      exact absurd (extract_extracted hx) h.not_extracted
  | refused =>
    obtain ⟨actual, hx, rfl, -⟩ := h
    cases stop₂ with
    | extract s₂ => exact absurd (extract_extracted hx) h₂.not_extracted
    | refused =>
      obtain ⟨actual₂, hx₂, rfl, -⟩ := h₂
      rw [hx] at hx₂; cases hx₂
      exact ⟨rfl, rfl, rfl⟩

/-- The place at which a failed `verify` stopped is unique: one named place holds, and no other named place holds
    for the same operation, expected value, Reader and starting state, with any error or final state. -/
theorem verify_error_unique (op : Operation) (expected : Outcome) (r : Reader) (w w' : Void IO.RealWorld)
    (e : IO.Error) (h : verify op expected r w = .error e w') :
    ∃ stop, VerifyFailed.At op expected r w e w' stop ∧
      ∀ stop₂ e₂ w₂, VerifyFailed.At op expected r w e₂ w₂ stop₂ → stop₂ = stop ∧ e₂ = e ∧ w₂ = w' := by
  obtain ⟨stop, hs⟩ := (verify_error_iff_at op expected r w w' e).mp h
  refine ⟨stop, hs, fun stop₂ e₂ w₂ h₂ => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := hs.unique h₂
  exact ⟨rfl, rfl, rfl⟩

end Nyxis.Internal.PostgresWrite
