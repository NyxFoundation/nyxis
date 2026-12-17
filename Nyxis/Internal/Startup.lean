import Nyxis.Internal.Log
import Nyxis.Internal.IOTrace

/-! The settings read by a server's `main` before `ApprovedServer.serve` (outside the main theorem; what a successful
read returned and what a refused read did are proved at the end of this file). Each refusal goes through `Log.refuse`:
one fixed text naming only the setting, never its value, and exit 1 under `Log.run`
(`Log.run_ok_iff`, `Log.run_refuse_ok_iff`). The text is one line when the
setting's name, which the caller passes, holds no line feed and no carriage return (`Log.Event.line_unbroken_iff`). -/
namespace Nyxis.Internal.Startup

/-- The port from the command-line arguments: none (8080) or one number from 1 to 65535. -/
def port (args : List String) : IO UInt16 :=
  match args with
  | [] => pure 8080
  | [s] => match s.toNat? with
    | some n => if 0 < n && n ≤ 65535 then pure n.toUInt16 else Log.refuse .arguments
    | none => Log.refuse .arguments
  | _ => Log.refuse .arguments

/-- A required setting: absent refuses as `required`; blank or containing NUL refuses as `invalid`. -/
def required (name : String) : IO String := do
  let some value ← IO.getEnv name | Log.refuse (.required name)
  if value.trimAscii.isEmpty || value.contains '\x00' then Log.refuse (.invalid name)
  pure value

/-- A setting checked by `valid`: absent refuses as `required`; a value failing `valid` refuses as `invalid`. -/
def requiredWith (name : String) (valid : String → Bool) : IO String := do
  let some value ← IO.getEnv name | Log.refuse (.required name)
  unless valid value do Log.refuse (.invalid name)
  pure value

/-! ### What a successful read of a setting returned -/

/-- If the actual `port` terminates normally, it performed no IO, and the port is 8080 for no argument and otherwise
    the number from 1 to 65535 that the single argument reads as (`String.toNat?`). -/
theorem port_success (args : List String) (w w' : Void IO.RealWorld) (p : UInt16)
    (h : port args w = .ok p w') :
    w' = w ∧ ((args = [] ∧ p = 8080) ∨
      ∃ s n, args = [s] ∧ s.toNat? = some n ∧ 0 < n ∧ n ≤ 65535 ∧ p = n.toUInt16) := by
  unfold port at h
  split at h
  · cases h; exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  · rename_i s
    cases hm : s.toNat? with
    | none =>
      simp only [hm] at h
      obtain ⟨we, he⟩ := Log.refuse_result (α := UInt16) .arguments w
      rw [he] at h; cases h
    | some n =>
      simp only [hm] at h
      split at h
      · rename_i hb
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        exact ⟨rfl, .inr ⟨s, n, rfl, hm, hb.1, hb.2, rfl⟩⟩
      · obtain ⟨we, he⟩ := Log.refuse_result (α := UInt16) .arguments w
        rw [he] at h; cases h
  · obtain ⟨we, he⟩ := Log.refuse_result (α := UInt16) .arguments w
    rw [he] at h; cases h

/-- If the actual `required` terminates normally, the environment variable was read once and was present, the result is
    its text unchanged, and that text is not blank (not empty after trimming ASCII whitespace) and contains no NUL.
    Normal termination is the only premise; what the operating system returns for the variable is not stated. -/
theorem required_success (name : String) (w w' : Void IO.RealWorld) (value : String)
    (h : required name w = .ok value w') :
    (IO.getEnv name : IO (Option String)) w = .ok (some value) w' ∧
      value.trimAscii.isEmpty = false ∧ value.contains '\x00' = false := by
  unfold required at h
  obtain ⟨o, wm, hg, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  cases o with
  | none =>
    obtain ⟨we, he⟩ := Log.refuse_result (α := String) (.required name) wm
    simp only [he] at h
    cases h
  | some raw =>
    dsimp only at h
    split at h
    · obtain ⟨we, he⟩ := Log.refuse_result (α := PUnit) (.invalid name) wm
      obtain ⟨a, wn, h1, _⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
      rw [he] at h1; cases h1
    · rename_i hv
      cases h
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hv
      exact ⟨hg, hv.1, hv.2⟩

/-- If the actual `requiredWith` terminates normally, the environment variable was read once and was present, the
    result is its text unchanged, and that text passed `valid`. -/
theorem requiredWith_success (name : String) (valid : String → Bool) (w w' : Void IO.RealWorld) (value : String)
    (h : requiredWith name valid w = .ok value w') :
    (IO.getEnv name : IO (Option String)) w = .ok (some value) w' ∧ valid value = true := by
  unfold requiredWith at h
  obtain ⟨o, wm, hg, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  cases o with
  | none =>
    obtain ⟨we, he⟩ := Log.refuse_result (α := String) (.required name) wm
    simp only [he] at h
    cases h
  | some raw =>
    dsimp only at h
    split at h
    · rename_i hv
      cases h
      exact ⟨hg, hv⟩
    · obtain ⟨we, he⟩ := Log.refuse_result (α := PUnit) (.invalid name) wm
      obtain ⟨a, wn, h1, _⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
      rw [he] at h1; cases h1

/-! ### What a refused read of a setting did

The readers have no other way to fail than the ones listed: `port` performs no IO of its own, and `required` /
`requiredWith` read the environment variable once. That read is an action of `BaseIO`, so it does not end with an
error (`IOTrace.baseIO_ne_error`), and the only failures are the fixed refusals. -/

/-- If the actual `port` ends with an error, the error is the fixed refusal `arguments` (its line names no argument),
    the only IO was the one write of that line (`Log.emit`), and the arguments are neither empty nor a single text
    that reads as a number from 1 to 65535. -/
theorem port_error (args : List String) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : port args w = .error e w') :
    e = IO.userError (Log.Event.refused .arguments).line ∧ Log.emit (.refused .arguments) w = .ok () w' ∧
      args ≠ [] ∧ ∀ s n, args = [s] → s.toNat? = some n → ¬(0 < n ∧ n ≤ 65535) := by
  unfold port at h
  cases args with
  | nil => cases h
  | cons a t =>
    cases t with
    | nil =>
      dsimp only at h
      cases hm : a.toNat? with
      | none =>
        simp only [hm] at h
        obtain ⟨rfl, hemit⟩ := Log.refuse_error h
        exact ⟨rfl, hemit, by simp, fun s n hs hn => by cases hs; rw [hm] at hn; cases hn⟩
      | some n =>
        simp only [hm] at h
        split at h
        · cases h
        · rename_i hb
          obtain ⟨rfl, hemit⟩ := Log.refuse_error h
          refine ⟨rfl, hemit, by simp, fun s n' hs hn => ?_⟩
          cases hs
          rw [hm] at hn
          cases hn
          simpa [Bool.and_eq_true, decide_eq_true_eq] using hb
    | cons b t' =>
      dsimp only at h
      obtain ⟨rfl, hemit⟩ := Log.refuse_error h
      exact ⟨rfl, hemit, by simp, fun s n hs => by cases hs⟩

/-- If the actual `required` ends with an error, one of these two happened. The environment variable was read once
    and was absent, and the error is the fixed refusal `required` naming the variable. Or it was read once and was
    present with a text that is blank or contains NUL, and the error is the fixed refusal `invalid` naming the
    variable. In both the only IO after the read is the one write of the refusal's line (`Log.emit`), which names the
    variable and never its value. The read itself does not end with an error (`IOTrace.baseIO_ne_error`). -/
theorem required_error (name : String) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : required name w = .error e w') :
    (∃ wm, (IO.getEnv name : IO (Option String)) w = .ok none wm ∧
      e = IO.userError (Log.Event.refused (.required name)).line ∧
      Log.emit (.refused (.required name)) wm = .ok () w') ∨
    ∃ value wm, (IO.getEnv name : IO (Option String)) w = .ok (some value) wm ∧
      (value.trimAscii.isEmpty || value.contains '\x00') = true ∧
      e = IO.userError (Log.Event.refused (.invalid name)).line ∧
      Log.emit (.refused (.invalid name)) wm = .ok () w' := by
  unfold required at h
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with hg | ⟨o, wm, hg, h⟩
  · exact absurd hg (IOTrace.baseIO_ne_error _ w w' e)
  · cases o with
    | none =>
      dsimp only at h
      obtain ⟨rfl, hemit⟩ := Log.refuse_error h
      exact .inl ⟨wm, hg, rfl, hemit⟩
    | some raw =>
      dsimp only at h
      split at h
      · rename_i hv
        rcases (IOTrace.bind_error _ _ _ _ _).mp h with h1 | ⟨a, wn, h1, _⟩
        · obtain ⟨rfl, hemit⟩ := Log.refuse_error h1
          exact .inr ⟨raw, wm, hg, hv, rfl, hemit⟩
        · obtain ⟨we, he⟩ := Log.refuse_result (α := PUnit) (.invalid name) wm
          rw [he] at h1
          cases h1
      · cases h

/-- If the actual `requiredWith` ends with an error, one of these two happened. The environment variable was read
    once and was absent, and the error is the fixed refusal `required` naming the variable. Or it was read once and
    was present with a text that does not pass `valid`, and the error is the fixed refusal `invalid` naming the
    variable. In both the only IO after the read is the one write of the refusal's line (`Log.emit`). The read itself
    does not end with an error (`IOTrace.baseIO_ne_error`). -/
theorem requiredWith_error (name : String) (valid : String → Bool) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : requiredWith name valid w = .error e w') :
    (∃ wm, (IO.getEnv name : IO (Option String)) w = .ok none wm ∧
      e = IO.userError (Log.Event.refused (.required name)).line ∧
      Log.emit (.refused (.required name)) wm = .ok () w') ∨
    ∃ value wm, (IO.getEnv name : IO (Option String)) w = .ok (some value) wm ∧ valid value = false ∧
      e = IO.userError (Log.Event.refused (.invalid name)).line ∧
      Log.emit (.refused (.invalid name)) wm = .ok () w' := by
  unfold requiredWith at h
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with hg | ⟨o, wm, hg, h⟩
  · exact absurd hg (IOTrace.baseIO_ne_error _ w w' e)
  · cases o with
    | none =>
      dsimp only at h
      obtain ⟨rfl, hemit⟩ := Log.refuse_error h
      exact .inl ⟨wm, hg, rfl, hemit⟩
    | some raw =>
      dsimp only at h
      split at h
      · cases h
      · rename_i hv
        rcases (IOTrace.bind_error _ _ _ _ _).mp h with h1 | ⟨a, wn, h1, _⟩
        · obtain ⟨rfl, hemit⟩ := Log.refuse_error h1
          exact .inr ⟨raw, wm, hg, by simpa using hv, rfl, hemit⟩
        · obtain ⟨we, he⟩ := Log.refuse_result (α := PUnit) (.invalid name) wm
          rw [he] at h1
          cases h1

/-! ### The converses: when the actual functions return and when they fail -/

/-- `port_success` with its converse: the actual `port` returns `p` at the state `w'` exactly when the state is
    unchanged and either there is no argument and `p` is 8080, or the single argument reads as a number from 1 to
    65535 and `p` is that number. -/
theorem port_ok_iff (args : List String) (w w' : Void IO.RealWorld) (p : UInt16) :
    port args w = .ok p w' ↔
      w' = w ∧ ((args = [] ∧ p = 8080) ∨
        ∃ s n, args = [s] ∧ s.toNat? = some n ∧ 0 < n ∧ n ≤ 65535 ∧ p = n.toUInt16) := by
  refine ⟨port_success args w w' p, ?_⟩
  rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨s, n, rfl, hn, h0, h1, rfl⟩⟩
  · rfl
  · unfold port
    have hb : (decide (0 < n) && decide (n ≤ 65535)) = true := by simp [h0, h1]
    simp only [hn, hb, ↓reduceIte]
    rfl

/-- `port_error` with its converse: the actual `port` ends with the error `e` at the state `w'` exactly when `e` is
    the fixed refusal `arguments`, the one call of `Log.emit` for it returned at `w'`, and the arguments are neither
    empty nor a single text that reads as a number from 1 to 65535. -/
theorem port_error_iff (args : List String) (w w' : Void IO.RealWorld) (e : IO.Error) :
    port args w = .error e w' ↔
      e = IO.userError (Log.Event.refused .arguments).line ∧ Log.emit (.refused .arguments) w = .ok () w' ∧
        args ≠ [] ∧ ∀ s n, args = [s] → s.toNat? = some n → ¬(0 < n ∧ n ≤ 65535) := by
  refine ⟨port_error args w w' e, ?_⟩
  rintro ⟨rfl, hemit, hne, hrange⟩
  have hr : (Log.refuse .arguments : IO UInt16) w = .error _ w' :=
    (Log.refuse_error_iff _ _ _ _).mpr ⟨rfl, hemit⟩
  unfold port
  cases args with
  | nil => exact absurd rfl hne
  | cons a t =>
    cases t with
    | nil =>
      dsimp only
      cases hm : a.toNat? with
      | none => exact hr
      | some n =>
        have hb : (decide (0 < n) && decide (n ≤ 65535)) = false := by
          have := hrange a n rfl hm
          simpa [Bool.and_eq_false_iff] using this
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact hr
    | cons b t' => exact hr

/-- `required_success` with its converse: the actual `required` returns `value` at the state `w'` exactly when the
    one read of the environment variable returned that text at `w'` and the text is not blank and contains no NUL.
    What the operating system returns for the variable is not stated. -/
theorem required_ok_iff (name : String) (w w' : Void IO.RealWorld) (value : String) :
    required name w = .ok value w' ↔
      (IO.getEnv name : IO (Option String)) w = .ok (some value) w' ∧
        value.trimAscii.isEmpty = false ∧ value.contains '\x00' = false := by
  refine ⟨required_success name w w' value, ?_⟩
  rintro ⟨hg, h1, h2⟩
  unfold required
  rw [IOTrace.bind_of_ok hg]
  simp only [h1, h2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- `requiredWith_success` with its converse: the actual `requiredWith` returns `value` at the state `w'` exactly when
    the one read of the environment variable returned that text at `w'` and the text passes `valid`. -/
theorem requiredWith_ok_iff (name : String) (valid : String → Bool) (w w' : Void IO.RealWorld) (value : String) :
    requiredWith name valid w = .ok value w' ↔
      (IO.getEnv name : IO (Option String)) w = .ok (some value) w' ∧ valid value = true := by
  refine ⟨requiredWith_success name valid w w' value, ?_⟩
  rintro ⟨hg, hv⟩
  unfold requiredWith
  rw [IOTrace.bind_of_ok hg]
  simp only [hv, ↓reduceIte]
  rfl

/-- `required_error` with its converse: the actual `required` ends with the error `e` at the state `w'` exactly in
    the two cases of `required_error` (the variable absent, or present with a blank or NUL-containing text; in each
    the fixed refusal naming the variable, and the one call of `Log.emit` from the state the read left, returning at
    `w'`). -/
theorem required_error_iff (name : String) (w w' : Void IO.RealWorld) (e : IO.Error) :
    required name w = .error e w' ↔
      (∃ wm, (IO.getEnv name : IO (Option String)) w = .ok none wm ∧
        e = IO.userError (Log.Event.refused (.required name)).line ∧
        Log.emit (.refused (.required name)) wm = .ok () w') ∨
      ∃ value wm, (IO.getEnv name : IO (Option String)) w = .ok (some value) wm ∧
        (value.trimAscii.isEmpty || value.contains '\x00') = true ∧
        e = IO.userError (Log.Event.refused (.invalid name)).line ∧
        Log.emit (.refused (.invalid name)) wm = .ok () w' := by
  refine ⟨required_error name w w' e, ?_⟩
  rintro (⟨wm, hg, rfl, hemit⟩ | ⟨value, wm, hg, hv, rfl, hemit⟩)
  · unfold required
    rw [IOTrace.bind_of_ok hg]
    exact (Log.refuse_error_iff _ _ _ _).mpr ⟨rfl, hemit⟩
  · unfold required
    rw [IOTrace.bind_of_ok hg]
    simp only [hv, ↓reduceIte]
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl ((Log.refuse_error_iff _ _ _ _).mpr ⟨rfl, hemit⟩))

/-- `requiredWith_error` with its converse: the actual `requiredWith` ends with the error `e` at the state `w'`
    exactly in the two cases of `requiredWith_error` (the variable absent, or present with a text that does not pass
    `valid`; in each the fixed refusal naming the variable, and the one call of `Log.emit` from the state the read
    left, returning at `w'`). -/
theorem requiredWith_error_iff (name : String) (valid : String → Bool) (w w' : Void IO.RealWorld) (e : IO.Error) :
    requiredWith name valid w = .error e w' ↔
      (∃ wm, (IO.getEnv name : IO (Option String)) w = .ok none wm ∧
        e = IO.userError (Log.Event.refused (.required name)).line ∧
        Log.emit (.refused (.required name)) wm = .ok () w') ∨
      ∃ value wm, (IO.getEnv name : IO (Option String)) w = .ok (some value) wm ∧ valid value = false ∧
        e = IO.userError (Log.Event.refused (.invalid name)).line ∧
        Log.emit (.refused (.invalid name)) wm = .ok () w' := by
  refine ⟨requiredWith_error name valid w w' e, ?_⟩
  rintro (⟨wm, hg, rfl, hemit⟩ | ⟨value, wm, hg, hv, rfl, hemit⟩)
  · unfold requiredWith
    rw [IOTrace.bind_of_ok hg]
    exact (Log.refuse_error_iff _ _ _ _).mpr ⟨rfl, hemit⟩
  · unfold requiredWith
    rw [IOTrace.bind_of_ok hg]
    simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl ((Log.refuse_error_iff _ _ _ _).mpr ⟨rfl, hemit⟩))

end Nyxis.Internal.Startup
