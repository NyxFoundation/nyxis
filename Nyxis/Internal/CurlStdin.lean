import Nyxis.Internal.IOTrace

/-! Shared helper that launches the approved curl with its configuration passed on standard input (`--config -`) (core
only; what the child process does is unproven — the curl of Assumptions 1 and 2 — while the control flow of `run`
around the process primitives, the quoting of the configuration and the reading of the status code from the output
have theorems below). Used by `StorageSign`, `MailSend`, `CallSend` and `Outbox` (`run`) and by `JwksFetch`
(`collect`). Credentials and request values are
placed only inside the configuration and never appear in the process arguments (by the definitions of the callers'
`arguments`, constant arrays and decimal numbers of the configuration or of a declared `sync` timeout, and for
`JwksFetch` the configured URL; not a theorem). Diagnostics (stderr) are discarded. Once
its standard input has been taken, the child is waited for on every path that returns, after a kill when reading or
waiting failed (`run_ok_iff`, `run_error_iff`); when taking standard input fails, `run` neither kills nor waits for
it. That `wait` reaps the child is the runtime's. -/
namespace Nyxis.Internal.CurlStdin

/-- Write the configuration to standard input. Takes ownership of the handle, which is closed when the last reference is
    dropped on return (this tells curl the configuration has ended; if it is not closed, curl keeps waiting for more).
    -/
private def feed (stdin : IO.FS.Handle) (input : String) : IO Bool := do
  try
    stdin.putStr input
    stdin.flush
    pure true
  catch _ => pure false

/-- Launch `curl <args>`, pass `input` on standard input, and return the exit code and standard output. -/
def run (args : Array String) (input : String) : IO (UInt32 × String) := do
  let spawned ← IO.Process.spawn {
    cmd := "curl", args, stdin := .piped, stdout := .piped, stderr := .null }
  -- Do not refer to the original child-process value afterwards (a remaining reference to its stdin keeps the handle
  -- open).
  let (stdin, child) ← spawned.takeStdin
  let fed ← feed stdin input
  try
    let output ← child.stdout.readToEnd
    let code ← child.wait
    return (if fed then code else 1, output)
  catch _ =>
    try child.kill catch _ => pure ()
    let _ ← child.wait
    return (1, "")

/-! ## The control flow of `run`

What `run` does is stated relative to the equations of the process primitives (`IO.Process.spawn`, `takeStdin`, the
writes to the handle, `wait`, `kill`) and of the read `readToEnd`: which of them were called, in which order and from
which IO state, and what `run` returns for each way they can end. What those primitives and the child process do is
outside Lean. `readToEnd` is a definition of the standard library over the read of the bytes; `readToEnd_ok_iff` and
`readToEnd_error_iff` open it by that one step, and `collected_iff` and `collectFailed_iff` restate `Collected` and
`CollectFailed` with them. -/

/-- The child process after its standard input was taken: standard output is a pipe, diagnostics are discarded. -/
abbrev Reader := IO.Process.Child { stdin := .null, stdout := .piped, stderr := .null }

/-- What `run` does with the child once the input was written (the same lines as in `run`; `run_eq`). -/
def collect (child : Reader) (exit : UInt32 → UInt32) : IO (UInt32 × String) := do
  try
    let output ← child.stdout.readToEnd
    let code ← child.wait
    return (exit code, output)
  catch _ =>
    try child.kill catch _ => pure ()
    let _ ← child.wait
    return (1, "")

/-- `run` is: start `curl` with exactly the given arguments, take its standard input, write the input, `collect`. -/
theorem run_eq (args : Array String) (input : String) :
    run args input = (do
      let spawned ← IO.Process.spawn { cmd := "curl", args, stdin := .piped, stdout := .piped, stderr := .null }
      let (stdin, child) ← spawned.takeStdin
      let fed ← feed stdin input
      collect child fun code => if fed then code else 1) := rfl

/-- The outcome of writing `input` to the handle: `fed = true` when the write and the flush both completed,
    `fed = false` when the write failed, or the write completed and the flush failed. -/
def Fed (stdin : IO.FS.Handle) (input : String) (fed : Bool) (w w' : Void IO.RealWorld) : Prop :=
  (fed = true ∧ ∃ wm, stdin.putStr input w = .ok () wm ∧ stdin.flush wm = .ok () w') ∨
  (fed = false ∧ ((∃ e, stdin.putStr input w = .error e w') ∨
    ∃ wm e, stdin.putStr input w = .ok () wm ∧ stdin.flush wm = .error e w'))

private theorem feed_ok_iff (stdin : IO.FS.Handle) (input : String) (fed : Bool) (w w' : Void IO.RealWorld) :
    feed stdin input w = .ok fed w' ↔ Fed stdin input fed w w' := by
  unfold feed Fed
  rw [IOTrace.tryCatch_ok_iff]
  constructor
  · rintro (h | ⟨e, wm, h, hp⟩)
    · obtain ⟨⟨⟩, w1, h1, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
      obtain ⟨⟨⟩, w2, h2, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
      obtain ⟨rfl, rfl⟩ := (IOTrace.pure_ok_iff _ _ _ _).mp h
      exact .inl ⟨rfl, w1, h1, h2⟩
    · obtain ⟨rfl, rfl⟩ := (IOTrace.pure_ok_iff _ _ _ _).mp hp
      refine .inr ⟨rfl, ?_⟩
      rcases (IOTrace.bind_error _ _ _ _ _).mp h with h1 | ⟨⟨⟩, w1, h1, h⟩
      · exact .inl ⟨e, h1⟩
      · rcases (IOTrace.bind_error _ _ _ _ _).mp h with h2 | ⟨⟨⟩, w2, h2, h⟩
        · exact .inr ⟨w1, e, h1, h2⟩
        · exact absurd h (IOTrace.pure_ne_error _ _ _ _)
  · rintro (⟨rfl, wm, h1, h2⟩ | ⟨rfl, ⟨e, h1⟩ | ⟨wm, e, h1, h2⟩⟩)
    · refine .inl ((IOTrace.bind_ok _ _ _ _ _).mpr ⟨(), wm, h1, (IOTrace.bind_ok _ _ _ _ _).mpr ⟨(), w', h2, rfl⟩⟩)
    · exact .inr ⟨e, w', (IOTrace.bind_error _ _ _ _ _).mpr (.inl h1), rfl⟩
    · exact .inr ⟨e, w', (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨(), wm, h1,
        (IOTrace.bind_error _ _ _ _ _).mpr (.inl h2)⟩), rfl⟩

private theorem feed_ne_error (stdin : IO.FS.Handle) (input : String) (w w' : Void IO.RealWorld) (e : IO.Error) :
    feed stdin input w ≠ .error e w' := by
  unfold feed
  exact IOTrace.tryCatch_pure_ne_error _ _ _ _ _

/-- The standard output was read to its end and the child was then waited for: its output and exit code. -/
def Collected (child : Reader) (code : UInt32) (output : String) (w w' : Void IO.RealWorld) : Prop :=
  ∃ wm, child.stdout.readToEnd w = .ok output wm ∧ child.wait wm = .ok code w'

/-- Reading the standard output failed, or it was read and waiting for the child failed. -/
def CollectFailed (child : Reader) (w w' : Void IO.RealWorld) : Prop :=
  (∃ e, child.stdout.readToEnd w = .error e w') ∨
  ∃ output wm e, child.stdout.readToEnd w = .ok output wm ∧ child.wait wm = .error e w'

/-- The child was sent the kill once; whether that call completed or failed is not distinguished. -/
def Killed (child : Reader) (w w' : Void IO.RealWorld) : Prop :=
  child.kill w = .ok () w' ∨ ∃ e, child.kill w = .error e w'

/-! ### The read of the output, one step into the standard library

`IO.FS.Handle.readToEnd` is a definition of the standard library, not a primitive: the read of the bytes
(`readBinToEnd`) followed by the strict decoding `String.fromUTF8?`. The statements below open that one step, so that
`Collected` and `CollectFailed` can be read in terms of the bytes. What `readBinToEnd` does (that the bytes are the ones
the child wrote) stays outside Lean. -/

/-- The strict decoding gives a text exactly when the bytes are valid UTF-8, and the text is then the one whose UTF-8
    is exactly those bytes: no byte is replaced, dropped or added. -/
theorem fromUTF8?_eq_some_iff (bytes : ByteArray) (text : String) :
    String.fromUTF8? bytes = some text ↔ bytes.IsValidUTF8 ∧ text.toUTF8 = bytes := by
  unfold String.fromUTF8?
  constructor
  · intro h
    split at h
    · rename_i hv
      cases h
      exact ⟨hv, rfl⟩
    · cases h
  · rintro ⟨hv, ht⟩
    simp only [hv, ↓reduceDIte]
    exact congrArg some (String.toByteArray_inj.mp ht.symm)

/-- The strict decoding gives no text exactly when the bytes are not valid UTF-8. -/
theorem fromUTF8?_eq_none_iff (bytes : ByteArray) : String.fromUTF8? bytes = none ↔ ¬ bytes.IsValidUTF8 := by
  unfold String.fromUTF8?
  constructor
  · intro h hv
    simp only [hv, ↓reduceDIte] at h
    cases h
  · intro hv
    simp only [hv, ↓reduceDIte]

/-- The error the standard library's `readToEnd` ends with when the bytes read are not valid UTF-8. -/
def notUtf8 : IO.Error := .userError "Tried to read from handle containing non UTF-8 data."

/-- The standard library's `readToEnd` returns a text exactly when its one call of the read of the bytes (`readBinToEnd`) returned, in the same
    final state, bytes that are valid UTF-8, and the text is the one with exactly those bytes. -/
theorem readToEnd_ok_iff (handle : IO.FS.Handle) (text : String) (w w' : Void IO.RealWorld) :
    handle.readToEnd w = .ok text w' ↔
      ∃ bytes, handle.readBinToEnd w = .ok bytes w' ∧ bytes.IsValidUTF8 ∧ text.toUTF8 = bytes := by
  unfold IO.FS.Handle.readToEnd
  rw [IOTrace.bind_ok]
  constructor
  · rintro ⟨bytes, wm, hr, hm⟩
    cases hd : String.fromUTF8? bytes with
    | some s =>
      simp only [hd] at hm
      obtain ⟨rfl, rfl⟩ := (IOTrace.pure_ok_iff _ _ _ _).mp hm
      exact ⟨bytes, hr, (fromUTF8?_eq_some_iff _ _).mp hd⟩
    | none =>
      simp only [hd] at hm
      cases hm
  · rintro ⟨bytes, hr, hv⟩
    refine ⟨bytes, w', hr, ?_⟩
    simp only [(fromUTF8?_eq_some_iff _ _).mpr hv]
    rfl

/-- The standard library's `readToEnd` ends with an error exactly when its one call of the read of the bytes (`readBinToEnd`) ended with that
    error, or that read returned bytes that are not valid UTF-8 and the error is the fixed `notUtf8` (the state is the
    one the read left): bytes that are not UTF-8 are never turned into a text. -/
theorem readToEnd_error_iff (handle : IO.FS.Handle) (e : IO.Error) (w w' : Void IO.RealWorld) :
    handle.readToEnd w = .error e w' ↔
      handle.readBinToEnd w = .error e w' ∨
      ∃ bytes, handle.readBinToEnd w = .ok bytes w' ∧ ¬ bytes.IsValidUTF8 ∧ e = notUtf8 := by
  unfold IO.FS.Handle.readToEnd
  rw [IOTrace.bind_error]
  constructor
  · rintro (hr | ⟨bytes, wm, hr, hm⟩)
    · exact .inl hr
    · cases hd : String.fromUTF8? bytes with
      | some s =>
        simp only [hd] at hm
        exact (IOTrace.pure_ne_error _ _ _ _ hm).elim
      | none =>
        simp only [hd] at hm
        obtain ⟨rfl, rfl⟩ := IOTrace.throw_error hm
        exact .inr ⟨bytes, hr, (fromUTF8?_eq_none_iff _).mp hd, rfl⟩
  · rintro (hr | ⟨bytes, hr, hv, rfl⟩)
    · exact .inl hr
    · refine .inr ⟨bytes, w', hr, ?_⟩
      simp only [(fromUTF8?_eq_none_iff _).mpr hv]
      rfl

/-- `Collected` in terms of the bytes: the one call of the read of the bytes (`readBinToEnd`) of the standard output returned bytes that are valid
    UTF-8, the output is the text with exactly those bytes, and the child was then waited for. -/
theorem collected_iff (child : Reader) (code : UInt32) (output : String) (w w' : Void IO.RealWorld) :
    Collected child code output w w' ↔
      ∃ bytes wm, child.stdout.readBinToEnd w = .ok bytes wm ∧ bytes.IsValidUTF8 ∧ output.toUTF8 = bytes ∧
        child.wait wm = .ok code w' := by
  unfold Collected
  constructor
  · rintro ⟨wm, hr, hw⟩
    obtain ⟨bytes, hb, hv, ht⟩ := (readToEnd_ok_iff _ _ _ _).mp hr
    exact ⟨bytes, wm, hb, hv, ht, hw⟩
  · rintro ⟨bytes, wm, hb, hv, ht, hw⟩
    exact ⟨wm, (readToEnd_ok_iff _ _ _ _).mpr ⟨bytes, hb, hv, ht⟩, hw⟩

/-- `CollectFailed` in terms of the bytes: the read of the bytes failed; or it returned bytes that are not valid
    UTF-8 (a read failure, in the state the read left; no text is made of them); or it returned valid UTF-8 and
    waiting for the child failed. -/
theorem collectFailed_iff (child : Reader) (w w' : Void IO.RealWorld) :
    CollectFailed child w w' ↔
      (∃ e, child.stdout.readBinToEnd w = .error e w') ∨
      (∃ bytes, child.stdout.readBinToEnd w = .ok bytes w' ∧ ¬ bytes.IsValidUTF8) ∨
      ∃ bytes wm e, child.stdout.readBinToEnd w = .ok bytes wm ∧ bytes.IsValidUTF8 ∧ child.wait wm = .error e w' := by
  unfold CollectFailed
  constructor
  · rintro (⟨e, hr⟩ | ⟨output, wm, e, hr, hw⟩)
    · rcases (readToEnd_error_iff _ _ _ _).mp hr with hb | ⟨bytes, hb, hv, _⟩
      · exact .inl ⟨e, hb⟩
      · exact .inr (.inl ⟨bytes, hb, hv⟩)
    · obtain ⟨bytes, hb, hv, _⟩ := (readToEnd_ok_iff _ _ _ _).mp hr
      exact .inr (.inr ⟨bytes, wm, e, hb, hv, hw⟩)
  · rintro (⟨e, hb⟩ | ⟨bytes, hb, hv⟩ | ⟨bytes, wm, e, hb, hv, hw⟩)
    · exact .inl ⟨e, (readToEnd_error_iff _ _ _ _).mpr (.inl hb)⟩
    · exact .inl ⟨notUtf8, (readToEnd_error_iff _ _ _ _).mpr (.inr ⟨bytes, hb, hv, rfl⟩)⟩
    · exact .inr ⟨String.fromUTF8 bytes hv, wm, e,
        (readToEnd_ok_iff _ _ _ _).mpr ⟨bytes, hb, hv, rfl⟩, hw⟩


private theorem return_ok {ρ α : Type} (x : ρ) (a : Except ρ α) (w w' : Void IO.RealWorld)
    (h : (EarlyReturnT.return x : EarlyReturnT ρ IO α) w = .ok a w') : a = .error x ∧ w' = w := by
  change EST.Out.ok (Except.error x) w = EST.Out.ok a w' at h
  cases h
  exact ⟨rfl, rfl⟩

private theorem return_ne_error {ρ α : Type} (x : ρ) (w w' : Void IO.RealWorld) (e : IO.Error) :
    (EarlyReturnT.return x : EarlyReturnT ρ IO α) w ≠ .error e w' := by
  intro h
  change EST.Out.ok (Except.error x) w = EST.Out.error e w' at h
  cases h

private theorem runK_ok {ρ : Type} (x r : ρ) (w w' : Void IO.RealWorld) :
    EarlyReturn.runK (α := ρ) (.error x) (fun r => (pure r : IO ρ)) (fun r => pure r) w = .ok r w' ↔
      r = x ∧ w' = w := IOTrace.pure_ok_iff _ _ _ _

private theorem kill_ok_iff (child : Reader) (w w' : Void IO.RealWorld) (u : Unit) :
    (try child.kill catch _ => pure ()) w = .ok u w' ↔ Killed child w w' := by
  rw [IOTrace.tryCatch_ok_iff]
  unfold Killed
  constructor
  · rintro (h | ⟨e, wm, h, hp⟩)
    · exact .inl h
    · obtain ⟨-, rfl⟩ := (IOTrace.pure_ok_iff _ _ _ _).mp hp
      exact .inr ⟨e, h⟩
  · rintro (h | ⟨e, h⟩)
    · exact .inl h
    · exact .inr ⟨e, w', h, rfl⟩

/-- `collect` returns normally in exactly two ways. The output was read to its end and the child was then waited
    for: the result is `exit` of the child's exit code with that output. Or reading or waiting failed (`CollectFailed`):
    the child was then sent the kill once (`Killed`, whether or not that call failed) and waited for from the state the
    kill left, that wait completed, and the result is the fixed `(1, "")`, whatever had been read. -/
theorem collect_ok_iff (child : Reader) (exit : UInt32 → UInt32) (r : UInt32 × String) (w w' : Void IO.RealWorld) :
    collect child exit w = .ok r w' ↔
      (∃ code output, Collected child code output w w' ∧ r = (exit code, output)) ∨
      (∃ wf wk code, CollectFailed child w wf ∧ Killed child wf wk ∧ child.wait wk = .ok code w' ∧ r = (1, "")) := by
  unfold collect
  rw [IOTrace.bind_ok]
  constructor
  · rintro ⟨a, wm, h, hr⟩
    rcases (IOTrace.tryCatch_ok_iff _ _ _ _ _).mp h with hb | ⟨e, wf, hb, hh⟩
    · obtain ⟨output, w1, h1, hb⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hb
      obtain ⟨code, w2, h2, hb⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hb
      obtain ⟨rfl, rfl⟩ := return_ok _ _ _ _ hb
      obtain ⟨rfl, rfl⟩ := (runK_ok _ _ _ _).mp hr
      exact .inl ⟨code, output, ⟨w1, h1, h2⟩, rfl⟩
    · obtain ⟨u, wk, hk, hh⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hh
      obtain ⟨code, w2, h2, hh⟩ := (IOTrace.bind_ok _ _ _ _ _).mp hh
      obtain ⟨rfl, rfl⟩ := return_ok _ _ _ _ hh
      obtain ⟨rfl, rfl⟩ := (runK_ok _ _ _ _).mp hr
      refine .inr ⟨wf, wk, code, ?_, (kill_ok_iff _ _ _ _).mp hk, h2, rfl⟩
      rcases (IOTrace.bind_error _ _ _ _ _).mp hb with h1 | ⟨output, w1, h1, hb⟩
      · exact .inl ⟨e, h1⟩
      · rcases (IOTrace.bind_error _ _ _ _ _).mp hb with h3 | ⟨code, w2, h3, hb⟩
        · exact .inr ⟨output, w1, e, h1, h3⟩
        · exact absurd hb (return_ne_error _ _ _ _)
  · rintro (⟨code, output, ⟨w1, h1, h2⟩, rfl⟩ | ⟨wf, wk, code, hf, hk, h2, rfl⟩)
    · refine ⟨.error (exit code, output), w', (IOTrace.tryCatch_ok_iff _ _ _ _ _).mpr (.inl ?_), rfl⟩
      exact (IOTrace.bind_ok _ _ _ _ _).mpr ⟨output, w1, h1, (IOTrace.bind_ok _ _ _ _ _).mpr ⟨code, w', h2, rfl⟩⟩
    · have hbody : ∃ e, (do
            let output ← child.stdout.readToEnd
            let code ← child.wait
            (EarlyReturnT.return (exit code, output) : EarlyReturnT (UInt32 × String) IO (UInt32 × String))) w =
          .error e wf := by
        rcases hf with ⟨e, h1⟩ | ⟨output, w1, e, h1, h3⟩
        · exact ⟨e, (IOTrace.bind_error _ _ _ _ _).mpr (.inl h1)⟩
        · exact ⟨e, (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨output, w1, h1,
            (IOTrace.bind_error _ _ _ _ _).mpr (.inl h3)⟩)⟩
      obtain ⟨e, hbody⟩ := hbody
      refine ⟨.error (1, ""), w', (IOTrace.tryCatch_ok_iff _ _ _ _ _).mpr (.inr ⟨e, wf, hbody, ?_⟩), rfl⟩
      exact (IOTrace.bind_ok _ _ _ _ _).mpr ⟨(), wk, (kill_ok_iff _ _ _ _).mpr hk,
        (IOTrace.bind_ok _ _ _ _ _).mpr ⟨code, w', h2, rfl⟩⟩

/-- `collect` ends with an error in exactly one way: reading or waiting failed, the child was sent the kill once, and
    the wait after the kill failed; the error is the one of that last wait. So no failure of the read, of the first
    wait or of the kill leaves `collect` without the kill and a second wait having been called. -/
theorem collect_error_iff (child : Reader) (exit : UInt32 → UInt32) (w w' : Void IO.RealWorld) (e : IO.Error) :
    collect child exit w = .error e w' ↔
      ∃ wf wk, CollectFailed child w wf ∧ Killed child wf wk ∧ child.wait wk = .error e w' := by
  unfold collect
  rw [IOTrace.bind_error]
  constructor
  · rintro (h | ⟨a, wm, h, hr⟩)
    · obtain ⟨e₀, wf, h, hh⟩ := (IOTrace.tryCatch_error_iff _ _ _ _ _).mp h
      have hf : CollectFailed child w wf := by
        rcases (IOTrace.bind_error _ _ _ _ _).mp h with h1 | ⟨output, w1, h1, h⟩
        · exact .inl ⟨e₀, h1⟩
        · rcases (IOTrace.bind_error _ _ _ _ _).mp h with h2 | ⟨code, w2, h2, h⟩
          · exact .inr ⟨output, w1, e₀, h1, h2⟩
          · exact absurd h (return_ne_error _ _ _ _)
      rcases (IOTrace.bind_error _ _ _ _ _).mp hh with hk | ⟨u, wk, hk, hh⟩
      · exact absurd hk (IOTrace.tryCatch_pure_ne_error _ _ _ _ _)
      · rcases (IOTrace.bind_error _ _ _ _ _).mp hh with h2 | ⟨code, w2, h2, hh⟩
        · exact ⟨wf, wk, hf, (kill_ok_iff _ _ _ _).mp hk, h2⟩
        · exact absurd hh (return_ne_error _ _ _ _)
    · cases a with
      | error x => exact absurd hr (IOTrace.pure_ne_error _ _ _ _)
      | ok x => exact absurd hr (IOTrace.pure_ne_error _ _ _ _)
  · rintro ⟨wf, wk, hf, hk, h2⟩
    have hbody : ∃ e₀, (do
          let output ← child.stdout.readToEnd
          let code ← child.wait
          (EarlyReturnT.return (exit code, output) : EarlyReturnT (UInt32 × String) IO (UInt32 × String))) w =
        .error e₀ wf := by
      rcases hf with ⟨e₀, h1⟩ | ⟨output, w1, e₀, h1, h3⟩
      · exact ⟨e₀, (IOTrace.bind_error _ _ _ _ _).mpr (.inl h1)⟩
      · exact ⟨e₀, (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨output, w1, h1,
          (IOTrace.bind_error _ _ _ _ _).mpr (.inl h3)⟩)⟩
    obtain ⟨e₀, hbody⟩ := hbody
    refine .inl ((IOTrace.tryCatch_error_iff _ _ _ _ _).mpr ⟨e₀, wf, hbody, ?_⟩)
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨(), wk, (kill_ok_iff _ _ _ _).mpr hk,
      (IOTrace.bind_error _ _ _ _ _).mpr (.inl h2)⟩)

/-- Every normal return of the actual `run`. The process started is `curl` with exactly the given arguments, standard
    input and output piped and diagnostics discarded; its standard input was taken and `input` written to it (`Fed`).
    Then either the output was read to its end and the child waited for, and the code returned is the child's exit code
    if the input was written and 1 if writing it failed; or reading or waiting failed, the child was killed and waited
    for, and the result is `(1, "")`. Not stated: what the child did, that the handle was closed, termination. -/
theorem run_ok_iff (args : Array String) (input : String) (code : UInt32) (output : String)
    (w w' : Void IO.RealWorld) :
    run args input w = .ok (code, output) w' ↔
      ∃ spawned w1 pair w2 fed w3,
        IO.Process.spawn { cmd := "curl", args, stdin := .piped, stdout := .piped, stderr := .null } w =
          .ok spawned w1 ∧
        spawned.takeStdin w1 = .ok pair w2 ∧ Fed pair.1 input fed w2 w3 ∧
        ((∃ exit, Collected pair.2 exit output w3 w' ∧ code = if fed then exit else 1) ∨
         (∃ wf wk exit, CollectFailed pair.2 w3 wf ∧ Killed pair.2 wf wk ∧ pair.2.wait wk = .ok exit w' ∧
            code = 1 ∧ output = "")) := by
  rw [run_eq, IOTrace.bind_ok]
  constructor
  · rintro ⟨spawned, w1, hs, h⟩
    obtain ⟨⟨stdin, child⟩, w2, ht, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
    obtain ⟨fed, w3, hf, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
    refine ⟨spawned, w1, (stdin, child), w2, fed, w3, hs, ht, (feed_ok_iff _ _ _ _ _).mp hf, ?_⟩
    rcases (collect_ok_iff _ _ _ _ _).mp h with ⟨exit, out, hc, hr⟩ | ⟨wf, wk, exit, hc, hk, hw, hr⟩
    · cases hr
      exact .inl ⟨exit, hc, rfl⟩
    · cases hr
      exact .inr ⟨wf, wk, exit, hc, hk, hw, rfl, rfl⟩
  · rintro ⟨spawned, w1, ⟨stdin, child⟩, w2, fed, w3, hs, ht, hf, hc⟩
    refine ⟨spawned, w1, hs, (IOTrace.bind_ok _ _ _ _ _).mpr ⟨(stdin, child), w2, ht,
      (IOTrace.bind_ok _ _ _ _ _).mpr ⟨fed, w3, (feed_ok_iff _ _ _ _ _).mpr hf, (collect_ok_iff _ _ _ _ _).mpr ?_⟩⟩⟩
    rcases hc with ⟨exit, hc, rfl⟩ | ⟨wf, wk, exit, hc, hk, hw, rfl, rfl⟩
    · exact .inl ⟨exit, output, hc, rfl⟩
    · exact .inr ⟨wf, wk, exit, hc, hk, hw, rfl⟩

/-- Every failure of the actual `run`: the process could not be started, or its standard input could not be taken
    (the child is then neither killed nor waited for by `run`), or reading or waiting failed and the wait after the
    kill failed too. A failed write of the input alone never makes `run` fail. -/
theorem run_error_iff (args : Array String) (input : String) (w w' : Void IO.RealWorld) (e : IO.Error) :
    run args input w = .error e w' ↔
      IO.Process.spawn { cmd := "curl", args, stdin := .piped, stdout := .piped, stderr := .null } w =
        .error e w' ∨
      ∃ spawned w1,
        IO.Process.spawn { cmd := "curl", args, stdin := .piped, stdout := .piped, stderr := .null } w =
          .ok spawned w1 ∧
        (spawned.takeStdin w1 = .error e w' ∨
         ∃ pair w2 fed w3 wf wk, spawned.takeStdin w1 = .ok pair w2 ∧ Fed pair.1 input fed w2 w3 ∧
           CollectFailed pair.2 w3 wf ∧ Killed pair.2 wf wk ∧ pair.2.wait wk = .error e w') := by
  rw [run_eq, IOTrace.bind_error]
  constructor
  · rintro (h | ⟨spawned, w1, hs, h⟩)
    · exact .inl h
    · refine .inr ⟨spawned, w1, hs, ?_⟩
      rcases (IOTrace.bind_error _ _ _ _ _).mp h with ht | ⟨⟨stdin, child⟩, w2, ht, h⟩
      · exact .inl ht
      · rcases (IOTrace.bind_error _ _ _ _ _).mp h with hf | ⟨fed, w3, hf, h⟩
        · exact absurd hf (feed_ne_error _ _ _ _ _)
        · obtain ⟨wf, wk, hc, hk, hw⟩ := (collect_error_iff _ _ _ _ _).mp h
          exact .inr ⟨(stdin, child), w2, fed, w3, wf, wk, ht, (feed_ok_iff _ _ _ _ _).mp hf, hc, hk, hw⟩
  · rintro (h | ⟨spawned, w1, hs, ht | ⟨⟨stdin, child⟩, w2, fed, w3, wf, wk, ht, hf, hc, hk, hw⟩⟩)
    · exact .inl h
    · exact .inr ⟨spawned, w1, hs, (IOTrace.bind_error _ _ _ _ _).mpr (.inl ht)⟩
    · exact .inr ⟨spawned, w1, hs, (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨(stdin, child), w2, ht,
        (IOTrace.bind_error _ _ _ _ _).mpr (.inr ⟨fed, w3, (feed_ok_iff _ _ _ _ _).mpr hf,
          (collect_error_iff _ _ _ _ _).mpr ⟨wf, wk, hc, hk, hw⟩⟩)⟩)⟩

/-- Turn a string into a quoted value for curl's configuration (escaping `\`, `"` and newlines). -/
def quote (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c =>
    if c == '\\' then "\\\\" else if c == '"' then "\\\"" else if c == '\n' then "\\n" else if c == '\r' then "\\r"
    else c.toString) ++ "\""

/-! ## The characters of a quoted value

`quote` is stated on character lists: `escape` is what one character becomes, and `readQuoted` is this file's reading
of the inside of a double-quoted value of curl's configuration (a backslash makes the next character literal, except
that `\n`, `\r`, `\t` and `\v` are the control characters; an unescaped `"` ends the value). That curl reads a
configuration this way is not proved here (curl is a child process). -/

/-- What `quote` writes for one character. -/
def escape (c : Char) : List Char :=
  if c = '\\' then ['\\', '\\'] else if c = '"' then ['\\', '"'] else if c = '\n' then ['\\', 'n']
  else if c = '\r' then ['\\', 'r'] else [c]

/-- The character an escaped character stands for. -/
def unescape (d : Char) : Char :=
  if d = 'n' then '\n' else if d = 'r' then '\r' else if d = 't' then '\t' else if d = 'v' then '\x0b' else d

/-- Reads the inside of a quoted value up to its closing `"`: the value and what follows the closing `"`. `none` if
    the value is not closed (by the definition; not stated by a theorem). -/
def readQuoted : List Char → Option (List Char × List Char)
  | [] => none
  | [c] => if c = '"' then some ([], []) else none
  | c :: d :: ds =>
    if c = '"' then some ([], d :: ds)
    else if c = '\\' then (readQuoted ds).map (fun r => (unescape d :: r.1, r.2))
    else (readQuoted (d :: ds)).map (fun r => (c :: r.1, r.2))

/-- The characters of `quote s`: an opening `"`, `escape` of each character, a closing `"`. -/
theorem quote_toList (s : String) : (quote s).toList = '"' :: (s.toList.flatMap escape ++ ['"']) := by
  have h : ∀ c : Char, (if (c == '\\') = true then "\\\\" else if (c == '"') = true then "\\\""
      else if (c == '\n') = true then "\\n" else if (c == '\r') = true then "\\r" else c.toString).toList =
      escape c := by
    intro c
    unfold escape
    by_cases h1 : c = '\\'
    · subst h1; rfl
    by_cases h2 : c = '"'
    · subst h2; rfl
    by_cases h3 : c = '\n'
    · subst h3; rfl
    by_cases h4 : c = '\r'
    · subst h4; rfl
    simp [h1, h2, h3, h4]
  have h' : (fun c : Char => (if (c == '\\') = true then "\\\\" else if (c == '"') = true then "\\\""
      else if (c == '\n') = true then "\\n" else if (c == '\r') = true then "\\r" else c.toString).toList) =
      escape := funext h
  simp only [quote, String.toList_append, String.toList_join, List.flatMap_map]
  rw [h']
  rfl

/-- No character `escape` writes is a line feed or a carriage return. -/
theorem escape_no_line_break (c x : Char) (h : x ∈ escape c) : x ≠ '\n' ∧ x ≠ '\r' := by
  unfold escape at h
  split at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at h; subst h; decide
  split at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h <;> subst h <;> decide
  split at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h <;> subst h <;> decide
  split at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h <;> subst h <;> decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; exact ⟨by assumption, by assumption⟩

/-- A quoted value contains no line feed and no carriage return, whatever the value is: it stays on the line of the
    configuration it was written on. -/
theorem quote_no_line_break (s : String) (x : Char) (h : x ∈ (quote s).toList) : x ≠ '\n' ∧ x ≠ '\r' := by
  rw [quote_toList] at h
  simp only [List.mem_cons, List.mem_append, List.mem_flatMap, List.not_mem_nil, or_false] at h
  rcases h with h | ⟨c, _, h⟩ | h
  · subst h; decide
  · exact escape_no_line_break c x h
  · subst h; decide

/-- What `escape` wrote for the characters of a value, followed by the closing `"`, is read back by `readQuoted` as
    exactly that value, and the reading stops at that `"`. -/
theorem escape_read (value rest : List Char) :
    readQuoted (value.flatMap escape ++ '"' :: rest) = some (value, rest) := by
  induction value with
  | nil => cases rest <;> simp [readQuoted]
  | cons c cs ih =>
    have tail : ∃ d ds, cs.flatMap escape ++ '"' :: rest = d :: ds :=
      List.exists_cons_of_ne_nil (by simp)
    obtain ⟨d, ds, hds⟩ := tail
    simp only [List.flatMap_cons, List.append_assoc]
    by_cases h1 : c = '\\'
    · subst h1; simp [escape, readQuoted, ih, unescape]
    by_cases h2 : c = '"'
    · subst h2; simp [escape, readQuoted, ih, unescape]
    by_cases h3 : c = '\n'
    · subst h3; simp [escape, readQuoted, ih, unescape]
    by_cases h4 : c = '\r'
    · subst h4; simp [escape, readQuoted, ih, unescape]
    simp only [escape, h1, h2, h3, h4, ite_false, List.cons_append, List.nil_append]
    rw [hds, readQuoted]
    simp only [h1, h2, ite_false]
    rw [← hds, ih]
    rfl

/-- `quote s` is an opening `"` followed by text that `readQuoted` reads back as exactly `s`, stopping at the closing
    `"` with `rest` (whatever follows the quoted value) left over. -/
theorem quote_read (s : String) (rest : List Char) :
    ∃ body, (quote s).toList ++ rest = '"' :: body ∧ readQuoted body = some (s.toList, rest) := by
  refine ⟨s.toList.flatMap escape ++ '"' :: rest, ?_, escape_read _ _⟩
  simp [quote_toList]

/-- A value written between double quotes as it is (without `quote`) is read back by `readQuoted` as exactly that
    value, stopping at the closing `"`, provided it contains no `"` and no `\`. (`StorageSign.configText` writes its
    checked values this way.) -/
theorem plain_read (value rest : List Char) (h : ∀ c ∈ value, c ≠ '"' ∧ c ≠ '\\') :
    readQuoted (value ++ '"' :: rest) = some (value, rest) := by
  induction value with
  | nil => cases rest <;> simp [readQuoted]
  | cons c cs ih =>
    have hc := h c (by simp)
    have ih' := ih (fun x hx => h x (by simp [hx]))
    obtain ⟨d, ds, hds⟩ : ∃ d ds, cs ++ '"' :: rest = d :: ds := List.exists_cons_of_ne_nil (by simp)
    simp only [List.cons_append]
    rw [hds, readQuoted]
    simp only [hc.1, hc.2, ite_false]
    rw [← hds, ih']
    rfl

/-! ## Reading the status code from the output

The senders ask curl to write a line feed and the HTTP status code after the body (`--write-out "\n%{http_code}"`).
`splitStatus` takes the output apart again. It is written with `String.split` on the character, which the standard
library relates to `List.splitOn`, so that the theorem below can be stated. -/

/-- Split curl's output (body + line feed + status code): the last line read as a decimal number, and everything
    before that line's line feed. `none` if the last line is not read by `String.toNat?`. -/
def splitStatus (output : String) : Option (Nat × String) :=
  match ((output.split '\n').toList.map (·.copy)).reverse with
  | code :: rest => (code.toNat?).map fun status => (status, "\n".intercalate rest.reverse)
  | [] => none

/-- What the actual `splitStatus` returns: the status is `String.toNat?` of a string `code`, and the output is exactly
    the text, a line feed and `code` — or `code` alone with an empty text, when the output has no line feed. So the
    text and the status are cut from the output at its last line feed and nothing of the output is dropped or
    reordered. Not stated: that the output is what curl wrote, or that curl wrote the server's body and status. -/
theorem splitStatus_some (output : String) (status : Nat) (text : String)
    (h : splitStatus output = some (status, text)) :
    ∃ code, code.toNat? = some status ∧ ((output = code ∧ text = "") ∨ output = text ++ "\n" ++ code) := by
  unfold splitStatus at h
  rw [String.toList_split_char] at h
  have hinv := List.intercalate_splitOn (xs := output.toList) '\n'
  generalize output.toList.splitOn '\n' = parts at h hinv
  rcases hr : (parts.map String.ofList).reverse with _ | ⟨code, rest⟩
  · rw [hr] at h; cases h
  rw [hr] at h
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨n, hn, rfl, rfl⟩ := h
  refine ⟨code, hn, ?_⟩
  have hp : parts.map String.ofList = rest.reverse ++ [code] := by
    have := congrArg List.reverse hr
    simpa using this
  have ho : output = "\n".intercalate (parts.map String.ofList) := by
    apply String.toList_inj.mp
    rw [String.toList_intercalate]
    simp only [List.map_map]
    have : (String.toList ∘ String.ofList) = (id : List Char → List Char) := by
      funext l; simp
    rw [this, List.map_id]
    exact hinv.symm
  rw [hp] at ho
  cases hrest : rest.reverse with
  | nil =>
    rw [hrest] at ho
    left
    simpa [String.intercalate_singleton] using ho
  | cons a as =>
    right
    rw [hrest] at ho
    rw [ho, String.intercalate_append_of_ne_nil (by simp) (by simp), String.intercalate_singleton]

/-- No piece of `List.splitOn` contains the separator. -/
theorem splitOn_no_separator (c : Char) (xs : List Char) : ∀ p ∈ xs.splitOn c, c ∉ p := by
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

/-- Splitting a text that ends with a separator and a piece without the separator: the pieces of what precedes, then
    that piece. -/
theorem splitOn_append_last (c : Char) (t code : List Char) (h : c ∉ code) :
    (t ++ c :: code).splitOn c = t.splitOn c ++ [code] := by
  induction t with
  | nil =>
    rw [List.nil_append, List.splitOn_cons_eq_ite_modifyHead]
    simp [List.splitOn_eq_singleton h, List.splitOn_nil]
  | cons x xs ih =>
    rw [List.cons_append, List.splitOn_cons_eq_ite_modifyHead, List.splitOn_cons_eq_ite_modifyHead, ih]
    have hnn := List.splitOn_ne_nil c xs
    generalize List.splitOn c xs = ls at *
    cases ls with
    | nil => exact (hnn rfl).elim
    | cons l ls => split <;> simp

/-- `splitStatus_some` with what it leaves out: the `code` the status is read from contains no line feed. So the line
    feed the output is cut at is its last one, and a line feed inside the body cannot move the cut: the text is
    everything before the last line feed, whatever it contains. Not stated: what `String.toNat?` accepts. -/
theorem splitStatus_code (output : String) (status : Nat) (text : String)
    (h : splitStatus output = some (status, text)) :
    ∃ code, code.toNat? = some status ∧ (∀ c ∈ code.toList, c ≠ '\n') ∧
      ((output = code ∧ text = "") ∨ output = text ++ "\n" ++ code) := by
  unfold splitStatus at h
  rw [String.toList_split_char] at h
  have hinv := List.intercalate_splitOn (xs := output.toList) '\n'
  have hmem := splitOn_no_separator '\n' output.toList
  generalize output.toList.splitOn '\n' = parts at h hinv hmem
  rcases hr : (parts.map String.ofList).reverse with _ | ⟨code, rest⟩
  · rw [hr] at h; cases h
  rw [hr] at h
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨n, hn, rfl, rfl⟩ := h
  have hp : parts.map String.ofList = rest.reverse ++ [code] := by
    have := congrArg List.reverse hr
    simpa using this
  have hcode : ∀ c ∈ code.toList, c ≠ '\n' := by
    have hin : code ∈ parts.map String.ofList := by rw [hp]; simp
    obtain ⟨p, hpm, rfl⟩ := List.mem_map.mp hin
    intro c hc hcn
    subst hcn
    exact hmem p hpm (by simpa using hc)
  refine ⟨code, hn, hcode, ?_⟩
  have ho : output = "\n".intercalate (parts.map String.ofList) := by
    apply String.toList_inj.mp
    rw [String.toList_intercalate]
    simp only [List.map_map]
    have : (String.toList ∘ String.ofList) = (id : List Char → List Char) := by
      funext l; simp
    rw [this, List.map_id]
    exact hinv.symm
  rw [hp] at ho
  cases hrest : rest.reverse with
  | nil =>
    rw [hrest] at ho
    left
    simpa [String.intercalate_singleton] using ho
  | cons a more =>
    right
    rw [hrest] at ho
    rw [ho, String.intercalate_append_of_ne_nil (by simp) (by simp), String.intercalate_singleton]

/-- The converse of `splitStatus_code`: an output that is a text, a line feed and a `code` without line feed that
    `String.toNat?` reads as `status` is split into exactly that status and that text. With `splitStatus_code`, the
    result of the actual `splitStatus` is determined by the output's last line feed. -/
theorem splitStatus_of_parts (text code : String) (status : Nat)
    (hcode : ∀ c ∈ code.toList, c ≠ '\n') (hn : code.toNat? = some status) :
    splitStatus (text ++ "\n" ++ code) = some (status, text) := by
  unfold splitStatus
  rw [String.toList_split_char]
  have hl : (text ++ "\n" ++ code).toList = text.toList ++ '\n' :: code.toList := by
    simp
  rw [hl, splitOn_append_last '\n' _ _ (fun hc => hcode _ hc rfl)]
  simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, String.ofList_toList, hn, Option.map_some,
    List.reverse_reverse]
  congr 2
  apply String.toList_inj.mp
  rw [String.toList_intercalate]
  simp only [List.map_map]
  have : (String.toList ∘ String.ofList) = (id : List Char → List Char) := by
    funext l; simp
  rw [this, List.map_id]
  exact List.intercalate_splitOn '\n'

/-- The same for an output without any line feed: the whole output is the code and the text is empty. -/
theorem splitStatus_of_code (code : String) (status : Nat)
    (hcode : ∀ c ∈ code.toList, c ≠ '\n') (hn : code.toNat? = some status) :
    splitStatus code = some (status, "") := by
  unfold splitStatus
  rw [String.toList_split_char]
  rw [List.splitOn_eq_singleton (fun hc => hcode _ hc rfl)]
  simp [hn]

end Nyxis.Internal.CurlStdin
