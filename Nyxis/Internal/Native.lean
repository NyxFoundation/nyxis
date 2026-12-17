import LeanPq.Extern
import Nyxis.Internal.IOTrace

/-! Turn a lean-pq FFI failure into an IO exception with a fixed message that contains no SQL, parameters, connection
string or server diagnostics. Each module of the connection layer uses this single conversion with its own message.
The theorems below say what the conversion returns in terms of the wrapped action (`native_ok_iff`,
`native_error_iff`, and both as `Wraps` in `native_wraps`); they say nothing about what the FFI did. -/
namespace Nyxis.Internal
open Nyxis.Internal.IOTrace (bind_ok bind_error)

def native (failure : String) (action : EIO LeanPq.Error α) : IO α := do
  match ← action.toBaseIO with
  | .ok value => pure value
  | .error _ => throw (IO.userError failure)

/-- `native` returns a value exactly when the wrapped FFI action returned that value between the same states. -/
theorem native_ok_iff (failure : String) (action : EIO LeanPq.Error α) (w w' : Void IO.RealWorld) (a : α) :
    native failure action w = .ok a w' ↔ action w = .ok a w' := by
  unfold native
  constructor
  · intro h
    obtain ⟨r, wm, hr, h⟩ := (bind_ok _ _ _ _ _).mp h
    dsimp [liftM, monadLift, MonadLift.monadLift, BaseIO.toEIO, EIO.toBaseIO] at hr
    cases hx : action w with
    | ok a' wa => rw [hx] at hr; cases hr; cases h; rfl
    | error e wa => rw [hx] at hr; cases hr; cases h
  · intro h
    refine (bind_ok _ _ _ _ _).mpr ⟨.ok a, w', ?_, rfl⟩
    dsimp [liftM, monadLift, MonadLift.monadLift, BaseIO.toEIO, EIO.toBaseIO]
    rw [h]

/-- `native` ends with an error exactly when the wrapped FFI action failed between the same states; the error is the
    fixed message and holds nothing the FFI said. -/
theorem native_error_iff (failure : String) (action : EIO LeanPq.Error α) (w w' : Void IO.RealWorld)
    (e : IO.Error) :
    native failure action w = .error e w' ↔ e = IO.userError failure ∧ ∃ e₀, action w = .error e₀ w' := by
  unfold native
  constructor
  · intro h
    rcases (bind_error _ _ _ _ _).mp h with hr | ⟨r, wm, hr, h⟩
    · dsimp [liftM, monadLift, MonadLift.monadLift, BaseIO.toEIO, EIO.toBaseIO] at hr
      cases hx : action w with
      | ok a' wa => rw [hx] at hr; cases hr
      | error e₀ wa => rw [hx] at hr; cases hr
    · dsimp [liftM, monadLift, MonadLift.monadLift, BaseIO.toEIO, EIO.toBaseIO] at hr
      cases hx : action w with
      | ok a' wa => rw [hx] at hr; cases hr; cases h
      | error e₀ wa => rw [hx] at hr; cases hr; cases h; exact ⟨rfl, e₀, rfl⟩
  · rintro ⟨rfl, e₀, h⟩
    refine (bind_error _ _ _ _ _).mpr (.inr ⟨.error e₀, w', ?_, rfl⟩)
    dsimp [liftM, monadLift, MonadLift.monadLift, BaseIO.toEIO, EIO.toBaseIO]
    rw [h]

/-- `field` is the FFI action `action` with its failure replaced by the fixed message `failure`: it returns exactly
    what the action returned, and ends with the fixed error exactly when the action failed, between the same IO
    states. What the action itself (lean-pq, libpq) did is not stated. -/
def Wraps (failure : String) (action : EIO LeanPq.Error α) (field : IO α) : Prop :=
  (∀ w w' a, field w = .ok a w' ↔ action w = .ok a w') ∧
  (∀ w w' e, field w = .error e w' ↔ e = IO.userError failure ∧ ∃ e₀, action w = .error e₀ w')

/-- `native failure action` is `action` with its failure replaced by the fixed message. -/
theorem native_wraps (failure : String) (action : EIO LeanPq.Error α) : Wraps failure action (native failure action) :=
  ⟨fun w w' a => native_ok_iff failure action w w' a, fun w w' e => native_error_iff failure action w w' e⟩

end Nyxis.Internal
