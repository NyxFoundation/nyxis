/-!
# Nyxis.Internal.IOTrace — lemmas decomposing IO completion, a dependence list for a run, and a relation for a boundary

Lemmas about completion of `IO` (= `EST IO.Error IO.RealWorld`) — successful and, for `bind`, `throw`, `mapM`,
`try … finally` and `try … catch`, with an error — shared by the connection layer's proofs.
They take the form "if `x >>= f` completes successfully from state `w` with value `b` and state `w'`, then `x` completes
successfully from `w` with some `a` and `wm`, and `f a` completes successfully from `wm` with `b` and `w'`", and are
used to unfold the definitions of actual IO functions and extract their return values and sequence of IO states. The
two `mapM` decompositions also have their converses (`mapM_ok_iff`, `mapM_error_iff`), and so has the failed
`try … finally` (`tryFinally_error_iff`) and the `try … catch` (`tryCatch_ok_iff`, `tryCatch_error_iff`). They say
nothing about the behavior of the outside world (FFI, DB, network).

After those, `Consults` states for one run of an action that takes a boundary a finite list of queries whose answers
from the boundary determine the run, with lemmas composing such lists. It is a statement of dependence and not a
trace of calls. At the end, `Answers` is the type of a relation between a query, an IO state and an outcome, with the
relation of a boundary function's own equations (`Answers.of`) and a relation restricted to a set of queries
(`Answers.on`): three definitions and no lemma, used by the trace predicates of other files written over a relation.
-/
namespace Nyxis.Internal.IOTrace

/-- Successful completion of `bind` decomposes into successful completion of the left side and successful completion of
    the right side from its value and state. -/
theorem bind_ok (x : IO α) (f : α → IO β) (w w' : Void IO.RealWorld) (b : β) :
    (x >>= f) w = .ok b w' ↔ ∃ a wm, x w = .ok a wm ∧ f a wm = .ok b w' := by
  change EST.bind x f w = _ ↔ _
  unfold EST.bind
  cases hx : x w with
  | error e we => simp
  | ok a wm =>
    constructor
    · intro h; exact ⟨a, wm, rfl, h⟩
    · rintro ⟨a', wm', he, h⟩
      cases he
      exact h

/-- A failed `bind` decomposes into a failure of the left side, or successful completion of the left side followed by
    a failure of the right side from its value and state. The error and the final state are those of the side that
    failed. -/
theorem bind_error (x : IO α) (f : α → IO β) (w w' : Void IO.RealWorld) (e : IO.Error) :
    (x >>= f) w = .error e w' ↔ x w = .error e w' ∨ ∃ a wm, x w = .ok a wm ∧ f a wm = .error e w' := by
  change EST.bind x f w = _ ↔ _
  unfold EST.bind
  cases hx : x w with
  | error e₀ we => simp
  | ok a wm =>
    constructor
    · intro h; exact .inr ⟨a, wm, rfl, h⟩
    · rintro (h | ⟨a', wm', he, h⟩)
      · cases h
      · cases he
        exact h

/-- When the left side of a `bind` completes successfully, the `bind` is the right side run from its value and state. -/
theorem bind_of_ok {x : IO α} {f : α → IO β} {w wm : Void IO.RealWorld} {a : α} (h : x w = .ok a wm) :
    (x >>= f) w = f a wm := by
  change EST.bind x f w = _
  unfold EST.bind
  rw [h]

/-- A `throw` followed by anything does not complete successfully. Used to discard the failing branch of an
    `unless … do throw …` guard when decomposing a successful run. -/
theorem throw_bind {ε : Type} {e : IO.Error} {f : ε → IO β} {w w' : Void IO.RealWorld} {b : β}
    (h : ((throw e : IO ε) >>= f) w = .ok b w') : False := by
  obtain ⟨a, wm, h1, _⟩ := (bind_ok _ _ _ _ _).mp h
  cases h1

/-- Successful completion of `try x finally f` decomposes into successful completion of `x` and, from the state it
    left, successful completion of the finalizer `f`; the value is the one `x` returned. (If `x` fails, the whole
    fails even when the finalizer succeeds.) -/
theorem tryFinally_ok (x : IO α) (f : IO β) (w w' : Void IO.RealWorld) (a : α) :
    (tryFinally x f) w = .ok a w' ↔ ∃ wm b, x w = .ok a wm ∧ f wm = .ok b w' := by
  change EST.bind (tryFinally' x fun _ => f) _ w = _ ↔ _
  unfold EST.bind
  simp only [tryFinally']
  cases hx : x w with
  | error e we =>
    cases hf : f we <;> simp [hf]
  | ok a' wm =>
    cases hf : f wm with
    | error e we =>
      simp only [hf]
      constructor
      · intro h; cases h
      · rintro ⟨wm', b', he, h⟩
        cases he
        rw [hf] at h
        cases h
    | ok b wf =>
      simp only [hf]
      constructor
      · intro h; cases h; exact ⟨wm, b, rfl, hf⟩
      · rintro ⟨wm', b', he, h⟩
        cases he
        rw [hf] at h
        cases h
        rfl

/-- A `throw` ends with exactly the thrown error and leaves the IO state unchanged. -/
theorem throw_error {e₀ e : IO.Error} {w w' : Void IO.RealWorld} (h : (throw e₀ : IO α) w = .error e w') :
    e = e₀ ∧ w' = w := by
  change EST.Out.error e₀ w = EST.Out.error e w' at h
  cases h
  exact ⟨rfl, rfl⟩

/-- A `throw` followed by anything ends with exactly the thrown error and leaves the IO state unchanged: what follows
    did not run. Used for the failing branch of an `unless … do throw …` guard when decomposing a failed run. -/
theorem throw_bind_error {ε : Type} {e₀ e : IO.Error} {f : ε → IO β} {w w' : Void IO.RealWorld}
    (h : ((throw e₀ : IO ε) >>= f) w = .error e w') : e = e₀ ∧ w' = w := by
  rcases (bind_error _ _ _ _ _).mp h with hf | ⟨_, _, hf, _⟩
  · exact throw_error hf
  · change EST.Out.error e₀ w = EST.Out.ok _ _ at hf
    cases hf

/-- A failed `try x finally f` decomposes into a failure of `x` with that error followed by successful completion of
    the finalizer `f` from the state `x` left, or a failure of the finalizer itself (run from the state `x` left,
    whether `x` succeeded or failed). The finalizer ran in every case. -/
theorem tryFinally_error (x : IO α) (f : IO β) (w w' : Void IO.RealWorld) (e : IO.Error) :
    (tryFinally x f) w = .error e w' →
      (∃ wm b, x w = .error e wm ∧ f wm = .ok b w') ∨
      (∃ wm, ((∃ a, x w = .ok a wm) ∨ (∃ e₀, x w = .error e₀ wm)) ∧ f wm = .error e w') := by
  change EST.bind (tryFinally' x fun _ => f) _ w = _ → _
  unfold EST.bind
  simp only [tryFinally']
  cases hx : x w with
  | error e₀ we =>
    cases hf : f we with
    | ok b wf =>
      simp only [hf]
      intro h
      cases h
      exact .inl ⟨we, b, rfl, hf⟩
    | error e₁ wf =>
      simp only [hf]
      intro h
      cases h
      exact .inr ⟨we, .inr ⟨e₀, rfl⟩, hf⟩
  | ok a wm =>
    cases hf : f wm with
    | ok b wf =>
      simp only [hf]
      intro h
      cases h
    | error e₁ wf =>
      simp only [hf]
      intro h
      cases h
      exact .inr ⟨wm, .inl ⟨a, rfl⟩, hf⟩

/-- `tryFinally_error` with its converse: `try x finally f` ends with the error `e` exactly when `x` failed with `e`
    and the finalizer then completed from the state `x` left, or the finalizer itself failed with `e` from the state
    `x` left (whether `x` succeeded or failed). So a failure of `x` followed by a completed finalizer is a failure of
    the whole with the error of `x` and the state the finalizer left. -/
theorem tryFinally_error_iff (x : IO α) (f : IO β) (w w' : Void IO.RealWorld) (e : IO.Error) :
    (tryFinally x f) w = .error e w' ↔
      (∃ wm b, x w = .error e wm ∧ f wm = .ok b w') ∨
      (∃ wm, ((∃ a, x w = .ok a wm) ∨ (∃ e₀, x w = .error e₀ wm)) ∧ f wm = .error e w') := by
  refine ⟨tryFinally_error x f w w' e, ?_⟩
  intro h
  change EST.bind (tryFinally' x fun _ => f) _ w = _
  unfold EST.bind
  simp only [tryFinally']
  rcases h with ⟨wm, b, hx, hf⟩ | ⟨wm, ⟨a, hx⟩ | ⟨e₀, hx⟩, hf⟩
  · simp only [hx, hf]
  · simp only [hx, hf]
  · simp only [hx, hf]

/-- `try x catch _ => pure a` never ends with an error: a failure of `x` is replaced by `a`. -/
theorem tryCatch_pure_ne_error (x : IO α) (a : α) (w w' : Void IO.RealWorld) (e : IO.Error) :
    (try x catch _ => pure a) w ≠ .error e w' := by
  intro h
  change EST.tryCatch _ _ w = .error e w' at h
  unfold EST.tryCatch at h
  split at h
  · cases h
  · cases h

/-- `try x catch e => h e` completes successfully exactly when `x` completed successfully (the handler did not run),
    or `x` failed and the handler, run on that error from the state the failure left, completed successfully. -/
theorem tryCatch_ok_iff (x : IO α) (h : IO.Error → IO α) (w w' : Void IO.RealWorld) (a : α) :
    (tryCatch x h) w = .ok a w' ↔ x w = .ok a w' ∨ ∃ e wm, x w = .error e wm ∧ h e wm = .ok a w' := by
  change EST.tryCatch _ _ w = _ ↔ _
  unfold EST.tryCatch
  cases hx : x w with
  | ok a' wm => simp
  | error e wm =>
    constructor
    · intro h'; exact .inr ⟨e, wm, rfl, h'⟩
    · rintro (h' | ⟨e', wm', he, h'⟩)
      · cases h'
      · cases he; exact h'

/-- `try x catch e => h e` ends with an error exactly when `x` failed and the handler, run on that error from the
    state the failure left, failed too. The error and the final state are those of the handler. -/
theorem tryCatch_error_iff (x : IO α) (h : IO.Error → IO α) (w w' : Void IO.RealWorld) (e : IO.Error) :
    (tryCatch x h) w = .error e w' ↔ ∃ e₀ wm, x w = .error e₀ wm ∧ h e₀ wm = .error e w' := by
  change EST.tryCatch _ _ w = _ ↔ _
  unfold EST.tryCatch
  cases hx : x w with
  | ok a' wm => simp
  | error e₁ wm =>
    constructor
    · intro h'; exact ⟨e₁, wm, rfl, h'⟩
    · rintro ⟨e', wm', he, h'⟩
      cases he; exact h'

/-- `pure a` completes with exactly `a` and leaves the IO state unchanged. -/
theorem pure_ok_iff (a b : α) (w w' : Void IO.RealWorld) : (pure a : IO α) w = .ok b w' ↔ b = a ∧ w' = w := by
  change EST.Out.ok a w = EST.Out.ok b w' ↔ _
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- `pure a` never ends with an error. -/
theorem pure_ne_error (a : α) (w w' : Void IO.RealWorld) (e : IO.Error) : (pure a : IO α) w ≠ .error e w' := by
  intro h
  change EST.Out.ok a w = EST.Out.error e w' at h
  cases h

/-- An action of `BaseIO` run in `IO` never ends with an error: `BaseIO` has no error to end with, and lifting it adds
    none. This covers `IO.mkRef`, the reads and writes of an `IO.Ref`, `IO.getEnv`, `IO.asTask` and `EIO.toBaseIO`,
    whatever the outside world does. Says nothing about the value returned. -/
theorem baseIO_ne_error (act : BaseIO α) (w w' : Void IO.RealWorld) (e : IO.Error) :
    (liftM act : IO α) w ≠ .error e w' := by
  intro h
  change (match act w with | .mk a s => EST.Out.ok a s) = _ at h
  cases hx : act w with
  | mk a s => rw [hx] at h; cases h

/-- A failed `bind` whose left side is an action of `BaseIO`: the left side completed, and the right side failed from
    its value and state. -/
theorem baseIO_bind_error {act : BaseIO α} {f : α → IO β} {w w' : Void IO.RealWorld} {e : IO.Error}
    (h : ((liftM act : IO α) >>= f) w = .error e w') :
    ∃ a wm, (liftM act : IO α) w = .ok a wm ∧ f a wm = .error e w' := by
  rcases (bind_error _ _ _ _ _).mp h with hx | hx
  · exact absurd hx (baseIO_ne_error act w w' e)
  · exact hx

/-- A sequence of successful completions of `f` applied to each element in order. Adjacent applications share the IO
    state. -/
inductive MapSuccess (f : α → IO β) : List α → List β → Void IO.RealWorld → Void IO.RealWorld → Prop where
  | nil (w) : MapSuccess f [] [] w w
  | cons {a as b bs w wm w'} :
      f a w = .ok b wm → MapSuccess f as bs wm w' → MapSuccess f (a :: as) (b :: bs) w w'

private theorem mapM_loop_success (f : α → IO β) (xs : List α) (acc : List β)
    (w w' : Void IO.RealWorld) (values : List β)
    (h : List.mapM.loop f xs acc w = .ok values w') :
    ∃ ys, values = acc.reverse ++ ys ∧ MapSuccess f xs ys w w' := by
  induction xs generalizing acc w with
  | nil =>
    change EST.Out.ok acc.reverse w = EST.Out.ok values w' at h
    cases h
    exact ⟨[], by simp, .nil _⟩
  | cons a as ih =>
    change EST.bind (f a) (fun b => List.mapM.loop f as (b :: acc)) w = .ok values w' at h
    unfold EST.bind at h
    split at h
    · rename_i b wm hb
      obtain ⟨ys, hv, ht⟩ := ih (b :: acc) wm h
      exact ⟨b :: ys, by simpa [List.reverse_cons, List.append_assoc] using hv, .cons hb ht⟩
    · cases h

/-- Successful completion of `List.mapM` decomposes into a sequence of per-element successful completions. -/
theorem mapM_success (f : α → IO β) (xs : List α) (w w' : Void IO.RealWorld) (values : List β)
    (h : xs.mapM f w = .ok values w') : MapSuccess f xs values w w' := by
  obtain ⟨ys, hv, ht⟩ := mapM_loop_success f xs [] w w' values h
  simpa using hv ▸ ht

private theorem mapM_loop_error (f : α → IO β) (xs : List α) (acc : List β)
    (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : List.mapM.loop f xs acc w = .error e w') :
    ∃ before a after values wm,
      xs = before ++ a :: after ∧ MapSuccess f before values w wm ∧ f a wm = .error e w' := by
  induction xs generalizing acc w with
  | nil =>
    change EST.Out.ok acc.reverse w = EST.Out.error e w' at h
    cases h
  | cons a as ih =>
    change EST.bind (f a) (fun b => List.mapM.loop f as (b :: acc)) w = .error e w' at h
    unfold EST.bind at h
    split at h
    · rename_i b wm hb
      obtain ⟨before, a', after, values, wk, hxs, hbefore, hfail⟩ := ih (b :: acc) wm h
      exact ⟨a :: before, a', after, b :: values, wk, by rw [hxs]; rfl, .cons hb hbefore, hfail⟩
    · rename_i e₀ we he
      cases h
      exact ⟨[], a, as, [], w, rfl, .nil _, he⟩

/-- A `List.mapM` that ends with an error stopped at one element: `f` completed successfully on each element
    before it, in order (`MapSuccess`), and failed on that element from the state the last success left. The error and
    the final state are those of that one failure, and the result does not depend on the elements after it
    (`mapM_error_iff`). -/
theorem mapM_error (f : α → IO β) (xs : List α) (w w' : Void IO.RealWorld) (e : IO.Error)
    (h : xs.mapM f w = .error e w') :
    ∃ before a after values wm,
      xs = before ++ a :: after ∧ MapSuccess f before values w wm ∧ f a wm = .error e w' :=
  mapM_loop_error f xs [] w w' e h

private theorem mapM_loop_of_success (f : α → IO β) (xs : List α) (acc ys : List β)
    (w w' : Void IO.RealWorld) (h : MapSuccess f xs ys w w') :
    List.mapM.loop f xs acc w = .ok (acc.reverse ++ ys) w' := by
  induction h generalizing acc with
  | nil w =>
    change EST.Out.ok acc.reverse w = EST.Out.ok (acc.reverse ++ []) w
    rw [List.append_nil]
  | @cons a as b bs w wm w' hb _ ih =>
    change EST.bind (f a) (fun b => List.mapM.loop f as (b :: acc)) w = _
    unfold EST.bind
    rw [hb]
    have h' := ih (b :: acc)
    rw [List.reverse_cons, List.append_assoc] at h'
    exact h'

private theorem mapM_loop_of_failed (f : α → IO β) (before : List α) (a : α) (after : List α)
    (acc values : List β) (w wm w' : Void IO.RealWorld) (e : IO.Error)
    (hb : MapSuccess f before values w wm) (hf : f a wm = .error e w') :
    List.mapM.loop f (before ++ a :: after) acc w = .error e w' := by
  induction hb generalizing acc with
  | nil w =>
    change EST.bind (f a) (fun b => List.mapM.loop f after (b :: acc)) w = _
    unfold EST.bind
    rw [hf]
  | @cons x xs y ys w wk wm hx _ ih =>
    change EST.bind (f x) (fun b => List.mapM.loop f (xs ++ a :: after) (b :: acc)) w = _
    unfold EST.bind
    rw [hx]
    exact ih (y :: acc) hf

/-- `mapM_success` with its converse: a `List.mapM` completes successfully with the values `values` exactly when `f`
    completed successfully on each element in order, each from the state the one before left, with those values
    (`MapSuccess`). So such a sequence of per-element completions is a successful `mapM`, ending in the state the
    last one left. -/
theorem mapM_ok_iff (f : α → IO β) (xs : List α) (w w' : Void IO.RealWorld) (values : List β) :
    xs.mapM f w = .ok values w' ↔ MapSuccess f xs values w w' := by
  refine ⟨mapM_success f xs w w' values, fun h => ?_⟩
  have h' := mapM_loop_of_success f xs [] values w w' h
  rw [List.reverse_nil, List.nil_append] at h'
  exact h'

/-- `mapM_error` with its converse: a `List.mapM` ends with the error `e` exactly when the list splits at one element
    such that `f` completed successfully on each element before it, in order (`MapSuccess`), and failed with `e` on
    that element from the state the last success left. So a failure of `f` on an element, after successes on the
    elements before it, ends the `mapM` with that error and that state, whatever the elements after it are. -/
theorem mapM_error_iff (f : α → IO β) (xs : List α) (w w' : Void IO.RealWorld) (e : IO.Error) :
    xs.mapM f w = .error e w' ↔
      ∃ before a after values wm,
        xs = before ++ a :: after ∧ MapSuccess f before values w wm ∧ f a wm = .error e w' := by
  refine ⟨mapM_error f xs w w' e, ?_⟩
  rintro ⟨before, a, after, values, wm, rfl, hb, hf⟩
  exact mapM_loop_of_failed f before a after [] values w wm w' e hb hf

/-! ## The answers of a boundary one run depends on

The connection code hands its SQL to a boundary it takes as an argument (a function from commands to IO actions, or
a structure of such functions). The lemmas above decompose one run into its steps. `Consults` states, for one run,
a finite list of queries such that the run is the same over every boundary that answers those queries alike. The
lemmas below carry such a list along `bind`, `List.foldlM`, `forIn` over a list, `List.mapM` and `try … catch`,
and from a part of a boundary to the whole (`comap`). -/

/-- The run of `x` over the boundary `b` from the IO state `w` consults the boundary only at finitely many queries,
    each satisfying `P`: there is a list `calls` of queries, each satisfying `P`, such that over every boundary `b'`
    that answers each query of the list as `b` does (`same b b' q`), `x` run from `w` is the same — it ends in the
    same value or the same error, and in the same IO state. What a query is and what answering it alike means are the
    user's (`Q`, `same`): in the connection code, for a boundary that is a function from commands to IO actions, a
    query is a command paired
    with the IO state it is answered from, and `same` says that the two boundaries return the same result and state
    for that command from that state. So the outcome of this one run is a function of `b`'s answers to the listed
    queries, and of nothing else about `b`. This is a statement of dependence, not a trace: the trace predicates of
    the connection code name the calls of a run as equations between consecutive IO states, and nothing here relates
    the list to those calls. Not stated: that each listed query is needed (the list may hold more than the run
    depends on), that the IO state of a listed query is one the run passed through, the order of the list, and
    anything about a run from another state or over a boundary that answers a listed query differently. -/
def Consults {B Q α : Type} (same : B → B → Q → Prop) (P : Q → Prop) (x : B → IO α) (b : B)
    (w : Void IO.RealWorld) : Prop :=
  ∃ calls : List Q, (∀ q ∈ calls, P q) ∧ ∀ b', (∀ q ∈ calls, same b b' q) → x b' w = x b w

section Consults
variable {B Q α β : Type} {same : B → B → Q → Prop} {P : Q → Prop} {b : B} {w : Void IO.RealWorld}

/-- An action that does not take the boundary has the empty list. -/
theorem Consults.const (y : IO α) : Consults same P (fun _ => y) b w :=
  ⟨[], fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl⟩

/-- A list whose queries satisfy `P` is a list whose queries satisfy a weaker `P'`. -/
theorem Consults.mono {P' : Q → Prop} {x : B → IO α} (h : Consults same P x b w) (hp : ∀ q, P q → P' q) :
    Consults same P' x b w := by
  obtain ⟨calls, hc, hd⟩ := h
  exact ⟨calls, fun q hq => hp q (hc q hq), hd⟩

/-- `bind` has such a list when the left side has one and, for every value and state the left side returned over
    `b` from `w`, the right side has one from that value and state. Nothing is asked of the right side when the
    left side failed over `b`. -/
theorem Consults.bind {x : B → IO α} {f : B → α → IO β} (hx : Consults same P x b w)
    (hf : ∀ a w', x b w = .ok a w' → Consults same P (fun b => f b a) b w') :
    Consults same P (fun b => x b >>= f b) b w := by
  obtain ⟨c1, hp1, hd1⟩ := hx
  cases hr : x b w with
  | ok a w' =>
    obtain ⟨c2, hp2, hd2⟩ := hf a w' hr
    refine ⟨c1 ++ c2, ?_, ?_⟩
    · intro q hq
      rcases List.mem_append.mp hq with h | h
      · exact hp1 q h
      · exact hp2 q h
    · intro b' hs
      have h1 : x b' w = .ok a w' := by
        rw [hd1 b' (fun q hq => hs q (List.mem_append.mpr (.inl hq))), hr]
      change (x b' >>= f b') w = (x b >>= f b) w
      rw [bind_of_ok h1, bind_of_ok hr]
      exact hd2 b' (fun q hq => hs q (List.mem_append.mpr (.inr hq)))
  | error e w' =>
    refine ⟨c1, hp1, ?_⟩
    intro b' hs
    have h1 : x b' w = .error e w' := by rw [hd1 b' hs, hr]
    change (x b' >>= f b') w = (x b >>= f b) w
    rw [(bind_error _ _ _ _ _).mpr (.inl h1), (bind_error _ _ _ _ _).mpr (.inl hr)]

/-- `List.foldlM`: if every step over an element of the list has such a list of queries from every accumulator and
    state, so has the fold. -/
theorem Consults.foldlM {γ : Type} {f : B → α → γ → IO α} (l : List γ)
    (h : ∀ a c w, c ∈ l → Consults same P (fun b => f b a c) b w) :
    ∀ a w, Consults same P (fun b => l.foldlM (f b) a) b w := by
  induction l with
  | nil => intro a w; exact Consults.const (pure a)
  | cons c rest ih =>
    intro a w
    simp only [List.foldlM_cons]
    exact Consults.bind (h a c w (List.mem_cons.mpr (.inl rfl)))
      (fun a' w' _ => ih (fun a c w hc => h a c w (List.mem_cons.mpr (.inr hc))) a' w')

/-- `forIn` over a list: if every run of the body on an element of the list has such a list of queries from every
    accumulator and state, so has the loop. -/
theorem Consults.forIn {γ : Type} {f : B → γ → α → IO (ForInStep α)} (l : List γ)
    (h : ∀ c a w, c ∈ l → Consults same P (fun b => f b c a) b w) :
    ∀ a w, Consults same P (fun b => forIn l a (f b)) b w := by
  induction l with
  | nil => intro a w; exact Consults.const (pure a)
  | cons c rest ih =>
    intro a w
    simp only [List.forIn_cons]
    refine Consults.bind (h c a w (List.mem_cons.mpr (.inl rfl))) (fun s w' _ => ?_)
    cases s with
    | done a' => exact Consults.const (pure a')
    | yield a' => exact ih (fun c a w hc => h c a w (List.mem_cons.mpr (.inr hc))) a' w'

/-- From a part of a boundary to the whole: if `x` over the part `g b` has such a list, then `x` composed with `g`
    has one over `b`, with each query `q` of the part read as the query `ι q` of the whole — provided answering
    `ι q` alike over the whole gives answering `q` alike over the part, and `P` is carried along `ι`. -/
theorem Consults.comap {B' Q' : Type} {same' : B' → B' → Q' → Prop} {P' : Q' → Prop} (g : B' → B) (ι : Q → Q')
    {x : B → IO α} {b : B'} (h : Consults same P x (g b) w)
    (hs : ∀ b' q, same' b b' (ι q) → same (g b) (g b') q) (hp : ∀ q, P q → P' (ι q)) :
    Consults same' P' (fun b => x (g b)) b w := by
  obtain ⟨calls, hc, hd⟩ := h
  refine ⟨calls.map ι, ?_, ?_⟩
  · intro q hq
    obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
    exact hp q0 (hc q0 hq0)
  · intro b' hb
    exact hd (g b') (fun q hq => hs b' q (hb (ι q) (List.mem_map.mpr ⟨q, hq, rfl⟩)))

private theorem Consults.mapM_loop {γ δ : Type} {f : B → γ → IO δ} (l : List γ)
    (h : ∀ c w, c ∈ l → Consults same P (fun b => f b c) b w) :
    ∀ acc w, Consults same P (fun b => List.mapM.loop (f b) l acc) b w := by
  induction l with
  | nil => intro acc w; exact Consults.const (pure acc.reverse)
  | cons c rest ih =>
    intro acc w
    change Consults same P (fun b => f b c >>= fun r => List.mapM.loop (f b) rest (r :: acc)) b w
    exact Consults.bind (h c w (List.mem_cons.mpr (.inl rfl)))
      (fun r w' _ => ih (fun c w hc => h c w (List.mem_cons.mpr (.inr hc))) (r :: acc) w')

/-- `List.mapM`: if the action on every element of the list has such a list of queries from every state, so has
    the `mapM`. -/
theorem Consults.mapM {γ δ : Type} {f : B → γ → IO δ} (l : List γ)
    (h : ∀ c w, c ∈ l → Consults same P (fun b => f b c) b w) (w : Void IO.RealWorld) :
    Consults same P (fun b => l.mapM (f b)) b w :=
  Consults.mapM_loop l h [] w

/-- `try … catch` has such a list when the body has one and, for every error and state with which the body failed
    over `b` from `w`, the handler has one on that error from that state. Nothing is asked of the handler when the
    body returned over `b`. -/
theorem Consults.tryCatch {x : B → IO α} {h : B → IO.Error → IO α} (hx : Consults same P x b w)
    (hh : ∀ e w', x b w = .error e w' → Consults same P (fun b => h b e) b w') :
    Consults same P (fun b => tryCatch (x b) (h b)) b w := by
  have hok : ∀ (y : IO α) (g : IO.Error → IO α) a w', y w = .ok a w' → MonadExcept.tryCatch y g w = .ok a w' := by
    intro y g a w' hy
    change EST.tryCatch _ _ w = _
    unfold EST.tryCatch
    rw [hy]
  have herr : ∀ (y : IO α) (g : IO.Error → IO α) e w', y w = .error e w' → MonadExcept.tryCatch y g w = g e w' := by
    intro y g e w' hy
    change EST.tryCatch _ _ w = _
    unfold EST.tryCatch
    rw [hy]
  obtain ⟨c1, hp1, hd1⟩ := hx
  cases hr : x b w with
  | ok a w' =>
    refine ⟨c1, hp1, ?_⟩
    intro b' hs
    have h1 : x b' w = .ok a w' := by rw [hd1 b' hs, hr]
    change MonadExcept.tryCatch (x b') (h b') w = MonadExcept.tryCatch (x b) (h b) w
    rw [hok _ _ a w' h1, hok _ _ a w' hr]
  | error e w' =>
    obtain ⟨c2, hp2, hd2⟩ := hh e w' hr
    refine ⟨c1 ++ c2, ?_, ?_⟩
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hp1 q hq
      · exact hp2 q hq
    · intro b' hs
      have h1 : x b' w = .error e w' := by
        rw [hd1 b' (fun q hq => hs q (List.mem_append.mpr (.inl hq))), hr]
      change MonadExcept.tryCatch (x b') (h b') w = MonadExcept.tryCatch (x b) (h b) w
      rw [herr _ _ e w' h1, herr _ _ e w' hr]
      exact hd2 b' (fun q hq => hs q (List.mem_append.mpr (.inr hq)))

end Consults

/-! ## A relation in place of a boundary

The trace predicates of the connection layer describe a run through equations of a boundary function — `f q w = r`:
asked the query `q` from the IO state `w`, the boundary returned the outcome `r` (a value or an error, with the IO
state it left). `Answers` is the type of a relation between those three, so that a trace predicate can be written over
such a relation in place of the function; the function's own equations are the relation `Answers.of f`, and
`Answers.on R P` is `R` restricted to the queries of `P`. -/

/-- A relation between a query, the IO state it is asked from, and an outcome: a value or an error, with the IO state
    left. -/
abbrev Answers (κ α : Type) : Type := κ → Void IO.RealWorld → EST.Out IO.Error IO.RealWorld α → Prop

/-- The equations of a boundary function as a relation: `q`, `w` and `r` are related exactly when `f q w = r`. -/
def Answers.of {κ α : Type} (f : κ → IO α) : Answers κ α := fun q w r => f q w = r

/-- A relation restricted to the queries of `P`: `q`, `w` and `r` are related exactly when `P q` holds and `R` relates
    them. -/
def Answers.on {κ α : Type} (R : Answers κ α) (P : κ → Prop) : Answers κ α := fun q w r => P q ∧ R q w r

end Nyxis.Internal.IOTrace
