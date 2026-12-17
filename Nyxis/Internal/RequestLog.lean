import Std.Http
import Nyxis.Internal.Log
import Nyxis.Internal.Generated
import Nyxis.Internal.IOTrace
import Nyxis.Internal.PostgresHttp

/-! The per-request log line. `wrap` is the outermost layer of the real server
(`ApprovedServer.serve`): it hands `Log.emit` one `Log.Event.request` line per request whose line ID could be
drawn, for inner layers whose result is ready when they return (`wrap_response`,
`wrap_error`; no line when the random source fails, `wrap_no_id`) — the method's token, the action name read back
from the request's cell (the docstring of `wrap` says what is and is not proved about it), the status code, the
milliseconds until the response was built and an ID drawn for the line — and nothing else from the request (no path,
query, header, body or principal) or from the response (no body or header).

The theorems below are about the actual `wrap`, for an inner layer `next` whose result is ready when it returns:
`wrap_response` and `wrap_error` give the one event handed to `Log.emit` and the result that goes on, and `wrap_no_id`
the case where no ID could be drawn; `wrap_result` puts them together for an inner layer that returns a ready response
whenever it returns (the only failure value `wrap` then passes on is that of the random source). They do not cover an inner layer that returns a pending task (for example one
still reading the body), and say nothing about delivery of the line (outside Lean). -/
namespace Nyxis.Internal.RequestLog

open Std.Async

/-- A random 16-hex-digit ID for one log line. -/
def freshId : IO String := do
  let bytes ← IO.getRandomBytes 8
  return String.join (bytes.toList.map Generated.hex2)

/-- Runs `next` and writes the request's line. `next` receives this request's `note`, which both backends `serve`
    mounts — the receiving front's (`PostgresRun.handleReceived`) and the authenticated entry's — call once with the
    action's name before they run, by the definition of `PostgresHttp.noting` (`ApprovedServer.serve_handler`). For the requests that
    `ApprovedServer.Unnamed` lists, under its conditions (OPTIONS; `GET /health` when that path is not a receiving
    path; the readiness route `GET /health/ready`; a refusal by the applied-sources guard; an admitted request whose
    body read completed immediately with an exception; an admitted notification, read immediately, that
    `Receive.verify` rejected), the layers `serve` mounts, run from the IO state `Unnamed` names, return the same
    result for any two `note`s (`ApprovedServer.layers_unnamed`). That the line of such a request has no name is not a
    theorem: nothing states that no layer calls `note` then (it is read from the definitions of the layers), nor what
    the reference returns when nothing set it (the runtime's reference). When `next` returns a failure ready
    (`wrap_error`; a pending task is not covered), the line says `no response` and the error goes on unchanged to
    the HTTP library. -/
def wrap
    (next : (Option String → IO Unit) → Std.Http.Request Std.Http.Body.Stream →
      ContextAsync (Std.Http.Response Std.Http.Body.Any))
    (req : Std.Http.Request Std.Http.Body.Stream) : ContextAsync (Std.Http.Response Std.Http.Body.Any) := do
  let start ← PostgresHttp.immediateIO IO.monoMsNow
  let id ← PostgresHttp.immediateIO freshId
  let action ← PostgresHttp.immediateIO (IO.mkRef (none : Option String))
  let method := toString req.line.method
  let line (status : Option UInt16) : ContextAsync Unit := PostgresHttp.immediateIO do
    let stop ← IO.monoMsNow
    Log.emit (.request method (← action.get) status (stop - start) id)
  try
    let response ← next (fun name => action.set name) req
    line (some response.line.status.toCode)
    return response
  catch e =>
    line none
    throw e

/-- A successful `freshId` read the random source once, for 8 bytes, and nothing else; the ID is the two lowercase hex
    digits of each byte, in order. -/
theorem freshId_success (w w' : Void IO.RealWorld) (id : String) (h : freshId w = .ok id w') :
    ∃ bytes, IO.getRandomBytes 8 w = .ok bytes w' ∧ id = String.join (bytes.toList.map Generated.hex2) := by
  unfold freshId at h
  obtain ⟨bytes, w1, hb, h⟩ := (IOTrace.bind_ok _ _ _ _ _).mp h
  change EST.Out.ok _ w1 = EST.Out.ok id w' at h
  cases h
  exact ⟨bytes, hb, rfl⟩

/-- A `freshId` that ended with an error is the one read of the random source failing: the error and the resulting
    state are that read's, and nothing else was done. (`wrap_no_id` says what `wrap` does then.) -/
theorem freshId_error (w w' : Void IO.RealWorld) (e : IO.Error) (h : freshId w = .error e w') :
    IO.getRandomBytes 8 w = .error e w' := by
  unfold freshId at h
  rcases (IOTrace.bind_error _ _ _ _ _).mp h with hb | ⟨bytes, w1, hb, h⟩
  · exact hb
  · change EST.Out.ok _ w1 = EST.Out.error e w' at h
    cases h

private theorem lift_ok {α : Type} (action : IO α) (w wa : Void IO.RealWorld) (a : α) (h : action w = .ok a wa) :
    (EAsync.lift action).toRawBaseIO w = .mk (.pure (.ok a)) wa := by
  change (match action.toBaseIO w with
    | .mk a wa => ST.Out.mk (MaybeTask.pure a) wa) = _
  simp only [EIO.toBaseIO, h]

private theorem lift_error {α : Type} (action : IO α) (w wa : Void IO.RealWorld) (e : IO.Error)
    (h : action w = .error e wa) :
    (EAsync.lift action).toRawBaseIO w = .mk (.pure (.error e)) wa := by
  change (match action.toBaseIO w with
    | .mk a wa => ST.Out.mk (MaybeTask.pure a) wa) = _
  simp only [EIO.toBaseIO, h]

private theorem bind_ready_ok {α β : Type} (x : EAsync IO.Error α) (f : α → EAsync IO.Error β)
    (w wa : Void IO.RealWorld) (a : α) (h : x.toRawBaseIO w = .mk (.pure (.ok a)) wa) :
    (EAsync.bind x f).toRawBaseIO w = (f a).toRawBaseIO wa := by
  simp only [EAsync.bind, BaseAsync.bind, BaseAsync.mk, BaseAsync.toRawBaseIO] at h ⊢
  simp only [bind, instMonadBaseIO._aux_13, ST.bind]
  rw [h]
  rfl

private theorem bind_ready_error {α β : Type} (x : EAsync IO.Error α) (f : α → EAsync IO.Error β)
    (w wa : Void IO.RealWorld) (e : IO.Error) (h : x.toRawBaseIO w = .mk (.pure (.error e)) wa) :
    (EAsync.bind x f).toRawBaseIO w = .mk (.pure (.error e)) wa := by
  simp only [EAsync.bind, BaseAsync.bind, BaseAsync.mk, BaseAsync.toRawBaseIO] at h ⊢
  simp only [bind, instMonadBaseIO._aux_13, ST.bind]
  rw [h]
  rfl

private theorem tryCatch_ready_ok {α : Type} (x : EAsync IO.Error α) (f : IO.Error → EAsync IO.Error α)
    (w wa : Void IO.RealWorld) (a : α) (h : x.toRawBaseIO w = .mk (.pure (.ok a)) wa) :
    (EAsync.tryCatch x f).toRawBaseIO w = .mk (.pure (.ok a)) wa := by
  simp only [EAsync.tryCatch, BaseAsync.bind, BaseAsync.mk, BaseAsync.toRawBaseIO] at h ⊢
  simp only [bind, instMonadBaseIO._aux_13, ST.bind]
  rw [h]
  rfl

private theorem tryCatch_ready_error {α : Type} (x : EAsync IO.Error α) (f : IO.Error → EAsync IO.Error α)
    (w wa : Void IO.RealWorld) (e : IO.Error) (h : x.toRawBaseIO w = .mk (.pure (.error e)) wa) :
    (EAsync.tryCatch x f).toRawBaseIO w = (f e).toRawBaseIO wa := by
  simp only [EAsync.tryCatch, BaseAsync.bind, BaseAsync.mk, BaseAsync.toRawBaseIO] at h ⊢
  simp only [bind, instMonadBaseIO._aux_13, ST.bind]
  rw [h]
  rfl

/-- The line of a request whose inner layers returned a response. Name what the actual `wrap` reads, in order: the
    clock (`start`), the ID (`freshId`), a new reference holding `none`, then `next` — which receives exactly that
    reference's `set` as its `note`, the same request and the same context — returning `response` ready, then the clock
    again (`stop`) and the reference (`name`). Then `wrap` hands `Log.emit` exactly one event, the request line of the
    method's token, `name`, the response's status code, `stop - start` and the ID, and returns that same `response`
    from the state `emit` left. Writing the line never fails (`Log.emit_success`), so there is no premise about it. -/
theorem wrap_response
    (next : (Option String → IO Unit) → Std.Http.Request Std.Http.Body.Stream →
      ContextAsync (Std.Http.Response Std.Http.Body.Any))
    (req : Std.Http.Request Std.Http.Body.Stream) (ctx : Std.CancellationContext)
    (w w1 w2 w3 wn wt wg : Void IO.RealWorld) (start stop : Nat) (id : String)
    (action : IO.Ref (Option String)) (name : Option String)
    (response : Std.Http.Response Std.Http.Body.Any)
    (hs : (IO.monoMsNow : IO Nat) w = .ok start w1)
    (hi : freshId w1 = .ok id w2)
    (ha : (IO.mkRef (none : Option String) : IO _) w2 = .ok action w3)
    (hn : (next (fun name => action.set name) req ctx).toRawBaseIO w3 = .mk (.pure (.ok response)) wn)
    (ht : (IO.monoMsNow : IO Nat) wn = .ok stop wt)
    (hg : (action.get : IO _) wt = .ok name wg) :
    ∃ we, Log.emit (.request (toString req.line.method) name (some response.line.status.toCode)
        (stop - start) id) wg = .ok () we ∧
      (wrap next req ctx).toRawBaseIO w = .mk (.pure (.ok response)) we := by
  obtain ⟨we, he⟩ := Log.emit_success (.request (toString req.line.method) name
    (some response.line.status.toCode) (stop - start) id) wg
  refine ⟨we, he, ?_⟩
  unfold wrap
  change (EAsync.bind (EAsync.lift (IO.monoMsNow : IO Nat)) _).toRawBaseIO w = _
  rw [bind_ready_ok _ _ _ _ _ (lift_ok _ _ _ _ hs)]
  change (EAsync.bind (EAsync.lift freshId) _).toRawBaseIO w1 = _
  rw [bind_ready_ok _ _ _ _ _ (lift_ok _ _ _ _ hi)]
  change (EAsync.bind (EAsync.lift (IO.mkRef (none : Option String) : IO _)) _).toRawBaseIO w2 = _
  rw [bind_ready_ok _ _ _ _ _ (lift_ok _ _ _ _ ha)]
  have hline : (do
      let stop ← (IO.monoMsNow : IO Nat)
      Log.emit (.request (toString req.line.method) (← action.get) (some response.line.status.toCode)
        (stop - start) id) : IO Unit) wn = .ok () we :=
    (IOTrace.bind_ok _ _ _ _ _).mpr ⟨stop, wt, ht, (IOTrace.bind_ok _ _ _ _ _).mpr ⟨name, wg, hg, he⟩⟩
  change (EAsync.bind (EAsync.tryCatch (EAsync.bind (next _ req ctx) _) _) _).toRawBaseIO w3 = _
  refine (bind_ready_ok _ _ w3 we ?a (tryCatch_ready_ok _ _ w3 we ?a ?h)).trans ?_
  case h =>
    rw [bind_ready_ok _ _ _ _ _ hn]
    change (EAsync.bind (EAsync.lift _) _).toRawBaseIO wn = _
    rw [bind_ready_ok _ _ _ _ _ (lift_ok _ _ _ _ hline)]
    rfl
  rfl

/-- The line of a request whose inner layers failed. With the same reads as in `wrap_response`, when `next` returns the
    error `e` ready, `wrap` hands `Log.emit` exactly one event — the request line with no status (`no response`) — and
    the result is that same error `e`, unchanged, from the state `emit` left: the handler neither swallows the error
    nor turns it into a response. -/
theorem wrap_error
    (next : (Option String → IO Unit) → Std.Http.Request Std.Http.Body.Stream →
      ContextAsync (Std.Http.Response Std.Http.Body.Any))
    (req : Std.Http.Request Std.Http.Body.Stream) (ctx : Std.CancellationContext)
    (w w1 w2 w3 wn wt wg : Void IO.RealWorld) (start stop : Nat) (id : String)
    (action : IO.Ref (Option String)) (name : Option String) (e : IO.Error)
    (hs : (IO.monoMsNow : IO Nat) w = .ok start w1)
    (hi : freshId w1 = .ok id w2)
    (ha : (IO.mkRef (none : Option String) : IO _) w2 = .ok action w3)
    (hn : (next (fun name => action.set name) req ctx).toRawBaseIO w3 = .mk (.pure (.error e)) wn)
    (ht : (IO.monoMsNow : IO Nat) wn = .ok stop wt)
    (hg : (action.get : IO _) wt = .ok name wg) :
    ∃ we, Log.emit (.request (toString req.line.method) name none (stop - start) id) wg = .ok () we ∧
      (wrap next req ctx).toRawBaseIO w = .mk (.pure (.error e)) we := by
  obtain ⟨we, he⟩ := Log.emit_success (.request (toString req.line.method) name none (stop - start) id) wg
  refine ⟨we, he, ?_⟩
  unfold wrap
  change (EAsync.bind (EAsync.lift (IO.monoMsNow : IO Nat)) _).toRawBaseIO w = _
  rw [bind_ready_ok _ _ _ _ _ (lift_ok _ _ _ _ hs)]
  change (EAsync.bind (EAsync.lift freshId) _).toRawBaseIO w1 = _
  rw [bind_ready_ok _ _ _ _ _ (lift_ok _ _ _ _ hi)]
  change (EAsync.bind (EAsync.lift (IO.mkRef (none : Option String) : IO _)) _).toRawBaseIO w2 = _
  rw [bind_ready_ok _ _ _ _ _ (lift_ok _ _ _ _ ha)]
  have hline : (do
      let stop ← (IO.monoMsNow : IO Nat)
      Log.emit (.request (toString req.line.method) (← action.get) none (stop - start) id) : IO Unit) wn =
        .ok () we :=
    (IOTrace.bind_ok _ _ _ _ _).mpr ⟨stop, wt, ht, (IOTrace.bind_ok _ _ _ _ _).mpr ⟨name, wg, hg, he⟩⟩
  change (EAsync.bind (EAsync.tryCatch (EAsync.bind (next _ req ctx) _) _) _).toRawBaseIO w3 = _
  refine bind_ready_error _ _ w3 we e ?_
  rw [tryCatch_ready_error _ _ w3 wn e (bind_ready_error _ _ _ _ _ hn)]
  change (EAsync.bind (EAsync.lift _) _).toRawBaseIO wn = _
  rw [bind_ready_ok _ _ _ _ _ (lift_ok _ _ _ _ hline)]
  rfl

/-- When the ID cannot be drawn (the random source fails with `e`), `wrap` does not call `next` and writes no line: the
    result is that error, from the state the failed read left. -/
theorem wrap_no_id
    (next : (Option String → IO Unit) → Std.Http.Request Std.Http.Body.Stream →
      ContextAsync (Std.Http.Response Std.Http.Body.Any))
    (req : Std.Http.Request Std.Http.Body.Stream) (ctx : Std.CancellationContext)
    (w w1 w2 : Void IO.RealWorld) (start : Nat) (e : IO.Error)
    (hs : (IO.monoMsNow : IO Nat) w = .ok start w1)
    (hi : freshId w1 = .error e w2) :
    (wrap next req ctx).toRawBaseIO w = .mk (.pure (.error e)) w2 := by
  unfold wrap
  change (EAsync.bind (EAsync.lift (IO.monoMsNow : IO Nat)) _).toRawBaseIO w = _
  rw [bind_ready_ok _ _ _ _ _ (lift_ok _ _ _ _ hs)]
  change (EAsync.bind (EAsync.lift freshId) _).toRawBaseIO w1 = _
  exact bind_ready_error _ _ _ _ _ (lift_error _ _ _ _ hi)

/-- What a returned `wrap` did, as one statement. The first clock read completed (`start`). Then either the ID could
    not be drawn — `freshId` failed with `e`, the result is that error from the state the failed read left, `next` was
    not called and no line was written — or every read completed, `next` (called once with the new reference's `set`
    as its `note`) returned `response` ready, exactly one event was handed to `Log.emit` (the request line of
    `wrap_response`), and the result is that same `response` from the state `emit` left. -/
def Returned
    (next : (Option String → IO Unit) → Std.Http.Request Std.Http.Body.Stream →
      ContextAsync (Std.Http.Response Std.Http.Body.Any))
    (req : Std.Http.Request Std.Http.Body.Stream) (ctx : Std.CancellationContext)
    (w w' : Void IO.RealWorld)
    (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any))) : Prop :=
  ∃ start w1, (IO.monoMsNow : IO Nat) w = .ok start w1 ∧
    ((∃ e, freshId w1 = .error e w' ∧ pending = .pure (.error e)) ∨
      (∃ id w2 action w3 response wn stop wt name wg,
        freshId w1 = .ok id w2 ∧
        (IO.mkRef (none : Option String) : IO _) w2 = .ok action w3 ∧
        (next (fun name => action.set name) req ctx).toRawBaseIO w3 = .mk (.pure (.ok response)) wn ∧
        (IO.monoMsNow : IO Nat) wn = .ok stop wt ∧
        (action.get : IO _) wt = .ok name wg ∧
        Log.emit (.request (toString req.line.method) name (some response.line.status.toCode)
          (stop - start) id) wg = .ok () w' ∧
        pending = .pure (.ok response)))

/-- Every way the actual `wrap` returns, for an inner layer that returns a ready response whenever it returns (`hnext`;
    `ApprovedServer.layers_ne_error` proves this of the layers `serve` mounts, under its hypothesis about the read of
    the body). No premise about the clock, the random source or the reference: the clock reads, the creation of the
    reference and its read are actions of `BaseIO` and do not end with an error (`IOTrace.baseIO_ne_error`), and writing
    the line never fails (`Log.emit_success`). So the only failure value `wrap` passes on is that of the one read of
    the random source for the line's ID (`freshId_error`), before `next` is called; otherwise the result is the
    response of `next`, after exactly one line. Says nothing about whether `wrap` or `next` returns, and does not cover
    an inner layer that returns a pending task or a failure value. -/
theorem wrap_result
    (next : (Option String → IO Unit) → Std.Http.Request Std.Http.Body.Stream →
      ContextAsync (Std.Http.Response Std.Http.Body.Any))
    (req : Std.Http.Request Std.Http.Body.Stream) (ctx : Std.CancellationContext)
    (hnext : ∀ (note : Option String → IO Unit) (w₀ w₁ : Void IO.RealWorld)
      (p : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any))),
      (next note req ctx).toRawBaseIO w₀ = .mk p w₁ → ∃ response, p = .pure (.ok response))
    (w w' : Void IO.RealWorld)
    (pending : MaybeTask (Except IO.Error (Std.Http.Response Std.Http.Body.Any)))
    (h : (wrap next req ctx).toRawBaseIO w = .mk pending w') :
    Returned next req ctx w w' pending := by
  cases hs : (IO.monoMsNow : IO Nat) w with
  | error e w1 => exact absurd hs (IOTrace.baseIO_ne_error _ _ _ _)
  | ok start w1 =>
    refine ⟨start, w1, hs, ?_⟩
    cases hi : freshId w1 with
    | error e w2 =>
      rw [wrap_no_id next req ctx w w1 w2 start e hs hi] at h
      cases h
      exact .inl ⟨e, rfl, rfl⟩
    | ok id w2 =>
      cases ha : (IO.mkRef (none : Option String) : IO _) w2 with
      | error e w3 => exact absurd ha (IOTrace.baseIO_ne_error _ _ _ _)
      | ok action w3 =>
        cases hn : (next (fun name => action.set name) req ctx).toRawBaseIO w3 with
        | mk p wn =>
          obtain ⟨response, rfl⟩ := hnext _ w3 wn p hn
          cases ht : (IO.monoMsNow : IO Nat) wn with
          | error e wt => exact absurd ht (IOTrace.baseIO_ne_error _ _ _ _)
          | ok stop wt =>
            cases hg : (action.get : IO _) wt with
            | error e wg => exact absurd hg (IOTrace.baseIO_ne_error _ _ _ _)
            | ok name wg =>
              obtain ⟨we, he, hw⟩ := wrap_response next req ctx w w1 w2 w3 wn wt wg start stop id action name
                response hs hi ha hn ht hg
              rw [hw] at h
              cases h
              exact .inr ⟨id, w2, action, w3, response, wn, stop, wt, name, wg, rfl, ha, hn, ht, hg, he, rfl⟩

/-! ### The converses: when the actual functions return and when they fail -/

/-- `freshId_success` with its converse: the actual `freshId` returns `id` at the state `w'` exactly when the one
    read of 8 bytes of the random source returned at `w'` and `id` is the hex digits of those bytes. -/
theorem freshId_ok_iff (w w' : Void IO.RealWorld) (id : String) :
    freshId w = .ok id w' ↔
      ∃ bytes, IO.getRandomBytes 8 w = .ok bytes w' ∧ id = String.join (bytes.toList.map Generated.hex2) := by
  refine ⟨freshId_success w w' id, ?_⟩
  rintro ⟨bytes, hb, rfl⟩
  unfold freshId
  rw [IOTrace.bind_of_ok hb]
  rfl

/-- `freshId_error` with its converse: the actual `freshId` ends with an error exactly when the one read of the random
    source ended with that error at that state. -/
theorem freshId_error_iff (w w' : Void IO.RealWorld) (e : IO.Error) :
    freshId w = .error e w' ↔ IO.getRandomBytes 8 w = .error e w' := by
  refine ⟨freshId_error w w' e, fun hb => ?_⟩
  unfold freshId
  exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hb)

/-! ### One line: the texts of the request line

`Log.Event.line_unbroken_iff` reduces "the line holds no line break" to the texts the event carries. For the request
line those are the method, the ID and the action name. The first two are built by `wrap` itself and hold none
(`method_unbroken`, `freshId_unbroken`), so the event that `wrap_response` and `wrap_error` name (for an inner layer whose result is
ready when it returns) has a line without a line break exactly when the name read back from the reference holds none
(`request_line_unbroken_iff`); a name that is a value of the actual `PostgresHttp.actionName` holds none
(`request_line_unbroken_of_actionName`). A line break here is a line feed or a carriage return (`Log.Unbroken`). -/

/-- The token of a method holds no line break, for every method (the type is a closed set of fixed words). -/
theorem method_unbroken (method : Std.Http.Method) : Log.Unbroken (toString method) := by
  cases method <;> decide

private theorem hexDigit_unbroken : ∀ n : Fin 16, Generated.hexDigit n.val ≠ '\n' ∧ Generated.hexDigit n.val ≠ '\r' := by
  decide

/-- An ID that the actual `freshId` returned holds no line break (its characters are hex digits). The premise is that
    `freshId` returned it. -/
theorem freshId_unbroken (w w' : Void IO.RealWorld) (id : String) (h : freshId w = .ok id w') : Log.Unbroken id := by
  obtain ⟨bytes, _, rfl⟩ := freshId_success w w' id h
  intro c hc
  rw [String.toList_join, List.mem_flatMap] at hc
  obtain ⟨s, hs, hc⟩ := hc
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs
  rw [Generated.hex2_toList] at hc
  have h1 : b.toNat / 16 < 16 := by have := b.toNat_lt; omega
  have h2 : b.toNat % 16 < 16 := by omega
  rcases List.mem_cons.mp hc with rfl | hc
  · exact hexDigit_unbroken ⟨_, h1⟩
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact hexDigit_unbroken ⟨_, h2⟩
    · cases hc

/-- The request line with the method's token and an ID the actual `freshId` returned (the two texts `wrap` builds
    itself; `wrap_response` and `wrap_error` give the event in this form) holds no line break exactly when the action
    name does not, or there is none. The premise is that `freshId` returned the ID. Says nothing about which name is
    read back from the reference. -/
theorem request_line_unbroken_iff (method : Std.Http.Method) (name : Option String) (status : Option UInt16)
    (milliseconds : Nat) (id : String) (w w' : Void IO.RealWorld) (hi : freshId w = .ok id w') :
    Log.Unbroken (Log.Event.request (toString method) name status milliseconds id).line ↔
      ∀ n, name = some n → Log.Unbroken n := by
  rw [Log.Event.line_unbroken_iff]
  simp only [Log.Event.texts, List.forall_mem_cons]
  constructor
  · rintro ⟨_, _, hn⟩ n rfl
    exact hn n (by simp)
  · intro hn
    refine ⟨method_unbroken method, freshId_unbroken w w' id hi, fun t ht => ?_⟩
    cases name with
    | none => simp at ht
    | some n =>
      have ht' : t = n := by simpa using ht
      exact ht' ▸ hn n rfl

/-- When the action name is the value of the actual `PostgresHttp.actionName` for some App and request (the value
    `PostgresHttp.noting` hands to `note`), the request line holds no line break. The premise is that `freshId`
    returned the ID; the name is written as that value in the statement. That the name `wrap` reads back from the
    reference is that value is not stated here. -/
theorem request_line_unbroken_of_actionName (method : Std.Http.Method) (app : Runtime.App)
    (request : Runtime.AuthenticatedRequest) (status : Option UInt16) (milliseconds : Nat) (id : String)
    (w w' : Void IO.RealWorld) (hi : freshId w = .ok id w') :
    Log.Unbroken
      (Log.Event.request (toString method) (PostgresHttp.actionName app request) status milliseconds id).line := by
  refine (request_line_unbroken_iff method _ status milliseconds id w w' hi).mpr (fun n hn c hc => ?_)
  obtain ⟨_, _, _, hchars⟩ := PostgresHttp.actionName_declared app request n hn
  rcases hchars c hc with ha | rfl
  · constructor <;> (rintro rfl; revert ha; decide)
  · decide

end Nyxis.Internal.RequestLog
