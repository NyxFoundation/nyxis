import Nyxis.Internal.StorageSign
import Nyxis.Internal.MailSend
import Nyxis.Internal.CallSend
import Nyxis.Internal.IOTrace

/-! Execution of declared external effects (Assumptions 1 and 2; core only). The choice of the sender by the record's kind
is proved at the end of this file; the senders' control flow around the run of curl (its input and what is done with its output) is stated in their own files, and
what curl and the outside do is not stated.

Only for the external-effect contents recorded by the authorization layer (`Authz.Payload`), the connection layer
(`PostgresRun.runStaged`) performs, according to the kind, issuing to Storage (`StorageSign`), sending mail
(`MailSend`), or a `sync` external API call (`CallSend`). The configuration (`Config`) is core configuration and is not
determined from any field of the request. An effect whose kind is not configured cannot be executed and throws (the
whole request becomes 503). `async` calls are written by the connection layer to the outbox (`Nyxis.Internal.Outbox`)
and never come here. -/
namespace Nyxis.Internal.ExternalSend

/-- External-effect configuration. An effect whose field is absent results in 503. -/
structure Config where
  /-- Supabase Storage. -/
  storage : Option StorageSign.Config := none
  /-- The mail relay and sender. -/
  mail : Option MailSend.Config := none
  /-- The authentication header and limits for each external API destination. -/
  calls : Option CallSend.Config := none

/-- Execute the recorded contents. Issuing a signed URL yields the resulting URL (`none` means the object does not
    exist), mail yields `none` (no result value), and a `sync` call yields the response (`called` / `calledError`).
    `async` calls are not sent here: the connection layer (`PostgresRun.driver`) writes them to the outbox in the
    request's transaction (`Nyxis.Internal.Outbox.enqueue`), so they never reach here (exception). `requestId` is the
    unique ID nyxis generated for the request (`Authz.Generated.id` of the record); it is used only to determine the
    value of a declared idempotency header. -/
def send (config : Config) (requestId : String) : Authz.Payload → IO Authz.ExternalResult
  | .upload object => sign true object
  | .download object => sign false object
  | .mail recipient subject body => do
    let some mail := config.mail | throw (IO.userError "mail is not configured")
    MailSend.send mail recipient subject body
    pure .none
  | .call destination method url body mode =>
    match mode with
    | .async => throw (IO.userError "async calls are written to the outbox by the connection layer")
    | .sync timeout response => do
      let some calls := config.calls | throw (IO.userError "external api calls are not configured")
      CallSend.call calls requestId destination method url body timeout response
where
  sign (upload : Bool) (object : String) : IO Authz.ExternalResult :=
    match config.storage with
    | some storage => do
      match ← StorageSign.sign storage upload object with
      | some url => pure (.signed url)
      | none => pure .none
    | none => throw (IO.userError "storage is not configured")

/-- Issuing a signed URL through the actual `send`: if it terminates normally, Storage is configured and the actual
    `StorageSign.sign` was called with that configuration, the same direction (`upload`) and exactly the given object
    path, from the same IO state to the same final state; the result is `signed url` for the URL it returned and `none`
    when it returned none. Normal termination is the only premise. What `StorageSign.sign` sends and what Storage does
    are not included. -/
theorem sign_success (config : Config) (upload : Bool) (object : String) (result : Authz.ExternalResult)
    (w w' : Void IO.RealWorld) (h : send.sign config upload object w = .ok result w') :
    ∃ storage url?, config.storage = some storage ∧
      StorageSign.sign storage upload object w = .ok url? w' ∧
      result = (match url? with | some url => .signed url | none => .none) := by
  unfold send.sign at h
  rcases hs : config.storage with _ | storage
  · simp only [hs] at h; cases h
  · simp only [hs] at h
    obtain ⟨url?, wm, hsign, hrest⟩ := (IOTrace.bind_ok _ _ w w' _).mp h
    cases url? with
    | none =>
      change EST.Out.ok Authz.ExternalResult.none wm = _ at hrest
      cases hrest
      exact ⟨storage, none, rfl, hsign, rfl⟩
    | some url =>
      change EST.Out.ok (Authz.ExternalResult.signed url) wm = _ at hrest
      cases hrest
      exact ⟨storage, some url, rfl, hsign, rfl⟩

/-- A recorded `upload` is executed by the actual `send` only as `StorageSign.sign` for an upload of the record's
    object path (`sign_success`). The request ID is not used. -/
theorem send_upload_success (config : Config) (requestId object : String) (result : Authz.ExternalResult)
    (w w' : Void IO.RealWorld) (h : send config requestId (.upload object) w = .ok result w') :
    ∃ storage url?, config.storage = some storage ∧
      StorageSign.sign storage true object w = .ok url? w' ∧
      result = (match url? with | some url => .signed url | none => .none) :=
  sign_success config true object result w w' h

/-- A recorded `download` is executed by the actual `send` only as `StorageSign.sign` for a download of the record's
    object path (`sign_success`). The request ID is not used. -/
theorem send_download_success (config : Config) (requestId object : String) (result : Authz.ExternalResult)
    (w w' : Void IO.RealWorld) (h : send config requestId (.download object) w = .ok result w') :
    ∃ storage url?, config.storage = some storage ∧
      StorageSign.sign storage false object w = .ok url? w' ∧
      result = (match url? with | some url => .signed url | none => .none) :=
  sign_success config false object result w w' h

/-- A recorded `mail` is executed by the actual `send` only as `MailSend.send` with the configured relay and exactly
    the record's recipient, subject and body, from the same IO state to the same final state, and its result is `none`.
    Normal termination is the only premise. What `MailSend.send` hands to curl and what the relay does are not
    included. -/
theorem send_mail_success (config : Config) (requestId recipient subject body : String)
    (result : Authz.ExternalResult) (w w' : Void IO.RealWorld)
    (h : send config requestId (.mail recipient subject body) w = .ok result w') :
    ∃ mail, config.mail = some mail ∧
      MailSend.send mail recipient subject body w = .ok () w' ∧ result = .none := by
  unfold send at h
  rcases hm : config.mail with _ | mail
  · simp only [hm] at h; cases h
  · simp only [hm] at h
    obtain ⟨u, wm, hsend, hrest⟩ := (IOTrace.bind_ok _ _ w w' _).mp h
    change EST.Out.ok Authz.ExternalResult.none wm = _ at hrest
    cases hrest
    exact ⟨mail, rfl, hsend, rfl⟩

/-- A recorded `sync` call is executed by the actual `send` only as `CallSend.call` with the configured destinations,
    the given request ID and exactly the record's destination, method, URL, body, time limit and response type; the
    result and the final IO state are those of that call. Normal termination is the only premise. What `CallSend.call`
    hands to curl, how it decodes the response, and what the destination does are not included. -/
theorem send_sync_success (config : Config) (requestId destination : String) (method : Db.CallMethod) (url : String)
    (body : Option (List (Db.Column × Db.Cell))) (timeout : Option Nat) (response : Cedar.Validation.CedarType)
    (result : Authz.ExternalResult) (w w' : Void IO.RealWorld)
    (h : send config requestId (.call destination method url body (.sync timeout response)) w = .ok result w') :
    ∃ calls, config.calls = some calls ∧
      CallSend.call calls requestId destination method url body timeout response w = .ok result w' := by
  unfold send at h
  rcases hc : config.calls with _ | calls
  · simp only [hc] at h; cases h
  · simp only [hc] at h
    exact ⟨calls, rfl, h⟩

/-- The actual `send` never terminates normally for an `async` call: nothing is sent from here for such a record (the
    connection layer writes it to the outbox instead; `PostgresRun.driver_external_success`). -/
theorem send_async_fails (config : Config) (requestId destination : String) (method : Db.CallMethod) (url : String)
    (body : Option (List (Db.Column × Db.Cell))) (result : Authz.ExternalResult) (w w' : Void IO.RealWorld) :
    send config requestId (.call destination method url body .async) w ≠ .ok result w' := by
  intro h
  unfold send at h
  cases h

/-! ## A failed execution

The other direction of the theorems above, for the actual `send`: which sender a failed execution reached, if any. -/

/-- Issuing a signed URL through the actual `send`, when it ends with an error: either Storage is not configured — the
    fixed error, the IO state unchanged, nothing was called — or the actual `StorageSign.sign`, called with the
    configured Storage, the same direction and exactly the given object path from the same IO state, ended with that
    error in that final state (what it did before failing is `StorageSign.sign_error`). -/
theorem sign_error (config : Config) (upload : Bool) (object : String) (e : IO.Error)
    (w w' : Void IO.RealWorld) (h : send.sign config upload object w = .error e w') :
    (config.storage = none ∧ e = IO.userError "storage is not configured" ∧ w' = w) ∨
    ∃ storage, config.storage = some storage ∧ StorageSign.sign storage upload object w = .error e w' := by
  unfold send.sign at h
  rcases hs : config.storage with _ | storage
  · simp only [hs] at h
    obtain ⟨rfl, rfl⟩ := IOTrace.throw_error h
    exact .inl ⟨rfl, rfl, rfl⟩
  · simp only [hs] at h
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with hsign | ⟨url?, wm, hsign, hrest⟩
    · exact .inr ⟨storage, rfl, hsign⟩
    · cases url? with
      | none =>
        change EST.Out.ok _ _ = EST.Out.error _ _ at hrest
        cases hrest
      | some url =>
        change EST.Out.ok _ _ = EST.Out.error _ _ at hrest
        cases hrest

/-- A recorded `upload` whose execution by the actual `send` ends with an error reached nothing but
    `StorageSign.sign` for an upload of the record's object path, if anything (`sign_error`). -/
theorem send_upload_error (config : Config) (requestId object : String) (e : IO.Error)
    (w w' : Void IO.RealWorld) (h : send config requestId (.upload object) w = .error e w') :
    (config.storage = none ∧ e = IO.userError "storage is not configured" ∧ w' = w) ∨
    ∃ storage, config.storage = some storage ∧ StorageSign.sign storage true object w = .error e w' :=
  sign_error config true object e w w' h

/-- A recorded `download` whose execution by the actual `send` ends with an error reached nothing but
    `StorageSign.sign` for a download of the record's object path, if anything (`sign_error`). -/
theorem send_download_error (config : Config) (requestId object : String) (e : IO.Error)
    (w w' : Void IO.RealWorld) (h : send config requestId (.download object) w = .error e w') :
    (config.storage = none ∧ e = IO.userError "storage is not configured" ∧ w' = w) ∨
    ∃ storage, config.storage = some storage ∧ StorageSign.sign storage false object w = .error e w' :=
  sign_error config false object e w w' h

/-- A recorded `mail` whose execution by the actual `send` ends with an error: either mail is not configured — the
    fixed error, the IO state unchanged, nothing was called — or the actual `MailSend.send`, called with the configured
    relay and exactly the record's recipient, subject and body from the same IO state, ended with that error in that
    final state (what it did before failing is `MailSend.send_error`). Nothing ran after it. -/
theorem send_mail_error (config : Config) (requestId recipient subject body : String) (e : IO.Error)
    (w w' : Void IO.RealWorld) (h : send config requestId (.mail recipient subject body) w = .error e w') :
    (config.mail = none ∧ e = IO.userError "mail is not configured" ∧ w' = w) ∨
    ∃ mail, config.mail = some mail ∧ MailSend.send mail recipient subject body w = .error e w' := by
  unfold send at h
  rcases hm : config.mail with _ | mail
  · simp only [hm] at h
    obtain ⟨rfl, rfl⟩ := IOTrace.throw_error h
    exact .inl ⟨rfl, rfl, rfl⟩
  · simp only [hm] at h
    rcases (IOTrace.bind_error _ _ _ _ _).mp h with hsend | ⟨u, wm, hsend, hrest⟩
    · exact .inr ⟨mail, rfl, hsend⟩
    · change EST.Out.ok _ _ = EST.Out.error _ _ at hrest
      cases hrest

/-- A recorded `sync` call whose execution by the actual `send` ends with an error: either external API calls are not
    configured — the fixed error, the IO state unchanged, nothing was called — or the actual `CallSend.call`, called
    with the configured destinations, the given request ID and exactly the record's destination, method, URL, body,
    time limit and response type from the same IO state, ended with that error in that final state (what it did before
    failing is `CallSend.call_error`). -/
theorem send_sync_error (config : Config) (requestId destination : String) (method : Db.CallMethod) (url : String)
    (body : Option (List (Db.Column × Db.Cell))) (timeout : Option Nat) (response : Cedar.Validation.CedarType)
    (e : IO.Error) (w w' : Void IO.RealWorld)
    (h : send config requestId (.call destination method url body (.sync timeout response)) w = .error e w') :
    (config.calls = none ∧ e = IO.userError "external api calls are not configured" ∧ w' = w) ∨
    ∃ calls, config.calls = some calls ∧
      CallSend.call calls requestId destination method url body timeout response w = .error e w' := by
  unfold send at h
  rcases hc : config.calls with _ | calls
  · simp only [hc] at h
    obtain ⟨rfl, rfl⟩ := IOTrace.throw_error h
    exact .inl ⟨rfl, rfl, rfl⟩
  · simp only [hc] at h
    exact .inr ⟨calls, rfl, h⟩

/-- How the actual `send` ends for an `async` call, which it never completes (`send_async_fails`): with the fixed
    error, leaving the IO state unchanged. Nothing is sent or called from here for such a record. -/
theorem send_async_error (config : Config) (requestId destination : String) (method : Db.CallMethod) (url : String)
    (body : Option (List (Db.Column × Db.Cell))) (e : IO.Error) (w w' : Void IO.RealWorld)
    (h : send config requestId (.call destination method url body .async) w = .error e w') :
    e = IO.userError "async calls are written to the outbox by the connection layer" ∧ w' = w := by
  unfold send at h
  exact IOTrace.throw_error h

/-- `sign_success` with its converse: issuing a signed URL through the actual `send` returns `result` at the state `w'`
    exactly when Storage is configured, the actual `StorageSign.sign` with that configuration, the same direction and
    the given object path returned from `w` to `w'`, and `result` is `signed url` for the URL it returned and `none`
    when it returned none. What `StorageSign.sign` sends and what Storage does are not included. -/
theorem sign_ok_iff (config : Config) (upload : Bool) (object : String) (result : Authz.ExternalResult)
    (w w' : Void IO.RealWorld) :
    send.sign config upload object w = .ok result w' ↔
      ∃ storage url?, config.storage = some storage ∧
        StorageSign.sign storage upload object w = .ok url? w' ∧
        result = (match url? with | some url => .signed url | none => .none) := by
  refine ⟨sign_success config upload object result w w', ?_⟩
  rintro ⟨storage, url?, hs, hsign, rfl⟩
  unfold send.sign
  simp only [hs]
  rw [IOTrace.bind_of_ok hsign]
  cases url? <;> rfl

/-- `sign_error` with its converse: issuing a signed URL through the actual `send` ends with the error `e` at the state
    `w'` exactly when either Storage is not configured, `e` is the fixed error and the state is unchanged, or the
    actual `StorageSign.sign` with the configured Storage, the same direction and the given object path ended with
    `e` from `w` to `w'`. -/
theorem sign_error_iff (config : Config) (upload : Bool) (object : String) (e : IO.Error)
    (w w' : Void IO.RealWorld) :
    send.sign config upload object w = .error e w' ↔
      (config.storage = none ∧ e = IO.userError "storage is not configured" ∧ w' = w) ∨
      ∃ storage, config.storage = some storage ∧ StorageSign.sign storage upload object w = .error e w' := by
  refine ⟨sign_error config upload object e w w', ?_⟩
  rintro (⟨hs, rfl, rfl⟩ | ⟨storage, hs, hsign⟩)
  · unfold send.sign
    simp only [hs]
    rfl
  · unfold send.sign
    simp only [hs]
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hsign)

/-- `send_upload_success` with its converse (`sign_ok_iff` for an upload; the request ID is not used). -/
theorem send_upload_ok_iff (config : Config) (requestId object : String) (result : Authz.ExternalResult)
    (w w' : Void IO.RealWorld) :
    send config requestId (.upload object) w = .ok result w' ↔
      ∃ storage url?, config.storage = some storage ∧
        StorageSign.sign storage true object w = .ok url? w' ∧
        result = (match url? with | some url => .signed url | none => .none) :=
  sign_ok_iff config true object result w w'

/-- `send_upload_error` with its converse (`sign_error_iff` for an upload; the request ID is not used). -/
theorem send_upload_error_iff (config : Config) (requestId object : String) (e : IO.Error)
    (w w' : Void IO.RealWorld) :
    send config requestId (.upload object) w = .error e w' ↔
      (config.storage = none ∧ e = IO.userError "storage is not configured" ∧ w' = w) ∨
      ∃ storage, config.storage = some storage ∧ StorageSign.sign storage true object w = .error e w' :=
  sign_error_iff config true object e w w'

/-- `send_download_success` with its converse (`sign_ok_iff` for a download; the request ID is not used). -/
theorem send_download_ok_iff (config : Config) (requestId object : String) (result : Authz.ExternalResult)
    (w w' : Void IO.RealWorld) :
    send config requestId (.download object) w = .ok result w' ↔
      ∃ storage url?, config.storage = some storage ∧
        StorageSign.sign storage false object w = .ok url? w' ∧
        result = (match url? with | some url => .signed url | none => .none) :=
  sign_ok_iff config false object result w w'

/-- `send_download_error` with its converse (`sign_error_iff` for a download; the request ID is not used). -/
theorem send_download_error_iff (config : Config) (requestId object : String) (e : IO.Error)
    (w w' : Void IO.RealWorld) :
    send config requestId (.download object) w = .error e w' ↔
      (config.storage = none ∧ e = IO.userError "storage is not configured" ∧ w' = w) ∨
      ∃ storage, config.storage = some storage ∧ StorageSign.sign storage false object w = .error e w' :=
  sign_error_iff config false object e w w'

/-- `send_mail_success` with its converse: the actual `send` of a recorded `mail` returns `result` at the state `w'`
    exactly when mail is configured, the actual `MailSend.send` with the configured relay and the record's recipient,
    subject and body returned from `w` to `w'`, and `result` is `none`. What `MailSend.send` hands to curl and what
    the relay does are not included. -/
theorem send_mail_ok_iff (config : Config) (requestId recipient subject body : String)
    (result : Authz.ExternalResult) (w w' : Void IO.RealWorld) :
    send config requestId (.mail recipient subject body) w = .ok result w' ↔
      ∃ mail, config.mail = some mail ∧
        MailSend.send mail recipient subject body w = .ok () w' ∧ result = .none := by
  refine ⟨send_mail_success config requestId recipient subject body result w w', ?_⟩
  rintro ⟨mail, hm, hsend, rfl⟩
  unfold send
  simp only [hm]
  rw [IOTrace.bind_of_ok hsend]
  rfl

/-- `send_mail_error` with its converse: the actual `send` of a recorded `mail` ends with the error `e` at the state
    `w'` exactly when either mail is not configured, `e` is the fixed error and the state is unchanged, or the actual
    `MailSend.send` with the configured relay and the record's recipient, subject and body ended with `e` from `w`
    to `w'`. -/
theorem send_mail_error_iff (config : Config) (requestId recipient subject body : String) (e : IO.Error)
    (w w' : Void IO.RealWorld) :
    send config requestId (.mail recipient subject body) w = .error e w' ↔
      (config.mail = none ∧ e = IO.userError "mail is not configured" ∧ w' = w) ∨
      ∃ mail, config.mail = some mail ∧ MailSend.send mail recipient subject body w = .error e w' := by
  refine ⟨send_mail_error config requestId recipient subject body e w w', ?_⟩
  rintro (⟨hm, rfl, rfl⟩ | ⟨mail, hm, hsend⟩)
  · unfold send
    simp only [hm]
    rfl
  · unfold send
    simp only [hm]
    exact (IOTrace.bind_error _ _ _ _ _).mpr (.inl hsend)

/-- `send_sync_success` with its converse: the actual `send` of a recorded `sync` call returns `result` at the state
    `w'` exactly when external API calls are configured and the actual `CallSend.call` with the configured
    destinations, the given request ID and the record's destination, method, URL, body, time limit and response type
    returned `result` from `w` to `w'`. What `CallSend.call` does is not included. -/
theorem send_sync_ok_iff (config : Config) (requestId destination : String) (method : Db.CallMethod) (url : String)
    (body : Option (List (Db.Column × Db.Cell))) (timeout : Option Nat) (response : Cedar.Validation.CedarType)
    (result : Authz.ExternalResult) (w w' : Void IO.RealWorld) :
    send config requestId (.call destination method url body (.sync timeout response)) w = .ok result w' ↔
      ∃ calls, config.calls = some calls ∧
        CallSend.call calls requestId destination method url body timeout response w = .ok result w' := by
  refine ⟨send_sync_success config requestId destination method url body timeout response result w w', ?_⟩
  rintro ⟨calls, hc, h⟩
  unfold send
  simp only [hc]
  exact h

/-- `send_sync_error` with its converse: the actual `send` of a recorded `sync` call ends with the error `e` at the
    state `w'` exactly when either external API calls are not configured, `e` is the fixed error and the state is
    unchanged, or the actual `CallSend.call` with the same arguments ended with `e` from `w` to `w'`. -/
theorem send_sync_error_iff (config : Config) (requestId destination : String) (method : Db.CallMethod) (url : String)
    (body : Option (List (Db.Column × Db.Cell))) (timeout : Option Nat) (response : Cedar.Validation.CedarType)
    (e : IO.Error) (w w' : Void IO.RealWorld) :
    send config requestId (.call destination method url body (.sync timeout response)) w = .error e w' ↔
      (config.calls = none ∧ e = IO.userError "external api calls are not configured" ∧ w' = w) ∨
      ∃ calls, config.calls = some calls ∧
        CallSend.call calls requestId destination method url body timeout response w = .error e w' := by
  refine ⟨send_sync_error config requestId destination method url body timeout response e w w', ?_⟩
  rintro (⟨hc, rfl, rfl⟩ | ⟨calls, hc, h⟩)
  · unfold send
    simp only [hc]
    rfl
  · unfold send
    simp only [hc]
    exact h

end Nyxis.Internal.ExternalSend
