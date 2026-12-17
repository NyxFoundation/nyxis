import TeamDocs
import TeamDocs.Server

/-! Startup of team-docs. Connection code trusted under Assumptions 1 and 3, outside the theorems. Imports the internal DB connection
after loading the audited application (`TeamDocs`). Do not import this module from application modules, and do not widen
AppCheck's trusted set. Credentials are taken only from environment variables; no DDL or seed data is applied at
startup.
-/

-- The deployment used at startup is exactly the declared approved source. A type-correct substitution fails here at
-- build time.
example : TeamDocs.Server.deployment.sources = TeamDocs.Approved.sources := rfl

-- The theorem about this application concludes with the core's `AuthorizationSafety` (the nine properties, each stated
-- next to its reading) for the App built from the declared sources; it does not restate them as a conjunction chain.
run_cmd do
  let type := (← Lean.getConstInfo ``TeamDocs.Approved.authorization_safety).type
  unless type.getForallBody.getAppFn.isConstOf ``Nyxis.Runtime.AuthorizationSafety do
    throwError "TeamDocs.Approved.authorization_safety must conclude with Nyxis.Runtime.AuthorizationSafety"
  if type.getUsedConstants.contains ``And then
    throwError "TeamDocs.Approved.authorization_safety writes out a conjunction"

-- The axiom check of the declaration and the deployment lives in this application.
run_cmd do
  for n in [``TeamDocs.Approved.app_schema, ``TeamDocs.Approved.app_policies,
      ``TeamDocs.Approved.authorization_safety, ``TeamDocs.Server.serve_handler,
      ``TeamDocs.Server.readAll_response] do
    let axioms ← Lean.collectAxioms n
    for a in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "{n} depends on a disallowed axiom: {a}"

#print axioms TeamDocs.Approved.authorization_safety
#print axioms TeamDocs.Server.serve_handler
#print axioms TeamDocs.Server.readAll_response

def main (args : List String) : IO UInt32 := Nyxis.Internal.Log.run do
  let port ← Nyxis.Internal.Startup.port args
  let conninfo ← Nyxis.Internal.Startup.required "NYXIS_DATABASE_URL"
  let issuer ← Nyxis.Internal.Startup.requiredWith "NYXIS_SUPABASE_ISSUER"
    (fun s => (Nyxis.Internal.JwksFetch.urlOfIssuer s).isSome)
  let cors ← match Nyxis.Internal.Cors.parse ((← IO.getEnv "NYXIS_CORS_ORIGINS").getD "") with
    | .ok config => pure config
    | .error _ => Nyxis.Internal.Log.refuse (.invalid "NYXIS_CORS_ORIGINS")
  -- Supabase Storage (issuing signed URLs for attachments). Set all three or none (issuance is then 503).
  let storage ← match (← IO.getEnv "NYXIS_STORAGE_URL"), (← IO.getEnv "NYXIS_STORAGE_BUCKET"),
      (← IO.getEnv "NYXIS_STORAGE_SERVICE_KEY") with
    | none, none, none => pure none
    | some url, some bucket, some key =>
      match Nyxis.Internal.StorageSign.Config.parse url bucket key with
      | some config => pure (some config)
      | none => Nyxis.Internal.Log.refuse (.invalid "NYXIS_STORAGE_URL / NYXIS_STORAGE_BUCKET / NYXIS_STORAGE_SERVICE_KEY")
    | _, _, _ => Nyxis.Internal.Log.refuse (.incomplete
      ["NYXIS_STORAGE_URL", "NYXIS_STORAGE_BUCKET", "NYXIS_STORAGE_SERVICE_KEY"])
  -- Mail relay (sending notifications). Set both or neither (sending is then 503).
  let mail ← match (← IO.getEnv "NYXIS_SMTP_URL"), (← IO.getEnv "NYXIS_MAIL_FROM") with
    | none, none => pure none
    | some url, some sender =>
      match Nyxis.Internal.MailSend.Config.parse url sender with
      | some config => pure (some config)
      | none => Nyxis.Internal.Log.refuse (.invalid "NYXIS_SMTP_URL / NYXIS_MAIL_FROM")
    | _, _ => Nyxis.Internal.Log.refuse (.incomplete ["NYXIS_SMTP_URL", "NYXIS_MAIL_FROM"])
  -- Service principal and periodic job interval. With periodic jobs (`TeamDocs.jobs`), startup is refused without a
  -- service principal.
  let service ← match (← IO.getEnv "NYXIS_SERVICE_PRINCIPAL") with
    | none => pure none
    | some principal =>
      match Nyxis.Internal.Jobs.Config.parse principal ((← IO.getEnv "NYXIS_JOB_INTERVAL_SECONDS").getD "60") with
      | some config => pure (some config)
      | none => Nyxis.Internal.Log.refuse (.invalid "NYXIS_SERVICE_PRINCIPAL / NYXIS_JOB_INTERVAL_SECONDS")
  -- Keys for the external API destinations. Every environment variable named by an `@external` in the approved source
  -- (`NYXIS_EXT_SUMMARIZER` / `NYXIS_EXT_AUDIT` / `NYXIS_EXT_BILLING`) is required; startup is refused without them
  -- (`CallSend.Config.load`). Values are never printed. Limits are `NYXIS_CALL_*` (optional).
  -- The secret of the receiving service (`NYXIS_RECV_BILLING`, named by `signature:` in the approved source) is read by
  -- the core itself inside `serve` (`Receive.Config.load`); startup is refused without it.
  let calls ← Nyxis.Internal.CallSend.Config.load TeamDocs.schema.destinations
  -- The outbox's internal loop (started because the approved source has an `async` call). Interval, maximum attempts
  -- and backoff base are `NYXIS_OUTBOX_INTERVAL_SECONDS` / `NYXIS_OUTBOX_MAX_ATTEMPTS` /
  -- `NYXIS_OUTBOX_BACKOFF_BASE_SECONDS` (optional).
  let outbox ← Nyxis.Internal.Outbox.Config.load
  TeamDocs.Server.serve port conninfo issuer TeamDocs.router cors { storage, mail, calls := some calls } TeamDocs.jobs service
    outbox
