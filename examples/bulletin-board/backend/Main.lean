import BulletinBoard
import BulletinBoard.Server

/-! Sample-specific startup, trusted connection code under Assumptions 1 and 3, outside the theorem.
Sample runs its final application audit before this module imports the internal database
bridge. Do not import this launcher from application modules or expand AppCheck's trust set.
Credentials come only from the environment; startup performs no DDL or data seeding.
-/

-- The deployment used by startup is definitionally the declared sources; a well-typed
-- replacement of `Server.deployment.sources` fails here at build time.
example : BulletinBoard.Server.deployment.sources = BulletinBoard.Approved.sources := rfl

-- The theorem about this application concludes with the core's `AuthorizationSafety` (the nine properties, each stated
-- next to its reading) for the App built from the declared sources; it does not restate them as a conjunction chain.
run_cmd do
  let type := (← Lean.getConstInfo ``BulletinBoard.Approved.authorization_safety).type
  unless type.getForallBody.getAppFn.isConstOf ``Nyxis.Runtime.AuthorizationSafety do
    throwError "BulletinBoard.Approved.authorization_safety must conclude with Nyxis.Runtime.AuthorizationSafety"
  if type.getUsedConstants.contains ``And then
    throwError "BulletinBoard.Approved.authorization_safety writes out a conjunction"

-- Keep the concrete declaration and deployment axiom checks with this application.
run_cmd do
  for n in [``BulletinBoard.Approved.app_schema, ``BulletinBoard.Approved.app_policies,
      ``BulletinBoard.Approved.authorization_safety, ``BulletinBoard.Server.serve_handler,
      ``BulletinBoard.Server.readAll_response] do
    let axioms ← Lean.collectAxioms n
    for a in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "{n} depends on a disallowed axiom: {a}"

#print axioms BulletinBoard.Approved.authorization_safety
#print axioms BulletinBoard.Server.serve_handler
#print axioms BulletinBoard.Server.readAll_response

def main (args : List String) : IO UInt32 := Nyxis.Internal.Log.run do
  let port ← Nyxis.Internal.Startup.port args
  let conninfo ← Nyxis.Internal.Startup.required "NYXIS_DATABASE_URL"
  let issuer ← Nyxis.Internal.Startup.requiredWith "NYXIS_SUPABASE_ISSUER"
    (fun s => (Nyxis.Internal.JwksFetch.urlOfIssuer s).isSome)
  let cors ← match Nyxis.Internal.Cors.parse ((← IO.getEnv "NYXIS_CORS_ORIGINS").getD "") with
    | .ok config => pure config
    | .error _ => Nyxis.Internal.Log.refuse (.invalid "NYXIS_CORS_ORIGINS")
  BulletinBoard.Server.serve port conninfo issuer BulletinBoard.router cors
