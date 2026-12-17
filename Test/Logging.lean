import Nyxis
import Nyxis.Internal.ApprovedServer
import Nyxis.Internal.Migrate
import Nyxis.Internal.PostgresValue

/-!
# Test.Logging — the real startup on test sources, for the integration check of what the core writes

Places, in a core-only test source (strings; not an application file), everything whose data could reach a log: a
table `Item` with a text column, two `@external` destinations — `Pay` (`bearer NYXIS_EXT_PAY`, called `sync`) and
`Notify` (`bearer NYXIS_EXT_NOTIFY`, called `async` through the outbox) — and a receiving service `Billing`
(`receive: /hooks/billing; signature: stripe-v1 NYXIS_RECV_BILLING; event: body id`). The destinations' base URL is the
mock API of `scripts/check-logging.py` (`https://localhost:<NYXIS_CHECK_EXTERNAL_PORT>`).

Unlike the other test servers, this one is not a re-composition: `main` is written like an application's `main` —
`Log.run`, the settings through `Startup` and the core loaders (`CallSend.Config.load`, `Outbox.Config.load`), then the
real `ApprovedServer.serve` (the curl check, the receiving secrets, the applied-sources check, the outbox's internal
loop, the per-request log line, CORS, the applied-sources guard, the receiving front, and the authenticated entry point
with the production JWKS verifier for `NYXIS_SUPABASE_ISSUER`). Nothing in this file writes to the standard output or
the standard error once the test sources are known to parse, so every line the Python side reads from a started (or
refused) server is the core's own.

Modes:
- `sources <version> <dir>` writes `<dir>/schema.cedarschema` and `<dir>/policies.cedar` (the two files an operator
  hands to `nyxisMigrate`). `v1` is the test source; `v2` differs in the policies only (administrators read every item).
- `[port]` serves the version named by `NYXIS_CHECK_SOURCES` (default `v1`) on the database `NYXIS_DATABASE_URL` as it
  is (no provisioning, no migration).

Routes: `POST /items/{id}` (`createItem`; the owner is the principal and the column `body` is the request body),
`GET /items/{id}` (`readItem`; answers the row's `body`), `POST /items/{id}/charge` (`chargeItem`, the `sync` call:
answers the decoded response, or the destination's status and body), `POST /items/{id}/notify` (`notifyItem`, the
`async` call) and `POST /hooks/billing` (the receiving path: `markItem` to `paid` on the item named in the body).
-/

namespace Test.Logging

open Cedar.Spec Cedar.Data Nyxis Nyxis.Db Nyxis.Authz Nyxis.Runtime Nyxis.Internal

def schemaText (base : String) : String :=
  "entity User = { \"admin\": Bool };\n" ++
  "entity Anonymous;\n" ++
  "@external(\"base: " ++ base ++ "/pay; auth: bearer NYXIS_EXT_PAY\")\n" ++
  "entity Pay;\n" ++
  "@external(\"base: " ++ base ++ "/notify; auth: bearer NYXIS_EXT_NOTIFY\")\n" ++
  "entity Notify;\n" ++
  "@external(\"auth: none; receive: /hooks/billing; signature: stripe-v1 NYXIS_RECV_BILLING; event: body id\")\n" ++
  "entity Billing;\n" ++
  "entity Item = { \"owner\": User, \"body\": String, \"status\": String };\n" ++
  "@effect(\"insert Item\")\n" ++
  "action \"createItem\" appliesTo { principal: [User, Anonymous], resource: [Item], context: { \"values\": { \"owner\": User, \"body\": String, \"status\": String } } };\n" ++
  "@effect(\"read Item\")\n" ++
  "action \"readItem\" appliesTo { principal: [User, Anonymous], resource: [Item] };\n" ++
  "@effect(\"update Item(status)\")\n" ++
  "action \"markItem\" appliesTo { principal: [User, Anonymous, Billing], resource: [Item], context: { \"values\": { \"status\"?: String } } };\n" ++
  "@effect(\"call Pay POST /v1/charges/{key} Item(body) sync 2s -> { id: String, status: String }\")\n" ++
  "action \"chargeItem\" appliesTo { principal: [User, Anonymous], resource: [Item] };\n" ++
  "@effect(\"call Notify POST /v1/events/{key} Item(body) async\")\n" ++
  "action \"notifyItem\" appliesTo { principal: [User, Anonymous], resource: [Item] };\n"

def ownerPolicies : String :=
  "permit (principal is User, action == Action::\"createItem\", resource is Item)\n" ++
  "  when { context.values.owner == principal && context.values.status == \"new\" };\n" ++
  "permit (principal is User, action in [Action::\"readItem\", Action::\"chargeItem\", Action::\"notifyItem\"], resource is Item)\n" ++
  "  when { resource.owner == principal };\n" ++
  "permit (principal is Billing, action == Action::\"markItem\", resource is Item)\n" ++
  "  when { context.values has status && context.values.status == \"paid\" };\n"

def adminPolicies : String :=
  ownerPolicies ++
  "permit (principal is User, action == Action::\"readItem\", resource is Item)\n" ++
  "  when { principal.admin };\n"

def version (base name : String) : Option Migrate.Sources :=
  match name with
  | "v1" => some ⟨schemaText base, ownerPolicies⟩
  | "v2" => some ⟨schemaText base, adminPolicies⟩
  | _ => none

-- Both versions parse, their shapes compile, and they declare the three services and the `async` call.
#guard ["v1", "v2"].all fun n => match version "https://localhost:1" n with
  | some s => match Migrate.parse s, PostgresShape.compile s.schema with
    | .ok (schema, _), .ok shape =>
      (PostgresShape.validateSchema shape schema).isOk && schema.destinations.length == 3 &&
        Outbox.declaresAsync schema
    | _, _ => false
  | none => false

def act (name : String) : EntityUID := ⟨⟨"Action", []⟩, name⟩
def str (s : String) : Value := .prim (.string s)
def row (kvs : List (Column × Cell)) : Row := Map.make kvs

def respond (success : Std.Http.Status) (body : Option Row → String) : Outcome → Http.Response
  | .ok r => ⟨success, body r, []⟩
  | .list rows _ => ⟨.ok, String.intercalate "," (rows.map Prod.fst), []⟩
  | .denied => ⟨.forbidden, "forbidden", []⟩
  | .notFound => ⟨.notFound, "not found", []⟩
  | .conflict => ⟨.conflict, "conflict", []⟩
  | .signed url => ⟨.ok, url, []⟩
  | .called value => ⟨.ok, (CallSend.jsonOf value).compress, []⟩
  | .calledError status text => ⟨.paymentRequired, s!"{status}:{text}", []⟩

def cellText (r : Row) (c : String) : String :=
  match r.find? c with
  | some v => (PostgresValue.encode v).toOption.getD "?"
  | none => "missing"

/-- The string field `key` of a JSON body (empty if absent). -/
def fieldOf (key body : String) : String :=
  match Lean.Json.parse body with
  | .ok j => (j.getObjValAs? String key).toOption.getD ""
  | .error _ => ""

def router : Http.Router := fun method path =>
  match method, (path.splitOn "/").filter (· ≠ "") with
  | .post, ["items", id] => some fun p _ req =>
      respond .created (fun _ => "created") <$> Handler.callAction (act "createItem") id
        (row [("owner", .prim (.entityUID p.uid)), ("body", str req.body), ("status", str "new")])
  | .get, ["items", id] => some fun _ _ _ =>
      respond .ok (fun r => (r.map fun r => "body=" ++ cellText r "body" ++ "\nstatus=" ++ cellText r "status").getD "")
        <$> Handler.callAction (act "readItem") id
  | .post, ["items", id, "charge"] => some fun _ _ _ =>
      respond .ok (fun _ => "") <$> Handler.callAction (act "chargeItem") id (row [])
  | .post, ["items", id, "notify"] => some fun _ _ _ =>
      respond .ok (fun _ => "queued") <$> Handler.callAction (act "notifyItem") id (row [])
  | .post, ["hooks", "billing"] => some fun _ _ req =>
      respond .ok (fun _ => "marked") <$> Handler.callAction (act "markItem") (fieldOf "item" req.body)
        (row [("status", str "paid")])
  | _, _ => none

/-- Writes the sources of a version as the two files an operator hands to `nyxisMigrate` (the directory must exist). -/
def writeSources (base name dir : String) : IO UInt32 := do
  let some sources := version base name | IO.eprintln "serve-logging: unknown version"; return 2
  IO.FS.writeFile (System.FilePath.mk dir / "schema.cedarschema") sources.schema
  IO.FS.writeFile (System.FilePath.mk dir / "policies.cedar") sources.policies
  IO.println s!"serve-logging: sources {name}"
  return 0

def main (args : List String) : IO UInt32 := do
  let base := s!"https://localhost:{(← IO.getEnv "NYXIS_CHECK_EXTERNAL_PORT").getD "1"}"
  if let ["sources", name, dir] := args then return ← writeSources base name dir
  let some sources := version base ((← IO.getEnv "NYXIS_CHECK_SOURCES").getD "v1")
    | IO.eprintln "serve-logging: unknown version"; return 2
  let .ok (schema, policies) := Migrate.parse sources
    | IO.eprintln "serve-logging: the test sources do not parse"; return 2
  let .ok shape := PostgresShape.compile sources.schema
    | IO.eprintln "serve-logging: the test shape does not compile"; return 2
  match h : PostgresShape.validateSchema shape schema with
  | .error _ => IO.eprintln "serve-logging: the test shape does not match the test schema"; return 2
  | .ok () =>
    let deployment : ApprovedServer.Deployment :=
      { sources := ⟨schema, policies⟩, shape, shape_valid := h, userType := ⟨"User", []⟩,
        user_not_anonymous := by decide, user_not_service := by decide }
    -- From here on, an application's `main`: the settings, then the real server.
    Log.run do
      let port ← Startup.port args
      let conninfo ← Startup.required "NYXIS_DATABASE_URL"
      let issuer ← Startup.requiredWith "NYXIS_SUPABASE_ISSUER" (fun s => (JwksFetch.urlOfIssuer s).isSome)
      let calls ← CallSend.Config.load schema.destinations
      let outbox ← Outbox.Config.load
      ApprovedServer.serve deployment port conninfo issuer router {} { calls := some calls } [] none outbox

end Test.Logging

def main (args : List String) : IO UInt32 := Test.Logging.main args
