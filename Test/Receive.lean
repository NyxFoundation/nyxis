import Nyxis
import Nyxis.Internal.PostgresInit
import Nyxis.Internal.PostgresHttp
import Nyxis.Internal.PostgresValue

/-!
# Test.Receive — a test server for the real-DB integration check of receiving notifications from external services

Places, in a core-only test source (a string; not an application file), two services that declare receiving — `Billing`
(`receive: /hooks/billing; signature: stripe-v1 NYXIS_RECV_BILLING; event: body id`) and `Shipping`
(`receive: /hooks/shipping; signature: stripe-v1 NYXIS_RECV_SHIPPING; event: header Shipping-Event-Id`) — tables
`Account` and `Payment`, an action `markPaid` whose principal can be either service (the policies permit it to
`Billing` only, with `status == "paid"`, so a verified `Shipping` notification is still denied by the authorization
layer), and an action `recordPayment` (also `Billing` only) that inserts one `Payment` row keyed by the request's
generated ID — not idempotent, so the number of `Payment` rows counts how many times notifications were applied.
It also places actions the policies never permit to a service — `changePlan` (`update Account(plan)`, the account's
owner only) and `grantAdmin` (`update User(admin)`, a user clearing their own attribute only) — and `registerUser`, so a
verified notification whose handler calls them (`"kind": "escalate"` in the body) shows that the service's principal
gets no more than the policies permit it.
Provisions the fresh DB pointed to by `NYXIS_DATABASE_URL`, loads the receiving configuration from the test source and
the environment (`Receive.Config.load`; the secrets `NYXIS_RECV_BILLING` and `NYXIS_RECV_SHIPPING`), and serves on the given port a copy of
the production composition `PostgresHttp.handleServed` (without the `noting` layer, whose default note does nothing,
and with no outgoing calls configured: receiving in front of the authenticated entry point, continuing
into the staged real-DB backends `PostgresRun.handleReceived` (which records the notification ID in nyxis's reserved
table `_nyxis_received` in the same transaction) and `PostgresRun.handleStaged`), except that the JWT verifier is an
opaque test-only credential check and each backend is wrapped to print one line `backend call` per invocation (so the
Python side can tell that a rejected notification reached neither the handler, the authorization layer nor the DB; a
duplicate notification does reach `handleReceived`, which answers with its fixed response without running the
handler).
`scripts/check-receive.py` starts it and sends the notifications over real HTTP.

Routes: `POST /accounts/{id}` (a user opens an account), `GET /accounts/{id}` (the owner reads it),
`POST /hooks/billing` and `POST /hooks/shipping` (the receiving paths: record a payment, then mark the account named in
the body as paid — so a notification for a missing account fails after its first write),
`POST /mark/{id}` (an ordinary route calling the same action). The router drops empty path segments, so
`/hooks/billing/` reaches the same handler as an ordinary (JWT-authenticated) request. A receiving path's body with
`"kind": "escalate"` instead calls `changePlan` and `grantAdmin` (answering 200 with both outcomes); `POST /users/{id}`
registers a user and `POST /escalate/{account}/{user}` makes the same two calls (to the plan `basic`, clearing `admin`)
as an ordinary request. The handlers of the last two answer with the principal they were given, the selected
request headers and the body, so the Python side can check who the principal was and that neither the signature header
nor the secret reached the handler. Credentials, secrets and connection targets are never printed.
-/

namespace Test.Receive

open Cedar.Spec Cedar.Data Nyxis Nyxis.Db Nyxis.Authz Nyxis.Runtime Nyxis.Internal

def schemaText : String :=
  "entity User = { \"admin\": Bool };\n" ++
  "entity Anonymous;\n" ++
  "@external(\"auth: none; receive: /hooks/billing; signature: stripe-v1 NYXIS_RECV_BILLING; event: body id\")\n" ++
  "entity Billing;\n" ++
  "@external(\"auth: none; receive: /hooks/shipping; signature: stripe-v1 NYXIS_RECV_SHIPPING; event: header Shipping-Event-Id\")\n" ++
  "entity Shipping;\n" ++
  "entity Account = { \"owner\": User, \"plan\": String, \"status\": String };\n" ++
  "entity Payment = { \"account\": String };\n" ++
  "@effect(\"insert Account\")\n" ++
  "action \"openAccount\" appliesTo { principal: [User, Anonymous], resource: [Account], context: { \"values\": { \"owner\": User, \"plan\": String, \"status\": String } } };\n" ++
  "@effect(\"read Account\")\n" ++
  "action \"readAccount\" appliesTo { principal: [User, Anonymous], resource: [Account] };\n" ++
  "@effect(\"update Account(status)\")\n" ++
  "action \"markPaid\" appliesTo { principal: [User, Anonymous, Billing, Shipping], resource: [Account], context: { \"values\": { \"status\"?: String } } };\n" ++
  "@effect(\"insert Payment\")\n" ++
  "action \"recordPayment\" appliesTo { principal: [User, Anonymous, Billing, Shipping], resource: [Payment], context: { \"values\": { \"account\": String } } };\n" ++
  "@effect(\"insert User\")\n" ++
  "action \"registerUser\" appliesTo { principal: [User, Anonymous, Billing, Shipping], resource: [User], context: { \"values\": { \"admin\": Bool } } };\n" ++
  "@effect(\"update Account(plan)\")\n" ++
  "action \"changePlan\" appliesTo { principal: [User, Anonymous, Billing, Shipping], resource: [Account], context: { \"values\": { \"plan\"?: String } } };\n" ++
  "@effect(\"update User(admin)\")\n" ++
  "action \"grantAdmin\" appliesTo { principal: [User, Anonymous, Billing, Shipping], resource: [User], context: { \"values\": { \"admin\"?: Bool } } };\n"

def policiesText : String :=
  "permit (principal is User, action == Action::\"openAccount\", resource is Account)\n" ++
  "  when { context.values.owner == principal && context.values.status == \"new\" };\n" ++
  "permit (principal is User, action == Action::\"readAccount\", resource is Account)\n" ++
  "  when { resource.owner == principal };\n" ++
  "permit (principal is Billing, action == Action::\"markPaid\", resource is Account)\n" ++
  "  when { context.values has status && context.values.status == \"paid\" };\n" ++
  "permit (principal is Billing, action == Action::\"recordPayment\", resource is Payment);\n" ++
  "permit (principal is User, action == Action::\"registerUser\", resource is User)\n" ++
  "  when { resource == principal && context.values.admin == false };\n" ++
  "permit (principal is User, action == Action::\"changePlan\", resource is Account)\n" ++
  "  when { resource.owner == principal };\n" ++
  "permit (principal is User, action == Action::\"grantAdmin\", resource is User)\n" ++
  "  when { resource == principal && context.values has admin && context.values.admin == false };\n"

def userT : EntityType := ⟨"User", []⟩
def act (name : String) : EntityUID := ⟨⟨"Action", []⟩, name⟩
def str (s : String) : Value := .prim (.string s)
def row (kvs : List (Column × Cell)) : Row := Map.make kvs

def principalText : Principal → String
  | .anonymous => "anonymous"
  | .user uid => uid.ty.id ++ "::" ++ uid.eid

def outcomeText : Outcome → String
  | .ok _ => "ok"
  | .denied => "denied"
  | .notFound => "notFound"
  | .conflict => "conflict"
  | _ => "other"

def statusOf : Outcome → Std.Http.Status
  | .ok _ => .ok
  | .denied => .forbidden
  | .notFound => .notFound
  | .conflict => .conflict
  | _ => .internalServerError

/-- The string field `key` of the notification body `{"id": …, "account": "<id>", …}` (empty if absent). -/
def fieldOf (key body : String) : String :=
  match Lean.Json.parse body with
  | .ok j => (j.getObjValAs? String key).toOption.getD ""
  | .error _ => ""

def accountOf (body : String) : String := fieldOf "account" body

/-- Record a payment (keyed by the request's generated ID), then mark the account paid, and answer with what the
    handler was given. The first outcome that is not `ok` decides the answer. -/
def mark (account : String) : Principal → Generated → Http.Request → Handler Http.Response := fun p g req => do
  let paid ← Handler.callAction (act "recordPayment") g.id (row [("account", str account)])
  let outcome ← if paid matches .ok _ then Handler.callAction (act "markPaid") account (row [("status", str "paid")])
    else pure paid
  let headers := ";".intercalate (req.headers.map fun h => h.1.name ++ "=" ++ h.2)
  pure ⟨statusOf outcome,
    s!"principal={principalText p}\noutcome={outcomeText outcome}\nheaders={headers}\nbody={req.body}", []⟩

/-- Change the plan of `account` (a column of another table than the payments) and set the `admin` attribute of
    `user`, and answer 200 with both outcomes whatever they are (so a receiving transaction commits and records the
    notification even when both calls are denied: an unchanged row then shows that the denied operation was never
    issued, not merely rolled back). The policies permit `changePlan` only to the account's owner and `grantAdmin` only
    to a user clearing their own attribute — never to a service. -/
def escalate (account user plan : String) (admin : Bool) : Principal → Generated → Http.Request → Handler Http.Response :=
  fun p _ _ => do
    let planned ← Handler.callAction (act "changePlan") account (row [("plan", str plan)])
    let granted ← Handler.callAction (act "grantAdmin") user (row [("admin", .prim (.bool admin))])
    pure ⟨.ok, s!"principal={principalText p}\nplan={outcomeText planned}\nadmin={outcomeText granted}", []⟩

/-- A receiving path's handler: a body with `"kind": "escalate"` tries `escalate` (to the plan `enterprise`, granting
    `admin`), any other body records a payment and marks the account paid (`mark`). -/
def hook : Principal → Generated → Http.Request → Handler Http.Response := fun p g req =>
  if fieldOf "kind" req.body == "escalate" then
    escalate (accountOf req.body) (fieldOf "user" req.body) "enterprise" true p g req
  else mark (accountOf req.body) p g req

def router : Http.Router := fun method path =>
  match method, (path.splitOn "/").filter (· ≠ "") with
  | .post, ["accounts", id] => some fun p _ _ => do
      let o ← Handler.callAction (act "openAccount") id
        (row [("owner", .prim (.entityUID p.uid)), ("plan", str "pro"), ("status", str "new")])
      pure ⟨if o matches .ok _ then .created else statusOf o, outcomeText o, []⟩
  | .get, ["accounts", id] => some fun _ _ _ => do
      match ← Handler.callAction (act "readAccount") id with
      | .ok (some r) =>
        let status := match r.find? "status" with
          | some (.prim (.string s)) => s
          | _ => "?"
        pure ⟨.ok, s!"status={status}", []⟩
      | o => pure ⟨statusOf o, outcomeText o, []⟩
  | .post, ["users", id] => some fun _ _ _ => do
      let o ← Handler.callAction (act "registerUser") id (row [("admin", .prim (.bool false))])
      pure ⟨if o matches .ok _ then .created else statusOf o, outcomeText o, []⟩
  | .post, ["hooks", "billing"] => some hook
  | .post, ["hooks", "shipping"] => some hook
  | .post, ["mark", id] => some (mark id)
  | .post, ["escalate", account, user] => some (escalate account user "basic" false)
  | _, _ => none

def main (args : List String) : IO UInt32 := do
  let some port := (args.head?.getD "18117").toNat?.filter (fun n => 0 < n && n ≤ 65535) |>.map Nat.toUInt16
    | IO.eprintln "port out of range"; return 2
  let some conninfo ← IO.getEnv "NYXIS_DATABASE_URL"
    | IO.eprintln "NYXIS_DATABASE_URL is required"; return 2
  let .ok schema := CedarSchema.parse schemaText
    | IO.eprintln "serve-receive: the test schema does not parse"; return 2
  let .ok policies := CedarPolicy.parse policiesText
    | IO.eprintln "serve-receive: the test policies do not parse"; return 2
  let .ok shape := PostgresShape.compile schemaText
    | IO.eprintln "serve-receive: the test shape does not compile"; return 2
  let app : App := ⟨schema, policies, router, []⟩
  -- A missing secret refuses startup naming only the variable (the same loader as production).
  let receive ← match ← (Receive.Config.load schema.destinations).toBaseIO with
    | .ok r => pure r
    | .error e => IO.eprintln s!"serve-receive: {e}"; return 3
  PostgresInit.provision conninfo schema
  -- An opaque test-only credential. Neither a JWT nor the deployed verifier.
  let verify : String → IO (Option String) := fun token =>
    match token with
    | "test-alice" => pure (some "alice")
    | "test-bob" => pure (some "bob")
    | _ => pure none
  let stdout ← IO.getStdout
  let backend : AuthenticatedRequest → IO Http.Response := fun r => do
    stdout.putStrLn "backend call"
    stdout.flush
    PostgresRun.handleStaged PostgresRun.ungated conninfo app shape {} r
  let received : String → String → AuthenticatedRequest → IO Http.Response := fun service eventId r => do
    stdout.putStrLn "backend call"
    stdout.flush
    PostgresRun.handleReceived PostgresRun.ungated conninfo app shape {} service eventId r
  IO.println s!"serve-receive: listening on port {port}"
  (← IO.getStdout).flush
  -- A copy of `PostgresHttp.handleServed` (what `ApprovedServer.serve` composes, without its `RequestLog.wrap` and
  -- `AppliedGuard.wrap`) with the counted backend in place of each `noting note app (…)` backend (the JWT entry is
  -- `handleVerified`'s definition, `handleAuthenticatedWith (principalOf …) Generated.fresh backend`).
  Http.serve port (Std.Http.Server.Handler.ofFn
    (Cors.wrap {} (PostgresHttp.handleReceiving receive Generated.fresh received
      (PostgresHttp.handleAuthenticatedWith (HttpAuth.principalOf userT verify) Generated.fresh backend))))
  return 0

end Test.Receive

def main (args : List String) : IO UInt32 := Test.Receive.main args

/-! The signature header's parser on fixed headers (what it accepts, ignores and refuses). -/
section ParserCases
open Nyxis.Internal.Receive

private def hexA : String := String.ofList (List.replicate 64 'a')
private def hexB : String := String.ofList (List.replicate 62 'B' ++ ['0', '9'])
private def shape (header : String) : Option (Nat × List (List UInt8)) :=
  (parseStripeV1 header).map fun (p : Nat × List ByteArray) => (p.1, p.2.map fun b => [b.data[0]!, b.data[31]!])

#guard shape s!"t=1700000000,v1={hexA},v1={hexB}" == some (1700000000, [[0xaa, 0xaa], [0xbb, 0x09]])
#guard shape s!" t=12 , v1={hexA} " == some (12, [[0xaa, 0xaa]])
#guard shape s!"\tt=5\n,v1={hexB}\r" == some (5, [[0xbb, 0x09]])
#guard shape s!",,t=007,,v0={hexA},v1={hexA}," == some (7, [[0xaa, 0xaa]])
#guard shape s!"t=123456789012,v1={hexA},v1,=,t" == some (123456789012, [[0xaa, 0xaa]])
#guard (["", ",", "t=1", s!"v1={hexA}", s!"t=1,t=2,v1={hexA}", s!"t=,v1={hexA}", s!"t=1234567890123,v1={hexA}",
  s!"t=1_0,v1={hexA}", s!"t=1,v1={hexA}x", s!"t=1,v1=zz{hexA}", s!"t=1=2,v1={hexA}", s!"t =5,v1={hexA}",
  s!"t= 5,v1={hexA}", s!"T=5,v1={hexA}", s!"t=5,V1={hexA}", s!"t=5,v1={hexA},v1=", s!"t=٣,v1={hexA}",
  s!"t=5,v1={hexA},t=", s!"t=5;v1={hexA}", s!"t=5,v1={hexA} v1={hexB}"].all fun h => (parseStripeV1 h).isNone)

end ParserCases
