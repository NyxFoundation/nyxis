import Nyxis
import Nyxis.Internal.Migrate
import Nyxis.Internal.PostgresHttp
import Nyxis.Internal.AppliedGuard
import Nyxis.Internal.Cors
import Nyxis.Internal.RequestLog
import Nyxis.Internal.PostgresValue

/-!
# Test.Migrate — initialization and migration against a real database

A core-only series of test sources (strings, not app files), applied by `scripts/check-migrate.py` to a new local
database through the executable `checkMigrate`:

- `v1` — tables `User` and `Note`, two actions and two policies.
- `v2` — `Note` gains an optional column `title`.
- `v3` — a new table `Tag`.
- `v4` — the policies only (administrators read every note and every tag).
- `required` — `v4` plus a required column `Note.pinned` without a declared default (rejected: there is no value for
  existing rows).
- `v5` — `v4` plus the required columns `Note.pinned` (`@default("false")`) and `Note.kind` (`@default("it's a \"note\" \\ x")`):
  the existing rows get those values (the text has a quote, double quotes and a backslash).
- `removed` — `v4` without the column `Note.body` (destructive: rejected without the explicit designation).
- `retyped` — `v4` with `Note.body` as a `Long` (destructive: rejected without the explicit designation).
- `v6` — `v5` without the column `Note.kind` (destructive) and with a new table `Memo` (additive).
- `v7` — `v6` with `Note.title` required (destructive; the existing rows without a title fail it).
- `v8` — `v7` with `Note.pinned` as a `Long` (destructive; the existing booleans fail it).
- `v9` — `v8` with `@unique("label")` on `Tag` (destructive; two tags with the same label fail it).
- `v10` — `v9` without the table `Tag` (destructive), and the policies without `readTag`.
- `received`, `linked`, `reference` — only for the pure checks: a newly declared receiving service, a new table that
  references an existing one, and a reference newly declared on an existing table (rejected).

Modes: `init <version>` (`Migrate.initializeDatabase`), `review <version>` (`Migrate.review`), `migrate <version>`
(`Migrate.migrate`; `migrate <version> --destructive` allows destructive changes), `adopt <version>`
(`Migrate.adoptDatabase`), `provision <version>` (the table-only `PostgresInit.provision`, which leaves no applied history),
`serve <version> <port>` and `serve-unguarded <version> <port>` (the server of that version on the database as it is; see below). The database is `NYXIS_DATABASE_URL`. The last
line of standard output starts with `check-migrate: `; failures print one fixed line on standard error and exit 1.
-/

namespace Test.Migrate
open Nyxis Nyxis.Internal

/-- `attrs` are the attributes of `Note`; an `insert` action's context lists every column, so `createNote` repeats them
    (`values` without the `@default` annotations, which belong to the table only). -/
def userAndNote (attrs : String) (values : String := attrs) : String :=
  "entity User = { \"admin\": Bool };\n" ++
  "entity Note = { " ++ attrs ++ " };\n" ++
  "@effect(\"read Note\")\n" ++
  "action \"readNote\" appliesTo { principal: [User], resource: [Note] };\n" ++
  "@effect(\"insert Note\")\n" ++
  "action \"createNote\" appliesTo { principal: [User], resource: [Note], " ++
  "context: { \"values\": { " ++ values ++ " } } };\n"

def tag : String :=
  "entity Tag = { \"note\": Note, \"label\": String };\n" ++
  "@effect(\"read Tag\")\n" ++
  "action \"readTag\" appliesTo { principal: [User], resource: [Tag] };\n"

def ownerPolicies : String :=
  "permit (principal is User, action == Action::\"readNote\", resource is Note)\n" ++
  "  when { resource.owner == principal };\n" ++
  "permit (principal is User, action == Action::\"createNote\", resource is Note)\n" ++
  "  when { context.values.owner == principal };\n"

def adminNotePolicies : String :=
  ownerPolicies ++
  "permit (principal is User, action == Action::\"readNote\", resource is Note)\n" ++
  "  when { principal.admin };\n"

def adminPolicies : String :=
  ownerPolicies ++
  "permit (principal is User, action == Action::\"readNote\", resource is Note)\n" ++
  "  when { principal.admin };\n" ++
  "permit (principal is User, action == Action::\"readTag\", resource is Tag)\n" ++
  "  when { principal.admin };\n"

/-- A receiving service (its reserved table is created when it is first declared). -/
def pay : String :=
  "@external(\"auth: none; receive: /hooks/pay; signature: stripe-v1 NYXIS_RECV_PAY; event: body id\")\n" ++
  "entity Pay;\n"

/-- A new table that references an existing one. -/
def link : String :=
  "@references(\"note restrict\")\n" ++
  "entity Link = { \"note\": Note, \"url\": String };\n" ++
  "@effect(\"read Link\")\n" ++
  "action \"readLink\" appliesTo { principal: [User], resource: [Link] };\n"

/-- A new table (`v6`). -/
def memo : String :=
  "entity Memo = { \"text\": String };\n" ++
  "@effect(\"read Memo\")\n" ++
  "action \"readMemo\" appliesTo { principal: [User], resource: [Memo] };\n"

def base : String := "\"owner\": User, \"body\": String"
def titled : String := base ++ ", \"title\"?: String"
def defaulted : String := titled ++ ", @default(\"false\") \"pinned\": Bool, @default(\"it's a \\\"note\\\" \\\\ x\") \"kind\": String"
def defaultedValues : String := titled ++ ", \"pinned\": Bool, \"kind\": String"
def kindless : String := titled ++ ", \"pinned\": Bool"
def entitled : String := base ++ ", \"title\": String, \"pinned\": Bool"
def counted : String := base ++ ", \"title\": String, \"pinned\": Long"

def version : String → Option Migrate.Sources
  | "v1" => some ⟨userAndNote base, ownerPolicies⟩
  | "v2" => some ⟨userAndNote titled, ownerPolicies⟩
  | "v3" => some ⟨userAndNote titled ++ tag, ownerPolicies⟩
  | "v4" => some ⟨userAndNote titled ++ tag, adminPolicies⟩
  | "required" => some ⟨userAndNote (titled ++ ", \"pinned\": Bool") ++ tag, adminPolicies⟩
  | "removed" => some ⟨userAndNote "\"owner\": User, \"title\"?: String" ++ tag, adminPolicies⟩
  | "retyped" => some ⟨userAndNote "\"owner\": User, \"body\": Long, \"title\"?: String" ++ tag, adminPolicies⟩
  | "v5" => some ⟨userAndNote defaulted defaultedValues ++ tag, adminPolicies⟩
  | "v6" => some ⟨userAndNote kindless ++ tag ++ memo, adminPolicies⟩
  | "v7" => some ⟨userAndNote entitled ++ tag ++ memo, adminPolicies⟩
  | "v8" => some ⟨userAndNote counted ++ tag ++ memo, adminPolicies⟩
  | "v9" => some ⟨userAndNote counted ++ "@unique(\"label\")\n" ++ tag ++ memo, adminPolicies⟩
  | "v10" => some ⟨userAndNote counted ++ memo, adminNotePolicies⟩
  | "received" => some ⟨userAndNote titled ++ tag ++ pay, adminPolicies⟩
  | "linked" => some ⟨userAndNote titled ++ tag ++ link, adminPolicies⟩
  | "reference" =>
    some ⟨(userAndNote titled).replace "entity Note" "@references(\"owner restrict\")\nentity Note" ++ tag, adminPolicies⟩
  | _ => none

/-! ## Pure checks of the difference -/

def parsed (name : String) : Except String Authz.Schema :=
  match (version name).map Migrate.parse with
  | some (.ok (schema, _)) => .ok schema
  | some (.error e) => .error e
  | none => .error "unknown version"

def changes (a b : String) : Except String (List String) := do
  return (← Migrate.diff (← parsed a) (← parsed b)).map Migrate.Change.describe

#guard ["received", "linked", "reference", "v1", "v2", "v3", "v4", "v5", "required", "removed", "retyped", "v6", "v7", "v8",
  "v9", "v10"].all fun n => (parsed n).isOk
#guard changes "v1" "v1" == .ok []
#guard changes "v1" "v2" == .ok ["add column Note.title"]
#guard changes "v2" "v3" == .ok ["add table Tag"]
#guard changes "v3" "v4" == .ok []
#guard changes "v1" "v4" == .ok ["add table Tag", "add column Note.title"]
#guard changes "v4" "required" == .error "adds required column Note.pinned without a declared default"
#guard changes "v4" "removed" == .ok ["drop column Note.body"]
#guard changes "v4" "retyped" == .ok ["change the type of column Note.body"]
#guard changes "v3" "v2" == .ok ["drop table Tag"]
-- The destructive changes, one kind per version, and how they are reviewed.
#guard changes "v5" "v6" == .ok ["add table Memo", "drop column Note.kind"]
#guard changes "v6" "v7" == .ok ["make column Note.title required"]
#guard changes "v7" "v6" == .ok ["make column Note.title optional"]
#guard changes "v7" "v8" == .ok ["change the type of column Note.pinned"]
#guard changes "v8" "v9" == .ok ["add uniqueness Tag(label)"]
#guard changes "v9" "v10" == .ok ["drop table Tag"]
#guard changes "v9" "v8" == .error "removes a uniqueness declaration of an existing table"
#guard changes "v6" "v10" == .ok ["drop table Tag", "make column Note.title required", "change the type of column Note.pinned"]
def destructive (a b : String) : Except String (List Bool) := do
  return (← Migrate.diff (← parsed a) (← parsed b)).map Migrate.Change.destructive
#guard destructive "v1" "v4" == .ok [false, false]
#guard destructive "v5" "v6" == .ok [false, true]
#guard destructive "v7" "v6" == .ok [false]
#guard ["v7", "v8", "v9", "v10"].zip ["v6", "v7", "v8", "v9"] |>.all fun (b, a) => destructive a b == .ok [true]
#guard (do return Migrate.summary (← Migrate.diff (← parsed "v5") (← parsed "v6")) : Except String String) ==
  .ok "additive: add table Memo | destructive: drop column Note.kind"
#guard (do return Migrate.summary (← Migrate.diff (← parsed "v3") (← parsed "v4")) : Except String String) ==
  .ok "additive: none | destructive: none"
#guard changes "v4" "received" == .ok ["add reserved table _nyxis_received"]
#guard changes "received" "v4" == .error "removes every receiving service"
#guard changes "v4" "linked" == .ok ["add table Link"]
#guard changes "v4" "reference" == .error "changes a referential-integrity declaration of an existing table"
def planned' (a b : String) : Except String (List (PostgresSql.Command × String)) := do
  let some sources := version b | .error "unknown version"
  return (← Migrate.plan (← parsed a) (← parsed b) (← Migrate.defaults sources)).2

def changesWithDefaults (a b : String) : Except String (List String) := do
  let some sources := version b | .error "unknown version"
  return (← Migrate.diff (← parsed a) (← parsed b) (← Migrate.defaults sources)).map Migrate.Change.describe

#guard changesWithDefaults "v4" "v5" ==
  .ok ["add column Note.pinned (existing rows: [\"bool\",false])", "add column Note.kind (existing rows: [\"string\",\"it's a \\\"note\\\" \\\\ x\"])"]
-- Without the declared defaults the same difference is not additive; `required` has none.
#guard changes "v4" "v5" == .error "adds required column Note.pinned without a declared default"
#guard changesWithDefaults "v4" "required" == .error "adds required column Note.pinned without a declared default"
-- A default matters only for a new column of an existing table: a new table with a default is just a new table.
#guard changesWithDefaults "v1" "v5" == .ok ["add table Tag", "add column Note.title",
  "add column Note.pinned (existing rows: [\"bool\",false])", "add column Note.kind (existing rows: [\"string\",\"it's a \\\"note\\\" \\\\ x\"])"]

/-! ### Declaring defaults (`CedarSchema.defaults`; rejected declarations fail `CedarSchema.parse`, so the build) -/

def noteWith (attrs : String) : String :=
  "entity User;\nentity Note = { \"owner\": User, " ++ attrs ++ " };\n" ++
  "@effect(\"read Note\")\naction \"readNote\" appliesTo { principal: [User], resource: [Note] };\n"

def declared (attrs : String) : Except String (List (String × String)) := do
  let ds ← (CedarSchema.defaults (noteWith attrs)).mapError (·.msg)
  ds.mapM fun (t, c, v) => do return (t.id ++ "." ++ c, ← PostgresValue.encode v)

def rejected (src : String) (fragment : String) : Bool :=
  match CedarSchema.parse src with
  | .error e => (e.msg.splitOn fragment).length > 1
  | .ok _ => false

#guard declared "@default(\"-42\") \"rank\": Long, @default(\"true\") \"open\": Bool, @default(\"\") \"memo\": String" ==
  .ok [("Note.rank", "[\"int\",\"-42\"]"), ("Note.open", "[\"bool\",true]"), ("Note.memo", "[\"string\",\"\"]")]
#guard declared "\"rank\": Long" == .ok []
#guard rejected (noteWith "@default(\"1\") \"rank\"?: Long") "only for required attributes"
#guard rejected (noteWith "@default(\"yes\") \"open\": Bool") "must be \"true\" or \"false\""
#guard rejected (noteWith "@default(\"1.5\") \"rank\": Long") "decimal integer"
#guard rejected (noteWith "@default(\"+1\") \"rank\": Long") "decimal integer"
#guard rejected (noteWith "@default(\"1_000\") \"rank\": Long") "decimal integer"
#guard rejected (noteWith "@default(\"007\") \"rank\": Long") "decimal integer"
#guard rejected (noteWith "@default(\"-\") \"rank\": Long") "decimal integer"
#guard (CedarSchema.parse (noteWith "@default(\"0\") \"rank\": Long")).isOk
#guard rejected ("@default(\"1\")\n" ++ noteWith "\"rank\": Long") "found on a declaration"
#guard rejected (noteWith "\"rank\": Long" ++ "@default(\"1\")\n@effect(\"read Note\")\naction \"other\" appliesTo { principal: [User], resource: [Note] };\n") "found on a declaration"
#guard rejected (noteWith "@default(\"9223372036854775808\") \"rank\": Long") "decimal integer"
#guard (CedarSchema.parse (noteWith "@default(\"-9223372036854775808\") \"rank\": Long")).isOk
#guard rejected (noteWith "@default(\"alice\") \"by\": User") "only on Bool, Long and String"
#guard rejected (noteWith "@default(\"x\") \"tags\": Set<String>") "only on Bool, Long and String"
#guard rejected (noteWith "@default(\"a\") @default(\"b\") \"memo\": String") "more than one @default"
#guard rejected (noteWith "\"meta\": { @default(\"a\") \"memo\": String }") "table's own record"
#guard rejected (noteWith "\"memo\": String" ++ "type Info = { @default(\"a\") \"memo\": String };\n") "common type Info"
#guard rejected ("entity User;\nentity Note = { \"owner\": User };\n@effect(\"insert Note\")\n" ++
    "action \"createNote\" appliesTo { principal: [User], resource: [Note], " ++
    "context: { \"values\": { @default(\"x\") \"owner\": User } } };\n") "context of action createNote"
#guard rejected ("entity User;\nentity Note = { \"owner\": User } tags { @default(\"a\") \"memo\": String };\n" ++
    "@effect(\"read Note\")\naction \"readNote\" appliesTo { principal: [User], resource: [Note] };\n") "tags of Note"

#guard ((planned' "v4" "v5").map (·.map (·.1.sql))) == .ok
  [ "ALTER TABLE \"public\".\"Note\" ADD COLUMN \"pinned\" jsonb DEFAULT $nyxis$[\"bool\",false]$nyxis$::jsonb"
  , "ALTER TABLE \"public\".\"Note\" ALTER COLUMN \"pinned\" DROP DEFAULT"
  , "ALTER TABLE \"public\".\"Note\" ADD COLUMN \"kind\" jsonb DEFAULT $nyxis$[\"string\",\"it's a \\\"note\\\" \\\\ x\"]$nyxis$::jsonb"
  , "ALTER TABLE \"public\".\"Note\" ALTER COLUMN \"kind\" DROP DEFAULT" ]

-- The check on the dollar-quoted default: a text that contains the tag, or ends in the tag without its last `$`, is
-- rejected; the storage format of a string that ends that way is not (it ends in `"]`).
#guard PostgresSql.closesEarly "[\"string\",\"a$nyxis$b\"]"
#guard PostgresSql.closesEarly "x$nyxis"
#guard !PostgresSql.closesEarly "[\"string\",\"x$nyxis\"]"
#guard !PostgresSql.closesEarly "[\"string\",\"$nyxi$ $ nyxis$\"]"

def planned (a b : String) : Except String (List (PostgresSql.Command × String)) := do
  return (← Migrate.plan (← parsed a) (← parsed b)).2

#guard ((planned "v1" "v3").map (·.map (·.2))) == .ok ["CREATE TABLE", "ALTER TABLE"]
#guard ((planned "v4" "linked").map (·.map (·.2))) == .ok ["CREATE TABLE", "ALTER TABLE", "CREATE INDEX"]
#guard ((planned "v4" "received").map (·.map (·.1.sql))) == .ok (PostgresSql.received.map (·.1.sql))
#guard ((planned "v1" "v2").map (·.map (·.1.sql))) ==
  .ok ["ALTER TABLE \"public\".\"Note\" ADD COLUMN \"title\" jsonb"]
#guard ((planned "v5" "v6").map (·.map (·.2))) == .ok ["CREATE TABLE", "ALTER TABLE"]
#guard ((planned "v5" "v6").map (·.map (·.1.sql) |>.drop 1)) ==
  .ok ["ALTER TABLE \"public\".\"Note\" DROP COLUMN \"kind\""]
#guard ((planned "v6" "v7").map (·.length)) == .ok 0
#guard ((planned "v7" "v8").map (·.length)) == .ok 0
#guard ((planned "v8" "v9").map (·.map (·.1.sql))) == .ok ["ALTER TABLE \"public\".\"Tag\" ADD UNIQUE (\"label\")"]
#guard ((planned "v9" "v10").map (·.map (·.1.sql))) == .ok ["DROP TABLE \"public\".\"Tag\""]
#guard ((planned "v9" "v10").map (·.map (·.2))) == .ok ["DROP TABLE"]
#guard ((parsed "v8").toOption.bind fun s => (PostgresSql.lockShare s ⟨"Note", []⟩).toOption.map (·.sql)) ==
  some "LOCK TABLE \"public\".\"Note\" IN SHARE MODE"
-- A table of the sources cannot take the reserved name of the applied history.
#guard match parsed "v1" with
  | .ok s => (PostgresInit.plan s).isOk &&
      !(PostgresSql.createTable { s with tables := [(⟨"_nyxis_applied", []⟩, ["x"])] } ⟨"_nyxis_applied", []⟩).isOk
  | .error _ => false

/-! ### Adoption: the scratch namespace and the reported difference -/

#guard (PostgresSql.inNamespace "_nyxis_adopt" ⟨"ALTER TABLE \"public\".\"Link\" ADD CONSTRAINT \"Link_note_fkey\" " ++
    "FOREIGN KEY (\"_nyxis_ref_note\") REFERENCES \"public\".\"Note\" (\"_nyxis_id\") ON DELETE RESTRICT", #[]⟩).sql ==
  "ALTER TABLE \"_nyxis_adopt\".\"Link\" ADD CONSTRAINT \"Link_note_fkey\" FOREIGN KEY (\"_nyxis_ref_note\") " ++
    "REFERENCES \"_nyxis_adopt\".\"Note\" (\"_nyxis_id\") ON DELETE RESTRICT"
-- Every table of initialization's plan moves to the scratch namespace (none is left in `public`), the reserved ones too.
#guard ["v1", "linked", "received"].all fun n => match parsed n with
  | .ok s => match PostgresInit.plan s with
    | .ok commands => commands.all fun (c, _) =>
        let moved := (PostgresSql.inNamespace PostgresSql.adoptNamespace c).sql
        (moved.splitOn "\"public\"").length == 1 && (moved.splitOn "\"_nyxis_adopt\".").length == (c.sql.splitOn "\"public\".").length
    | .error _ => false
  | .error _ => false
-- An identifier that contains the qualifier's text is not touched (its quotes are doubled).
#guard (PostgresSql.inNamespace "x" ⟨"CREATE TABLE \"public\".\"a\"\"public\"\".b\" (\"c\"\"public\"\".\" jsonb)", #[]⟩).sql ==
  "CREATE TABLE \"x\".\"a\"\"public\"\".b\" (\"c\"\"public\"\".\" jsonb)"
#guard Migrate.difference ["a", "b"] ["a", "b", "c"] == "unexpected c"
#guard Migrate.difference ["a", "b", "d"] ["a", "c"] == "unexpected c; missing b; missing d"
#guard Migrate.difference ["a", "a"] ["a"] == "the same items occur a different number of times"

/-! ## A server of one version

`serve <version> [port]` serves the named version's sources against the database as it is (no provisioning, no
migration), through the same composition as the real startup `ApprovedServer.serve`: both backends run their
transactions with the gate `AppliedGuard.pin guard`, which reads the applied version inside each transaction as its first
step; the applied-sources check at
startup (`AppliedGuard.start`: the process exits 1 without listening when the database's latest applied sources are
other sources or there is no applied history), then the per-request log line (`RequestLog.wrap`) → CORS → the
applied-sources guard (`AppliedGuard.wrap`: once other
sources are applied, the fixed 503 `applied sources changed`) → the receiving front (no receiving route here) → the
production authenticated real-DB entry point `PostgresHttp.handleVerified` (the staged backend
`PostgresRun.handleStaged` behind `PostgresHttp.noting`, which hands the request's action name to the log line); only the credential check is an opaque test-only one (`test-alice`, `test-bob`, `test-root`). Routes:
`GET /notes/{id}` (`readNote`; answers every column of the row, `missing` for an absent optional one),
`POST /notes/{id}` (`createNote`; the owner is the principal, the other columns are the body's JSON object of strings
and booleans), `GET /tags/{id}` (`readTag`, which the policies permit to administrators from `v4` on).

`serve-unguarded <version> <port>` is exactly the same server except that the layer `AppliedGuard.wrap guard` is left
out, so every request reaches its transaction without the per-request check, the way a request does whose check
finished just before a migration committed; only the gate `AppliedGuard.pin guard` inside the transaction can refuse
it. It prints the same `check-migrate: serving …` line. -/

def noteColumns : List String := ["owner", "body", "title", "pinned", "kind"]

def cellText (r : Db.Row) (c : String) : String :=
  match r.find? c with
  | some v => match PostgresValue.encode v with
    | .ok s => s
    | .error _ => "?"
  | none => "missing"

def outcomeText : Nyxis.Outcome → String
  | .ok _ => "ok"
  | .denied => "denied"
  | .notFound => "notFound"
  | .conflict => "conflict"
  | _ => "other"

def statusOf : Nyxis.Outcome → Std.Http.Status
  | .ok _ => .ok
  | .denied => .forbidden
  | .notFound => .notFound
  | .conflict => .conflict
  | _ => .internalServerError

/-- The body's JSON object of strings and booleans as cells (other values are left out). -/
def cellsOf (body : String) : List (Db.Column × Db.Cell) :=
  match Lean.Json.parse body >>= Lean.Json.getObj? with
  | .ok kvs => kvs.toList.filterMap fun (k, v) => match v with
    | .str s => some (k, .prim (.string s))
    | .bool b => some (k, .prim (.bool b))
    | _ => none
  | .error _ => []

def act (name : String) : Cedar.Spec.EntityUID := ⟨⟨"Action", []⟩, name⟩

def router : Http.Router := fun method path =>
  match method, (path.splitOn "/").filter (· ≠ "") with
  | .get, ["notes", id] => some fun _ _ _ => do
      match ← Handler.callAction (act "readNote") id with
      | .ok (some r) => pure ⟨.ok, "\n".intercalate (noteColumns.map fun c => c ++ "=" ++ cellText r c), []⟩
      | o => pure ⟨statusOf o, outcomeText o, []⟩
  | .post, ["notes", id] => some fun p _ req => do
      let o ← Handler.callAction (act "createNote") id
        (Cedar.Data.Map.make (("owner", .prim (.entityUID p.uid)) :: cellsOf req.body))
      pure ⟨if o matches .ok _ then .created else statusOf o, outcomeText o, []⟩
  | .get, ["tags", id] => some fun _ _ _ => do
      let o ← Handler.callAction (act "readTag") id
      pure ⟨statusOf o, outcomeText o, []⟩
  | .get, ["probe", name] => some fun _ _ _ => do
      let o ← Handler.callAction (act name) "n1"
      pure ⟨statusOf o, outcomeText o, []⟩
  | .get, ["fixed"] => some fun _ _ _ => pure ⟨.ok, "fixed", []⟩
  | _, _ => none

/-! ## The action name of the request's log line

`PostgresHttp.actionName` is the first action the selected handler calls, only when the sources declare it and its name
is an identifier. `GET /probe/{name}` calls the action named by the path segment and `GET /fixed` answers without a
call, so these checks (and `scripts/check-monitoring.py` over real HTTP) show that a name taken from the request is
never the logged name unless it is one of the declared actions' names. -/

def loggedAction (name : String) (method : Std.Http.Method) (path : String) : Except String (Option String) :=
  match (version name).map Migrate.parse with
  | some (.ok (schema, policies)) =>
    .ok (PostgresHttp.actionName ⟨schema, policies, router, []⟩
      { principal := .anonymous, generated := { now := ⟨0⟩, id := "g" }, request := { method, path, body := "" } })
  | some (.error e) => .error e
  | none => .error "unknown version"

#guard loggedAction "v1" .get "/notes/n1" == .ok (some "readNote")
#guard loggedAction "v1" .post "/notes/n1" == .ok (some "createNote")
-- `readTag` is declared from `v3` on; before that the handler's call names nothing the sources declare.
#guard loggedAction "v1" .get "/tags/t1" == .ok none
#guard loggedAction "v3" .get "/tags/t1" == .ok (some "readTag")
#guard loggedAction "v1" .get "/probe/readNote" == .ok (some "readNote")
#guard loggedAction "v1" .get "/probe/marker-in-the-path" == .ok none
#guard loggedAction "v1" .get "/probe/ReadNote" == .ok none
#guard loggedAction "v1" .get "/fixed" == .ok none
#guard loggedAction "v1" .get "/nope" == .ok none
#guard loggedAction "v1" .delete "/notes/n1" == .ok none

#guard PostgresHttp.loggableName "readNote" && PostgresHttp.loggableName "_a1" && PostgresHttp.loggableName "A"
#guard !PostgresHttp.loggableName "" && !PostgresHttp.loggableName "1a" && !PostgresHttp.loggableName "read note"
#guard !PostgresHttp.loggableName "read\nNote" && !PostgresHttp.loggableName "read-note" && !PostgresHttp.loggableName "naïve"
#guard PostgresHttp.loggableName (String.ofList (List.replicate 64 'a'))
#guard !PostgresHttp.loggableName (String.ofList (List.replicate 65 'a'))

def serve (conninfo name : String) (port : UInt16) (guarded : Bool := true) : IO UInt32 := do
  let some sources := version name | IO.eprintln "check-migrate: unknown version"; return 2
  let .ok (schema, policies) := Migrate.parse sources
    | IO.eprintln "check-migrate: the sources do not parse"; return 2
  let .ok shape := PostgresShape.compile sources.schema
    | IO.eprintln "check-migrate: the shape does not compile"; return 2
  let app : Runtime.App := ⟨schema, policies, router, []⟩
  let verify : String → IO (Option String) := fun token =>
    match token with
    | "test-alice" => pure (some "alice")
    | "test-bob" => pure (some "bob")
    | "test-root" => pure (some "root")
    | _ => pure none
  let guard ← match ← (AppliedGuard.start conninfo ⟨schema, policies⟩).toBaseIO with
    | .ok guard => pure guard
    | .error e => IO.eprintln s!"check-migrate failed: serve {name}: {e}"; return 1
  IO.println s!"check-migrate: serving {name} on port {port}"
  (← IO.getStdout).flush
  Http.serve port (Std.Http.Server.Handler.ofFn
    (RequestLog.wrap fun note =>
      let front := PostgresHttp.handleReceiving {} Generated.fresh
        (fun service eventId => PostgresHttp.noting note app
          (PostgresRun.handleReceived (AppliedGuard.pin guard) conninfo app shape {} service eventId))
        (PostgresHttp.handleVerified (AppliedGuard.pin guard) conninfo app shape {} ⟨"User", []⟩ verify note)
      Cors.wrap {} (if guarded then AppliedGuard.wrap guard front else front)))
  return 0

/-! ## The executable -/

def describeReview : Migrate.Review → String
  | .upToDate v => s!"up to date at version {v}"
  | .changes v cs => s!"from version {v}: " ++ Migrate.summary cs
  | .rejected v reason => s!"from version {v}: rejected: {reason}"

def describe : Migrate.Outcome → String
  | .upToDate v => s!"up to date at version {v}"
  | .applied v [] => s!"applied version {v} (no table changes)"
  | .applied v cs => s!"applied version {v}: " ++ "; ".intercalate (cs.map Migrate.Change.describe)

/-- Writes the sources of a version as the two files an operator hands to `nyxisMigrate`: `<dir>/schema.cedarschema`
    and `<dir>/policies.cedar` (the directory must exist). -/
def writeSources (name dir : String) : IO UInt32 := do
  let some sources := version name | IO.eprintln "check-migrate: unknown version"; return 2
  IO.FS.writeFile (System.FilePath.mk dir / "schema.cedarschema") sources.schema
  IO.FS.writeFile (System.FilePath.mk dir / "policies.cedar") sources.policies
  IO.println s!"check-migrate: sources {name}"
  return 0

def main (args : List String) : IO UInt32 := do
  if let ["sources", name, dir] := args then return ← writeSources name dir
  let some conninfo ← IO.getEnv "NYXIS_DATABASE_URL"
    | IO.eprintln "NYXIS_DATABASE_URL is required"; return 2
  let run (mode name : String) (act : Migrate.Sources → IO String) : IO UInt32 := do
    let some sources := version name | IO.eprintln "check-migrate: unknown version"; return 2
    match ← (act sources).toBaseIO with
    | .ok line => IO.println s!"check-migrate: {mode} {name}: {line}"; return 0
    | .error e => IO.eprintln s!"check-migrate failed: {mode} {name}: {e}"; return 1
  match args with
  | ["init", name] => run "init" name fun s => do Migrate.initializeDatabase conninfo s; pure "initialized version 1"
  | ["review", name] => run "review" name fun s => describeReview <$> Migrate.review conninfo s
  | ["migrate", name] => run "migrate" name fun s => describe <$> Migrate.migrate conninfo s
  | ["migrate", name, "--destructive"] =>
    run "migrate" name fun s => describe <$> Migrate.migrate conninfo s (destructive := true)
  | ["adopt", name] => run "adopt" name fun s => do Migrate.adoptDatabase conninfo s; pure "adopted as version 1"
  | ["provision", name] => run "provision" name fun s => do
      let .ok (schema, _) := Migrate.parse s | throw (IO.userError "the sources do not parse")
      PostgresInit.provision conninfo schema; pure "provisioned without applied history"
  | ["serve", name, port] =>
    let some p := port.toNat?.filter (fun n => 0 < n && n ≤ 65535) | IO.eprintln "port out of range"; return 2
    serve conninfo name p.toUInt16
  | ["serve-unguarded", name, port] =>
    let some p := port.toNat?.filter (fun n => 0 < n && n ≤ 65535) | IO.eprintln "port out of range"; return 2
    serve conninfo name p.toUInt16 (guarded := false)
  | _ => IO.eprintln "usage: checkMigrate init|review|migrate|adopt|provision <version> | migrate <version> --destructive | serve <version> <port> | serve-unguarded <version> <port> | sources <version> <dir>"; return 2

end Test.Migrate

def main (args : List String) : IO UInt32 := Test.Migrate.main args
