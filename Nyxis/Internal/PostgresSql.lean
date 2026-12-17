import Nyxis.Authz
import Nyxis.Internal.PostgresValue

/-! Internal SQL planning for applications (Assumption 1). No SQL is executed here. The theorems at the end of the file
state where primary keys, cell values and filter constants go, the whole text of the provisioning and migration
statements generated from the schema (the texts of the reserved tables are literals of their definitions) and of the
statements of the request path, and that every name they write from the schema passed `identifier`'s checks; what
PostgreSQL does with the text is outside them. In the texts generated here, identifiers come only from the schema, from
names generated from it and from nyxis's fixed names (`publicTables` returns names of the catalog that its caller writes
into a lock statement; that is `Migrate`'s); the primary keys, cell values and filter constants of requests reach
PostgreSQL only as parameters (`operation_parameters`, `selectFiltered_parameters`; the text does not depend on the
primary keys and cell values, and depends on a filter constant only through `filterClass` (whether an equality's
constant can be stored, which cast an ordering's kind selects): `operation_sql_eq`, `selectFiltered_sql_eq`).
The one value written into a text is the declared
default in `addColumnWithDefault`, as a dollar-quoted literal (`addColumnWithDefault_text`,
`addColumnWithDefault_closes`). Entity types without a namespace are used. Namespaced types are
rejected until their DB layout is settled. A nullable JSONB column represents a missing attribute. SQL NULL is not a
Cedar cell.
-/
namespace Nyxis.Internal.PostgresSql
open Nyxis Db Cedar.Spec

structure Command where
  sql : String
  parameters : Array String
  deriving BEq, Repr

private def invalid : Except String α := .error "Unsupported PostgreSQL schema or operation"

/-- The characters of a name as written inside a quoted identifier: every `"` is written twice, every other character
    once. -/
def quoteChars : List Char → List Char
  | [] => []
  | c :: cs => if c = '"' then '"' :: '"' :: quoteChars cs else c :: quoteChars cs

/-- A name as a quoted identifier: an opening `"`, `quoteChars` of the name, a closing `"`. -/
def quoted (s : String) : String := "\"" ++ String.ofList (quoteChars s.toList) ++ "\""

/-- PostgreSQL truncates identifiers longer than 63 bytes. Reject rather than let two names become the same. -/
private def identifier (s : String) : Except String String :=
  if s.isEmpty || s.contains '\x00' || s.utf8ByteSize > 63 then invalid
  else .ok (quoted s)

private def keyColumn := "_nyxis_id"

/-- The name of nyxis's reserved table (the outbox). A table of the approved sources with this name is refused by every
    generator here (`layout`; `Writable`, `layout_ok_iff`). -/
def outboxTable : String := "_nyxis_outbox"

/-- The name of nyxis's reserved table of processed notifications (receiving from external services). A table of the
    approved sources with this name is refused by every generator here (`layout`; `Writable`, `layout_ok_iff`). -/
def receivedTable : String := "_nyxis_received"

/-- The name of nyxis's reserved table of applied sources (the history written by initialization and migration). A table
    of the approved sources with this name is refused by every generator here (`layout`; `Writable`, `layout_ok_iff`). -/
def appliedTable : String := "_nyxis_applied"

private def layout (schema : Authz.Schema) (table : Table) :
    Except String (String × List Column) := do
  if !table.path.isEmpty || table.id == outboxTable || table.id == receivedTable ||
      table.id == appliedTable then invalid else do
    let entries := schema.tables.filter (fun entry => entry.1 == table)
    let [(_, columns)] := entries | invalid
    if columns.contains keyColumn || columns.eraseDups != columns then invalid else do
      let _ ← columns.mapM identifier
      let name ← identifier table.id
      -- Qualify explicitly so as not to depend on the connection's search_path.
      return ("\"public\"." ++ name, columns)

private def keyParam (key : Key) : Except String String :=
  if key.contains '\x00' then invalid else .ok key

private def cells (columns : List Column) (row : Row) :
    Except String (List (String × String)) :=
  row.toList.mapM fun (column, value) => do
    if !columns.contains column then invalid else do
      return (← identifier column, ← PostgresValue.encode value)

private def join (parts : List String) := String.intercalate ", " parts
private def keySql := "\"_nyxis_id\""

/-- The name of the generated column holding the ID from a reference column's storage format. -/
def refColumn (column : Column) : String := "_nyxis_ref_" ++ column

/-- Planning for provisioning only. IF NOT EXISTS is not used, and a mismatching existing table is never silently
accepted. Constraints: a uniqueness tuple is `UNIQUE (column, …)` (NULL = a missing attribute is not compared; the same
as the model's `Authz.uniqueViolation`). A referential-integrity column gets a generated column holding the ID
(`column ->> 3`) of the storage format `["entity", namespace, type, ID]`, and `foreignKeys` adds the foreign keys after
all tables. These back up the decision (the model): if the decision is wrong, the SQL fails and the whole request is
closed. -/
def createTable (schema : Authz.Schema) (table : Table) : Except String Command := do
  let (name, columns) ← layout schema table
  let fields ← columns.mapM fun c => return (← identifier c) ++ " jsonb"
  let refs ← (schema.constraints.references.filter (·.table == table)).mapM fun r => do
    if !columns.contains r.column then invalid else
    return (← identifier (refColumn r.column)) ++ " text COLLATE \"C\" GENERATED ALWAYS AS (" ++
      (← identifier r.column) ++ " ->> 3) STORED"
  let uniques ← (schema.constraints.uniques.filter (·.table == table)).mapM fun u => do
    if u.columns.isEmpty || u.columns.eraseDups != u.columns then invalid else
    let cols ← u.columns.mapM fun c => if !columns.contains c then invalid else identifier c
    return "UNIQUE (" ++ join cols ++ ")"
  return ⟨"CREATE TABLE " ++ name ++ " (" ++
    join ((keySql ++ " text COLLATE \"C\" PRIMARY KEY") :: fields ++ refs ++ uniques) ++ ")", #[]⟩

/-- Referential-integrity foreign keys: from the generated column to the referenced primary key, with RESTRICT on delete
(cascades are decided by the model and issued explicitly; the DB constraint backs that up). An index is created on the
referencing side's generated column (so that fetching referencing rows — the decision materials for restrict / cascade
on delete — does not depend on the size of the whole referencing table). Issued after `createTable` for all tables. Each
command is paired with its expected command tag. -/
def foreignKeys (schema : Authz.Schema) : Except String (List (Command × String)) := do
  let commands ← schema.constraints.references.mapM fun r => do
    let (name, columns) ← layout schema r.table
    let (target, _) ← layout schema r.target
    if !columns.contains r.column then invalid else
    let constraint ← identifier (r.table.id ++ "_" ++ r.column ++ "_fkey")
    let index ← identifier (r.table.id ++ "_" ++ r.column ++ "_ref_idx")
    let ref ← identifier (refColumn r.column)
    return [ (⟨"ALTER TABLE " ++ name ++ " ADD CONSTRAINT " ++ constraint ++ " FOREIGN KEY (" ++ ref ++
        ") REFERENCES " ++ target ++ " (" ++ keySql ++ ") ON DELETE RESTRICT", #[]⟩, "ALTER TABLE")
      , (⟨"CREATE INDEX " ++ index ++ " ON " ++ name ++ " (" ++ ref ++ ")", #[]⟩, "CREATE INDEX") ]
  return commands.flatten

/-- The qualified name of the reserved table `_nyxis_outbox`. -/
def outboxName : String := "\"public\".\"" ++ outboxTable ++ "\""

/-- Provisioning of nyxis's reserved table `_nyxis_outbox` (the outbox). Its shape is fixed by `docs/external-calls.md`
§4.3 (the columns and the states `pending` / `sent` / `failed`). It is created by nyxis, not declared by the approved
sources; a table of the sources with the same name is refused by every generator (`layout_ok_iff`), so no handler or
policy reaches this table through `operation` or `selectFiltered` (`operation_declared`, `selectFiltered_declared`).
Recording an `async` call
(`Nyxis.Internal.Outbox.enqueue`) writes one row in the request's transaction, and the internal loop (`Outbox.loop`)
sends the `pending` rows. With a partial index that picks only `pending` rows that are due, the cost of each loop
iteration does not depend on the number of sent or failed rows. Emitted after all tables, each command paired with its
expected tag. -/
def outbox : List (Command × String) :=
  [ (⟨"CREATE TABLE " ++ outboxName ++ " (" ++ join
        [ keySql ++ " text COLLATE \"C\" PRIMARY KEY"
        , "\"principal\" text NOT NULL", "\"action\" text NOT NULL", "\"target\" text NOT NULL"
        , "\"destination\" text NOT NULL", "\"method\" text NOT NULL", "\"url\" text NOT NULL", "\"body\" jsonb"
        , "\"state\" text NOT NULL CHECK (\"state\" IN ('pending', 'sent', 'failed'))"
        , "\"attempts\" integer NOT NULL DEFAULT 0", "\"next_at\" timestamptz NOT NULL"
        , "\"last_status\" integer", "\"last_error\" text"
        , "\"created_at\" timestamptz NOT NULL", "\"sent_at\" timestamptz" ] ++ ")", #[]⟩, "CREATE TABLE")
  , (⟨"CREATE INDEX \"" ++ outboxTable ++ "_pending_idx\" ON " ++ outboxName ++
        " (\"next_at\") WHERE \"state\" = 'pending'", #[]⟩, "CREATE INDEX") ]

/-- The qualified name of the reserved table `_nyxis_received`. -/
def receivedName : String := "\"public\".\"" ++ receivedTable ++ "\""

/-- Provisioning of nyxis's reserved table `_nyxis_received` (processed notifications; `docs/external-calls.md` §4.4).
One row per notification that was applied: the receiving service's name and the notification ID read from the place
the sources declare, unique as a pair, and the time it was recorded. It is created by nyxis, not declared by the
approved sources; a table of the sources with the same name is refused by every generator (`layout_ok_iff`), so no
handler or policy reaches this table through `operation` or `selectFiltered`. The row is written in the notification's
own transaction before the handler runs (`PostgresRun.handleReceived`). No statement generated here deletes or updates
its rows (`operation`, the generator of `DELETE` and `UPDATE`, refuses reserved ids: `operation_declared`; so do
`addColumnWithDefault`, whose default is written into the existing rows of its own table
(`addColumnWithDefault_text`), `dropTables` and `dropColumn`: `dropTables_text`, `dropColumn_text`; and in every
statement generated from the schema, as read by `QualifiedRead` (for the first statement of `addColumnWithDefault`,
the text before its dollar quote), a name written directly after `"public".` is none of the reserved names: the
`_qualified` theorems); that no entry point of nyxis does is not stated as one theorem (the operator prunes the
rows). Emitted only when the sources declare a receiving service. -/
def received : List (Command × String) :=
  [ (⟨"CREATE TABLE " ++ receivedName ++ " (" ++ join
        [ "\"service\" text COLLATE \"C\" NOT NULL", "\"event_id\" text COLLATE \"C\" NOT NULL"
        , "\"received_at\" timestamptz NOT NULL"
        , "PRIMARY KEY (\"service\", \"event_id\")" ] ++ ")", #[]⟩, "CREATE TABLE") ]

/-- Records a notification as processed, unless the same service's same notification ID is already recorded (then no
    row is inserted: the command tag is `INSERT 0 0`). Parameters: `$1` the service's name, `$2` the notification ID. -/
def recordReceived (service eventId : String) : Command :=
  ⟨"INSERT INTO " ++ receivedName ++ " (\"service\", \"event_id\", \"received_at\") VALUES ($1, $2, now()) " ++
    "ON CONFLICT (\"service\", \"event_id\") DO NOTHING", #[service, eventId]⟩

/-- The qualified name of the reserved table `_nyxis_applied`. -/
def appliedName : String := "\"public\".\"" ++ appliedTable ++ "\""

/-- Provisioning of nyxis's reserved table `_nyxis_applied` (the applied sources). One row per application of approved
sources by initialization or migration (`Nyxis.Internal.Migrate`): a version number counted from 1, the Cedar schema and
policies exactly as approved, and the time. It is created by nyxis, not declared by the approved sources; a table of the
sources with the same name is refused by every generator (`layout_ok_iff`), so no handler or policy reaches this table
through `operation` or `selectFiltered`. Its rows are written by `recordApplied`, which initialization and migration
issue in the transaction of the DDL they record (the `Migrate` theorems). No statement generated here deletes or
updates its rows (`operation`, `addColumnWithDefault`, `dropTables` and `dropColumn` refuse reserved ids:
`operation_declared`, `addColumnWithDefault_text`, `dropTables_text`, `dropColumn_text`; and in every statement
generated from the schema, as read by `QualifiedRead` (for the first statement of `addColumnWithDefault`, the text
before its dollar quote), a name written directly after `"public".` is none of the reserved names: the `_qualified`
theorems); that no entry point of nyxis does is not stated as one theorem. -/
def applied : List (Command × String) :=
  [ (⟨"CREATE TABLE " ++ appliedName ++ " (" ++ join
        [ "\"version\" integer PRIMARY KEY CHECK (\"version\" >= 1)", "\"schema\" text NOT NULL"
        , "\"policies\" text NOT NULL", "\"applied_at\" timestamptz NOT NULL" ] ++ ")", #[]⟩, "CREATE TABLE") ]

/-- Records one application of sources. Parameters: `$1` the version, `$2` the schema, `$3` the policies. -/
def recordApplied (version : Nat) (schema policies : String) : Command :=
  ⟨"INSERT INTO " ++ appliedName ++ " (\"version\", \"schema\", \"policies\", \"applied_at\") " ++
    "VALUES ($1::integer, $2, $3, now())", #[toString version, schema, policies]⟩

/-- Takes the table lock that serializes migrations (a second migration waits here until the first one ends). Requests are
    not blocked by this lock (PostgreSQL's lock modes, trusted): they read this table (`AppliedGuard.admit` on a
    connection of its own before the request's transaction, `AppliedGuard.pin` in it before any other statement;
    neither reads once the guard has recorded `changed`) and the application's tables. -/
def lockApplied : Command :=
  ⟨"LOCK TABLE " ++ appliedName ++ " IN SHARE ROW EXCLUSIVE MODE", #[]⟩

/-- The latest applied sources: one row `version`, `schema`, `policies`, or none. The ordering names the table's integer
    column through the alias `a` (a bare `"version"` in ORDER BY would name the text output column, and `'9'` sorts
    after `'10'`). -/
def selectLatestApplied : Command :=
  ⟨"SELECT a.\"version\"::text, a.\"schema\", a.\"policies\" FROM " ++ appliedName ++
    " a ORDER BY a.\"version\" DESC LIMIT 1", #[]⟩

/-- The latest applied version only: one row, the version as text (NULL when the table is empty). Read by a running
    server before each request (`AppliedGuard`); it reads no other table. -/
def selectLatestVersion : Command :=
  ⟨"SELECT max(a.\"version\")::text FROM " ++ appliedName ++ " a", #[]⟩

/-- Whether the reserved table `_nyxis_applied` exists: one row, `true` or `false`. -/
def appliedExists : Command :=
  ⟨"SELECT (pg_catalog.to_regclass('" ++ appliedName ++ "') IS NOT NULL)::text", #[]⟩

/-- The scratch namespace of adoption (`Migrate.adoptDatabase`). It is created and filled only inside a savepoint that is
    rolled back after the check (or, when a step fails, discarded with the whole transaction, which is PostgreSQL's
    rollback), so adoption never commits it (the statements are the `Migrate` adoption theorems;
    that PostgreSQL then discards it is PostgreSQL's). -/
def adoptNamespace : String := "_nyxis_adopt"

/-- The characters of the qualifier `"public".` that every generated table name starts with. -/
def publicQualifier : List Char := ['"', 'p', 'u', 'b', 'l', 'i', 'c', '"', '.']

/-- `text` read from the left, with every occurrence of `publicQualifier` replaced by `q` and every other character
    kept. -/
def requalify (q : List Char) : List Char → List Char
  | [] => []
  | c :: cs =>
    if publicQualifier.isPrefixOf (c :: cs) then q ++ requalify q ((c :: cs).drop publicQualifier.length)
    else c :: requalify q cs
termination_by text => text.length
decreasing_by
  all_goals simp [publicQualifier]
  all_goals omega

/-- `command` with the qualifier `"public".` replaced by `quoted ns` and `.` (`requalify`). Used only on
    `PostgresInit.plan`'s commands, whose only literals are fixed by nyxis. Every table name nyxis generates is
    qualified as `"public".` (`layout` and the reserved tables), and inside a quoted identifier every `"` is doubled,
    so the exact text `"public".` occurs nowhere else in those commands: the section "The scratch namespace of
    adoption" proves, statement by statement, that the result is the same text with only the qualifiers replaced. -/
def inNamespace (ns : String) (command : Command) : Command :=
  { command with sql := String.ofList (requalify ((quoted ns).toList ++ ['.']) command.sql.toList) }

/-- A description of everything in one namespace (`$1`), one row per item, sorted: every relation (tables, indexes,
    sequences, views …) with its kind, persistence and row-level-security flags; every live column of every table with
    its type, NOT NULL, collation (with its namespace), generated / identity kind and default expression; every
    constraint (`pg_get_constraintdef`; a foreign key's qualifier is removed when it points into the same namespace and
    marked otherwise); every index (`pg_get_indexdef` without the table's qualifier, and whether it is valid and ready);
    every trigger that is not internal; every rule on a table; every row-level-security policy; and every inheritance
    link with a parent or a child in the namespace. Two namespaces with the same description have the same tables,
    columns, constraints, indexes, triggers, rules, policies and inheritance under the same names. Only names and
    definitions from the catalog appear, never row data. -/
def describeNamespace (ns : String) : Command :=
  ⟨"SELECT d FROM (" ++
    "SELECT 'relation ' || c.relkind::text || ' ' || quote_ident(c.relname) || ' persistence=' || " ++
      "c.relpersistence::text || ' rls=' || c.relrowsecurity::text || ' force-rls=' || c.relforcerowsecurity::text " ++
      "AS d FROM pg_catalog.pg_class c WHERE c.relnamespace = $1::regnamespace " ++
    "UNION ALL SELECT 'column ' || quote_ident(c.relname) || '.' || quote_ident(a.attname) || ' ' || " ++
      "pg_catalog.format_type(a.atttypid, a.atttypmod) || CASE WHEN a.attnotnull THEN ' not null' ELSE '' END || " ++
      "' collate=' || coalesce(quote_ident(cn.nspname) || '.' || quote_ident(co.collname), '') || " ++
      "' generated=' || a.attgenerated::text || " ++
      "' identity=' || a.attidentity::text || ' default=' || coalesce(pg_catalog.pg_get_expr(ad.adbin, ad.adrelid), '') " ++
      "FROM pg_catalog.pg_class c JOIN pg_catalog.pg_attribute a ON a.attrelid = c.oid AND a.attnum > 0 " ++
      "AND NOT a.attisdropped LEFT JOIN pg_catalog.pg_collation co ON co.oid = a.attcollation " ++
      "LEFT JOIN pg_catalog.pg_namespace cn ON cn.oid = co.collnamespace " ++
      "LEFT JOIN pg_catalog.pg_attrdef ad ON ad.adrelid = c.oid AND ad.adnum = a.attnum " ++
      "WHERE c.relnamespace = $1::regnamespace AND c.relkind IN ('r', 'p') " ++
    "UNION ALL SELECT 'constraint ' || quote_ident(c.relname) || ' ' || quote_ident(k.conname) || ' ' || " ++
      "k.contype::text || ' ' || replace(pg_catalog.pg_get_constraintdef(k.oid), ' REFERENCES ' || " ++
      "coalesce(quote_ident(fn.nspname), '') || '.', ' REFERENCES ') || CASE WHEN f.oid IS NULL OR " ++
      "f.relnamespace = c.relnamespace THEN '' ELSE ' (other namespace)' END " ++
      "FROM pg_catalog.pg_constraint k JOIN pg_catalog.pg_class c ON c.oid = k.conrelid " ++
      "LEFT JOIN pg_catalog.pg_class f ON f.oid = k.confrelid " ++
      "LEFT JOIN pg_catalog.pg_namespace fn ON fn.oid = f.relnamespace WHERE c.relnamespace = $1::regnamespace " ++
    "UNION ALL SELECT 'index ' || quote_ident(c.relname) || ' ' || replace(pg_catalog.pg_get_indexdef(i.indexrelid), " ++
      "' ON ' || quote_ident(n.nspname) || '.', ' ON ') || ' valid=' || i.indisvalid::text || ' ready=' || " ++
      "i.indisready::text FROM pg_catalog.pg_index i " ++
      "JOIN pg_catalog.pg_class c ON c.oid = i.indrelid JOIN pg_catalog.pg_namespace n ON n.oid = c.relnamespace " ++
      "WHERE c.relnamespace = $1::regnamespace " ++
    "UNION ALL SELECT 'trigger ' || quote_ident(c.relname) || ' ' || quote_ident(t.tgname) FROM pg_catalog.pg_trigger t " ++
      "JOIN pg_catalog.pg_class c ON c.oid = t.tgrelid WHERE c.relnamespace = $1::regnamespace AND NOT t.tgisinternal " ++
    "UNION ALL SELECT 'rule ' || quote_ident(c.relname) || ' ' || quote_ident(r.rulename) FROM pg_catalog.pg_rewrite r " ++
      "JOIN pg_catalog.pg_class c ON c.oid = r.ev_class WHERE c.relnamespace = $1::regnamespace AND c.relkind IN ('r', 'p') " ++
    "UNION ALL SELECT 'policy ' || quote_ident(c.relname) || ' ' || quote_ident(p.polname) FROM pg_catalog.pg_policy p " ++
      "JOIN pg_catalog.pg_class c ON c.oid = p.polrelid WHERE c.relnamespace = $1::regnamespace " ++
    "UNION ALL SELECT 'inheritance ' || quote_ident(h.relname) || ' ' || quote_ident(pa.relname) || " ++
      "CASE WHEN h.relnamespace = pa.relnamespace THEN '' ELSE ' (other namespace)' END " ++
      "FROM pg_catalog.pg_inherits i JOIN pg_catalog.pg_class h ON h.oid = i.inhrelid " ++
      "JOIN pg_catalog.pg_class pa ON pa.oid = i.inhparent " ++
      "WHERE h.relnamespace = $1::regnamespace OR pa.relnamespace = $1::regnamespace" ++
    ") s ORDER BY d COLLATE \"C\"", #[ns]⟩

/-- The tables of the schema `public` as one `LOCK TABLE …` statement's list (identifiers quoted by PostgreSQL's
    `format('%I')`), or the empty text when there are none. Adoption reads it before its transaction
    (`Migrate.readTables`), writes it into `LOCK TABLE … IN SHARE ROW EXCLUSIVE MODE` as the first statement of its
    transaction, so that the namespace is described after the lock is granted and, by PostgreSQL's lock (trusted), no
    other transaction can alter, index or write those tables until it ends, and reads it again under the lock to check
    that it is the list that was locked. A table created in `public` after the transaction's first read is in no list
    (PostgreSQL has no lock that prevents it; trusted: nothing else creates tables or other relations in `public`
    during an adoption). -/
def publicTables : Command :=
  ⟨"SELECT coalesce(string_agg(format('%I.%I', 'public', c.relname), ', ' ORDER BY c.relname COLLATE \"C\"), '') " ++
    "FROM pg_catalog.pg_class c WHERE c.relnamespace = 'public'::regnamespace AND c.relkind IN ('r', 'p')", #[]⟩

/-- Adds one column (a missing attribute is SQL NULL, the same as every column). Used only by migration, for a column
    that is new in the new sources. -/
def addColumn (schema : Authz.Schema) (table : Table) (column : Column) : Except String Command := do
  let (name, columns) ← layout schema table
  if !columns.contains column then invalid else
  return ⟨"ALTER TABLE " ++ name ++ " ADD COLUMN " ++ (← identifier column) ++ " jsonb", #[]⟩

/-- The tag of the dollar-quoted literal `addColumnWithDefault` writes, as characters: `$nyxis$`. -/
def dollarTag : List Char := "$nyxis$".toList

/-- Whether `pattern` occurs in a list of characters as a contiguous run (`occursIn_iff`). It reads the list from the
    left and asks at each position whether `pattern` starts there. -/
def occursIn (pattern : List Char) : List Char → Bool
  | [] => pattern.isPrefixOf []
  | c :: cs => pattern.isPrefixOf (c :: cs) || occursIn pattern cs

/-- Whether the tag would occur before the closing tag when `stored` is written between two tags: the tag occurs in
    `stored` followed by the closing tag without its last character. This holds exactly when `stored` contains the tag
    or ends in the tag without its last `$` (`closesEarly_iff`); in the second case the closing tag's first `$` would
    complete an occurrence that starts inside `stored`. -/
def closesEarly (stored : String) : Bool := occursIn dollarTag (stored.toList ++ dollarTag.dropLast)

/-- Adds one column for a required attribute and writes its declared default (`@default`, already in storage format) into
    every existing row: `ADD COLUMN … DEFAULT` (PostgreSQL fills the existing rows) and then `DROP DEFAULT` (later inserts
    give every required value themselves, so the database keeps no default). DDL takes no parameters, so the storage
    format is written as a dollar-quoted literal `$nyxis$…$nyxis$` (taken verbatim, whatever `standard_conforming_strings`
    is); a value with NUL, or one for which the tag would occur before the closing tag (`closesEarly`), is rejected.
    Used only by migration. -/
def addColumnWithDefault (schema : Authz.Schema) (table : Table) (column : Column) (stored : String) :
    Except String (List (Command × String)) := do
  let (name, columns) ← layout schema table
  if !columns.contains column || stored.contains '\x00' || closesEarly stored then invalid else
  let c ← identifier column
  return [ (⟨"ALTER TABLE " ++ name ++ " ADD COLUMN " ++ c ++ " jsonb DEFAULT $nyxis$" ++ stored ++ "$nyxis$::jsonb",
              #[]⟩, "ALTER TABLE")
         , (⟨"ALTER TABLE " ++ name ++ " ALTER COLUMN " ++ c ++ " DROP DEFAULT", #[]⟩, "ALTER TABLE") ]

/-- Drops tables that the new sources no longer declare, in one statement (so foreign keys between them do not
    impose an order), without CASCADE: anything else that depends on them makes the statement fail. `schema` is the
    old sources (the tables' layout). Used only by a migration the operator explicitly allowed to be destructive. -/
def dropTables (schema : Authz.Schema) (tables : List Table) : Except String Command := do
  if tables.isEmpty || tables.eraseDups != tables then invalid else
  let names ← tables.mapM fun t => (·.1) <$> layout schema t
  return ⟨"DROP TABLE " ++ join names, #[]⟩

/-- Drops one column that the new sources no longer declare (its values in every row are lost). `schema` is the old
    sources. Used only by a migration the operator explicitly allowed to be destructive. -/
def dropColumn (schema : Authz.Schema) (table : Table) (column : Column) : Except String Command := do
  let (name, columns) ← layout schema table
  if !columns.contains column then invalid else
  return ⟨"ALTER TABLE " ++ name ++ " DROP COLUMN " ++ (← identifier column), #[]⟩

/-- Locks one table against writes until the end of the transaction (`SHARE` mode: reads go on). Used only by migration,
    for a table whose column types or required attributes changed: first before the transaction's first read (so its
    snapshot is taken after the lock; `LOCK TABLE` takes no snapshot, PostgreSQL's, trusted), and again before the
    existing rows of that table are checked. -/
def lockShare (schema : Authz.Schema) (table : Table) : Except String Command := do
  let (name, _) ← layout schema table
  return ⟨"LOCK TABLE " ++ name ++ " IN SHARE MODE", #[]⟩

/-- Adds a uniqueness declaration to an existing table: the same `UNIQUE (column, …)` as `createTable` (PostgreSQL names
    it the same way). PostgreSQL checks the existing rows and the statement fails if two of them collide. Used only by a
    migration the operator explicitly allowed to be destructive. -/
def addUnique (schema : Authz.Schema) (unique : Unique) : Except String Command := do
  let (name, columns) ← layout schema unique.table
  if unique.columns.isEmpty || unique.columns.eraseDups != unique.columns then invalid else
  let cols ← unique.columns.mapM fun c => if !columns.contains c then invalid else identifier c
  return ⟨"ALTER TABLE " ++ name ++ " ADD UNIQUE (" ++ join cols ++ ")", #[]⟩

/-- The snapshot plan for constructing the current Cedar entities inside a SERIALIZABLE transaction. This is an internal
authorization material, not an unfiltered response to a handler; it is also migration's read of a table's existing
rows (`Migrate.checkRows`). -/
def selectTable (schema : Authz.Schema) (table : Table) : Except String Command := do
  let (name, columns) ← layout schema table
  let fields ← columns.mapM identifier
  return ⟨"SELECT " ++ join (keySql :: fields) ++ " FROM " ++ name, #[]⟩

/-- The SQL condition for one list filter. The same rules as the model's `Nyxis.Db.Filter.matches`:
- Equality is an exact match on the storage-format value (canonical JSONB): `column = $n::jsonb`.
- An ordering comparison compares the body (`column->>1`) only when the storage-format tag (`column->>0`) matches the
  kind of the query value (`CASE` looks at the tag first, so the body of a column of a different kind is never converted
  to a number). Integers, decimal, datetimes and durations compare as numbers, strings with "C" collation (code-point
  order), and booleans as boolean. Ordering on sets, records and entity references is rejected.
- If the column is NULL (a missing attribute), it does not match (both conditions become NULL / false).
- If an equality constant is a value that cannot be put into storage format (a string containing NUL, `ipaddr`, nested
  sets, a set or record not in canonical form, etc.), no stored row can equal that value (the storage format holds only values that went through nyxis's
  encoding; Assumptions 2 and 3), so the condition is the constant `false` (the model's `v == f.value` is also false). An ordering
  constant containing NUL is rejected (the model can compare it, so this errs on the closed side).
Identifiers come only from the columns of the approved sources, and values only from parameters. `index` is the number
of the next parameter to use. -/
private def filterSql (columns : List Column) (index : Nat) (f : Filter) :
    Except String (String × List String) := do
  if !columns.contains f.column then invalid
  let column ← identifier f.column
  match f.comparison with
  | .eq =>
    match PostgresValue.encode f.value with
    | .ok stored => return (column ++ " = $" ++ toString index ++ "::jsonb", [stored])
    | .error _ => return ("false", [])
  | comparison =>
    let op := match comparison with
      | .lt => "<"
      | .le => "<="
      | .gt => ">"
      | .ge => ">="
      | .eq => "="
    let (tag, text, cast) : String × String × String ← match f.value with
      | .prim (.int i) => pure ("int", toString i.toInt, "::numeric")
      | .ext (.decimal d) => pure ("decimal", toString d.toInt, "::numeric")
      | .ext (.datetime d) => pure ("datetime", toString d.val.toInt, "::numeric")
      | .ext (.duration d) => pure ("duration", toString d.val.toInt, "::numeric")
      | .prim (.bool b) => pure ("bool", toString b, "::boolean")
      | .prim (.string s) => if s.contains '\x00' then invalid else pure ("string", s, "")
      | _ => invalid
    let body := column ++ "->>1"
    let (lhs, rhs) :=
      if cast.isEmpty then ("(" ++ body ++ ") COLLATE \"C\"", "$" ++ toString (index + 1) ++ "::text")
      else ("(" ++ body ++ ")" ++ cast, "$" ++ toString (index + 1) ++ cast)
    return ("CASE WHEN " ++ column ++ "->>0 = $" ++ toString index ++ "::text THEN " ++
      lhs ++ " " ++ op ++ " " ++ rhs ++ " ELSE false END", [tag, text])

/-- Fetches the rows of a list's target table that match the query filters (filtering is done on the DB side). With no
filters, all rows, the same as `selectTable`. This is also an internal authorization material; the permit decision,
sorting and paging are done in Lean after fetching. -/
def selectFiltered (schema : Authz.Schema) (table : Table) (filters : List Filter) :
    Except String Command := do
  let (name, columns) ← layout schema table
  let fields ← columns.mapM identifier
  let (conditions, parameters) ← filters.foldlM (init := (([] : List String), ([] : List String)))
    fun (conditions, parameters) f => do
      let (condition, ps) ← filterSql columns (parameters.length + 1) f
      return (conditions ++ [condition], parameters ++ ps)
  let predicate := if conditions.isEmpty then "" else " WHERE " ++ " AND ".intercalate conditions
  return ⟨"SELECT " ++ join (keySql :: fields) ++ " FROM " ++ name ++ predicate, parameters.toArray⟩

/-- Turns only already-authorized model operations into SQL. Calling this is not authorization. The runtime must obtain
operations from Authz/Runtime and keep all processing within one transaction. Empty updates are rejected for now. This
must never become an unrestricted write.
-/
def operation (schema : Authz.Schema) (op : Operation) : Except String Command := do
  let (name, columns) ← layout schema op.target.ty
  let key ← keyParam op.target.eid
  let predicate := " WHERE " ++ keySql ++ " = $1::text"
  match op with
  | .read _ _ =>
    let fields ← columns.mapM identifier
    return ⟨"SELECT " ++ join (keySql :: fields) ++ " FROM " ++ name ++ predicate, #[key]⟩
  | .delete _ _ => return ⟨"DELETE FROM " ++ name ++ predicate, #[key]⟩
  | .insert _ _ row =>
    let values ← cells columns row
    let placeholders := values.zipIdx |>.map fun (_, i) => "$" ++ toString (i + 2) ++ "::jsonb"
    return ⟨"INSERT INTO " ++ name ++ " (" ++ join (keySql :: values.map Prod.fst) ++
      ") VALUES (" ++ join ("$1::text" :: placeholders) ++ ") ON CONFLICT (" ++
      keySql ++ ") DO NOTHING", #[key] ++ (values.map Prod.snd).toArray⟩
  | .update _ _ row =>
    let values ← cells columns row
    if values.isEmpty then invalid else do
      let assignments := values.zipIdx |>.map fun ((column, _), i) =>
        column ++ " = $" ++ toString (i + 2) ++ "::jsonb"
      return ⟨"UPDATE " ++ name ++ " SET " ++ join assignments ++ predicate,
        #[key] ++ (values.map Prod.snd).toArray⟩

/-! ## Where values go

The theorems below are about the generator itself: the generated text is the same whatever the primary key, the cell
values and the filter constants are, and those values are in the parameters. No SQL is executed here, and nothing is said
about what PostgreSQL does with the text and the parameters. How `identifier`'s output is read as one quoted identifier
is the section "Quoting of identifiers". -/

private theorem mapM_split {α : Type} (f : α → Except String (String × String))
    (g k : α → Except String String)
    (hf : ∀ a p, f a = .ok p → g a = .ok p.1 ∧ k a = .ok p.2) :
    ∀ (l : List α) (values : List (String × String)), l.mapM f = .ok values →
      l.mapM g = .ok (values.map Prod.fst) ∧ l.mapM k = .ok (values.map Prod.snd) := by
  intro l
  induction l with
  | nil =>
    intro values h
    simp [pure, Except.pure] at h
    subst h
    simp [pure, Except.pure]
  | cons a l ih =>
    intro values h
    rw [List.mapM_cons] at h
    cases hfa : f a with
    | error e => simp [hfa, bind, Except.bind] at h
    | ok p =>
      cases hl : l.mapM f with
      | error e => simp [hfa, hl, bind, Except.bind] at h
      | ok ps =>
        simp [hfa, hl, bind, Except.bind, pure, Except.pure] at h
        subst h
        obtain ⟨h1, h2⟩ := hf a p hfa
        obtain ⟨i1, i2⟩ := ih ps hl
        simp [List.mapM_cons, h1, h2, i1, i2, bind, Except.bind, pure, Except.pure]

private theorem mapM_mem {α β : Type} (f : α → Except String β) (P : α → Prop)
    (hf : ∀ a b, f a = .ok b → P a) :
    ∀ (l : List α) (values : List β), l.mapM f = .ok values → ∀ a ∈ l, P a := by
  intro l
  induction l with
  | nil => intro _ _ a ha; cases ha
  | cons a l ih =>
    intro values h b hb
    rw [List.mapM_cons] at h
    cases hfa : f a with
    | error e => simp [hfa, bind, Except.bind] at h
    | ok p =>
      cases hl : l.mapM f with
      | error e => simp [hfa, hl, bind, Except.bind] at h
      | ok ps =>
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hf _ _ hfa
        · exact ih ps hl b hb

private theorem cells_ok (columns : List Column) (row : Row) (values : List (String × String))
    (h : cells columns row = .ok values) :
    (row.toList.mapM (fun kv => identifier kv.1) = .ok (values.map Prod.fst) ∧
      row.toList.mapM (fun kv => PostgresValue.encode kv.2) = .ok (values.map Prod.snd)) ∧
    ∀ kv ∈ row.toList, kv.1 ∈ columns := by
  unfold cells at h
  refine ⟨mapM_split _ _ _ ?_ _ _ h, mapM_mem _ _ ?_ _ _ h⟩
  · rintro ⟨column, value⟩ p hp
    by_cases hc : column ∈ columns
    · cases hi : identifier column with
      | error e => simp [hc, hi, bind, Except.bind] at hp
      | ok q =>
        cases he : PostgresValue.encode value with
        | error e => simp [hc, hi, he, bind, Except.bind] at hp
        | ok s =>
          simp [hc, hi, he, bind, Except.bind, pure, Except.pure] at hp
          subst hp
          exact ⟨rfl, rfl⟩
    · simp [hc, invalid] at hp
  · rintro ⟨column, value⟩ p hp
    by_cases hc : column ∈ columns
    · exact hc
    · simp [hc, invalid] at hp

private theorem zipIdx_map_fst {β γ : Type} (F : (String × β) × Nat → γ)
    (hF : ∀ a b b' i, F ((a, b), i) = F ((a, b'), i)) :
    ∀ (l l' : List (String × β)) (n : Nat), l.map Prod.fst = l'.map Prod.fst →
      (l.zipIdx n).map F = (l'.zipIdx n).map F := by
  intro l
  induction l with
  | nil => intro l' n h; cases l' with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a l ih =>
    intro l' n h
    cases l' with
    | nil => simp at h
    | cons a' l' =>
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := a'
      simp at h
      obtain ⟨rfl, ht⟩ := h
      simp only [List.zipIdx_cons, List.map_cons]
      rw [hF a1 a2 b2 n, ih l' (n + 1) (by simpa using ht)]

private theorem layout_declared (schema : Authz.Schema) (table : Table) (name : String) (columns : List Column)
    (h : layout schema table = .ok (name, columns)) :
    ((table, columns) ∈ schema.tables ∧ table.id ≠ outboxTable ∧ table.id ≠ receivedTable ∧
      table.id ≠ appliedTable) ∧
    ∃ q, identifier table.id = .ok q ∧ name = "\"public\"." ++ q := by
  unfold layout at h
  split at h
  · simp [invalid] at h
  · rename_i hres
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hres
    obtain ⟨⟨⟨_, h1⟩, h2⟩, h3⟩ := hres
    simp only at h
    split at h
    · rename_i t cols hent
      split at h
      · simp [invalid] at h
      · cases hm : List.mapM identifier cols with
        | error e => simp [hm, bind, Except.bind] at h
        | ok qs =>
          cases hi : identifier table.id with
          | error e => simp [hm, hi, bind, Except.bind] at h
          | ok q =>
            simp [hm, hi, bind, Except.bind, pure, Except.pure] at h
            obtain ⟨rfl, rfl⟩ := h
            have hmem : (t, cols) ∈ List.filter (fun entry => entry.fst == table) schema.tables := by
              rw [hent]; exact List.mem_singleton.mpr rfl
            have hf := List.mem_filter.mp hmem
            have ht : t = table := by simpa using hf.2
            subst ht
            exact ⟨⟨hf.1, by simpa using h1, by simpa using h2, by simpa using h3⟩, q, rfl, rfl⟩
    · simp [invalid] at h

/-- Two operations of the same kind on the same table that name the same columns in the same order. Their primary keys
    and their cell values may differ. -/
def sameShape : Operation → Operation → Prop
  | .read t _, .read t' _ => t = t'
  | .delete t _, .delete t' _ => t = t'
  | .insert t _ row, .insert t' _ row' => t = t' ∧ row.toList.map Prod.fst = row'.toList.map Prod.fst
  | .update t _ row, .update t' _ row' => t = t' ∧ row.toList.map Prod.fst = row'.toList.map Prod.fst
  | _, _ => False

private theorem cells_fst_eq (columns : List Column) (row row' : Row) (values values' : List (String × String))
    (h : cells columns row = .ok values) (h' : cells columns row' = .ok values')
    (hs : row.toList.map Prod.fst = row'.toList.map Prod.fst) :
    values.map Prod.fst = values'.map Prod.fst := by
  have a := (cells_ok columns row values h).1.1
  have b := (cells_ok columns row' values' h').1.1
  have e : ∀ (l : List (Column × Cell)), l.mapM (fun kv => identifier kv.1) = (l.map Prod.fst).mapM identifier := by
    intro l; induction l with
    | nil => rfl
    | cons x l ih => simp [List.mapM_cons, ih]
  rw [e] at a b
  rw [hs] at a
  exact Except.ok.inj (a.symm.trans b)

private theorem bind_ok {α β : Type} {x : Except String α} {f : α → Except String β} {b : β}
    (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- The SQL text `operation` generates does not depend on the primary key or on the cell values: two operations of the
    same kind on the same table that name the same columns in the same order (`sameShape`) give the same text. Nothing
    is said about what PostgreSQL does with the text. -/
theorem operation_sql_eq (schema : Authz.Schema) (op op' : Operation) (c c' : Command)
    (hs : sameShape op op') (h : operation schema op = .ok c) (h' : operation schema op' = .ok c') :
    c.sql = c'.sql := by
  unfold operation at h h'
  cases op <;> cases op' <;> simp only [sameShape] at hs <;> simp only [Operation.target] at h h'
  · subst hs
    obtain ⟨p, hl, h⟩ := bind_ok h
    obtain ⟨key, hk, h⟩ := bind_ok h
    obtain ⟨fields, hf, h⟩ := bind_ok h
    obtain ⟨p', hl', h'⟩ := bind_ok h'
    obtain ⟨key', hk', h'⟩ := bind_ok h'
    obtain ⟨fields', hf', h'⟩ := bind_ok h'
    cases hl.symm.trans hl'
    cases hf.symm.trans hf'
    cases h; cases h'; rfl
  · obtain ⟨rfl, hrow⟩ := hs
    obtain ⟨p, hl, h⟩ := bind_ok h
    obtain ⟨key, hk, h⟩ := bind_ok h
    obtain ⟨values, hv, h⟩ := bind_ok h
    obtain ⟨p', hl', h'⟩ := bind_ok h'
    obtain ⟨key', hk', h'⟩ := bind_ok h'
    obtain ⟨values', hv', h'⟩ := bind_ok h'
    cases hl.symm.trans hl'
    have hfst := cells_fst_eq _ _ _ _ _ hv hv' hrow
    cases h; cases h'
    have hz := zipIdx_map_fst (fun x : (String × String) × Nat => "$" ++ toString (x.snd + 2) ++ "::jsonb")
      (fun _ _ _ _ => rfl) values values' 0 hfst
    simp only [hfst, hz]
  · obtain ⟨rfl, hrow⟩ := hs
    obtain ⟨p, hl, h⟩ := bind_ok h
    obtain ⟨key, hk, h⟩ := bind_ok h
    obtain ⟨values, hv, h⟩ := bind_ok h
    obtain ⟨p', hl', h'⟩ := bind_ok h'
    obtain ⟨key', hk', h'⟩ := bind_ok h'
    obtain ⟨values', hv', h'⟩ := bind_ok h'
    cases hl.symm.trans hl'
    have hfst := cells_fst_eq _ _ _ _ _ hv hv' hrow
    split at h
    · cases h
    split at h'
    · cases h'
    cases h; cases h'
    have hz := zipIdx_map_fst
      (fun x : (String × String) × Nat => x.1.fst ++ " = $" ++ toString (x.snd + 2) ++ "::jsonb")
      (fun _ _ _ _ => rfl) values values' 0 hfst
    simp only [hz]
  · subst hs
    obtain ⟨p, hl, h⟩ := bind_ok h
    obtain ⟨key, hk, h⟩ := bind_ok h
    obtain ⟨p', hl', h'⟩ := bind_ok h'
    obtain ⟨key', hk', h'⟩ := bind_ok h'
    cases hl.symm.trans hl'
    cases h; cases h'; rfl

/-- The cells an operation proposes, in the row's order (none for reads and deletes). -/
def proposedCells (op : Operation) : List (Column × Cell) := (op.proposed.map (·.toList)).getD []

/-- The parameters `operation` generates are exactly the primary key followed by the storage format
    (`PostgresValue.encode`) of the proposed cells, in the row's order (the key alone for reads and deletes). -/
theorem operation_parameters (schema : Authz.Schema) (op : Operation) (c : Command)
    (h : operation schema op = .ok c) :
    ∃ stored, (proposedCells op).mapM (fun kv => PostgresValue.encode kv.2) = .ok stored ∧
      c.parameters = #[op.target.eid] ++ stored.toArray := by
  unfold operation at h
  obtain ⟨p, hl, h⟩ := bind_ok h
  obtain ⟨key, hk, h⟩ := bind_ok h
  have hkey : key = op.target.eid := by
    unfold keyParam at hk
    split at hk
    · cases hk
    · exact (Except.ok.inj hk).symm
  subst hkey
  cases op <;> simp only [Operation.target, proposedCells, Operation.proposed, Option.map, Option.getD] at h ⊢
  · obtain ⟨fields, hf, h⟩ := bind_ok h
    cases h
    exact ⟨[], rfl, rfl⟩
  · obtain ⟨values, hv, h⟩ := bind_ok h
    cases h
    exact ⟨_, (cells_ok _ _ _ hv).1.2, rfl⟩
  · obtain ⟨values, hv, h⟩ := bind_ok h
    split at h
    · cases h
    cases h
    exact ⟨_, (cells_ok _ _ _ hv).1.2, rfl⟩
  · cases h
    exact ⟨[], rfl, rfl⟩

/-- A successful `operation` names a declared table that is not one of nyxis's reserved tables, and every column it
    writes is a declared column of that table. -/
theorem operation_declared (schema : Authz.Schema) (op : Operation) (c : Command)
    (h : operation schema op = .ok c) :
    ∃ columns, (op.target.ty, columns) ∈ schema.tables ∧ (∀ kv ∈ proposedCells op, kv.1 ∈ columns) ∧
      op.target.ty.id ≠ outboxTable ∧ op.target.ty.id ≠ receivedTable ∧ op.target.ty.id ≠ appliedTable := by
  unfold operation at h
  obtain ⟨⟨name, columns⟩, hl, h⟩ := bind_ok h
  obtain ⟨key, hk, h⟩ := bind_ok h
  obtain ⟨⟨hmem, h1, h2, h3⟩, _⟩ := layout_declared _ _ _ _ hl
  refine ⟨columns, hmem, ?_, h1, h2, h3⟩
  cases op <;> simp only [proposedCells, Operation.proposed, Option.map, Option.getD] at h ⊢
  · intro kv hkv; cases hkv
  · obtain ⟨values, hv, h⟩ := bind_ok h
    exact (cells_ok _ _ _ hv).2
  · obtain ⟨values, hv, h⟩ := bind_ok h
    exact (cells_ok _ _ _ hv).2
  · intro kv hkv; cases hkv

/-- What of a list filter the SQL text depends on: the column, the comparison, and one of three fixed marks — for an
    equality, whether the constant can be put into storage format; for an ordering, which cast the kind of the constant
    selects. The constant itself is not part of it. -/
def filterClass (f : Filter) : Column × Comparison × Option String :=
  (f.column, f.comparison,
    match f.comparison with
    | .eq =>
      (match PostgresValue.encode f.value with
        | .ok _ => some "::jsonb"
        | .error _ => none)
    | _ =>
      (match f.value with
        | .prim (.int _) | .ext (.decimal _) | .ext (.datetime _) | .ext (.duration _) => some "::numeric"
        | .prim (.bool _) => some "::boolean"
        | .prim (.string _) => some ""
        | _ => none))

private theorem filterSql_class (columns : List Column) (index : Nat) (f g : Filter)
    (c c' : String) (ps ps' : List String) (hc : filterClass f = filterClass g)
    (h : filterSql columns index f = .ok (c, ps)) (h' : filterSql columns index g = .ok (c', ps')) :
    c = c' ∧ ps.length = ps'.length := by
  obtain ⟨col, cmp, v⟩ := f
  obtain ⟨col', cmp', v'⟩ := g
  simp only [filterClass, Prod.mk.injEq] at hc
  obtain ⟨rfl, rfl, hc⟩ := hc
  unfold filterSql at h h'
  simp only at h h'
  by_cases hm : col ∈ columns
  · cases hi : identifier col with
    | error e => simp [hm, hi, bind, Except.bind] at h
    | ok q =>
      cases cmp
      · cases he : PostgresValue.encode v <;> cases he' : PostgresValue.encode v' <;>
          simp [he, he'] at hc <;>
          simp [hm, hi, he, he', bind, Except.bind, pure, Except.pure] at h h' <;>
            (obtain ⟨h1, h2⟩ := h; obtain ⟨h3, h4⟩ := h'; subst_vars; simp)
      all_goals
        rcases v with (_ | _ | _ | _) | _ | _ | (_ | _ | _ | _) <;>
        rcases v' with (_ | _ | _ | _) | _ | _ | (_ | _ | _ | _) <;>
        simp at hc <;>
        simp [hm, hi, invalid, bind, Except.bind, pure, Except.pure] at h h' <;>
        first
        | (obtain ⟨h1, h2⟩ := h; obtain ⟨h3, h4⟩ := h'; subst_vars; simp)
        | (split at h <;> split at h' <;> simp at h h'
           obtain ⟨h1, h2⟩ := h; obtain ⟨h3, h4⟩ := h'; subst_vars; simp)
  · simp [hm, invalid, bind, Except.bind] at h

private theorem foldlM_class
    (step : List String × List String → Filter → Except String (List String × List String))
    (hstep : ∀ cs ps ps' f g r r', filterClass f = filterClass g → ps.length = ps'.length →
      step (cs, ps) f = .ok r → step (cs, ps') g = .ok r' → r.1 = r'.1 ∧ r.2.length = r'.2.length) :
    ∀ (fs fs' : List Filter) cs ps ps' r r', fs.map filterClass = fs'.map filterClass → ps.length = ps'.length →
      fs.foldlM step (cs, ps) = .ok r → fs'.foldlM step (cs, ps') = .ok r' →
      r.1 = r'.1 ∧ r.2.length = r'.2.length := by
  intro fs
  induction fs with
  | nil =>
    intro fs' cs ps ps' r r' hc hp h h'
    cases fs' with
    | nil => cases h; cases h'; exact ⟨rfl, hp⟩
    | cons _ _ => simp at hc
  | cons f fs ih =>
    intro fs' cs ps ps' r r' hc hp h h'
    cases fs' with
    | nil => simp at hc
    | cons g fs' =>
      simp only [List.map_cons, List.cons.injEq] at hc
      rw [List.foldlM_cons] at h h'
      obtain ⟨⟨cs1, ps1⟩, hs, h⟩ := bind_ok h
      obtain ⟨⟨cs1', ps1'⟩, hs', h'⟩ := bind_ok h'
      obtain ⟨e1, e2⟩ := hstep _ _ _ _ _ _ _ hc.1 hp hs hs'
      simp only at e1 e2
      subst e1
      exact ih fs' _ _ _ _ _ hc.2 e2 h h'

/-- The text `selectFiltered` generates does not depend on the filters' constants: two lists of filters with the same
    columns, comparisons and marks (`filterClass`) give the same SQL text for the same table. -/
theorem selectFiltered_sql_eq (schema : Authz.Schema) (table : Table) (filters filters' : List Filter)
    (c c' : Command) (hc : filters.map filterClass = filters'.map filterClass)
    (h : selectFiltered schema table filters = .ok c) (h' : selectFiltered schema table filters' = .ok c') :
    c.sql = c'.sql := by
  unfold selectFiltered at h h'
  obtain ⟨⟨name, columns⟩, hl, h⟩ := bind_ok h
  obtain ⟨fields, hf, h⟩ := bind_ok h
  obtain ⟨⟨conds, params⟩, hfold, h⟩ := bind_ok h
  obtain ⟨p', hl', h'⟩ := bind_ok h'
  obtain ⟨fields', hf', h'⟩ := bind_ok h'
  obtain ⟨⟨conds', params'⟩, hfold', h'⟩ := bind_ok h'
  cases hl.symm.trans hl'
  cases hf.symm.trans hf'
  have key := foldlM_class _ ?_ _ _ _ _ _ _ _ hc rfl hfold hfold'
  · simp only at key
    obtain ⟨rfl, _⟩ := key
    cases h; cases h'; rfl
  · intro cs ps ps' f g r r' hcl hp hs hs'
    obtain ⟨⟨c1, p1⟩, hq, hs⟩ := bind_ok hs
    obtain ⟨⟨c2, p2⟩, hq', hs'⟩ := bind_ok hs'
    rw [hp] at hq
    obtain ⟨rfl, hlen⟩ := filterSql_class _ _ _ _ _ _ _ _ hcl hq hq'
    cases hs; cases hs'
    exact ⟨rfl, by simp [hp, hlen]⟩

private theorem foldlM_mem {σ α : Type} (step : σ → α → Except String σ) (P : α → Prop)
    (hstep : ∀ acc a r, step acc a = .ok r → P a) :
    ∀ (l : List α) (acc r : σ), l.foldlM step acc = .ok r → ∀ a ∈ l, P a := by
  intro l
  induction l with
  | nil => intro _ _ _ a ha; cases ha
  | cons x l ih =>
    intro acc r h a ha
    rw [List.foldlM_cons] at h
    obtain ⟨acc1, hs, h⟩ := bind_ok h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hstep _ _ _ hs
    · exact ih _ _ h a ha

/-- A successful `selectFiltered` names a declared table that is not one of nyxis's reserved tables, and every filter
    names a declared column of that table. -/
theorem selectFiltered_declared (schema : Authz.Schema) (table : Table) (filters : List Filter) (c : Command)
    (h : selectFiltered schema table filters = .ok c) :
    ∃ columns, (table, columns) ∈ schema.tables ∧ (∀ f ∈ filters, f.column ∈ columns) ∧
      table.id ≠ outboxTable ∧ table.id ≠ receivedTable ∧ table.id ≠ appliedTable := by
  unfold selectFiltered at h
  obtain ⟨⟨name, columns⟩, hl, h⟩ := bind_ok h
  obtain ⟨fields, hf, h⟩ := bind_ok h
  obtain ⟨⟨conds, params⟩, hfold, h⟩ := bind_ok h
  obtain ⟨⟨hmem, h1, h2, h3⟩, _⟩ := layout_declared _ _ _ _ hl
  refine ⟨columns, hmem, ?_, h1, h2, h3⟩
  refine foldlM_mem _ (fun f => f.column ∈ columns) ?_ _ _ _ hfold
  rintro ⟨cs, ps⟩ f r hs
  obtain ⟨⟨c1, p1⟩, hq, _⟩ := bind_ok hs
  unfold filterSql at hq
  by_cases hm : f.column ∈ columns
  · exact hm
  · simp [hm, invalid, bind, Except.bind] at hq

/-- The parameters one list filter contributes, written without the generator: an equality gives the storage format of
    its constant (`PostgresValue.encode`), or nothing when the constant cannot be put into storage format (the condition
    is then the constant `false`); an ordering gives the storage-format tag of the constant's kind and then the body
    the stored value is compared with (the integer's decimal text, the boolean's text, or the string itself), and
    nothing
    for a constant of any other kind (`filterSql` refuses one). That
    these two are the tag and the text of the body `PostgresValue.scalarFields` writes for the same constant is
    `filterParameters_stored`, for an `Orderable` constant only (for a string containing NUL `scalarFields` returns
    an error: `PostgresValue.scalarFields_ok_iff`). -/
def filterParameters (f : Filter) : List String :=
  match f.comparison with
  | .eq =>
    (match PostgresValue.encode f.value with
      | .ok stored => [stored]
      | .error _ => [])
  | _ =>
    (match f.value with
      | .prim (.int i) => ["int", toString i.toInt]
      | .ext (.decimal d) => ["decimal", toString d.toInt]
      | .ext (.datetime d) => ["datetime", toString d.val.toInt]
      | .ext (.duration d) => ["duration", toString d.val.toInt]
      | .prim (.bool b) => ["bool", toString b]
      | .prim (.string s) => ["string", s]
      | _ => [])

private theorem filterSql_parameters (columns : List Column) (index : Nat) (f : Filter)
    (c : String) (ps : List String) (h : filterSql columns index f = .ok (c, ps)) :
    ps = filterParameters f := by
  obtain ⟨col, cmp, v⟩ := f
  unfold filterSql at h
  simp only at h
  by_cases hm : col ∈ columns
  · cases hi : identifier col with
    | error e => simp [hm, hi, bind, Except.bind] at h
    | ok q =>
      cases cmp
      · cases he : PostgresValue.encode v <;>
          simp [hm, hi, he, bind, Except.bind, pure, Except.pure] at h <;>
          simp [filterParameters, he, h.2.symm]
      all_goals
        rcases v with (_ | _ | _ | _) | _ | _ | (_ | _ | _ | _) <;>
        simp [hm, hi, invalid, bind, Except.bind, pure, Except.pure] at h <;>
        first
        | (simp [filterParameters, h.2.symm]; done)
        | (split at h <;> simp at h
           simp [filterParameters, h.2.symm])
  · simp [hm, invalid, bind, Except.bind] at h

private theorem foldlM_parameters
    (step : List String × List String → Filter → Except String (List String × List String))
    (hstep : ∀ cs ps f r, step (cs, ps) f = .ok r → r.2 = ps ++ filterParameters f) :
    ∀ (fs : List Filter) cs ps r, fs.foldlM step (cs, ps) = .ok r → r.2 = ps ++ fs.flatMap filterParameters := by
  intro fs
  induction fs with
  | nil => intro cs ps r h; cases h; simp
  | cons f fs ih =>
    intro cs ps r h
    rw [List.foldlM_cons] at h
    obtain ⟨⟨cs1, ps1⟩, hs, h⟩ := bind_ok h
    have e := hstep _ _ _ _ hs
    simp only at e
    subst e
    rw [ih _ _ _ h]
    simp [List.flatMap_cons, List.append_assoc]

/-- The parameters `selectFiltered` generates are exactly the filters' parameters (`filterParameters`) in the filters'
    order, and nothing else: the constants of a list's filters reach PostgreSQL only as these parameters. Nothing is
    said about what PostgreSQL does with them (that the generated condition selects the rows `Db.Filter.matches`
    accepts stays outside). -/
theorem selectFiltered_parameters (schema : Authz.Schema) (table : Table) (filters : List Filter) (c : Command)
    (h : selectFiltered schema table filters = .ok c) :
    c.parameters = (filters.flatMap filterParameters).toArray := by
  unfold selectFiltered at h
  obtain ⟨⟨name, columns⟩, hl, h⟩ := bind_ok h
  obtain ⟨fields, hf, h⟩ := bind_ok h
  obtain ⟨⟨conds, params⟩, hfold, h⟩ := bind_ok h
  have key := foldlM_parameters _ ?_ _ _ _ _ hfold
  · simp only [List.nil_append] at key
    subst key
    cases h
    rfl
  · intro cs ps f r hs
    obtain ⟨⟨c1, p1⟩, hq, hs⟩ := bind_ok hs
    have e := filterSql_parameters _ _ _ _ _ hq
    subst e
    cases hs
    rfl

/-- The text of the commands of the reserved tables and of `describeNamespace` that take values is fixed: the service name and the notification ID, the
    version and the applied sources, and the namespace are in the parameters only. -/
theorem recordReceived_sql_eq (service eventId service' eventId' : String) :
    (recordReceived service eventId).sql = (recordReceived service' eventId').sql ∧
      (recordReceived service eventId).parameters = #[service, eventId] := ⟨rfl, rfl⟩

theorem recordApplied_sql_eq (version version' : Nat) (schema policies schema' policies' : String) :
    (recordApplied version schema policies).sql = (recordApplied version' schema' policies').sql ∧
      (recordApplied version schema policies).parameters = #[toString version, schema, policies] := ⟨rfl, rfl⟩

theorem describeNamespace_sql_eq (ns ns' : String) :
    (describeNamespace ns).sql = (describeNamespace ns').sql ∧ (describeNamespace ns).parameters = #[ns] :=
  ⟨rfl, rfl⟩

/-! ## Quoting of identifiers

`readQuoted` is the rule for the inside of a quoted identifier written as a Lean function: it is this file's reading of
PostgreSQL's lexer, not PostgreSQL. The theorems say that the text `identifier` writes is read back by that rule as the
name it was given and nothing more. That PostgreSQL follows the rule stays outside. -/

/-- The reading of the characters after an opening `"`: two `"` in a row are one `"` of the name, a single `"` ends
    the identifier, any other character is itself. Returns the name and the characters after the closing `"`, or `none`
    when the identifier is not closed. -/
def readQuoted : List Char → Option (List Char × List Char)
  | [] => none
  | [c] => if c = '"' then some ([], []) else none
  | c :: d :: ds =>
    if c = '"' then
      if d = '"' then (readQuoted ds).map (fun r => ('"' :: r.1, r.2)) else some ([], d :: ds)
    else (readQuoted (d :: ds)).map (fun r => (c :: r.1, r.2))

/-- What `quoteChars` wrote, followed by the closing `"`, is read back as exactly the name, and the reading stops at
    that closing `"` — whatever the name's characters are — provided the text that follows does not start with `"`. -/
theorem quoteChars_read (name rest : List Char) (hrest : rest.head? ≠ some '"') :
    readQuoted (quoteChars name ++ '"' :: rest) = some (name, rest) := by
  induction name with
  | nil =>
    cases rest with
    | nil => simp [quoteChars, readQuoted]
    | cons d ds =>
      have hd : d ≠ '"' := by simpa using hrest
      simp [quoteChars, readQuoted, hd]
  | cons c cs ih =>
    by_cases hc : c = '"'
    · subst hc
      simp [quoteChars, readQuoted, ih]
    · have hne : quoteChars cs ++ '"' :: rest ≠ [] := by simp
      obtain ⟨d, ds, hds⟩ := List.exists_cons_of_ne_nil hne
      simp only [quoteChars, hc, ite_false, List.cons_append]
      rw [hds, readQuoted]
      simp only [hc, ite_false]
      rw [← hds, ih]
      rfl

/-- The characters of `quoted s`: an opening `"`, `quoteChars` of the name, a closing `"`. -/
theorem quoted_toList (s : String) : (quoted s).toList = '"' :: (quoteChars s.toList ++ ['"']) := by
  simp [quoted, String.toList_append, String.toList_ofList]

/-- `quoted s`, followed by any text that does not start with `"`, is read after its opening `"` as the name `s` and
    that text. -/
theorem quoted_read (s : String) (rest : List Char) (hrest : rest.head? ≠ some '"') :
    ∃ body, (quoted s).toList ++ rest = '"' :: body ∧ readQuoted body = some (s.toList, rest) := by
  refine ⟨quoteChars s.toList ++ '"' :: rest, ?_, quoteChars_read _ _ hrest⟩
  simp [quoted_toList]

/-- The actual `identifier`: when it accepts a name, the name is not empty, has no NUL and is at most 63 bytes, and the
    text is `quoted` of that name. -/
theorem identifier_quoted (s q : String) (h : identifier s = .ok q) :
    q = quoted s ∧ s.isEmpty = false ∧ s.contains '\x00' = false ∧ s.utf8ByteSize ≤ 63 := by
  unfold identifier at h
  split at h
  · simp [invalid] at h
  · rename_i hc
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, decide_eq_true_eq, Nat.not_lt] at hc
    cases h
    exact ⟨rfl, hc.1.1, hc.1.2, hc.2⟩

/-! ## The text of the provisioning and migration statements

The generators of DDL, of the table lock and of the whole-table read take no row values. The theorems below give the
whole text each of them returns, for the actual functions: fixed keywords, the table as `qualified` (the fixed
`"public".` and `quoted` of the table's name) and each column as `quoted` of its name, for a table that is a declared,
non-reserved entry of the schema (`Declared`). The only premise is the successful result. What PostgreSQL does with the
text is outside them. -/

/-- The name a generator writes for a table of the sources: the fixed qualifier `"public".` and `quoted` of the table's
    name. -/
def qualified (table : Table) : String := "\"public\"." ++ quoted table.id

/-- `table` is an entry of the schema's tables with the column list `columns`, and is none of nyxis's reserved
    tables. -/
def Declared (schema : Authz.Schema) (table : Table) (columns : List Column) : Prop :=
  (table, columns) ∈ schema.tables ∧ table.id ≠ outboxTable ∧ table.id ≠ receivedTable ∧ table.id ≠ appliedTable

/-- The two statements `foreignKeys` writes for one reference: the foreign key from the generated column to the
    referenced primary key, and the index on the generated column, each with its expected command tag. -/
def referenceStatements (r : Reference) : List (Command × String) :=
  [ (⟨"ALTER TABLE " ++ qualified r.table ++ " ADD CONSTRAINT " ++ quoted (r.table.id ++ "_" ++ r.column ++ "_fkey") ++
        " FOREIGN KEY (" ++ quoted (refColumn r.column) ++ ") REFERENCES " ++ qualified r.target ++
        " (" ++ keySql ++ ") ON DELETE RESTRICT", #[]⟩, "ALTER TABLE")
  , (⟨"CREATE INDEX " ++ quoted (r.table.id ++ "_" ++ r.column ++ "_ref_idx") ++ " ON " ++ qualified r.table ++ " (" ++
        quoted (refColumn r.column) ++ ")", #[]⟩, "CREATE INDEX") ]

private theorem layout_qualified (schema : Authz.Schema) (table : Table) (name : String) (columns : List Column)
    (h : layout schema table = .ok (name, columns)) :
    name = qualified table ∧ Declared schema table columns := by
  obtain ⟨hd, q, hq, rfl⟩ := layout_declared schema table name columns h
  rw [(identifier_quoted _ _ hq).1]
  exact ⟨rfl, hd⟩

private theorem mapM_eq_map {α β : Type} (f : α → Except String β) (g : α → β) :
    ∀ (l : List α) (bs : List β), (∀ a ∈ l, ∀ b, f a = .ok b → b = g a) → l.mapM f = .ok bs → bs = l.map g := by
  intro l
  induction l with
  | nil =>
    intro bs _ h
    simp [pure, Except.pure] at h
    subst h
    rfl
  | cons a l ih =>
    intro bs hf h
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := bind_ok h
    obtain ⟨rest, hr, h⟩ := bind_ok h
    cases h
    rw [hf a (List.mem_cons_self ..) b hb, ih rest (fun x hx => hf x (List.mem_cons_of_mem _ hx)) hr]
    rfl

private theorem mapM_spec {α β : Type} (f : α → Except String β) (g : α → β) (P : α → Prop)
    (l : List α) (bs : List β) (hf : ∀ a ∈ l, ∀ b, f a = .ok b → b = g a ∧ P a) (h : l.mapM f = .ok bs) :
    bs = l.map g ∧ ∀ a ∈ l, P a := by
  refine ⟨mapM_eq_map f g l bs (fun a ha b hb => (hf a ha b hb).1) h, ?_⟩
  induction l generalizing bs with
  | nil => intro a ha; cases ha
  | cons a l ih =>
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := bind_ok h
    obtain ⟨rest, hr, h⟩ := bind_ok h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (hf _ (List.mem_cons_self ..) b hb).2
    · exact ih rest (fun y hy => hf y (List.mem_cons_of_mem _ hy)) hr x hx

private theorem quotedColumns (columns : List Column) (qs : List String)
    (h : columns.mapM identifier = .ok qs) : qs = columns.map quoted :=
  mapM_eq_map _ _ _ _ (fun a _ b hb => (identifier_quoted a b hb).1) h

/-- The text of `addColumn`: `ALTER TABLE <table> ADD COLUMN <column> jsonb`, for a declared column of a declared
    table. -/
theorem addColumn_text (schema : Authz.Schema) (table : Table) (column : Column) (c : Command)
    (h : addColumn schema table column = .ok c) :
    c = ⟨"ALTER TABLE " ++ qualified table ++ " ADD COLUMN " ++ quoted column ++ " jsonb", #[]⟩ ∧
      ∃ columns, Declared schema table columns ∧ column ∈ columns := by
  unfold addColumn at h
  obtain ⟨⟨name, columns⟩, hl, h⟩ := bind_ok h
  obtain ⟨rfl, hd⟩ := layout_qualified _ _ _ _ hl
  dsimp only at h
  split at h
  · simp [invalid] at h
  · rename_i hc
    obtain ⟨q, hq, h⟩ := bind_ok h
    cases h
    rw [(identifier_quoted _ _ hq).1]
    exact ⟨rfl, columns, hd, by simpa using hc⟩

/-- The text of `addColumnWithDefault`: `ADD COLUMN … jsonb DEFAULT` with the stored default between the fixed
    dollar-quote tags, then `ALTER COLUMN … DROP DEFAULT` of the same column. The stored default has no NUL and is not
    one for which the tag would occur before the closing tag (`closesEarly`, `addColumnWithDefault_closes`). -/
theorem addColumnWithDefault_text (schema : Authz.Schema) (table : Table) (column : Column) (stored : String)
    (l : List (Command × String)) (h : addColumnWithDefault schema table column stored = .ok l) :
    l = [ (⟨"ALTER TABLE " ++ qualified table ++ " ADD COLUMN " ++ quoted column ++ " jsonb DEFAULT $nyxis$" ++ stored ++
              "$nyxis$::jsonb", #[]⟩, "ALTER TABLE")
        , (⟨"ALTER TABLE " ++ qualified table ++ " ALTER COLUMN " ++ quoted column ++ " DROP DEFAULT", #[]⟩,
              "ALTER TABLE") ] ∧
      (∃ columns, Declared schema table columns ∧ column ∈ columns) ∧
      stored.contains '\x00' = false ∧ closesEarly stored = false := by
  unfold addColumnWithDefault at h
  obtain ⟨⟨name, columns⟩, hl, h⟩ := bind_ok h
  obtain ⟨rfl, hd⟩ := layout_qualified _ _ _ _ hl
  dsimp only at h
  split at h
  · simp [invalid] at h
  · rename_i hc
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
    obtain ⟨q, hq, h⟩ := bind_ok h
    cases h
    rw [(identifier_quoted _ _ hq).1]
    exact ⟨rfl, ⟨columns, hd, by simpa using hc.1.1⟩, hc.1.2, hc.2⟩

/-- The text of `dropColumn`: `ALTER TABLE <table> DROP COLUMN <column>`, for a declared column of a declared table of
    the schema it is given (migration gives it the old sources). -/
theorem dropColumn_text (schema : Authz.Schema) (table : Table) (column : Column) (c : Command)
    (h : dropColumn schema table column = .ok c) :
    c = ⟨"ALTER TABLE " ++ qualified table ++ " DROP COLUMN " ++ quoted column, #[]⟩ ∧
      ∃ columns, Declared schema table columns ∧ column ∈ columns := by
  unfold dropColumn at h
  obtain ⟨⟨name, columns⟩, hl, h⟩ := bind_ok h
  obtain ⟨rfl, hd⟩ := layout_qualified _ _ _ _ hl
  dsimp only at h
  split at h
  · simp [invalid] at h
  · rename_i hc
    obtain ⟨q, hq, h⟩ := bind_ok h
    cases h
    rw [(identifier_quoted _ _ hq).1]
    exact ⟨rfl, columns, hd, by simpa using hc⟩

/-- The text of `dropTables`: one `DROP TABLE` of the given tables in the given order, without `CASCADE`; the list is
    not empty and every table in it is a declared table of the schema it is given. -/
theorem dropTables_text (schema : Authz.Schema) (tables : List Table) (c : Command)
    (h : dropTables schema tables = .ok c) :
    c = ⟨"DROP TABLE " ++ String.intercalate ", " (tables.map qualified), #[]⟩ ∧ tables ≠ [] ∧
      ∀ t ∈ tables, ∃ columns, Declared schema t columns := by
  unfold dropTables at h
  split at h
  · simp [invalid] at h
  · rename_i hc
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
    obtain ⟨names, hn, h⟩ := bind_ok h
    cases h
    have hq : ∀ t ∈ tables, ∀ b, ((·.1) <$> layout schema t) = .ok b →
        b = qualified t ∧ ∃ columns, Declared schema t columns := by
      intro t _ b hb
      cases hlt : layout schema t with
      | error e => rw [hlt] at hb; cases hb
      | ok p =>
        obtain ⟨name, columns⟩ := p
        rw [hlt] at hb
        cases hb
        obtain ⟨rfl, hd⟩ := layout_qualified _ _ _ _ hlt
        exact ⟨rfl, columns, hd⟩
    rw [mapM_eq_map _ qualified _ _ (fun t ht b hb => (hq t ht b hb).1) hn]
    refine ⟨rfl, by simpa using hc.1, ?_⟩
    exact mapM_mem _ (fun t => ∃ columns, Declared schema t columns)
      (fun t b hb => by
        cases hlt : layout schema t with
        | error e => rw [hlt] at hb; cases hb
        | ok p => exact ⟨p.2, (layout_qualified _ _ p.1 p.2 hlt).2⟩) _ _ hn

/-- The text of `lockShare`: `LOCK TABLE <table> IN SHARE MODE`, for a declared table. -/
theorem lockShare_text (schema : Authz.Schema) (table : Table) (c : Command)
    (h : lockShare schema table = .ok c) :
    c = ⟨"LOCK TABLE " ++ qualified table ++ " IN SHARE MODE", #[]⟩ ∧ ∃ columns, Declared schema table columns := by
  unfold lockShare at h
  obtain ⟨⟨name, columns⟩, hl, h⟩ := bind_ok h
  obtain ⟨rfl, hd⟩ := layout_qualified _ _ _ _ hl
  cases h
  exact ⟨rfl, columns, hd⟩

/-- The text of `addUnique`: `ALTER TABLE <table> ADD UNIQUE (<columns>)` with the declaration's columns in its order;
    the list is not empty and every column in it is a declared column of the declared table. -/
theorem addUnique_text (schema : Authz.Schema) (unique : Unique) (c : Command)
    (h : addUnique schema unique = .ok c) :
    c = ⟨"ALTER TABLE " ++ qualified unique.table ++ " ADD UNIQUE (" ++
          String.intercalate ", " (unique.columns.map quoted) ++ ")", #[]⟩ ∧
      unique.columns ≠ [] ∧ ∃ columns, Declared schema unique.table columns ∧ ∀ x ∈ unique.columns, x ∈ columns := by
  unfold addUnique at h
  obtain ⟨⟨name, columns⟩, hl, h⟩ := bind_ok h
  obtain ⟨rfl, hd⟩ := layout_qualified _ _ _ _ hl
  dsimp only at h
  split at h
  · simp [invalid] at h
  · rename_i hc
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
    obtain ⟨cols, hcols, h⟩ := bind_ok h
    cases h
    rw [mapM_eq_map _ quoted _ _ (fun x _ b hb => by
      split at hb
      · simp [invalid] at hb
      · exact (identifier_quoted _ _ hb).1) hcols]
    refine ⟨rfl, by simpa using hc.1, columns, hd, ?_⟩
    exact mapM_mem _ (· ∈ columns) (fun x b hb => by
      split at hb
      · simp [invalid] at hb
      · rename_i hx; simpa using hx) _ _ hcols

/-- The text of `selectTable`: `SELECT` of the primary-key column and then the table's declared columns in the schema's
    order, `FROM` the declared table, with no condition and no parameter. -/
theorem selectTable_text (schema : Authz.Schema) (table : Table) (c : Command)
    (h : selectTable schema table = .ok c) :
    ∃ columns, Declared schema table columns ∧
      c = ⟨"SELECT " ++ String.intercalate ", " ("\"_nyxis_id\"" :: columns.map quoted) ++ " FROM " ++
            qualified table, #[]⟩ := by
  unfold selectTable at h
  obtain ⟨⟨name, columns⟩, hl, h⟩ := bind_ok h
  obtain ⟨rfl, hd⟩ := layout_qualified _ _ _ _ hl
  dsimp only at h
  obtain ⟨fields, hf, h⟩ := bind_ok h
  cases h
  rw [quotedColumns _ _ hf]
  exact ⟨columns, hd, rfl⟩

/-- The text of `createTable`: `CREATE TABLE <table> (…)` whose items are, in this order, the primary-key column, each
    declared column as `jsonb`, for each reference declared on this table the generated column holding the referenced
    ID, and for each uniqueness declaration on this table `UNIQUE (<columns>)`. -/
theorem createTable_text (schema : Authz.Schema) (table : Table) (c : Command)
    (h : createTable schema table = .ok c) :
    ∃ columns, Declared schema table columns ∧
      c = ⟨"CREATE TABLE " ++ qualified table ++ " (" ++ String.intercalate ", " (
            (keySql ++ " text COLLATE \"C\" PRIMARY KEY") :: columns.map (fun x => quoted x ++ " jsonb") ++
            (schema.constraints.references.filter (·.table == table)).map (fun r =>
              quoted (refColumn r.column) ++ " text COLLATE \"C\" GENERATED ALWAYS AS (" ++ quoted r.column ++
                " ->> 3) STORED") ++
            (schema.constraints.uniques.filter (·.table == table)).map (fun u =>
              "UNIQUE (" ++ String.intercalate ", " (u.columns.map quoted) ++ ")")) ++ ")", #[]⟩ := by
  unfold createTable at h
  obtain ⟨⟨name, columns⟩, hl, h⟩ := bind_ok h
  obtain ⟨rfl, hd⟩ := layout_qualified _ _ _ _ hl
  dsimp only at h
  obtain ⟨fields, hf, h⟩ := bind_ok h
  obtain ⟨refs, hr, h⟩ := bind_ok h
  obtain ⟨uniques, hu, h⟩ := bind_ok h
  cases h
  rw [mapM_eq_map _ (fun x => quoted x ++ " jsonb") _ _ (fun x _ b hb => by
      obtain ⟨q, hq, hb⟩ := bind_ok hb
      cases hb
      rw [(identifier_quoted _ _ hq).1]) hf,
    mapM_eq_map _ (fun r : Reference => quoted (refColumn r.column) ++ " text COLLATE \"C\" GENERATED ALWAYS AS (" ++
        quoted r.column ++ " ->> 3) STORED") _ _ (fun r _ b hb => by
      split at hb
      · simp [invalid] at hb
      · obtain ⟨q, hq, hb⟩ := bind_ok hb
        obtain ⟨q', hq', hb⟩ := bind_ok hb
        cases hb
        rw [(identifier_quoted _ _ hq).1, (identifier_quoted _ _ hq').1]) hr,
    mapM_eq_map _ (fun u : Unique => "UNIQUE (" ++ String.intercalate ", " (u.columns.map quoted) ++ ")") _ _
      (fun u _ b hb => by
      split at hb
      · simp [invalid] at hb
      · obtain ⟨cols, hcols, hb⟩ := bind_ok hb
        cases hb
        rw [mapM_eq_map _ quoted _ _ (fun x _ b hb => by
          split at hb
          · simp [invalid] at hb
          · exact (identifier_quoted _ _ hb).1) hcols]
        rfl) hu]
  exact ⟨columns, hd, rfl⟩

/-- The text of `foreignKeys`: for each reference of the schema, in the schema's order, the two statements of
    `referenceStatements`. -/
theorem foreignKeys_text (schema : Authz.Schema) (l : List (Command × String))
    (h : foreignKeys schema = .ok l) :
    l = (schema.constraints.references.map referenceStatements).flatten ∧
      ∀ r ∈ schema.constraints.references, (∃ columns, Declared schema r.table columns ∧ r.column ∈ columns) ∧
        ∃ columns, Declared schema r.target columns := by
  unfold foreignKeys at h
  obtain ⟨commands, hc, h⟩ := bind_ok h
  cases h
  suffices key : commands = schema.constraints.references.map referenceStatements ∧
      ∀ r ∈ schema.constraints.references, (∃ columns, Declared schema r.table columns ∧ r.column ∈ columns) ∧
        ∃ columns, Declared schema r.target columns by
    rw [key.1]
    exact ⟨rfl, key.2⟩
  refine mapM_spec _ referenceStatements _ _ _ (fun r _ b hb => ?_) hc
  obtain ⟨⟨name, columns⟩, hl, hb⟩ := bind_ok hb
  obtain ⟨rfl, hd⟩ := layout_qualified _ _ _ _ hl
  dsimp only at hb
  obtain ⟨⟨target, tcolumns⟩, hl', hb⟩ := bind_ok hb
  obtain ⟨rfl, hd'⟩ := layout_qualified _ _ _ _ hl'
  dsimp only at hb
  split at hb
  · simp [invalid] at hb
  · rename_i hcol
    obtain ⟨q1, hq1, hb⟩ := bind_ok hb
    obtain ⟨q2, hq2, hb⟩ := bind_ok hb
    obtain ⟨q3, hq3, hb⟩ := bind_ok hb
    cases hb
    rw [(identifier_quoted _ _ hq1).1, (identifier_quoted _ _ hq2).1, (identifier_quoted _ _ hq3).1]
    exact ⟨rfl, ⟨columns, hd, by simpa using hcol⟩, tcolumns, hd'⟩

/-! ## The names written, and the whole text of the statements of the request path

`Accepted` is what the private `identifier` checks of a name before it writes it. The `_names` theorems say, for each
actual provisioning / migration generator, that every name from the schema, and every name generated from one, that
its statement writes passed those checks (the fixed `"public"` and `"_nyxis_id"` are literals and do not go through
`identifier`). `operation_text` and `selectFiltered_text` give the whole text the two generators of the request path
return, with every table and column written as `quoted` of a name that passed the checks. The only premise of each is
the successful result. What PostgreSQL does with the text is outside them. -/

/-- What `identifier` checks of a name before writing it: the name is not empty, has no NUL, and is at most 63 bytes
    (PostgreSQL would truncate a longer one). -/
def Accepted (s : String) : Prop := s.isEmpty = false ∧ s.contains '\x00' = false ∧ s.utf8ByteSize ≤ 63

/-- The actual `identifier` accepts a name exactly when the name passes the three checks (`Accepted`), and what it
    returns is then `quoted` of the name. -/
theorem identifier_ok_iff (s q : String) : identifier s = .ok q ↔ q = quoted s ∧ Accepted s := by
  constructor
  · intro h
    exact identifier_quoted s q h
  · rintro ⟨rfl, h1, h2, h3⟩
    unfold identifier
    have h4 : ¬ (s.utf8ByteSize > 63) := Nat.not_lt.mpr h3
    simp [h1, h2, h4]

private theorem layout_accepted (schema : Authz.Schema) (table : Table) (name : String) (columns : List Column)
    (h : layout schema table = .ok (name, columns)) :
    Accepted table.id ∧ (∀ x ∈ columns, Accepted x) ∧
      ∀ columns', (table, columns') ∈ schema.tables → columns' = columns := by
  obtain ⟨_, q, hq, _⟩ := layout_declared schema table name columns h
  refine ⟨(identifier_quoted _ _ hq).2, ?_⟩
  unfold layout at h
  split at h
  · simp [invalid] at h
  · simp only at h
    split at h
    · rename_i t cols hent
      split at h
      · simp [invalid] at h
      · cases hm : List.mapM identifier cols with
        | error e => simp [hm, bind, Except.bind] at h
        | ok qs =>
          cases hi : identifier table.id with
          | error e => simp [hm, hi, bind, Except.bind] at h
          | ok q' =>
            simp [hm, hi, bind, Except.bind, pure, Except.pure] at h
            obtain ⟨_, rfl⟩ := h
            refine ⟨mapM_mem identifier Accepted (fun a b hb => (identifier_quoted a b hb).2) _ _ hm, ?_⟩
            intro columns' hmem
            have hf : (table, columns') ∈ List.filter (fun entry => entry.fst == table) schema.tables :=
              List.mem_filter.mpr ⟨hmem, by simp⟩
            rw [hent] at hf
            have he := List.mem_singleton.mp hf
            exact (Prod.mk.inj he).2
    · simp [invalid] at h

/-- The names `addColumn` writes: the table's name and the column passed `identifier`'s checks. -/
theorem addColumn_names (schema : Authz.Schema) (table : Table) (column : Column) (c : Command)
    (h : addColumn schema table column = .ok c) : Accepted table.id ∧ Accepted column := by
  unfold addColumn at h
  obtain ⟨⟨name, columns⟩, hl, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · simp [invalid] at h
  · obtain ⟨q, hq, h⟩ := bind_ok h
    exact ⟨(layout_accepted _ _ _ _ hl).1, (identifier_quoted _ _ hq).2⟩

/-- The names `addColumnWithDefault` writes: the table's name and the column passed `identifier`'s checks. -/
theorem addColumnWithDefault_names (schema : Authz.Schema) (table : Table) (column : Column) (stored : String)
    (l : List (Command × String)) (h : addColumnWithDefault schema table column stored = .ok l) :
    Accepted table.id ∧ Accepted column := by
  unfold addColumnWithDefault at h
  obtain ⟨⟨name, columns⟩, hl, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · simp [invalid] at h
  · obtain ⟨q, hq, h⟩ := bind_ok h
    exact ⟨(layout_accepted _ _ _ _ hl).1, (identifier_quoted _ _ hq).2⟩

/-- The names `dropColumn` writes: the table's name and the column passed `identifier`'s checks. -/
theorem dropColumn_names (schema : Authz.Schema) (table : Table) (column : Column) (c : Command)
    (h : dropColumn schema table column = .ok c) : Accepted table.id ∧ Accepted column := by
  unfold dropColumn at h
  obtain ⟨⟨name, columns⟩, hl, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · simp [invalid] at h
  · obtain ⟨q, hq, h⟩ := bind_ok h
    exact ⟨(layout_accepted _ _ _ _ hl).1, (identifier_quoted _ _ hq).2⟩

/-- The names `dropTables` writes: the name of every table of the list passed `identifier`'s checks. -/
theorem dropTables_names (schema : Authz.Schema) (tables : List Table) (c : Command)
    (h : dropTables schema tables = .ok c) : ∀ t ∈ tables, Accepted t.id := by
  unfold dropTables at h
  split at h
  · simp [invalid] at h
  · obtain ⟨names, hn, h⟩ := bind_ok h
    exact mapM_mem _ (fun t => Accepted t.id)
      (fun t b hb => by
        cases hlt : layout schema t with
        | error e => rw [hlt] at hb; cases hb
        | ok p => exact (layout_accepted _ _ p.1 p.2 hlt).1) _ _ hn

/-- The name `lockShare` writes: the table's name passed `identifier`'s checks. -/
theorem lockShare_names (schema : Authz.Schema) (table : Table) (c : Command)
    (h : lockShare schema table = .ok c) : Accepted table.id := by
  unfold lockShare at h
  obtain ⟨⟨name, columns⟩, hl, h⟩ := bind_ok h
  exact (layout_accepted _ _ _ _ hl).1

/-- The names `addUnique` writes: the table's name and every column of the declaration passed `identifier`'s checks. -/
theorem addUnique_names (schema : Authz.Schema) (unique : Unique) (c : Command)
    (h : addUnique schema unique = .ok c) : Accepted unique.table.id ∧ ∀ x ∈ unique.columns, Accepted x := by
  unfold addUnique at h
  obtain ⟨⟨name, columns⟩, hl, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · simp [invalid] at h
  · obtain ⟨cols, hcols, h⟩ := bind_ok h
    refine ⟨(layout_accepted _ _ _ _ hl).1, ?_⟩
    exact mapM_mem _ Accepted (fun x b hb => by
      split at hb
      · simp [invalid] at hb
      · exact (identifier_quoted _ _ hb).2) _ _ hcols

/-- The names `selectTable` writes: the table's name passed `identifier`'s checks, and so did every column of the
    table's entry in the schema (the columns `selectTable_text` writes). -/
theorem selectTable_names (schema : Authz.Schema) (table : Table) (c : Command)
    (h : selectTable schema table = .ok c) :
    Accepted table.id ∧ ∀ columns, Declared schema table columns → ∀ x ∈ columns, Accepted x := by
  unfold selectTable at h
  obtain ⟨⟨name, columns⟩, hl, h⟩ := bind_ok h
  obtain ⟨ht, hc, hu⟩ := layout_accepted _ _ _ _ hl
  refine ⟨ht, ?_⟩
  intro columns' hd
  rw [hu columns' hd.1]
  exact hc

/-- The names `createTable` writes: the table's name, every column of the table's entry in the schema, for each
    reference declared on the table its column and the generated column's name (`refColumn`), and every column of each
    uniqueness declaration on the table passed `identifier`'s checks. -/
theorem createTable_names (schema : Authz.Schema) (table : Table) (c : Command)
    (h : createTable schema table = .ok c) :
    Accepted table.id ∧ (∀ columns, Declared schema table columns → ∀ x ∈ columns, Accepted x) ∧
      (∀ r ∈ schema.constraints.references.filter (·.table == table),
        Accepted (refColumn r.column) ∧ Accepted r.column) ∧
      ∀ u ∈ schema.constraints.uniques.filter (·.table == table), ∀ x ∈ u.columns, Accepted x := by
  unfold createTable at h
  obtain ⟨⟨name, columns⟩, hl, h⟩ := bind_ok h
  obtain ⟨ht, hc, hu⟩ := layout_accepted _ _ _ _ hl
  dsimp only at h
  obtain ⟨fields, hf, h⟩ := bind_ok h
  obtain ⟨refs, hr, h⟩ := bind_ok h
  obtain ⟨uniques, hq, h⟩ := bind_ok h
  refine ⟨ht, ?_, ?_, ?_⟩
  · intro columns' hd
    rw [hu columns' hd.1]
    exact hc
  · exact mapM_mem _ (fun r : Reference => Accepted (refColumn r.column) ∧ Accepted r.column) (fun r b hb => by
      split at hb
      · simp [invalid] at hb
      · obtain ⟨q, hq, hb⟩ := bind_ok hb
        obtain ⟨q', hq', hb⟩ := bind_ok hb
        exact ⟨(identifier_quoted _ _ hq).2, (identifier_quoted _ _ hq').2⟩) _ _ hr
  · exact mapM_mem _ (fun u : Unique => ∀ x ∈ u.columns, Accepted x) (fun u b hb => by
      split at hb
      · simp [invalid] at hb
      · obtain ⟨cols, hcols, hb⟩ := bind_ok hb
        exact mapM_mem _ Accepted (fun x b hb => by
          split at hb
          · simp [invalid] at hb
          · exact (identifier_quoted _ _ hb).2) _ _ hcols) _ _ hq

/-- The names `foreignKeys` writes: for every reference of the schema, the names of both tables, the constraint's name,
    the index's name and the generated column's name (`refColumn`) passed `identifier`'s checks. -/
theorem foreignKeys_names (schema : Authz.Schema) (l : List (Command × String))
    (h : foreignKeys schema = .ok l) :
    ∀ r ∈ schema.constraints.references, Accepted r.table.id ∧ Accepted r.target.id ∧
      Accepted (r.table.id ++ "_" ++ r.column ++ "_fkey") ∧ Accepted (r.table.id ++ "_" ++ r.column ++ "_ref_idx") ∧
      Accepted (refColumn r.column) := by
  unfold foreignKeys at h
  obtain ⟨commands, hc, h⟩ := bind_ok h
  refine mapM_mem _ (fun r : Reference => Accepted r.table.id ∧ Accepted r.target.id ∧
      Accepted (r.table.id ++ "_" ++ r.column ++ "_fkey") ∧ Accepted (r.table.id ++ "_" ++ r.column ++ "_ref_idx") ∧
      Accepted (refColumn r.column)) (fun r b hb => ?_) _ _ hc
  obtain ⟨⟨name, columns⟩, hl, hb⟩ := bind_ok hb
  dsimp only at hb
  obtain ⟨⟨target, tcolumns⟩, hl', hb⟩ := bind_ok hb
  dsimp only at hb
  split at hb
  · simp [invalid] at hb
  · obtain ⟨q1, hq1, hb⟩ := bind_ok hb
    obtain ⟨q2, hq2, hb⟩ := bind_ok hb
    obtain ⟨q3, hq3, hb⟩ := bind_ok hb
    exact ⟨(layout_accepted _ _ _ _ hl).1, (layout_accepted _ _ _ _ hl').1, (identifier_quoted _ _ hq1).2,
      (identifier_quoted _ _ hq2).2, (identifier_quoted _ _ hq3).2⟩

/-- The condition on the primary-key column that the statements for one row end with: the text
    ` WHERE "_nyxis_id" = $1::text`. -/
def keyCondition : String := " WHERE " ++ "\"_nyxis_id\"" ++ " = $1::text"

/-- The whole text of the statement for one operation, written without the generator. `columns` is the column list of
    the target table's entry in the schema. A read selects the primary-key column and then the declared columns in the
    schema's order; an insert names the primary-key column and then the row's columns in the row's order, with the
    placeholders `$1::text`, `$2::jsonb`, `$3::jsonb`, …; an update assigns the row's columns in the row's order to
    `$2::jsonb`, `$3::jsonb`, …. Reads, updates and deletes end with `keyCondition`; an insert ends with
    `ON CONFLICT ("_nyxis_id") DO NOTHING`. -/
def operationText (columns : List Column) : Operation → String
  | .read t _ =>
    "SELECT " ++ String.intercalate ", " ("\"_nyxis_id\"" :: columns.map quoted) ++ " FROM " ++ qualified t ++
      keyCondition
  | .delete t _ => "DELETE FROM " ++ qualified t ++ keyCondition
  | .insert t _ row =>
    "INSERT INTO " ++ qualified t ++ " (" ++
      String.intercalate ", " ("\"_nyxis_id\"" :: row.toList.map (fun kv => quoted kv.1)) ++ ") VALUES (" ++
      String.intercalate ", " ("$1::text" :: row.toList.zipIdx.map (fun x => "$" ++ toString (x.2 + 2) ++ "::jsonb")) ++
      ") ON CONFLICT (" ++ "\"_nyxis_id\"" ++ ") DO NOTHING"
  | .update t _ row =>
    "UPDATE " ++ qualified t ++ " SET " ++
      String.intercalate ", "
        (row.toList.zipIdx.map (fun x => quoted x.1.1 ++ " = $" ++ toString (x.2 + 2) ++ "::jsonb")) ++
      keyCondition

private theorem zipIdx_map_quoted {β γ δ : Type} (F : String → Nat → δ) :
    ∀ (l : List (String × β)) (l' : List (String × γ)) (n : Nat),
      l.map Prod.fst = l'.map (fun kv => quoted kv.1) →
      (l.zipIdx n).map (fun x => F x.1.1 x.2) = (l'.zipIdx n).map (fun x => F (quoted x.1.1) x.2) := by
  intro l
  induction l with
  | nil => intro l' n h; cases l' with
    | nil => rfl
    | cons _ _ => simp at h
  | cons _ l ih =>
    intro l' n h
    cases l' with
    | nil => simp at h
    | cons _ l' =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.zipIdx_cons, List.map_cons]
      rw [h.1, ih l' (n + 1) h.2]

private theorem cells_quoted (columns : List Column) (row : Row) (values : List (String × String))
    (h : cells columns row = .ok values) :
    values.map Prod.fst = row.toList.map (fun kv => quoted kv.1) :=
  mapM_eq_map (fun kv : Column × Cell => identifier kv.1) (fun kv => quoted kv.1) _ _
    (fun _ _ _ hb => (identifier_quoted _ _ hb).1) (cells_ok columns row values h).1.1

/-- The whole text of a successful `operation` is `operationText` of the target table's column list: the target table
    is a declared, non-reserved entry of the schema with that column list, the table's name and every column of the
    list passed `identifier`'s checks, every column the operation proposes is in the list, and an update proposes at
    least one column. -/
theorem operation_text (schema : Authz.Schema) (op : Operation) (c : Command)
    (h : operation schema op = .ok c) :
    ∃ columns, Declared schema op.target.ty columns ∧ c.sql = operationText columns op ∧
      Accepted op.target.ty.id ∧ (∀ x ∈ columns, Accepted x) ∧ (∀ kv ∈ proposedCells op, kv.1 ∈ columns) ∧
      ∀ t k row, op = .update t k row → row.toList ≠ [] := by
  have hdecl := operation_declared schema op c h
  unfold operation at h
  obtain ⟨⟨name, columns⟩, hl, h⟩ := bind_ok h
  obtain ⟨key, hk, h⟩ := bind_ok h
  obtain ⟨rfl, hd⟩ := layout_qualified _ _ _ _ hl
  obtain ⟨ht, hc, hu⟩ := layout_accepted _ _ _ _ hl
  obtain ⟨columns', hmem, hprop, _⟩ := hdecl
  rw [hu columns' hmem] at hprop
  refine ⟨columns, hd, ?_, ht, hc, hprop, ?_⟩
  · cases op <;> simp only [Operation.target] at h ⊢
    · obtain ⟨fields, hf, h⟩ := bind_ok h
      cases h
      rw [quotedColumns _ _ hf]
      rfl
    · obtain ⟨values, hv, h⟩ := bind_ok h
      cases h
      have hq := cells_quoted _ _ _ hv
      have hz := zipIdx_map_quoted (β := String) (γ := Cell) (fun _ i => "$" ++ toString (i + 2) ++ "::jsonb")
        values _ 0 hq
      simp only [operationText]
      rw [← hq, ← hz]
      rfl
    · obtain ⟨values, hv, h⟩ := bind_ok h
      split at h
      · cases h
      cases h
      have hq := cells_quoted _ _ _ hv
      have hz := zipIdx_map_quoted (β := String) (γ := Cell)
        (fun s i => s ++ " = $" ++ toString (i + 2) ++ "::jsonb") values _ 0 hq
      simp only [operationText]
      rw [← hz]
      rfl
    · cases h
      rfl
  · rintro t k row rfl
    simp only [Operation.target] at h
    obtain ⟨values, hv, h⟩ := bind_ok h
    split at h
    · cases h
    · rename_i hne
      have hq := cells_quoted _ _ _ hv
      intro hnil
      rw [hnil] at hq
      cases values with
      | nil => simp at hne
      | cons _ _ => simp at hq

/-- The condition one list filter contributes, written without the generator, for a filter whose first parameter has
    the number `index`. An equality whose constant can be put into storage format compares the column with
    `$index::jsonb`; one whose constant cannot is the constant `false`. An ordering is a `CASE` on the stored tag
    (`column->>0 = $index::text`) that compares the stored body (`column->>1`) with the parameter `index + 1` — both
    cast to `numeric` for integers, decimals, datetimes and durations, to `boolean` for booleans, and for any other
    constant the body under `COLLATE "C"` with the parameter as `text` (the actual generator rejects every other
    constant except a string) — and whose `ELSE` is `false`. -/
def filterCondition (index : Nat) (f : Filter) : String :=
  match f.comparison with
  | .eq =>
    (match PostgresValue.encode f.value with
      | .ok _ => quoted f.column ++ " = $" ++ toString index ++ "::jsonb"
      | .error _ => "false")
  | comparison =>
    let op := match comparison with
      | .lt => "<"
      | .le => "<="
      | .gt => ">"
      | .ge => ">="
      | .eq => "="
    let cast : String := match f.value with
      | .prim (.int _) | .ext (.decimal _) | .ext (.datetime _) | .ext (.duration _) => "::numeric"
      | .prim (.bool _) => "::boolean"
      | _ => ""
    let body := quoted f.column ++ "->>1"
    let (lhs, rhs) :=
      if cast.isEmpty then ("(" ++ body ++ ") COLLATE \"C\"", "$" ++ toString (index + 1) ++ "::text")
      else ("(" ++ body ++ ")" ++ cast, "$" ++ toString (index + 1) ++ cast)
    "CASE WHEN " ++ quoted f.column ++ "->>0 = $" ++ toString index ++ "::text THEN " ++
      lhs ++ " " ++ op ++ " " ++ rhs ++ " ELSE false END"

/-- The conditions of a list of filters in the filters' order, when `count` parameters come before them: each filter's
    first parameter has the number that follows the parameters of the filters before it (`filterParameters`). -/
def filterConditions : Nat → List Filter → List String
  | _, [] => []
  | count, f :: fs => filterCondition (count + 1) f :: filterConditions (count + (filterParameters f).length) fs

private theorem filterSql_condition (columns : List Column) (index : Nat) (f : Filter)
    (c : String) (ps : List String) (h : filterSql columns index f = .ok (c, ps)) :
    c = filterCondition index f ∧ Accepted f.column := by
  obtain ⟨col, cmp, v⟩ := f
  unfold filterSql at h
  simp only at h
  by_cases hm : col ∈ columns
  · cases hi : identifier col with
    | error e => simp [hm, hi, bind, Except.bind] at h
    | ok q =>
      obtain ⟨rfl, ha⟩ := identifier_quoted _ _ hi
      refine ⟨?_, ha⟩
      cases cmp
      · cases he : PostgresValue.encode v <;>
          simp [hm, hi, he, bind, Except.bind, pure, Except.pure] at h <;>
          simp [filterCondition, he, h.1.symm]
      all_goals
        rcases v with (_ | _ | _ | _) | _ | _ | (_ | _ | _ | _) <;>
        simp [hm, hi, invalid, bind, Except.bind, pure, Except.pure] at h <;>
        first
        | (simp [filterCondition, h.1.symm]; done)
        | (split at h <;> simp at h
           simp [filterCondition, h.1.symm])
  · simp [hm, invalid, bind, Except.bind] at h

private theorem foldlM_conditions
    (step : List String × List String → Filter → Except String (List String × List String))
    (hstep : ∀ cs ps f r, step (cs, ps) f = .ok r →
      r = (cs ++ [filterCondition (ps.length + 1) f], ps ++ filterParameters f)) :
    ∀ (fs : List Filter) cs ps r, fs.foldlM step (cs, ps) = .ok r → r.1 = cs ++ filterConditions ps.length fs := by
  intro fs
  induction fs with
  | nil => intro cs ps r h; cases h; simp [filterConditions]
  | cons f fs ih =>
    intro cs ps r h
    rw [List.foldlM_cons] at h
    obtain ⟨r1, hs, h⟩ := bind_ok h
    have e := hstep _ _ _ _ hs
    subst e
    rw [ih _ _ _ h]
    simp [filterConditions, List.length_append, List.append_assoc]

/-- The whole text of a successful `selectFiltered`: `SELECT` of the primary-key column and then the table's declared
    columns in the schema's order, `FROM` the table, and — when there is a filter — ` WHERE ` and the filters'
    conditions (`filterConditions`, numbered from the first parameter) joined by ` AND `. The table is a declared,
    non-reserved entry of the schema, its name and every column of its list passed `identifier`'s checks, and every
    filter names a column of the list. -/
theorem selectFiltered_text (schema : Authz.Schema) (table : Table) (filters : List Filter) (c : Command)
    (h : selectFiltered schema table filters = .ok c) :
    ∃ columns, Declared schema table columns ∧
      c.sql = "SELECT " ++ String.intercalate ", " ("\"_nyxis_id\"" :: columns.map quoted) ++ " FROM " ++
        qualified table ++
        (if filters.isEmpty then "" else " WHERE " ++ " AND ".intercalate (filterConditions 0 filters)) ∧
      Accepted table.id ∧ (∀ x ∈ columns, Accepted x) ∧ ∀ f ∈ filters, f.column ∈ columns := by
  have hdecl := selectFiltered_declared schema table filters c h
  unfold selectFiltered at h
  obtain ⟨⟨name, columns⟩, hl, h⟩ := bind_ok h
  obtain ⟨fields, hf, h⟩ := bind_ok h
  obtain ⟨⟨conds, params⟩, hfold, h⟩ := bind_ok h
  obtain ⟨rfl, hd⟩ := layout_qualified _ _ _ _ hl
  obtain ⟨ht, hc, hu⟩ := layout_accepted _ _ _ _ hl
  obtain ⟨columns', hmem, hfilters, _⟩ := hdecl
  rw [hu columns' hmem] at hfilters
  refine ⟨columns, hd, ?_, ht, hc, hfilters⟩
  have key := foldlM_conditions _ ?_ _ _ _ _ hfold
  · simp only [List.nil_append, List.length_nil] at key
    subst key
    cases h
    rw [quotedColumns _ _ hf]
    cases filters with
    | nil => rfl
    | cons f fs => simp [filterConditions, join, keySql]
  · intro cs ps f r hs
    obtain ⟨⟨c1, p1⟩, hq, hs⟩ := bind_ok hs
    have e := filterSql_parameters _ _ _ _ _ hq
    have e' := (filterSql_condition _ _ _ _ _ hq).1
    subst e
    subst e'
    cases hs
    rfl

/-! ## When the generators succeed

The theorems above take a successful result as their premise. The `_ok_iff` theorems below state, for each actual
generator, exactly when it returns a result, and that the result is then the stated text and parameters: the table
passes the checks of the private `layout` (`Writable`), and each generator's own conditions hold. Every other input is
refused; the text of the refusal is not stated. What PostgreSQL does with the text is outside them. -/

/-- What the private `layout` checks of a table before any generator writes it: the table's type has no namespace and is
    none of nyxis's reserved tables; the schema has exactly one entry for it, with the column list `columns`; no column
    is the primary-key column's name; no column is listed twice; and every column and the table's name pass
    `identifier`'s checks (`Accepted`). -/
def Writable (schema : Authz.Schema) (table : Table) (columns : List Column) : Prop :=
  table.path = [] ∧ table.id ≠ outboxTable ∧ table.id ≠ receivedTable ∧ table.id ≠ appliedTable ∧
    schema.tables.filter (fun entry => entry.1 == table) = [(table, columns)] ∧
    "_nyxis_id" ∉ columns ∧ columns.eraseDups = columns ∧ (∀ x ∈ columns, Accepted x) ∧ Accepted table.id

private theorem mapM_ok {α β : Type} (f : α → Except String β) (g : α → β) :
    ∀ (l : List α), (∀ a ∈ l, f a = .ok (g a)) → l.mapM f = .ok (l.map g) := by
  intro l
  induction l with
  | nil => intro _; simp [pure, Except.pure]
  | cons a l ih =>
    intro h
    rw [List.mapM_cons, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

private theorem ok_bind {α β : Type} (a : α) (f : α → Except String β) : (Except.ok a >>= f) = f a := rfl

private theorem identifier_accepted (s : String) (h : Accepted s) : identifier s = .ok (quoted s) :=
  (identifier_ok_iff s _).mpr ⟨rfl, h⟩

/-- The actual private `layout` returns a name and a column list exactly when the table passes its checks with that
    column list (`Writable`), and the name is then `qualified` of the table. -/
theorem layout_ok_iff (schema : Authz.Schema) (table : Table) (name : String) (columns : List Column) :
    layout schema table = .ok (name, columns) ↔ name = qualified table ∧ Writable schema table columns := by
  constructor
  · intro h
    obtain ⟨rfl, hd⟩ := layout_qualified _ _ _ _ h
    obtain ⟨ht, hc, _⟩ := layout_accepted _ _ _ _ h
    refine ⟨rfl, ?_⟩
    unfold layout at h
    split at h
    · simp [invalid] at h
    · rename_i hres
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hres
      obtain ⟨⟨⟨h0, _⟩, _⟩, _⟩ := hres
      simp only at h
      split at h
      · rename_i t cols hent
        split at h
        · simp [invalid] at h
        · rename_i hcols
          simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hcols
          cases hm : List.mapM identifier cols with
          | error e => simp [hm, bind, Except.bind] at h
          | ok qs =>
            cases hi : identifier table.id with
            | error e => simp [hm, hi, bind, Except.bind] at h
            | ok q' =>
              simp [hm, hi, bind, Except.bind, pure, Except.pure] at h
              obtain ⟨_, rfl⟩ := h
              have hmem : (t, cols) ∈ List.filter (fun entry => entry.fst == table) schema.tables := by
                rw [hent]; exact List.mem_singleton.mpr rfl
              have ht' : t = table := by simpa using (List.mem_filter.mp hmem).2
              subst ht'
              exact ⟨by simpa using h0, hd.2.1, hd.2.2.1, hd.2.2.2, hent, by simpa [keyColumn] using hcols.1,
                by simpa using hcols.2, hc, ht⟩
      · simp [invalid] at h
  · rintro ⟨rfl, hp, h1, h2, h3, hent, hk, hdup, hc, ht⟩
    have hm := mapM_ok identifier quoted columns (fun x hx => identifier_accepted x (hc x hx))
    have hi := identifier_accepted _ ht
    unfold layout
    simp only [hent]
    simp [hp, h1, h2, h3, hk, hdup, hm, hi, keyColumn, qualified, bind, Except.bind, pure, Except.pure]

/-- The actual `lockShare` returns a result exactly for a table that passes `layout`'s checks, and the result is then
    the stated text with no parameter. -/
theorem lockShare_ok_iff (schema : Authz.Schema) (table : Table) (c : Command) :
    lockShare schema table = .ok c ↔
      c = ⟨"LOCK TABLE " ++ qualified table ++ " IN SHARE MODE", #[]⟩ ∧ ∃ columns, Writable schema table columns := by
  constructor
  · intro h
    refine ⟨(lockShare_text _ _ _ h).1, ?_⟩
    unfold lockShare at h
    obtain ⟨⟨name, columns⟩, hl, h⟩ := bind_ok h
    exact ⟨columns, ((layout_ok_iff _ _ _ _).mp hl).2⟩
  · rintro ⟨rfl, columns, hw⟩
    have hl := (layout_ok_iff schema table _ columns).mpr ⟨rfl, hw⟩
    simp [lockShare, hl, bind, Except.bind, pure, Except.pure]

/-- The actual `selectTable` returns a result exactly for a table that passes `layout`'s checks, and the result is then
    the stated text, over the table's column list, with no parameter. -/
theorem selectTable_ok_iff (schema : Authz.Schema) (table : Table) (c : Command) :
    selectTable schema table = .ok c ↔ ∃ columns, Writable schema table columns ∧
      c = ⟨"SELECT " ++ String.intercalate ", " ("\"_nyxis_id\"" :: columns.map quoted) ++ " FROM " ++
            qualified table, #[]⟩ := by
  constructor
  · intro h
    unfold selectTable at h
    obtain ⟨⟨name, columns⟩, hl, h⟩ := bind_ok h
    obtain ⟨rfl, hw⟩ := (layout_ok_iff _ _ _ _).mp hl
    dsimp only at h
    obtain ⟨fields, hf, h⟩ := bind_ok h
    cases h
    rw [quotedColumns _ _ hf]
    exact ⟨columns, hw, rfl⟩
  · rintro ⟨columns, hw, rfl⟩
    have hl := (layout_ok_iff schema table _ columns).mpr ⟨rfl, hw⟩
    have hm := mapM_ok identifier quoted columns (fun x hx => identifier_accepted x (hw.2.2.2.2.2.2.2.1 x hx))
    simp [selectTable, hl, hm, join, keySql, bind, Except.bind, pure, Except.pure]

/-- The actual `addColumn` returns a result exactly for a column of the column list of a table that passes `layout`'s
    checks, and the result is then the stated text with no parameter. -/
theorem addColumn_ok_iff (schema : Authz.Schema) (table : Table) (column : Column) (c : Command) :
    addColumn schema table column = .ok c ↔
      c = ⟨"ALTER TABLE " ++ qualified table ++ " ADD COLUMN " ++ quoted column ++ " jsonb", #[]⟩ ∧
        ∃ columns, Writable schema table columns ∧ column ∈ columns := by
  constructor
  · intro h
    refine ⟨(addColumn_text _ _ _ _ h).1, ?_⟩
    unfold addColumn at h
    obtain ⟨⟨name, columns⟩, hl, h⟩ := bind_ok h
    dsimp only at h
    split at h
    · simp [invalid] at h
    · rename_i hc
      exact ⟨columns, ((layout_ok_iff _ _ _ _).mp hl).2, by simpa using hc⟩
  · rintro ⟨rfl, columns, hw, hc⟩
    have hl := (layout_ok_iff schema table _ columns).mpr ⟨rfl, hw⟩
    have hi := identifier_accepted column (hw.2.2.2.2.2.2.2.1 column hc)
    simp [addColumn, hl, hc, hi, bind, Except.bind, pure, Except.pure]

/-- The actual `dropColumn` returns a result exactly for a column of the column list of a table that passes `layout`'s
    checks, and the result is then the stated text with no parameter. -/
theorem dropColumn_ok_iff (schema : Authz.Schema) (table : Table) (column : Column) (c : Command) :
    dropColumn schema table column = .ok c ↔
      c = ⟨"ALTER TABLE " ++ qualified table ++ " DROP COLUMN " ++ quoted column, #[]⟩ ∧
        ∃ columns, Writable schema table columns ∧ column ∈ columns := by
  constructor
  · intro h
    refine ⟨(dropColumn_text _ _ _ _ h).1, ?_⟩
    unfold dropColumn at h
    obtain ⟨⟨name, columns⟩, hl, h⟩ := bind_ok h
    dsimp only at h
    split at h
    · simp [invalid] at h
    · rename_i hc
      exact ⟨columns, ((layout_ok_iff _ _ _ _).mp hl).2, by simpa using hc⟩
  · rintro ⟨rfl, columns, hw, hc⟩
    have hl := (layout_ok_iff schema table _ columns).mpr ⟨rfl, hw⟩
    have hi := identifier_accepted column (hw.2.2.2.2.2.2.2.1 column hc)
    simp [dropColumn, hl, hc, hi, bind, Except.bind, pure, Except.pure]

/-- The actual `addColumnWithDefault` returns a result exactly for a column of the column list of a table that passes
    `layout`'s checks and a stored default that has no NUL and for which `closesEarly` is false, and the result is
    then the two stated statements. -/
theorem addColumnWithDefault_ok_iff (schema : Authz.Schema) (table : Table) (column : Column) (stored : String)
    (l : List (Command × String)) :
    addColumnWithDefault schema table column stored = .ok l ↔
      l = [ (⟨"ALTER TABLE " ++ qualified table ++ " ADD COLUMN " ++ quoted column ++ " jsonb DEFAULT $nyxis$" ++
                stored ++ "$nyxis$::jsonb", #[]⟩, "ALTER TABLE")
          , (⟨"ALTER TABLE " ++ qualified table ++ " ALTER COLUMN " ++ quoted column ++ " DROP DEFAULT", #[]⟩,
                "ALTER TABLE") ] ∧
        (∃ columns, Writable schema table columns ∧ column ∈ columns) ∧
        stored.contains '\x00' = false ∧ closesEarly stored = false := by
  constructor
  · intro h
    obtain ⟨ht, _, h0, hs⟩ := addColumnWithDefault_text _ _ _ _ _ h
    refine ⟨ht, ?_, h0, hs⟩
    unfold addColumnWithDefault at h
    obtain ⟨⟨name, columns⟩, hl, h⟩ := bind_ok h
    dsimp only at h
    split at h
    · simp [invalid] at h
    · rename_i hc
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
      exact ⟨columns, ((layout_ok_iff _ _ _ _).mp hl).2, by simpa using hc.1.1⟩
  · rintro ⟨rfl, ⟨columns, hw, hc⟩, h0, hs⟩
    have hl := (layout_ok_iff schema table _ columns).mpr ⟨rfl, hw⟩
    have hi := identifier_accepted column (hw.2.2.2.2.2.2.2.1 column hc)
    simp [addColumnWithDefault, hl, hc, hi, h0, hs, bind, Except.bind, pure, Except.pure]

/-- The actual `dropTables` returns a result exactly for a non-empty list without repetition of tables that each pass
    `layout`'s checks, and the result is then the stated text with no parameter. -/
theorem dropTables_ok_iff (schema : Authz.Schema) (tables : List Table) (c : Command) :
    dropTables schema tables = .ok c ↔
      c = ⟨"DROP TABLE " ++ String.intercalate ", " (tables.map qualified), #[]⟩ ∧ tables ≠ [] ∧
        tables.eraseDups = tables ∧ ∀ t ∈ tables, ∃ columns, Writable schema t columns := by
  constructor
  · intro h
    obtain ⟨ht, hne, _⟩ := dropTables_text _ _ _ h
    refine ⟨ht, hne, ?_⟩
    unfold dropTables at h
    split at h
    · simp [invalid] at h
    · rename_i hc
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
      obtain ⟨names, hn, h⟩ := bind_ok h
      refine ⟨by simpa using hc.2, ?_⟩
      exact mapM_mem _ (fun t => ∃ columns, Writable schema t columns)
        (fun t b hb => by
          cases hlt : layout schema t with
          | error e => rw [hlt] at hb; cases hb
          | ok p => exact ⟨p.2, ((layout_ok_iff _ _ p.1 p.2).mp hlt).2⟩) _ _ hn
  · rintro ⟨rfl, hne, hdup, hw⟩
    have hm := mapM_ok (fun t => (·.1) <$> layout schema t) qualified tables (fun t ht => by
      obtain ⟨columns, hwt⟩ := hw t ht
      rw [(layout_ok_iff schema t _ columns).mpr ⟨rfl, hwt⟩]
      rfl)
    simp [dropTables, hne, hdup, hm, join, bind, Except.bind, pure, Except.pure]

/-- The actual `addUnique` returns a result exactly for a non-empty list without repetition of columns that are all in
    the column list of a table that passes `layout`'s checks, and the result is then the stated text with no
    parameter. -/
theorem addUnique_ok_iff (schema : Authz.Schema) (unique : Unique) (c : Command) :
    addUnique schema unique = .ok c ↔
      c = ⟨"ALTER TABLE " ++ qualified unique.table ++ " ADD UNIQUE (" ++
            String.intercalate ", " (unique.columns.map quoted) ++ ")", #[]⟩ ∧
        unique.columns ≠ [] ∧ unique.columns.eraseDups = unique.columns ∧
        ∃ columns, Writable schema unique.table columns ∧ ∀ x ∈ unique.columns, x ∈ columns := by
  constructor
  · intro h
    obtain ⟨ht, hne, _⟩ := addUnique_text _ _ _ h
    refine ⟨ht, hne, ?_⟩
    unfold addUnique at h
    obtain ⟨⟨name, columns⟩, hl, h⟩ := bind_ok h
    dsimp only at h
    split at h
    · simp [invalid] at h
    · rename_i hc
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
      obtain ⟨cols, hcols, h⟩ := bind_ok h
      refine ⟨by simpa using hc.2, columns, ((layout_ok_iff _ _ _ _).mp hl).2, ?_⟩
      exact mapM_mem _ (· ∈ columns) (fun x b hb => by
        split at hb
        · simp [invalid] at hb
        · rename_i hx; simpa using hx) _ _ hcols
  · rintro ⟨rfl, hne, hdup, columns, hw, hsub⟩
    have hl := (layout_ok_iff schema unique.table _ columns).mpr ⟨rfl, hw⟩
    have hm := mapM_ok (fun c => if c ∈ columns then identifier c else invalid) quoted unique.columns
      (fun x hx => by
        simp only [hsub x hx, ↓reduceIte]
        exact identifier_accepted x (hw.2.2.2.2.2.2.2.1 x (hsub x hx)))
    simp [addUnique, hl, hne, hdup, hm, join, bind, Except.bind, pure, Except.pure]

/-- The actual `createTable` returns a result exactly when the table passes `layout`'s checks, every reference declared
    on it names a column of its column list whose generated column's name (`refColumn`) passes `identifier`'s checks,
    and every uniqueness declaration on it is a non-empty list without repetition of columns of the list; the result is
    then the stated text with no parameter. -/
theorem createTable_ok_iff (schema : Authz.Schema) (table : Table) (c : Command) :
    createTable schema table = .ok c ↔ ∃ columns, Writable schema table columns ∧
      (∀ r ∈ schema.constraints.references.filter (·.table == table),
        r.column ∈ columns ∧ Accepted (refColumn r.column)) ∧
      (∀ u ∈ schema.constraints.uniques.filter (·.table == table),
        u.columns ≠ [] ∧ u.columns.eraseDups = u.columns ∧ ∀ x ∈ u.columns, x ∈ columns) ∧
      c = ⟨"CREATE TABLE " ++ qualified table ++ " (" ++ String.intercalate ", " (
            (keySql ++ " text COLLATE \"C\" PRIMARY KEY") :: columns.map (fun x => quoted x ++ " jsonb") ++
            (schema.constraints.references.filter (·.table == table)).map (fun r =>
              quoted (refColumn r.column) ++ " text COLLATE \"C\" GENERATED ALWAYS AS (" ++ quoted r.column ++
                " ->> 3) STORED") ++
            (schema.constraints.uniques.filter (·.table == table)).map (fun u =>
              "UNIQUE (" ++ String.intercalate ", " (u.columns.map quoted) ++ ")")) ++ ")", #[]⟩ := by
  constructor
  · intro h
    obtain ⟨columns', hd', htext⟩ := createTable_text _ _ _ h
    unfold createTable at h
    obtain ⟨⟨name, columns⟩, hl, h⟩ := bind_ok h
    obtain ⟨_, _, hu⟩ := layout_accepted _ _ _ _ hl
    obtain rfl := hu columns' hd'.1
    dsimp only at h
    obtain ⟨fields, hf, h⟩ := bind_ok h
    obtain ⟨refs, hr, h⟩ := bind_ok h
    obtain ⟨uniques, hq, h⟩ := bind_ok h
    refine ⟨columns', ((layout_ok_iff _ _ _ _).mp hl).2, ?_, ?_, htext⟩
    · exact mapM_mem _ (fun r : Reference => r.column ∈ columns' ∧ Accepted (refColumn r.column)) (fun r b hb => by
        split at hb
        · simp [invalid] at hb
        · rename_i hx
          obtain ⟨q, hq, hb⟩ := bind_ok hb
          exact ⟨by simpa using hx, (identifier_quoted _ _ hq).2⟩) _ _ hr
    · exact mapM_mem _ (fun u : Unique => u.columns ≠ [] ∧ u.columns.eraseDups = u.columns ∧
          ∀ x ∈ u.columns, x ∈ columns') (fun u b hb => by
        split at hb
        · simp [invalid] at hb
        · rename_i hx
          simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hx
          obtain ⟨cols, hcols, hb⟩ := bind_ok hb
          exact ⟨by simpa using hx.1, by simpa using hx.2, mapM_mem _ (· ∈ columns') (fun x b hb => by
            split at hb
            · simp [invalid] at hb
            · rename_i hx; simpa using hx) _ _ hcols⟩) _ _ hq
  · rintro ⟨columns, hw, hrefs, huniques, rfl⟩
    have hl := (layout_ok_iff schema table _ columns).mpr ⟨rfl, hw⟩
    have hacc := hw.2.2.2.2.2.2.2.1
    have hf := mapM_ok (fun c => do return (← identifier c) ++ " jsonb") (fun x => quoted x ++ " jsonb") columns
      (fun x hx => by rw [identifier_accepted x (hacc x hx)]; rfl)
    have hr := mapM_ok (fun r : Reference => do
        if !columns.contains r.column then invalid else
        return (← identifier (refColumn r.column)) ++ " text COLLATE \"C\" GENERATED ALWAYS AS (" ++
          (← identifier r.column) ++ " ->> 3) STORED")
      (fun r => quoted (refColumn r.column) ++ " text COLLATE \"C\" GENERATED ALWAYS AS (" ++ quoted r.column ++
        " ->> 3) STORED") _ (fun r hx => by
        obtain ⟨hin, ha⟩ := hrefs r hx
        have hin' : (!columns.contains r.column) = false := by simpa using hin
        simp only [hin', Bool.false_eq_true, ↓reduceIte]
        rw [identifier_accepted _ ha, identifier_accepted _ (hacc _ hin)]
        rfl)
    have hu := mapM_ok (fun u : Unique => do
        if u.columns.isEmpty || u.columns.eraseDups != u.columns then invalid else
        let cols ← u.columns.mapM fun c => if !columns.contains c then invalid else identifier c
        return "UNIQUE (" ++ join cols ++ ")")
      (fun u => "UNIQUE (" ++ String.intercalate ", " (u.columns.map quoted) ++ ")") _ (fun u hx => by
        obtain ⟨hne, hdup, hsub⟩ := huniques u hx
        have hm := mapM_ok (fun c => if c ∈ columns then identifier c else invalid) quoted u.columns
          (fun x hx => by
            simp only [hsub x hx, ↓reduceIte]
            exact identifier_accepted x (hacc x (hsub x hx)))
        simp [hne, hdup, hm, join, bind, Except.bind, pure, Except.pure])
    unfold createTable
    rw [hl, ok_bind]
    dsimp only
    rw [hf, hr, hu]
    rfl

/-- The actual `foreignKeys` returns a result exactly when, for every reference of the schema, both tables pass
    `layout`'s checks, the column is in the referencing table's column list, and the constraint's name, the index's
    name and the generated column's name (`refColumn`) pass `identifier`'s checks; the result is then the two
    statements of `referenceStatements` for each reference, in the schema's order. -/
theorem foreignKeys_ok_iff (schema : Authz.Schema) (l : List (Command × String)) :
    foreignKeys schema = .ok l ↔
      l = (schema.constraints.references.map referenceStatements).flatten ∧
        ∀ r ∈ schema.constraints.references, (∃ columns, Writable schema r.table columns ∧ r.column ∈ columns) ∧
          (∃ columns, Writable schema r.target columns) ∧
          Accepted (r.table.id ++ "_" ++ r.column ++ "_fkey") ∧ Accepted (r.table.id ++ "_" ++ r.column ++ "_ref_idx") ∧
          Accepted (refColumn r.column) := by
  constructor
  · intro h
    refine ⟨(foreignKeys_text _ _ h).1, ?_⟩
    unfold foreignKeys at h
    obtain ⟨commands, hc, h⟩ := bind_ok h
    refine mapM_mem _ (fun r : Reference => (∃ columns, Writable schema r.table columns ∧ r.column ∈ columns) ∧
      (∃ columns, Writable schema r.target columns) ∧
      Accepted (r.table.id ++ "_" ++ r.column ++ "_fkey") ∧ Accepted (r.table.id ++ "_" ++ r.column ++ "_ref_idx") ∧
      Accepted (refColumn r.column)) (fun r b hb => ?_) _ _ hc
    obtain ⟨⟨name, columns⟩, hl, hb⟩ := bind_ok hb
    dsimp only at hb
    obtain ⟨⟨target, tcolumns⟩, hl', hb⟩ := bind_ok hb
    dsimp only at hb
    split at hb
    · simp [invalid] at hb
    · rename_i hcol
      obtain ⟨q1, hq1, hb⟩ := bind_ok hb
      obtain ⟨q2, hq2, hb⟩ := bind_ok hb
      obtain ⟨q3, hq3, hb⟩ := bind_ok hb
      exact ⟨⟨columns, ((layout_ok_iff _ _ _ _).mp hl).2, by simpa using hcol⟩,
        ⟨tcolumns, ((layout_ok_iff _ _ _ _).mp hl').2⟩, (identifier_quoted _ _ hq1).2,
        (identifier_quoted _ _ hq2).2, (identifier_quoted _ _ hq3).2⟩
  · rintro ⟨rfl, hall⟩
    unfold foreignKeys
    rw [mapM_ok _ referenceStatements _ (fun r hr => by
      obtain ⟨⟨columns, hw, hin⟩, ⟨tcolumns, hw'⟩, h1, h2, h3⟩ := hall r hr
      have hin' : (!columns.contains r.column) = false := by simpa using hin
      rw [(layout_ok_iff schema r.table _ columns).mpr ⟨rfl, hw⟩, ok_bind]
      dsimp only
      rw [(layout_ok_iff schema r.target _ tcolumns).mpr ⟨rfl, hw'⟩, ok_bind]
      simp only [hin', Bool.false_eq_true, ↓reduceIte]
      rw [identifier_accepted _ h1, identifier_accepted _ h2, identifier_accepted _ h3]
      rfl)]
    rfl

/-- The constants an ordering comparison is generated for: an integer, a decimal, a datetime, a duration, a boolean, or
    a string without NUL. An ordering on any other constant (an entity reference, a set, a record, an IP address, a
    string containing NUL) is refused. -/
def Orderable : Cell → Prop
  | .prim (.int _) | .ext (.decimal _) | .ext (.datetime _) | .ext (.duration _) | .prim (.bool _) => True
  | .prim (.string s) => s.contains '\x00' = false
  | _ => False

/-- The two parameters of an ordering filter on an `Orderable` constant, against the storage format of the same
    value: the first is the tag the real `PostgresValue.scalarFields` writes first for the constant, and the second is
    the text of the body it writes second — the string itself where the body is a JSON string (an integer's, a
    decimal's, a datetime's or a duration's decimal text, or a string constant; which kind gives which body is
    `PostgresValue.scalarFields_ordered`, not this statement), `toString` of the boolean where it is a JSON boolean.
    `PostgresValue.encode` returns, for the constant, the text `Json.compress` prints for that two-element array.
    Nothing is said about what PostgreSQL reads from a stored text with `->>0` and `->>1`, nor about how it
    compares. -/
theorem filterParameters_stored (f : Filter) (hc : f.comparison ≠ .eq) (ho : Orderable f.value) :
    ∃ (tag text : String) (body : Json),
      PostgresValue.scalarFields f.value = .ok #[.str tag, body] ∧
      PostgresValue.encode f.value = .ok (Json.arr #[.str tag, body]).compress ∧
      filterParameters f = [tag, text] ∧
      (body = .str text ∨ ∃ b : Bool, body = .bool b ∧ text = toString b) := by
  obtain ⟨col, cmp, v⟩ := f
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := PostgresValue.scalarFields_ordered
  have enc : ∀ fs, PostgresValue.scalarFields v = .ok fs → (∀ s, v ≠ .set s) → (∀ m, v ≠ .record m) →
      PostgresValue.encode v = .ok (Json.arr fs).compress := by
    intro fs hfs hs hm
    unfold PostgresValue.encode PostgresValue.fields
    cases v with
    | set s => exact absurd rfl (hs s)
    | record m => exact absurd rfl (hm m)
    | prim p => simp only [hfs]; rfl
    | ext x => simp only [hfs]; rfl
  have hne : cmp ≠ .eq := hc
  rcases v with (b | i | s | u) | s | m | (d | ip | dt | du)
  · exact ⟨"bool", toString b, .bool b, h5 b, enc _ (h5 b) (by simp) (by simp),
      by cases cmp <;> first | exact absurd rfl hne | rfl, .inr ⟨b, rfl, rfl⟩⟩
  · exact ⟨"int", toString i.toInt, _, h1 i, enc _ (h1 i) (by simp) (by simp),
      by cases cmp <;> first | exact absurd rfl hne | rfl, .inl rfl⟩
  · have hn : s.contains '\x00' = false := ho
    exact ⟨"string", s, _, h6 s hn, enc _ (h6 s hn) (by simp) (by simp),
      by cases cmp <;> first | exact absurd rfl hne | rfl, .inl rfl⟩
  · exact ho.elim
  · exact ho.elim
  · exact ho.elim
  · exact ⟨"decimal", toString d.toInt, _, h2 d, enc _ (h2 d) (by simp) (by simp),
      by cases cmp <;> first | exact absurd rfl hne | rfl, .inl rfl⟩
  · exact ho.elim
  · exact ⟨"datetime", toString dt.val.toInt, _, h3 dt, enc _ (h3 dt) (by simp) (by simp),
      by cases cmp <;> first | exact absurd rfl hne | rfl, .inl rfl⟩
  · exact ⟨"duration", toString du.val.toInt, _, h4 du, enc _ (h4 du) (by simp) (by simp),
      by cases cmp <;> first | exact absurd rfl hne | rfl, .inl rfl⟩

private theorem filterSql_checked (columns : List Column) (index : Nat) (f : Filter)
    (c : String) (ps : List String) (h : filterSql columns index f = .ok (c, ps)) :
    f.column ∈ columns ∧ (f.comparison = .eq ∨ Orderable f.value) := by
  obtain ⟨col, cmp, v⟩ := f
  unfold filterSql at h
  simp only at h
  by_cases hm : col ∈ columns
  · refine ⟨hm, ?_⟩
    cases hi : identifier col with
    | error e => simp [hm, hi, bind, Except.bind] at h
    | ok q =>
      cases cmp
      · exact Or.inl rfl
      all_goals
        right
        rcases v with (_ | _ | _ | _) | _ | _ | (_ | _ | _ | _) <;>
        simp [hm, hi, invalid, bind, Except.bind, pure, Except.pure] at h <;>
        first
        | (simp [Orderable]; done)
        | (split at h <;> simp at h
           rename_i hs
           simpa [Orderable] using hs)
  · simp [hm, invalid, bind, Except.bind] at h

private theorem filterSql_ok (columns : List Column) (index : Nat) (f : Filter)
    (hm : f.column ∈ columns) (ha : Accepted f.column) (ho : f.comparison = .eq ∨ Orderable f.value) :
    filterSql columns index f = .ok (filterCondition index f, filterParameters f) := by
  obtain ⟨col, cmp, v⟩ := f
  have hi := identifier_accepted col ha
  unfold filterSql
  simp only at hm ho ⊢
  cases cmp
  · cases he : PostgresValue.encode v <;>
      simp [hm, hi, he, filterCondition, filterParameters, bind, Except.bind, pure, Except.pure]
  all_goals
    rcases ho with ho | ho
    · cases ho
    · rcases v with (_ | _ | _ | _) | _ | _ | (_ | _ | _ | _) <;>
        first
        | (simp [Orderable] at ho; done)
        | (simp [hm, hi, filterCondition, filterParameters, invalid, bind, Except.bind, pure, Except.pure]; done)
        | (simp only [Orderable] at ho
           simp [hm, hi, ho, filterCondition, filterParameters, bind, Except.bind, pure, Except.pure])

private theorem foldlM_ok
    (step : List String × List String → Filter → Except String (List String × List String)) (P : Filter → Prop)
    (hstep : ∀ cs ps f, P f →
      step (cs, ps) f = .ok (cs ++ [filterCondition (ps.length + 1) f], ps ++ filterParameters f)) :
    ∀ (fs : List Filter) cs ps, (∀ f ∈ fs, P f) →
      fs.foldlM step (cs, ps) = .ok (cs ++ filterConditions ps.length fs, ps ++ fs.flatMap filterParameters) := by
  intro fs
  induction fs with
  | nil => intro cs ps _; simp [filterConditions, pure, Except.pure]
  | cons f fs ih =>
    intro cs ps h
    rw [List.foldlM_cons, hstep _ _ _ (h f (List.mem_cons_self ..)), ok_bind,
      ih _ _ (fun g hg => h g (List.mem_cons_of_mem _ hg))]
    simp [filterConditions, List.length_append, List.append_assoc]

/-- The actual `selectFiltered` returns a result exactly when the table passes `layout`'s checks and every filter
    names a column of the table's column list and is an equality or an ordering on an `Orderable` constant; the result
    is then the stated text with the filters' parameters (`filterParameters`) in the filters' order. -/
theorem selectFiltered_ok_iff (schema : Authz.Schema) (table : Table) (filters : List Filter) (c : Command) :
    selectFiltered schema table filters = .ok c ↔ ∃ columns, Writable schema table columns ∧
      (∀ f ∈ filters, f.column ∈ columns ∧ (f.comparison = .eq ∨ Orderable f.value)) ∧
      c = ⟨"SELECT " ++ String.intercalate ", " ("\"_nyxis_id\"" :: columns.map quoted) ++ " FROM " ++
            qualified table ++
            (if filters.isEmpty then "" else " WHERE " ++ " AND ".intercalate (filterConditions 0 filters)),
          (filters.flatMap filterParameters).toArray⟩ := by
  constructor
  · intro h
    obtain ⟨columns', hd', hsql, _⟩ := selectFiltered_text _ _ _ _ h
    have hpar := selectFiltered_parameters _ _ _ _ h
    unfold selectFiltered at h
    obtain ⟨⟨name, columns⟩, hl, h⟩ := bind_ok h
    obtain ⟨fields, hf, h⟩ := bind_ok h
    obtain ⟨⟨conds, params⟩, hfold, h⟩ := bind_ok h
    obtain ⟨_, _, hu⟩ := layout_accepted _ _ _ _ hl
    obtain rfl := hu columns' hd'.1
    refine ⟨columns', ((layout_ok_iff _ _ _ _).mp hl).2, ?_, ?_⟩
    · exact foldlM_mem _ (fun f => f.column ∈ columns' ∧ (f.comparison = .eq ∨ Orderable f.value))
        (fun acc f r hs => by
          obtain ⟨⟨c1, p1⟩, hq, hs⟩ := bind_ok hs
          exact filterSql_checked _ _ _ _ _ hq) _ _ _ hfold
    · obtain ⟨sql, parameters⟩ := c
      simp only at hsql hpar
      rw [hsql, hpar]
  · rintro ⟨columns, hw, hfs, rfl⟩
    have hl := (layout_ok_iff schema table _ columns).mpr ⟨rfl, hw⟩
    have hacc := hw.2.2.2.2.2.2.2.1
    have hm := mapM_ok identifier quoted columns (fun x hx => identifier_accepted x (hacc x hx))
    unfold selectFiltered
    rw [hl, ok_bind]
    dsimp only
    rw [hm, ok_bind, foldlM_ok _ (fun f => f.column ∈ columns ∧ (f.comparison = .eq ∨ Orderable f.value)) ?_
      filters [] [] hfs, ok_bind]
    · cases filters with
      | nil => rfl
      | cons f fs => simp [filterConditions, join, keySql, pure, Except.pure]
    · intro cs ps f hf
      dsimp only
      rw [filterSql_ok columns _ f hf.1 (hacc _ hf.1) hf.2]
      rfl

private theorem mapM_exists {α β : Type} (f : α → Except String β) :
    ∀ (l : List α), (∀ a ∈ l, ∃ b, f a = .ok b) → ∃ bs, l.mapM f = .ok bs ∧ bs.length = l.length := by
  intro l
  induction l with
  | nil => intro _; exact ⟨[], by simp [pure, Except.pure], rfl⟩
  | cons a l ih =>
    intro h
    obtain ⟨b, hb⟩ := h a (List.mem_cons_self ..)
    obtain ⟨bs, hbs, hlen⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨b :: bs, ?_, by simp [hlen]⟩
    rw [List.mapM_cons, hb, hbs]
    rfl

private theorem cells_exists (columns : List Column) (row : Row)
    (h : ∀ kv ∈ row.toList, kv.1 ∈ columns ∧ Accepted kv.1 ∧ ∃ s, PostgresValue.encode kv.2 = .ok s) :
    ∃ values, cells columns row = .ok values ∧ values.length = row.toList.length := by
  unfold cells
  refine mapM_exists _ _ (fun kv hkv => ?_)
  obtain ⟨hin, ha, s, hs⟩ := h kv hkv
  obtain ⟨column, value⟩ := kv
  have hin' : (!columns.contains column) = false := by simpa using hin
  refine ⟨(quoted column, s), ?_⟩
  simp only [hin', Bool.false_eq_true, ↓reduceIte]
  rw [identifier_accepted _ ha, hs]
  rfl

private theorem Writable.unique {schema : Authz.Schema} {table : Table} {columns columns' : List Column}
    (hw : Writable schema table columns) (hmem : (table, columns') ∈ schema.tables) : columns' = columns := by
  have hf : (table, columns') ∈ List.filter (fun entry => entry.fst == table) schema.tables :=
    List.mem_filter.mpr ⟨hmem, by simp⟩
  rw [hw.2.2.2.2.1] at hf
  exact (Prod.mk.inj (List.mem_singleton.mp hf)).2

/-- The actual `operation` returns a result exactly when the target table passes `layout`'s checks, the primary key has
    no NUL, every proposed column is in the table's column list, every proposed value can be put into storage format
    (`PostgresValue.encode` returns a result for each; `PostgresValue.encode_ok_iff` says for which values), and an
    update proposes at least one column; the result is then `operationText` of the column list with the primary key and
    the stored values as its parameters. -/
theorem operation_ok_iff (schema : Authz.Schema) (op : Operation) (c : Command) :
    operation schema op = .ok c ↔ ∃ columns stored, Writable schema op.target.ty columns ∧
      op.target.eid.contains '\x00' = false ∧ (∀ kv ∈ proposedCells op, kv.1 ∈ columns) ∧
      (∀ t k row, op = .update t k row → row.toList ≠ []) ∧
      (proposedCells op).mapM (fun kv => PostgresValue.encode kv.2) = .ok stored ∧
      c = ⟨operationText columns op, #[op.target.eid] ++ stored.toArray⟩ := by
  constructor
  · intro h
    obtain ⟨columns', hd', hsql, _, _, hprop, hupd⟩ := operation_text _ _ _ h
    obtain ⟨stored, hst, hpar⟩ := operation_parameters _ _ _ h
    have hw : Writable schema op.target.ty columns' ∧ op.target.eid.contains '\x00' = false := by
      unfold operation at h
      obtain ⟨⟨name, columns⟩, hl, h⟩ := bind_ok h
      obtain ⟨key, hk, h⟩ := bind_ok h
      obtain ⟨_, _, hu⟩ := layout_accepted _ _ _ _ hl
      obtain rfl := hu columns' hd'.1
      refine ⟨((layout_ok_iff _ _ _ _).mp hl).2, ?_⟩
      unfold keyParam at hk
      split at hk
      · cases hk
      · rename_i hn
        simpa using hn
    refine ⟨columns', stored, hw.1, hw.2, hprop, hupd, hst, ?_⟩
    obtain ⟨sql, parameters⟩ := c
    simp only at hsql hpar
    rw [hsql, hpar]
  · rintro ⟨columns, stored, hw, hkey, hprop, hupd, hst, rfl⟩
    have hl := (layout_ok_iff schema op.target.ty _ columns).mpr ⟨rfl, hw⟩
    have hacc := hw.2.2.2.2.2.2.2.1
    have hk : keyParam op.target.eid = .ok op.target.eid := by simp [keyParam, hkey]
    have henc := mapM_mem (fun kv : Column × Cell => PostgresValue.encode kv.2)
      (fun kv => ∃ s, PostgresValue.encode kv.2 = .ok s) (fun a b hb => ⟨b, hb⟩) _ _ hst
    have hex : ∃ c', operation schema op = .ok c' := by
      cases hop : operation schema op with
      | ok c' => exact ⟨c', rfl⟩
      | error e =>
        exfalso
        unfold operation at hop
        rw [hl, ok_bind] at hop
        dsimp only at hop
        rw [hk, ok_bind] at hop
        cases op with
        | read t k =>
          have hm := mapM_ok identifier quoted columns (fun x hx => identifier_accepted x (hacc x hx))
          simp [hm, bind, Except.bind, pure, Except.pure] at hop
        | delete t k => simp [pure, Except.pure] at hop
        | insert t k row =>
          have hprop' : ∀ kv ∈ row.toList, kv.1 ∈ columns := by
            simpa [proposedCells, Operation.proposed] using hprop
          have henc' : ∀ kv ∈ row.toList, ∃ s, PostgresValue.encode kv.2 = .ok s := by
            simpa [proposedCells, Operation.proposed] using henc
          obtain ⟨values, hv, _⟩ := cells_exists columns row
            (fun kv hkv => ⟨hprop' kv hkv, hacc _ (hprop' kv hkv), henc' kv hkv⟩)
          simp [hv, bind, Except.bind, pure, Except.pure] at hop
        | update t k row =>
          have hprop' : ∀ kv ∈ row.toList, kv.1 ∈ columns := by
            simpa [proposedCells, Operation.proposed] using hprop
          have henc' : ∀ kv ∈ row.toList, ∃ s, PostgresValue.encode kv.2 = .ok s := by
            simpa [proposedCells, Operation.proposed] using henc
          obtain ⟨values, hv, hlen⟩ := cells_exists columns row
            (fun kv hkv => ⟨hprop' kv hkv, hacc _ (hprop' kv hkv), henc' kv hkv⟩)
          have hne : values ≠ [] := by
            intro hnil
            rw [hnil] at hlen
            exact hupd t k row rfl (List.length_eq_zero_iff.mp hlen.symm)
          simp [hv, hne, bind, Except.bind, pure, Except.pure] at hop
    obtain ⟨c', hc'⟩ := hex
    rw [hc']
    obtain ⟨columns', hd', hsql, _⟩ := operation_text _ _ _ hc'
    obtain ⟨stored', hst', hpar⟩ := operation_parameters _ _ _ hc'
    obtain rfl := hw.unique hd'.1
    cases hst.symm.trans hst'
    obtain ⟨sql, parameters⟩ := c'
    simp only at hsql hpar
    rw [hsql, hpar]

/-! ## The scratch namespace of adoption

`inNamespace` rewrites a statement of initialization's plan into the scratch namespace by replacing the text
`"public".` (`requalify`). The theorems below are about the actual `inNamespace` and the actual generators: for each
kind of statement of the plan (`createTable`, the two statements of `foreignKeys` for a reference, the fixed `outbox`
and `received`), the rewritten statement is the same text with `quoted ns` and `.` in the place of each qualifier
`"public".` and nothing else changed, whatever the names of the tables and columns are (a name may itself contain the
qualifier's characters: its `"` are doubled by `quoted`). The `…In` definitions display those texts; at the namespace
`public` they are the generators' own texts. What PostgreSQL then creates in the namespace is outside them. -/

/-- The scratch namespace has no `"`: as a quoted identifier it is the name between two `"`, which is how
    `Migrate.adoptDatabase` writes it in `CREATE SCHEMA`. -/
theorem adoptNamespace_quoted :
    quoted adoptNamespace = "\"" ++ adoptNamespace ++ "\"" ∧ '"' ∉ adoptNamespace.toList := by decide

/-- At the qualifier, `requalify` writes the new qualifier and goes on after it. -/
theorem requalify_qualifier (q rest : List Char) :
    requalify q (publicQualifier ++ rest) = q ++ requalify q rest := by
  simp [publicQualifier, requalify]

private theorem qualifier_prefix_cons (c : Char) (cs : List Char) :
    publicQualifier.isPrefixOf (c :: cs) = ('"' == c && ['p', 'u', 'b', 'l', 'i', 'c', '"', '.'].isPrefixOf cs) := rfl

private theorem requalify_keep (q : List Char) (c : Char) (cs : List Char)
    (h : publicQualifier.isPrefixOf (c :: cs) = false) : requalify q (c :: cs) = c :: requalify q cs := by
  rw [requalify, h]
  rfl

private theorem requalify_other (q : List Char) (c : Char) (cs : List Char) (h : c ≠ '"') :
    requalify q (c :: cs) = c :: requalify q cs := by
  refine requalify_keep q c cs ?_
  rw [qualifier_prefix_cons, beq_eq_false_iff_ne.mpr (Ne.symm h), Bool.false_and]

/-- `text` differs from `pattern` at a position both have. -/
private def differs : List Char → List Char → Bool
  | p :: ps, c :: cs => p != c || differs ps cs
  | _, _ => false

private theorem differs_prefix (pattern text rest : List Char) (h : differs pattern text = true) :
    pattern.isPrefixOf (text ++ rest) = false := by
  induction pattern generalizing text with
  | nil => simp [differs] at h
  | cons p ps ih =>
    cases text with
    | nil => simp [differs] at h
    | cons c cs =>
      simp only [differs, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
      simp only [List.cons_append, List.isPrefixOf, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      rcases h with h | h
      · exact .inl h
      · exact .inr (ih _ h)

/-- No occurrence of the qualifier starts in `text`, whatever follows it: from every position, `text` differs from
    the qualifier before it ends. A check for the fixed parts of the statements. -/
private def fixedText : List Char → Bool
  | [] => true
  | c :: cs => differs publicQualifier (c :: cs) && fixedText cs

private theorem requalify_fixed (q text rest : List Char) (h : fixedText text = true) :
    requalify q (text ++ rest) = text ++ requalify q rest := by
  induction text with
  | nil => rfl
  | cons c cs ih =>
    simp only [fixedText, Bool.and_eq_true] at h
    have hp := differs_prefix _ _ rest h.1
    rw [List.cons_append] at hp ⊢
    rw [requalify_keep _ _ _ hp, ih h.2]
    rfl

private theorem quoteChars_prefix (w n rest : List Char) (hw : '"' ∉ w) (hrest : rest.head? ≠ some '.') :
    (w ++ ['"', '.']).isPrefixOf (quoteChars n ++ '"' :: rest) = false := by
  induction w generalizing n with
  | nil =>
    cases n with
    | nil =>
      cases rest with
      | nil => rfl
      | cons d ds =>
        have hd : ('.' == d) = false := beq_eq_false_iff_ne.mpr (fun h => hrest (by simp [h.symm]))
        show ('"' == '"' && ('.' == d && [].isPrefixOf ds)) = false
        rw [hd]
        rfl
    | cons c cs =>
      by_cases hc : c = '"'
      · subst hc
        rfl
      · have hq : ('"' == c) = false := beq_eq_false_iff_ne.mpr (Ne.symm hc)
        simp only [quoteChars, hc, ite_false, List.cons_append, List.nil_append, List.isPrefixOf, hq, Bool.false_and]
  | cons x w ih =>
    have hx : (x == '"') = false := beq_eq_false_iff_ne.mpr (fun h => hw (by simp [h]))
    have hw' : '"' ∉ w := fun h => hw (by simp [h])
    cases n with
    | nil => simp only [quoteChars, List.cons_append, List.nil_append, List.isPrefixOf, hx, Bool.false_and]
    | cons c cs =>
      by_cases hc : c = '"'
      · subst hc
        simp only [quoteChars, ite_true, List.cons_append, List.isPrefixOf, hx, Bool.false_and]
      · simp only [quoteChars, hc, ite_false, List.cons_append, List.isPrefixOf, ih _ hw', Bool.and_false]

private theorem requalify_quoteChars (q n rest : List Char) (hdot : rest.head? ≠ some '.')
    (hp : rest.head? ≠ some 'p') :
    requalify q (quoteChars n ++ '"' :: rest) = quoteChars n ++ '"' :: requalify q rest := by
  induction n with
  | nil =>
    refine requalify_keep q '"' rest ?_
    rw [qualifier_prefix_cons]
    cases rest with
    | nil => rfl
    | cons d ds =>
      have hd : ('p' == d) = false := beq_eq_false_iff_ne.mpr (fun h => hp (by simp [h.symm]))
      show ('"' == '"' && ('p' == d && _)) = false
      rw [hd]
      rfl
  | cons c cs ih =>
    by_cases hc : c = '"'
    · subst hc
      have h2 : ['p', 'u', 'b', 'l', 'i', 'c', '"', '.'].isPrefixOf (quoteChars cs ++ '"' :: rest) = false :=
        quoteChars_prefix ['p', 'u', 'b', 'l', 'i', 'c'] cs rest (by decide) hdot
      simp only [quoteChars, ite_true, List.cons_append]
      rw [requalify_keep q '"' _ rfl, requalify_keep q '"' _ (by rw [qualifier_prefix_cons, h2, Bool.and_false]), ih]
    · simp only [quoteChars, hc, ite_false, List.cons_append]
      rw [requalify_other q c _ hc, ih]

/-- A quoted identifier is kept as it is, whatever its name — also a name that contains the qualifier's characters —
    provided the text after it starts with neither `.` nor `p`. (After `.` the identifier `"public"` would be the
    qualifier itself; a text starting with `public".` after the closing `"` would form one with it.) -/
theorem requalify_quoted (q : List Char) (s : String) (rest : List Char)
    (hdot : rest.head? ≠ some '.') (hp : rest.head? ≠ some 'p') :
    requalify q ((quoted s).toList ++ rest) = (quoted s).toList ++ requalify q rest := by
  have h2 : ['p', 'u', 'b', 'l', 'i', 'c', '"', '.'].isPrefixOf (quoteChars s.toList ++ '"' :: rest) = false :=
    quoteChars_prefix ['p', 'u', 'b', 'l', 'i', 'c'] s.toList rest (by decide) hdot
  rw [quoted_toList]
  simp only [List.cons_append, List.append_assoc, List.nil_append]
  rw [requalify_keep q '"' _ (by rw [qualifier_prefix_cons, h2, Bool.and_false]), requalify_quoteChars _ _ _ hdot hp]

/-- Rewriting `s` into the namespace `ns` gives `s'`, whatever text follows. -/
private def Moved (ns s s' : String) : Prop :=
  ∀ rest, requalify ((quoted ns).toList ++ ['.']) (s.toList ++ rest) =
    s'.toList ++ requalify ((quoted ns).toList ++ ['.']) rest

/-- The text starts with a character other than `.` and `p`. -/
private def safeStart : List Char → Bool
  | c :: _ => c != '.' && c != 'p'
  | [] => false

private theorem safeStart_head (l rest : List Char) (h : safeStart l = true) :
    (l ++ rest).head? ≠ some '.' ∧ (l ++ rest).head? ≠ some 'p' := by
  cases l with
  | nil => simp [safeStart] at h
  | cons c l => simpa [safeStart] using h

private theorem moved_append {ns a a' b b' : String} (ha : Moved ns a a') (hb : Moved ns b b') :
    Moved ns (a ++ b) (a' ++ b') := by
  intro rest
  rw [String.toList_append, String.toList_append, List.append_assoc, ha, hb, List.append_assoc]

private theorem moved_fixed (ns s : String) (h : fixedText s.toList = true) : Moved ns s s :=
  fun rest => requalify_fixed _ _ rest h

private theorem moved_qualifier (ns : String) : Moved ns "\"public\"." (quoted ns ++ ".") := by
  intro rest
  rw [show "\"public\".".toList = publicQualifier by decide, requalify_qualifier, String.toList_append]
  rfl

private theorem moved_quoted (ns s lit t t' : String) (hs : safeStart lit.toList = true)
    (h : Moved ns (lit ++ t) (lit ++ t')) : Moved ns (quoted s ++ (lit ++ t)) (quoted s ++ (lit ++ t')) := by
  intro rest
  have hh := safeStart_head lit.toList (t.toList ++ rest) hs
  have hd : ((lit ++ t).toList ++ rest).head? ≠ some '.' := by
    rw [String.toList_append, List.append_assoc]; exact hh.1
  have hp : ((lit ++ t).toList ++ rest).head? ≠ some 'p' := by
    rw [String.toList_append, List.append_assoc]; exact hh.2
  rw [String.toList_append (s := quoted s), String.toList_append (s := quoted s), List.append_assoc,
    requalify_quoted _ _ _ hd hp, h rest, List.append_assoc]

private theorem moved_quoted_fixed (ns s lit : String) (hs : safeStart lit.toList = true)
    (h : fixedText lit.toList = true) : Moved ns (quoted s ++ lit) (quoted s ++ lit) := by
  have := moved_quoted ns s lit "" "" hs (by simpa using moved_fixed ns lit h)
  simpa using this

private theorem moved_intercalate (ns sep : String) (l : List String) (hsep : Moved ns sep sep)
    (h : ∀ x ∈ l, Moved ns x x) : Moved ns (sep.intercalate l) (sep.intercalate l) := by
  induction l with
  | nil => intro rest; simp
  | cons t l ih =>
    cases l with
    | nil => simpa using h t (by simp)
    | cons u l =>
      rw [String.intercalate_cons_cons]
      exact moved_append (moved_append (h t (by simp)) hsep) (ih fun x hx => h x (by simp [hx]))

private theorem moved_quotedList (ns : String) (columns : List String) :
    Moved ns (", ".intercalate (columns.map quoted) ++ ")") (", ".intercalate (columns.map quoted) ++ ")") := by
  induction columns with
  | nil => simpa using moved_fixed ns ")" (by decide)
  | cons x l ih =>
    cases l with
    | nil => simpa using moved_quoted_fixed ns x ")" (by decide) (by decide)
    | cons y l =>
      rw [List.map_cons, List.map_cons, String.intercalate_cons_cons, String.append_assoc, String.append_assoc]
      exact moved_quoted ns x ", " _ _ (by decide) (moved_append (moved_fixed ns ", " (by decide)) ih)

private theorem inNamespace_of_moved (ns : String) (c : Command) (s' : String) (h : Moved ns c.sql s') :
    inNamespace ns c = ⟨s', c.parameters⟩ := by
  have := h []
  simp only [List.append_nil, requalify] at this
  simp [inNamespace, this]

/-- The name of a table of the sources in the namespace `ns`: `quoted ns`, `.` and `quoted` of the table's name. -/
def qualifiedIn (ns : String) (table : Table) : String := quoted ns ++ "." ++ quoted table.id

/-- In the namespace `public`, `qualifiedIn` is `qualified`. -/
theorem qualifiedIn_public (table : Table) : qualifiedIn "public" table = qualified table := by
  simp [qualifiedIn, qualified, show quoted "public" = "\"public\"" by decide]

private theorem moved_qualified (ns : String) (table : Table) (lit t t' : String)
    (hs : safeStart lit.toList = true) (h : Moved ns (lit ++ t) (lit ++ t')) :
    Moved ns (qualified table ++ (lit ++ t)) (qualifiedIn ns table ++ (lit ++ t')) := by
  rw [qualified, qualifiedIn, String.append_assoc, String.append_assoc]
  exact moved_append (moved_qualifier ns) (moved_quoted ns _ lit t t' hs h)

/-- The text of `createTable` (`createTable_text`) with the table in the namespace `ns`. -/
def createTableIn (ns : String) (schema : Authz.Schema) (table : Table) (columns : List Column) : Command :=
  ⟨"CREATE TABLE " ++ qualifiedIn ns table ++ " (" ++ String.intercalate ", " (
      (keySql ++ " text COLLATE \"C\" PRIMARY KEY") :: columns.map (fun x => quoted x ++ " jsonb") ++
      (schema.constraints.references.filter (·.table == table)).map (fun r =>
        quoted (refColumn r.column) ++ " text COLLATE \"C\" GENERATED ALWAYS AS (" ++ quoted r.column ++
          " ->> 3) STORED") ++
      (schema.constraints.uniques.filter (·.table == table)).map (fun u =>
        "UNIQUE (" ++ String.intercalate ", " (u.columns.map quoted) ++ ")")) ++ ")", #[]⟩

/-- The actual `createTable` and `inNamespace`: the statement `createTable` returned is `createTableIn` at `public`,
    and `inNamespace ns` makes of it `createTableIn` at `ns` — the same text with the table's qualifier replaced and
    every column, generated column and uniqueness item unchanged. -/
theorem createTable_inNamespace (ns : String) (schema : Authz.Schema) (table : Table) (c : Command)
    (h : createTable schema table = .ok c) :
    ∃ columns, Declared schema table columns ∧ c = createTableIn "public" schema table columns ∧
      inNamespace ns c = createTableIn ns schema table columns := by
  obtain ⟨columns, hd, rfl⟩ := createTable_text schema table c h
  refine ⟨columns, hd, by simp only [createTableIn, qualifiedIn_public], ?_⟩
  refine inNamespace_of_moved ns _ _ ?_
  simp only [String.append_assoc]
  refine moved_append (moved_fixed ns _ (by decide)) (moved_qualified ns _ " (" _ _ (by decide)
    (moved_append (moved_fixed ns _ (by decide)) (moved_append
      (moved_intercalate ns ", " _ (moved_fixed ns _ (by decide)) ?_) (moved_fixed ns _ (by decide)))))
  intro x hx
  simp only [List.mem_cons, List.mem_append, List.mem_map] at hx
  rcases hx with ((rfl | ⟨y, _, rfl⟩) | ⟨r, _, rfl⟩) | ⟨u, _, rfl⟩
  · exact moved_fixed ns _ (by decide)
  · exact moved_quoted_fixed ns _ _ (by decide) (by decide)
  · exact moved_quoted ns _ _ _ _ (by decide) (moved_append (moved_fixed ns _ (by decide))
      (moved_quoted_fixed ns _ _ (by decide) (by decide)))
  · exact moved_append (moved_fixed ns _ (by decide)) (moved_quotedList ns _)

/-- `referenceStatements` with both tables in the namespace `ns`. -/
def referenceStatementsIn (ns : String) (r : Reference) : List (Command × String) :=
  [ (⟨"ALTER TABLE " ++ qualifiedIn ns r.table ++ " ADD CONSTRAINT " ++
        quoted (r.table.id ++ "_" ++ r.column ++ "_fkey") ++ " FOREIGN KEY (" ++ quoted (refColumn r.column) ++
        ") REFERENCES " ++ qualifiedIn ns r.target ++ " (" ++ keySql ++ ") ON DELETE RESTRICT", #[]⟩, "ALTER TABLE")
  , (⟨"CREATE INDEX " ++ quoted (r.table.id ++ "_" ++ r.column ++ "_ref_idx") ++ " ON " ++ qualifiedIn ns r.table ++
        " (" ++ quoted (refColumn r.column) ++ ")", #[]⟩, "CREATE INDEX") ]

/-- In the namespace `public`, `referenceStatementsIn` is `referenceStatements`. -/
theorem referenceStatementsIn_public (r : Reference) : referenceStatementsIn "public" r = referenceStatements r := by
  simp only [referenceStatementsIn, referenceStatements, qualifiedIn_public]

/-- The actual `inNamespace` on the two statements `foreignKeys` writes for a reference (`foreignKeys_text`): both
    qualifiers of the foreign key (the referencing and the referenced table) and the qualifier of the index are
    replaced, the names of the constraint, the index and the generated column are unchanged, and so are the expected
    tags. -/
theorem referenceStatements_inNamespace (ns : String) (r : Reference) :
    (referenceStatements r).map (fun p => (inNamespace ns p.1, p.2)) = referenceStatementsIn ns r := by
  simp only [referenceStatements, referenceStatementsIn, List.map_cons, List.map_nil]
  congr 1
  · congr 1
    refine inNamespace_of_moved ns _ _ ?_
    simp only [String.append_assoc]
    refine moved_append (moved_fixed ns _ (by decide)) ?_
    refine moved_qualified ns _ _ _ _ (by decide) (moved_append (moved_fixed ns _ (by decide)) ?_)
    refine moved_quoted ns _ _ _ _ (by decide) (moved_append (moved_fixed ns _ (by decide)) ?_)
    refine moved_quoted ns _ _ _ _ (by decide) (moved_append (moved_fixed ns _ (by decide)) ?_)
    exact moved_qualified ns _ " (" _ _ (by decide) (moved_fixed ns _ (by decide))
  · congr 1
    congr 1
    refine inNamespace_of_moved ns _ _ ?_
    simp only [String.append_assoc]
    refine moved_append (moved_fixed ns _ (by decide)) ?_
    refine moved_quoted ns _ _ _ _ (by decide) (moved_append (moved_fixed ns _ (by decide)) ?_)
    refine moved_qualified ns _ _ _ _ (by decide) (moved_append (moved_fixed ns _ (by decide)) ?_)
    exact moved_quoted_fixed ns _ _ (by decide) (by decide)

/-- The two statements of `outbox` with the reserved table in the namespace `ns`. -/
def outboxIn (ns : String) : List (Command × String) :=
  [ (⟨"CREATE TABLE " ++ quoted ns ++ "." ++ quoted outboxTable ++ " (" ++ join
        [ keySql ++ " text COLLATE \"C\" PRIMARY KEY"
        , "\"principal\" text NOT NULL", "\"action\" text NOT NULL", "\"target\" text NOT NULL"
        , "\"destination\" text NOT NULL", "\"method\" text NOT NULL", "\"url\" text NOT NULL", "\"body\" jsonb"
        , "\"state\" text NOT NULL CHECK (\"state\" IN ('pending', 'sent', 'failed'))"
        , "\"attempts\" integer NOT NULL DEFAULT 0", "\"next_at\" timestamptz NOT NULL"
        , "\"last_status\" integer", "\"last_error\" text"
        , "\"created_at\" timestamptz NOT NULL", "\"sent_at\" timestamptz" ] ++ ")", #[]⟩, "CREATE TABLE")
  , (⟨"CREATE INDEX \"" ++ outboxTable ++ "_pending_idx\" ON " ++ quoted ns ++ "." ++ quoted outboxTable ++
        " (\"next_at\") WHERE \"state\" = 'pending'", #[]⟩, "CREATE INDEX") ]

/-- In the namespace `public`, `outboxIn` is `outbox`. -/
theorem outboxIn_public : outboxIn "public" = outbox := by
  have h : ∀ s : String, s ++ quoted "public" ++ "." ++ quoted outboxTable = s ++ outboxName := fun s => by
    rw [String.append_assoc, String.append_assoc]
    congr 1
  simp only [outboxIn, outbox, h]

private theorem moved_public (ns t t' : String) (h : Moved ns t t') :
    Moved ns (quoted "public" ++ ("." ++ t)) (quoted ns ++ ("." ++ t')) := by
  rw [← String.append_assoc, ← String.append_assoc, show quoted "public" ++ "." = "\"public\"." by decide]
  exact moved_append (moved_qualifier ns) h

private theorem moved_items (ns : String) (l : List String) (h : l.all (fun x => fixedText x.toList) = true) :
    Moved ns (join l ++ ")") (join l ++ ")") :=
  moved_append (moved_intercalate ns ", " l (moved_fixed ns _ (by decide))
    (fun x hx => moved_fixed ns x (List.all_eq_true.mp h x hx))) (moved_fixed ns _ (by decide))

/-- The actual `inNamespace` on the fixed statements of `outbox`: the qualifier of the reserved table is replaced in
    both, and nothing else. -/
theorem outbox_inNamespace (ns : String) : outbox.map (fun p => (inNamespace ns p.1, p.2)) = outboxIn ns := by
  rw [← outboxIn_public]
  simp only [outboxIn, List.map_cons, List.map_nil]
  congr 1
  · congr 1
    refine inNamespace_of_moved ns _ _ ?_
    simp only [String.append_assoc]
    exact moved_append (moved_fixed ns _ (by decide)) (moved_public ns _ _ (moved_quoted ns _ " (" _ _ (by decide)
      (moved_append (moved_fixed ns _ (by decide)) (moved_items ns _ (by decide)))))
  · congr 1
    congr 1
    refine inNamespace_of_moved ns _ _ ?_
    have hpre : ∀ t : String, "CREATE INDEX \"" ++ (outboxTable ++ ("_pending_idx\" ON " ++ t)) =
        "CREATE INDEX \"_nyxis_outbox_pending_idx\" ON " ++ t := fun t => by
      rw [← String.append_assoc, ← String.append_assoc,
        show "CREATE INDEX \"" ++ outboxTable ++ "_pending_idx\" ON " =
          "CREATE INDEX \"_nyxis_outbox_pending_idx\" ON " by decide]
    simp only [String.append_assoc, hpre]
    exact moved_append (moved_fixed ns _ (by decide))
      (moved_public ns _ _ (moved_quoted_fixed ns _ _ (by decide) (by decide)))

/-- The statement of `received` with the reserved table in the namespace `ns`. -/
def receivedIn (ns : String) : List (Command × String) :=
  [ (⟨"CREATE TABLE " ++ quoted ns ++ "." ++ quoted receivedTable ++ " (" ++ join
        [ "\"service\" text COLLATE \"C\" NOT NULL", "\"event_id\" text COLLATE \"C\" NOT NULL"
        , "\"received_at\" timestamptz NOT NULL"
        , "PRIMARY KEY (\"service\", \"event_id\")" ] ++ ")", #[]⟩, "CREATE TABLE") ]

/-- In the namespace `public`, `receivedIn` is `received`. -/
theorem receivedIn_public : receivedIn "public" = received := by
  have h : ∀ s : String, s ++ quoted "public" ++ "." ++ quoted receivedTable = s ++ receivedName := fun s => by
    rw [String.append_assoc, String.append_assoc]
    congr 1
  simp only [receivedIn, received, h]

/-- The actual `inNamespace` on the fixed statement of `received`: the qualifier of the reserved table is replaced,
    and nothing else. -/
theorem received_inNamespace (ns : String) : received.map (fun p => (inNamespace ns p.1, p.2)) = receivedIn ns := by
  rw [← receivedIn_public]
  simp only [receivedIn, List.map_cons, List.map_nil]
  congr 1
  congr 1
  refine inNamespace_of_moved ns _ _ ?_
  simp only [String.append_assoc]
  exact moved_append (moved_fixed ns _ (by decide)) (moved_public ns _ _ (moved_quoted ns _ " (" _ _ (by decide)
    (moved_append (moved_fixed ns _ (by decide)) (moved_items ns _ (by decide)))))

/-! ## The dollar-quoted default of an added column

`addColumnWithDefault` writes the stored default between two copies of the tag `$nyxis$`. PostgreSQL ends a
dollar-quoted literal at the first occurrence of the tag after the opening one. The theorems below are about the
generated text only: in the text after the opening tag, no occurrence of the tag starts before the end of the stored
default, so the first occurrence is the closing tag nyxis wrote. What PostgreSQL's lexer does with the text stays
outside Lean. -/

/-- `occursIn pattern l` holds exactly when `l` has `pattern` as a contiguous run. -/
theorem occursIn_iff (pattern l : List Char) :
    occursIn pattern l = true ↔ ∃ pre post, l = pre ++ pattern ++ post := by
  induction l with
  | nil =>
    simp only [occursIn, List.isPrefixOf_iff_prefix]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨[], t, by simpa using ht.symm⟩
    · rintro ⟨pre, post, h⟩
      have h' := h.symm
      simp only [List.append_eq_nil_iff] at h'
      exact ⟨[], by simp [h'.1.2]⟩
  | cons c cs ih =>
    simp only [occursIn, Bool.or_eq_true, List.isPrefixOf_iff_prefix, ih]
    constructor
    · rintro (⟨t, ht⟩ | ⟨pre, post, h⟩)
      · exact ⟨[], t, by simpa using ht.symm⟩
      · exact ⟨c :: pre, post, by simp [h]⟩
    · rintro ⟨pre, post, h⟩
      cases pre with
      | nil => exact .inl ⟨post, by simpa using h.symm⟩
      | cons p pre =>
        simp only [List.cons_append, List.cons.injEq] at h
        exact .inr ⟨pre, post, h.2⟩

/-- What `closesEarly` rejects: exactly the texts that contain the tag, and the texts that end in the tag without
    its last `$`. -/
theorem closesEarly_iff (stored : String) :
    closesEarly stored = true ↔
      (∃ pre post, stored.toList = pre ++ dollarTag ++ post) ∨ dollarTag.dropLast <:+ stored.toList := by
  unfold closesEarly
  rw [occursIn_iff]
  constructor
  · rintro ⟨pre, post, e⟩
    rcases List.append_eq_append_iff.mp e with ⟨a, h1, h2⟩ | ⟨c, h1, _⟩
    · have key : a = [] ∨ a = ['$'] ∨ (a ≠ [] ∧ a.getLast? ≠ some '$') := by
        have h2' : ['$', 'n', 'y', 'x', 'i', 's'] = a ++ post := h2
        rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, a⟩⟩⟩⟩⟩⟩⟩ <;>
          simp_all <;> first | exact .inl h2'.1.symm | (rintro rfl; simp at h2')
      rcases key with rfl | rfl | ⟨hne, hlast⟩
      · exact .inl ⟨pre, [], by simpa using h1.symm⟩
      · refine .inr ⟨pre, ?_⟩
        have ht : dollarTag = dollarTag.dropLast ++ ['$'] := by decide
        rw [ht, ← List.append_assoc] at h1
        exact List.append_cancel_right h1
      · exfalso
        have := congrArg List.getLast? h1
        simp [dollarTag, List.getLast?_append] at this
        cases hl : a.getLast? with
        | none => exact hne (List.getLast?_eq_none_iff.mp hl)
        | some x => rw [hl] at this hlast; simp at this; exact hlast (by rw [this])
    · exact .inl ⟨pre, c, h1⟩
  · rintro (⟨pre, post, e⟩ | ⟨pre, e⟩)
    · exact ⟨pre, post ++ dollarTag.dropLast, by simp [e]⟩
    · refine ⟨pre, ['n', 'y', 'x', 'i', 's'], ?_⟩
      rw [← e]; simp [dollarTag]


/-- For a text the real `PostgresValue.encode` returned, the second case of `closesEarly_iff` does not arise (the text
    ends with `]`, `PostgresValue.encode_brackets`): the tag would occur before the closing tag exactly when the text
    contains the tag. So `addColumnWithDefault` refuses the storage format of a declared default only for a value
    whose text contains `$nyxis$`, or for a text with NUL (the other check of `addColumnWithDefault`). -/
theorem closesEarly_encoded (value : Cedar.Spec.Value) (stored : String)
    (h : PostgresValue.encode value = .ok stored) :
    closesEarly stored = true ↔ ∃ pre post, stored.toList = pre ++ dollarTag ++ post := by
  rw [closesEarly_iff]
  constructor
  · rintro (h1 | ⟨pre, h2⟩)
    · exact h1
    · obtain ⟨inner, hs⟩ := PostgresValue.encode_brackets value stored h
      rw [hs] at h2
      have h3 := congrArg List.getLast? h2
      have h4 : ('[' :: inner ++ [']'] : List Char).getLast? = some ']' := by
        rw [show ('[' :: inner ++ [']'] : List Char) = ('[' :: inner) ++ [']'] from rfl, List.getLast?_append]
        rfl
      rw [h4] at h3
      have h5 : (pre ++ dollarTag.dropLast).getLast? = some 's' := by
        rw [List.getLast?_append]
        rfl
      rw [h5] at h3
      exact absurd h3 (by decide)
  · exact fun h1 => .inl h1

/-- A text that `closesEarly` does not reject, written before the tag and any `rest`: every occurrence of the tag
    starts at or after the end of the text. -/
theorem closesEarly_first (stored : String) (h : closesEarly stored = false) (pre post rest : List Char)
    (e : stored.toList ++ dollarTag ++ rest = pre ++ dollarTag ++ post) : stored.toList <+: pre := by
  by_cases hl : stored.toList.length ≤ pre.length
  · exact List.prefix_of_prefix_length_le ⟨dollarTag ++ rest, by simpa using e⟩ ⟨dollarTag ++ post, by simp⟩ hl
  · exfalso
    have h1 : pre ++ dollarTag <+: stored.toList ++ dollarTag ++ rest := ⟨post, e.symm⟩
    have h2 : stored.toList ++ dollarTag.dropLast <+: stored.toList ++ dollarTag ++ rest :=
      ⟨['$'] ++ rest, by simp [dollarTag]⟩
    have h3 : pre ++ dollarTag <+: stored.toList ++ dollarTag.dropLast :=
      List.prefix_of_prefix_length_le h1 h2 (by simp [dollarTag] at hl ⊢; omega)
    obtain ⟨t, ht⟩ := h3
    have : closesEarly stored = true := (occursIn_iff _ _).mpr ⟨pre, t, ht.symm⟩
    rw [h] at this; cases this

/-- The first statement of the actual `addColumnWithDefault` is a fixed text up to and including the opening tag,
    then the stored default, the tag and `::jsonb`; and in what follows the opening tag, every occurrence of the tag
    starts at or after the end of the stored default, so the first one is the closing tag. -/
theorem addColumnWithDefault_closes (schema : Authz.Schema) (table : Table) (column : Column) (stored : String)
    (l : List (Command × String)) (h : addColumnWithDefault schema table column stored = .ok l) :
    (∃ second, l = [ (⟨"ALTER TABLE " ++ qualified table ++ " ADD COLUMN " ++ quoted column ++ " jsonb DEFAULT " ++
        String.ofList (dollarTag ++ (stored.toList ++ dollarTag ++ "::jsonb".toList)), #[]⟩, "ALTER TABLE"), second ]) ∧
      ∀ pre post, stored.toList ++ dollarTag ++ "::jsonb".toList = pre ++ dollarTag ++ post →
        stored.toList <+: pre := by
  obtain ⟨hl, _, _, hc⟩ := addColumnWithDefault_text _ _ _ _ _ h
  have hs : "ALTER TABLE " ++ qualified table ++ " ADD COLUMN " ++ quoted column ++ " jsonb DEFAULT $nyxis$" ++
      stored ++ "$nyxis$::jsonb" = "ALTER TABLE " ++ qualified table ++ " ADD COLUMN " ++ quoted column ++ " jsonb DEFAULT " ++
        String.ofList (dollarTag ++ (stored.toList ++ dollarTag ++ "::jsonb".toList)) := by
    apply String.toList_inj.mp
    simp [dollarTag, String.toList_append]
  exact ⟨⟨_, by rw [hl, hs]⟩, fun pre post e => closesEarly_first stored hc pre post _ e⟩

/-! ## One table's SELECTs succeed together

`selectFiltered` and the read of `operation` generate their text from the same layout and the same quoted columns as
`selectTable`, so where either succeeds `selectTable` succeeds too. The fetch of decision materials issues the first
two and `PostgresResult.extract` calls the third on the result; these theorems are what links a refusal described for
the extraction back to the fetch that reached it. -/

/-- Where the filtered SELECT of a table was generated, the unfiltered SELECT of the same table is generated too. -/
theorem selectTable_ok_of_selectFiltered (schema : Authz.Schema) (table : Table) (filters : List Filter)
    (c : Command) (h : selectFiltered schema table filters = .ok c) : ∃ c', selectTable schema table = .ok c' := by
  unfold selectFiltered at h
  obtain ⟨⟨name, columns⟩, hl, h⟩ := bind_ok h
  obtain ⟨fields, hf, -⟩ := bind_ok h
  unfold selectTable
  rw [hl]
  simp only [bind, Except.bind, hf]
  exact ⟨_, rfl⟩

/-- Where the point read of a row was generated, the unfiltered SELECT of the row's table is generated too. -/
theorem selectTable_ok_of_read (schema : Authz.Schema) (table : Table) (key : Key)
    (c : Command) (h : operation schema (.read table key) = .ok c) : ∃ c', selectTable schema table = .ok c' := by
  unfold operation at h
  obtain ⟨⟨name, columns⟩, hl, h⟩ := bind_ok h
  obtain ⟨keyText, -, h⟩ := bind_ok h
  obtain ⟨fields, hf, -⟩ := bind_ok h
  unfold selectTable
  simp only [Operation.target] at hl
  rw [hl]
  simp only [bind, Except.bind, hf]
  exact ⟨_, rfl⟩

/-! ## Reading the names of a whole statement

`quoted_read` reads one written name back, provided the text after it does not start with `"`. The theorems of this
section discharge that premise for every text the generators of the schema's tables return (not for the fixed texts of
the reserved tables; the fixed texts of `recordReceived` and `recordApplied` are read at the end of this section,
`ListedRead`) and compose the readings over the whole text: read from left to right with the quoted-identifier
rule alone (`NamesRead`), each text is read to its end, and the names read are exactly the names written — the fixed
`public`, `_nyxis_id` and the collation `C`, the namespace where one is given, and the tables, the columns and the
generated names (generated column, constraint, index) from the schema — in the order they are written, each ending at
its own closing `"`. The same texts are read with one more condition on the characters outside the names (`BareRead`):
none is `'` or `&`, no `-` is followed by `-`, no `/` by `*`, and every `$` is followed by a digit; and with one more
on each of those `$` (`PlacedRead`): it comes directly after a space or `(`, and its digits are directly followed by
`:`, so that the `$` cannot be read as the continuation of an identifier before it nor its digits as the start of a
longer number or word; and with one more on each `.` outside the names and on each name (`QualifiedRead`): such a
`.` comes only directly after a quoted name, and a name written directly after `"public".` satisfies a given
condition — for the texts of the actual generators, that it is none of the names of the reserved tables
(`Unreserved`). The one exception is the first statement of `addColumnWithDefault`, of which only the text
before the opening tag is read: the dollar-quoted default with its two tags and the fixed `::jsonb` after it are left
out of the reading. The fixed text of `describeNamespace` is read at the end of this section in two ways: each `$`
with the characters directly around it (`describeNamespace_dollars`), and the whole text with a rule for string
literals and one for quoted names, which passes a `$` only outside both (`describeNamespace_outside`); what its names
and its literals are is not stated. That PostgreSQL reads
identifiers by this rule, that it starts a string literal, a comment, a
dollar quote or an identifier with Unicode escapes nowhere else, and what it does with the rest of the text, stays
outside. -/

section Names

/-- Reading a whole text from left to right with the quoted-identifier rule and nothing else: a character other than
    `"` is passed over, and at a `"` the name is what `readQuoted` reads up to the closing `"`, after which the reading
    goes on. `NamesRead text names` says that the text is read to its end in this way and that the names read are
    exactly `names`, in order. It is this file's reading, not PostgreSQL's lexer: it knows no string literal, no
    dollar quote and no comment, so it says something only about a text that has none of them around a `"`. -/
inductive NamesRead : List Char → List String → Prop
  | done : NamesRead [] []
  | skip (c : Char) (rest : List Char) (names : List String) (hc : c ≠ '"') (h : NamesRead rest names) :
      NamesRead (c :: rest) names
  | name (s : String) (body rest : List Char) (names : List String)
      (hread : readQuoted body = some (s.toList, rest)) (h : NamesRead rest names) :
      NamesRead ('"' :: body) (s :: names)

/-- The reading is a function of the text: one text is not read as two different lists of names. -/
theorem NamesRead.unique {text : List Char} {names names' : List String}
    (h : NamesRead text names) (h' : NamesRead text names') : names = names' := by
  induction h generalizing names' with
  | done => cases h'; rfl
  | skip c rest names hc _ ih =>
    cases h' with
    | skip _ _ _ _ h2 => exact ih h2
    | name => exact absurd rfl hc
  | name s body rest names hread _ ih =>
    cases h' with
    | skip _ _ _ hc _ => exact absurd rfl hc
    | name s' _ rest' names2 hread' h2 =>
      rw [hread] at hread'
      simp only [Option.some.injEq, Prod.mk.injEq] at hread'
      obtain ⟨hs, hr⟩ := hread'
      subst hr
      rw [String.toList_inj.mp hs, ih h2]

/-- Whether a character outside a quoted name may stand where it does, given the character after it (`none` at the end
    of the text): it is not `'` and not `&`; it is not a `-` followed by `-`, nor a `/` followed by `*`; and if it is
    `$`, a digit follows (`bareNext_iff`). A text whose characters outside the quoted names all pass has no `'` (which
    every string literal other than a dollar quote holds), no `--` and no `/*` (the two openings of a comment), no `$`
    other than one followed by a digit (a dollar quote opens with `$` followed by a tag or by `$`), and no `&` (the
    prefix `U&` or `u&` of an identifier with Unicode escapes ends in it). -/
def bareNext (c : Char) (next : Option Char) : Bool :=
  c != '\'' && c != '&' && !(c == '-' && next == some '-') && !(c == '/' && next == some '*') &&
    (c != '$' || next.any Char.isDigit)

/-- `bareNext` as a statement. -/
theorem bareNext_iff (c : Char) (next : Option Char) :
    bareNext c next = true ↔ c ≠ '\'' ∧ c ≠ '&' ∧ ¬(c = '-' ∧ next = some '-') ∧ ¬(c = '/' ∧ next = some '*') ∧
      (c = '$' → ∃ d, next = some d ∧ d.isDigit = true) := by
  simp only [bareNext, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
    Bool.or_eq_true, beq_eq_false_iff_ne, Option.any_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨h1, h0⟩, h2⟩, h3⟩, h4⟩
    refine ⟨h1, h0, ?_, ?_, ?_⟩
    · rintro ⟨hc, hn⟩
      rcases h2 with h | h
      · exact h hc
      · exact h hn
    · rintro ⟨hc, hn⟩
      rcases h3 with h | h
      · exact h hc
      · exact h hn
    · intro hc
      rcases h4 with h | h
      · exact absurd hc h
      · exact h
  · rintro ⟨h1, h0, h2, h3, h4⟩
    refine ⟨⟨⟨⟨h1, h0⟩, ?_⟩, ?_⟩, ?_⟩
    · by_cases hc : c = '-'
      · exact .inr fun hn => h2 ⟨hc, hn⟩
      · exact .inl hc
    · by_cases hc : c = '/'
      · exact .inr fun hn => h3 ⟨hc, hn⟩
      · exact .inl hc
    · by_cases hc : c = '$'
      · exact .inr (h4 hc)
      · exact .inl hc

/-- `NamesRead` with one more condition on the characters passed over: each character outside a quoted name passes
    `bareNext` with the character after it. So `BareRead text names` says that the text is read to its end by the
    quoted-identifier rule, that the names read are exactly `names`, and that outside those names the text holds no
    `'`, no `&`, no `--`, no `/*`, and no `$` other than one followed by a digit. Like `NamesRead` it is this file's
    reading and not PostgreSQL's lexer: that PostgreSQL starts a string literal, a comment, a dollar quote or an
    identifier with Unicode escapes only at those characters is not stated here. -/
inductive BareRead : List Char → List String → Prop
  | done : BareRead [] []
  | skip (c : Char) (rest : List Char) (names : List String) (hc : c ≠ '"') (hb : bareNext c rest.head? = true)
      (h : BareRead rest names) : BareRead (c :: rest) names
  | name (s : String) (body rest : List Char) (names : List String)
      (hread : readQuoted body = some (s.toList, rest)) (h : BareRead rest names) :
      BareRead ('"' :: body) (s :: names)

/-- A text read by `BareRead` is read by `NamesRead` to the same names. -/
theorem BareRead.namesRead {text : List Char} {names : List String} (h : BareRead text names) :
    NamesRead text names := by
  induction h with
  | done => exact .done
  | skip c rest names hc _ _ ih => exact .skip c rest names hc ih
  | name s body rest names hread _ ih => exact .name s body rest names hread ih

private theorem dropWhile_digits (ds rest : List Char) (hd : ∀ c ∈ ds, c.isDigit = true)
    (hr : rest.head? = some ':') : ((ds ++ rest).dropWhile Char.isDigit).head? = some ':' := by
  induction ds with
  | nil =>
    cases rest with
    | nil => simp at hr
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq] at hr
      subst hr
      simp [show ':'.isDigit = false from by decide]
  | cons d ds ih =>
    simp only [List.cons_append, List.dropWhile_cons, hd d (by simp), ↓reduceIte]
    exact ih fun c hc => hd c (by simp [hc])

private theorem digits_then_colon (rest : List Char) (h : (rest.dropWhile Char.isDigit).head? = some ':') :
    ∃ ds post, rest = ds ++ ':' :: post ∧ ∀ d ∈ ds, d.isDigit = true := by
  induction rest with
  | nil => simp at h
  | cons c cs ih =>
    simp only [List.dropWhile_cons] at h
    cases hc : c.isDigit with
    | true =>
      simp only [hc, ↓reduceIte] at h
      obtain ⟨ds, post, rfl, hd⟩ := ih h
      exact ⟨c :: ds, post, rfl, fun d hm => by
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hc
        · exact hd d hm⟩
    | false =>
      simp only [hc, Bool.false_eq_true, ↓reduceIte, List.head?_cons, Option.some.injEq] at h
      subst h
      exact ⟨[], cs, rfl, by simp⟩

/-- Whether a `$` outside a quoted name stands where a placeholder may, given the character before it (`none` at the
    start of the text) and the text after it: the character before it is a space or `(`, and the digits after it are
    followed by `:` (`placed_iff`). A space and `(` cannot continue an identifier, and `:` cannot continue a number
    or an identifier. -/
def placed (prev : Option Char) (rest : List Char) : Bool :=
  (prev == some ' ' || prev == some '(') && (rest.dropWhile Char.isDigit).head? == some ':'

/-- `placed` as a statement: the character before is a space or `(`, and the text after is some digits (possibly
    none here; `bareNext` asks for the first) and then `:`. -/
theorem placed_iff (prev : Option Char) (rest : List Char) :
    placed prev rest = true ↔ (prev = some ' ' ∨ prev = some '(') ∧
      ∃ ds post, rest = ds ++ ':' :: post ∧ ∀ d ∈ ds, d.isDigit = true := by
  simp only [placed, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  refine and_congr Iff.rfl ⟨fun h => digits_then_colon rest h, ?_⟩
  · rintro ⟨ds, post, rfl, hd⟩
    exact dropWhile_digits ds (':' :: post) hd rfl

/-- `BareRead` with one more condition, on every `$` passed over (a `$` outside a quoted name): it passes `placed`
    with the character before it and the text after it. The first argument is the character before the text (`none`
    for a whole text; after a quoted name it is the closing `"`). So `PlacedRead none text names` says what
    `BareRead text names` says and, besides, that every `$` outside the quoted names comes directly after a space or
    `(` and that the digits after it are directly followed by `:`. Like `BareRead` it is this file's reading and not
    PostgreSQL's lexer: that PostgreSQL reads a `$` and digits so placed as one parameter is not stated here. -/
inductive PlacedRead : Option Char → List Char → List String → Prop
  | done (prev : Option Char) : PlacedRead prev [] []
  | skip (prev : Option Char) (c : Char) (rest : List Char) (names : List String) (hc : c ≠ '"')
      (hb : bareNext c rest.head? = true) (hp : c = '$' → placed prev rest = true)
      (h : PlacedRead (some c) rest names) : PlacedRead prev (c :: rest) names
  | name (prev : Option Char) (s : String) (body rest : List Char) (names : List String)
      (hread : readQuoted body = some (s.toList, rest)) (h : PlacedRead (some '"') rest names) :
      PlacedRead prev ('"' :: body) (s :: names)

/-- A text read by `PlacedRead` is read by `BareRead` to the same names. -/
theorem PlacedRead.bareRead {prev : Option Char} {text : List Char} {names : List String}
    (h : PlacedRead prev text names) : BareRead text names := by
  induction h with
  | done => exact .done
  | skip _ c rest names hc hb _ _ ih => exact .skip c rest names hc hb ih
  | name _ s body rest names hread _ ih => exact .name s body rest names hread ih

/-- What `QualifiedRead` asks where a quoted name ends, of the name `s` just read and of the text `rest` after its
    closing `"`: if the name is `public` and a `.` follows directly, then a quoted name follows that `.` directly, and
    the name read there satisfies `P`. Nothing is asked of a name other than `public`, nor of `public` when no `.`
    follows it directly. -/
def QualifierChecked (P : String → Prop) (s : String) (rest : List Char) : Prop :=
  s = "public" → rest.head? = some '.' →
    ∃ t body after, rest = '.' :: '"' :: body ∧ readQuoted body = some (t.toList, after) ∧ P t

/-- `PlacedRead` with two more conditions. Every `.` passed over (a `.` outside a quoted name) comes directly after a
    `"`: read from the start of a whole text (first argument `none`), that `"` is the closing `"` of the name read just
    before, since a `"` is never passed over. And every name read passes `QualifierChecked P` with the text after it:
    where the name `public` is directly followed by `.`, a quoted name follows directly and satisfies `P`. So
    `QualifiedRead P none text names` says what `PlacedRead none text names` says and, besides, that outside the
    quoted names the text has no `.` other than one directly after a quoted name, and that every name written as
    `"public".` and a quoted name directly after it satisfies `P`. Like the readings above it is this file's reading
    and not PostgreSQL's lexer: that PostgreSQL takes a table from the schema `public` only where the text names it
    so, or through the connection's `search_path` where the text gives no schema, is not stated here; the reading
    also says nothing about a name qualified with a schema other than `public`. -/
inductive QualifiedRead (P : String → Prop) : Option Char → List Char → List String → Prop
  | done (prev : Option Char) : QualifiedRead P prev [] []
  | skip (prev : Option Char) (c : Char) (rest : List Char) (names : List String) (hc : c ≠ '"')
      (hb : bareNext c rest.head? = true) (hp : c = '$' → placed prev rest = true)
      (hd : c = '.' → prev = some '"') (h : QualifiedRead P (some c) rest names) :
      QualifiedRead P prev (c :: rest) names
  | name (prev : Option Char) (s : String) (body rest : List Char) (names : List String)
      (hread : readQuoted body = some (s.toList, rest)) (hq : QualifierChecked P s rest)
      (h : QualifiedRead P (some '"') rest names) : QualifiedRead P prev ('"' :: body) (s :: names)

/-- A text read by `QualifiedRead` is read by `PlacedRead` to the same names. -/
theorem QualifiedRead.placedRead {P : String → Prop} {prev : Option Char} {text : List Char} {names : List String}
    (h : QualifiedRead P prev text names) : PlacedRead prev text names := by
  induction h with
  | done prev => exact .done prev
  | skip prev c rest names hc hb hp _ _ ih => exact .skip prev c rest names hc hb hp ih
  | name prev s body rest names hread _ _ ih => exact .name prev s body rest names hread ih

/-- The reading with a weaker condition on the names after `"public".`: if every name that satisfies `P` satisfies
    `Q`, a text read by `QualifiedRead P` is read by `QualifiedRead Q` to the same names. -/
theorem QualifiedRead.mono {P Q : String → Prop} (hPQ : ∀ t, P t → Q t) {prev : Option Char} {text : List Char}
    {names : List String} (h : QualifiedRead P prev text names) : QualifiedRead Q prev text names := by
  induction h with
  | done prev => exact .done prev
  | skip prev c rest names hc hb hp hd _ ih => exact .skip prev c rest names hc hb hp hd ih
  | name prev s body rest names hread hq _ ih =>
    refine .name prev s body rest names hread (fun hs hr => ?_) ih
    obtain ⟨t, body', after, e, hrd, hp⟩ := hq hs hr
    exact ⟨t, body', after, e, hrd, hPQ t hp⟩

/-- `t` is none of the names of nyxis's reserved tables (`outboxTable`, `receivedTable`, `appliedTable`). -/
def Unreserved (t : String) : Prop := t ≠ outboxTable ∧ t ≠ receivedTable ∧ t ≠ appliedTable

/-- What the condition of `QualifiedRead` gives for the first quoted name of a text: if the text starts with characters
    none of which is `"`, then `quoted "public"`, a `.`, `quoted t` and a rest that does not start with `"`, and the
    text is read by `QualifiedRead P`, then `t` satisfies `P`. (The statement is only about a qualified name that is
    the first quoted name of the text; for a later one the condition is the same, in the definition, and is not
    restated as a theorem.) -/
theorem QualifiedRead.public_table {P : String → Prop} {prev : Option Char} (pre : List Char) (hpre : '"' ∉ pre)
    (t : String) (rest : List Char) (hrest : rest.head? ≠ some '"') {names : List String}
    (h : QualifiedRead P prev (pre ++ ((quoted "public").toList ++ '.' :: ((quoted t).toList ++ rest))) names) :
    P t := by
  induction pre generalizing prev names with
  | nil =>
    obtain ⟨body1, hb1, hrd1⟩ := quoted_read "public" ('.' :: ((quoted t).toList ++ rest)) (by simp)
    obtain ⟨body2, hb2, hrd2⟩ := quoted_read t rest hrest
    rw [List.nil_append, hb1] at h
    cases h with
    | skip _ _ _ _ hc => exact absurd rfl hc
    | name _ s _ rest' names' hread hq _ =>
      rw [hrd1] at hread
      simp only [Option.some.injEq, Prod.mk.injEq] at hread
      obtain ⟨hs, hr⟩ := hread
      subst hr
      obtain ⟨t', body', after, e, hrd, hp⟩ := hq (String.toList_inj.mp hs).symm (by simp)
      rw [hb2] at e
      simp only [List.cons.injEq, true_and] at e
      subst e
      rw [hrd2] at hrd
      simp only [Option.some.injEq, Prod.mk.injEq] at hrd
      rw [String.toList_inj.mp hrd.1]
      exact hp
  | cons c cs ih =>
    have hc : c ≠ '"' := fun e => hpre (by simp [e])
    rw [List.cons_append] at h
    cases h with
    | skip _ _ _ _ _ _ _ _ h' => exact ih (fun hm => hpre (by simp [hm])) h'
    | name => exact absurd rfl hc

private def endOk (c : Char) : Bool := c != '-' && c != '/' && c != '$'

private def lastOr (prev : Option Char) : List Char → Option Char
  | [] => prev
  | c :: cs => lastOr (some c) cs

private theorem lastOr_append (prev : Option Char) (a b : List Char) :
    lastOr prev (a ++ b) = lastOr (lastOr prev a) b := by
  induction a generalizing prev with
  | nil => rfl
  | cons c cs ih => exact ih (some c)

private theorem lastOr_concat (prev : Option Char) (l : List Char) (c : Char) : lastOr prev (l ++ [c]) = some c := by
  rw [lastOr_append]; rfl

private def lastOk (l : List Char) : Bool :=
  match lastOr none l with
  | some c => c == ' ' || c == '('
  | none => false

private theorem lastOk_any (l : List Char) (h : lastOk l = true) (prev : Option Char) :
    lastOr prev l = some ' ' ∨ lastOr prev l = some '(' := by
  cases l with
  | nil => simp [lastOk, lastOr] at h
  | cons c cs =>
    have e : lastOr prev (c :: cs) = lastOr none (c :: cs) := rfl
    rw [e]
    unfold lastOk at h
    split at h
    · rename_i x hx
      rw [hx]
      simpa using h
    · cases h

/-- The check on a literal piece. `ok` says whether the character before the piece is a space or `(`. -/
private def plain (ok : Bool) : List Char → Bool
  | [] => true
  | c :: cs => c != '"' && c != '.' && bareNext c cs.head? && (!cs.isEmpty || endOk c) &&
      (c != '$' || (ok && (cs.dropWhile Char.isDigit).head? == some ':')) && plain (c == ' ' || c == '(') cs

/-- The check on a literal piece that ends with the `$` of a placeholder whose digits follow the piece. -/
private def plainDollar (ok : Bool) : List Char → Bool
  | [] => false
  | c :: cs =>
    if cs.isEmpty then c == '$' && ok
    else c != '"' && c != '$' && c != '.' && bareNext c cs.head? && plainDollar (c == ' ' || c == '(') cs

private def plainStart : List Char → Bool
  | c :: _ => c != '"' && c != '.'
  | [] => false

/-- What may follow a piece: a text that starts neither with `"` nor with `.`. -/
private def Free (rest : List Char) : Prop := rest.head? ≠ some '"' ∧ rest.head? ≠ some '.'

variable {P : String → Prop}

private def Reads (P : String → Prop) (s : String) (ns : List String) : Prop :=
  ∀ prev rest more, Free rest → QualifiedRead P (lastOr prev s.toList) rest more →
    QualifiedRead P prev (s.toList ++ rest) (ns ++ more)

/-- `Reads` for a piece that starts with the `$` of a placeholder: only after a space or `(`. -/
private def ReadsAfter (P : String → Prop) (s : String) (ns : List String) : Prop :=
  ∀ prev rest more, (prev = some ' ' ∨ prev = some '(') → Free rest →
    QualifiedRead P (lastOr prev s.toList) rest more → QualifiedRead P prev (s.toList ++ rest) (ns ++ more)

private def Colon (b : String) : Prop := ∀ rest, (b.toList ++ rest).head? = some ':'

private theorem colon_lit (lit b : String) (h : lit.toList.head? = some ':') : Colon (lit ++ b) := by
  intro rest
  rw [String.toList_append, List.append_assoc]
  cases hl : lit.toList with
  | nil => rw [hl] at h; cases h
  | cons c cs => rw [hl] at h; simpa using h

private theorem colon_plain (lit : String) (h : lit.toList.head? = some ':') : Colon lit := by
  intro rest
  cases hl : lit.toList with
  | nil => rw [hl] at h; cases h
  | cons c cs => rw [hl] at h; simpa using h

private theorem bareNext_end (c : Char) (next : Option Char) (h : bareNext c none = true) (he : endOk c = true) :
    bareNext c next = true := by
  simp only [bareNext, endOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at h he ⊢
  simp [he.1.1, he.1.2, he.2, h.1.1.1.1, h.1.1.1.2]

private theorem dropWhile_head_append (l rest : List Char)
    (h : (l.dropWhile Char.isDigit).head? = some ':') :
    ((l ++ rest).dropWhile Char.isDigit).head? = some ':' := by
  induction l with
  | nil => simp at h
  | cons c cs ih =>
    simp only [List.cons_append, List.dropWhile_cons] at h ⊢
    cases hc : c.isDigit with
    | true => simp only [hc, ↓reduceIte] at h ⊢; exact ih h
    | false => simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢; simpa using h

private theorem placedRead_plain (ok : Bool) (prev : Option Char) (l rest : List Char) (more : List String)
    (hl : plain ok l = true) (hok : ok = true → prev = some ' ' ∨ prev = some '(')
    (h : QualifiedRead P (lastOr prev l) rest more) : QualifiedRead P prev (l ++ rest) more := by
  induction l generalizing ok prev with
  | nil => exact h
  | cons c cs ih =>
    simp only [plain, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hl
    obtain ⟨⟨⟨⟨⟨hq, hdot⟩, hb⟩, he⟩, hd⟩, hp⟩ := hl
    refine .skip prev c _ more hq ?_ ?_ (fun hc => absurd hc hdot) (ih _ (some c) hp (by simp) h)
    · cases cs with
      | nil =>
        rcases he with he | he
        · simp at he
        · exact bareNext_end c _ hb he
      | cons d ds => exact hb
    · intro hc
      rcases hd with hd | ⟨hd, hcol⟩
      · exact absurd hc hd
      · have := hok hd
        simp only [placed, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
        exact ⟨this, dropWhile_head_append _ _ hcol⟩

private theorem plain_mono (ok : Bool) (l : List Char) (h : plain false l = true) : plain ok l = true := by
  cases l with
  | nil => rfl
  | cons c cs =>
    simp only [plain, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
      Bool.false_eq_true, false_and, or_false] at h ⊢
    exact ⟨⟨h.1.1, .inl h.1.2⟩, h.2⟩

private theorem digit_plain (c : Char) (h : c.isDigit = true) :
    c ≠ '"' ∧ c ≠ '$' ∧ c ≠ '.' ∧ endOk c = true ∧ ∀ next, bareNext c next = true := by
  have ne : ∀ d : Char, d.isDigit = false → c ≠ d := by
    rintro d hd rfl
    rw [h] at hd
    exact absurd hd (by decide)
  have h1 := ne '"' (by decide)
  have h2 := ne '\'' (by decide)
  have h3 := ne '-' (by decide)
  have h4 := ne '/' (by decide)
  have h5 := ne '$' (by decide)
  have h6 := ne '&' (by decide)
  refine ⟨h1, h5, ne '.' (by decide), by simp [endOk, h3, h4, h5],
    fun next => by simp [bareNext, h2, h3, h4, h5, h6]⟩

private theorem plain_digits (ok : Bool) (l : List Char) (h : ∀ c ∈ l, c.isDigit = true) : plain ok l = true := by
  induction l generalizing ok with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨h1, h5, h7, h2, h3⟩ := digit_plain c (h c (by simp))
    simp only [plain, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true]
    exact ⟨⟨⟨⟨⟨h1, h7⟩, h3 _⟩, .inr h2⟩, .inl h5⟩, ih _ fun x hx => h x (by simp [hx])⟩

private theorem placedRead_dollar (ok : Bool) (prev : Option Char) (l ds rest : List Char) (more : List String)
    (hl : plainDollar ok l = true) (hok : ok = true → prev = some ' ' ∨ prev = some '(')
    (hd : ∀ c ∈ ds, c.isDigit = true) (hne : ds ≠ []) (hcol : rest.head? = some ':')
    (h : QualifiedRead P (lastOr prev (l ++ ds)) rest more) : QualifiedRead P prev (l ++ (ds ++ rest)) more := by
  induction l generalizing ok prev with
  | nil => simp [plainDollar] at hl
  | cons c cs ih =>
    cases cs with
    | nil =>
      have hc : c = '$' ∧ ok = true := by simpa [plainDollar] using hl
      obtain ⟨rfl, hk⟩ := hc
      cases ds with
      | nil => exact absurd rfl hne
      | cons d ds =>
        refine .skip prev '$' _ more (by decide) ?_ ?_ (fun hc => absurd hc (by decide))
          (placedRead_plain false (some '$') _ rest more (plain_digits _ _ hd) (by simp) h)
        · have := hd d (by simp)
          simp [bareNext, this]
        · intro _
          simp only [placed, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
          exact ⟨hok hk, dropWhile_digits (d :: ds) rest hd hcol⟩
    | cons e es =>
      simp only [plainDollar, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne,
        ne_eq] at hl
      exact .skip prev c _ more hl.1.1.1.1 hl.1.2 (fun hc => absurd hc hl.1.1.1.2) (fun hc => absurd hc hl.1.1.2)
        (ih _ (some c) hl.2 (by simp) h)

private theorem plainDollar_mono (ok : Bool) (l : List Char) (h : plainDollar false l = true) :
    plainDollar ok l = true := by
  cases l with
  | nil => exact h
  | cons c cs =>
    cases cs with
    | nil => simp [plainDollar] at h
    | cons e es => exact h

private theorem plainStart_head (l rest : List Char) (h : plainStart l = true) : Free (l ++ rest) := by
  cases l with
  | nil => simp [plainStart] at h
  | cons c l => simpa [plainStart, Free] using h

private theorem Reads.after {s : String} {ns : List String} (h : Reads P s ns) : ReadsAfter P s ns :=
  fun prev rest more _ hr hm => h prev rest more hr hm

private theorem reads_plain (lit : String) (h : plain false lit.toList = true) : Reads P lit [] :=
  fun prev rest more _ hm => placedRead_plain false prev _ rest more h (by simp) hm

private theorem readsAfter_plain (lit : String) (h : plain true lit.toList = true) : ReadsAfter P lit [] :=
  fun prev rest more hp _ hm => placedRead_plain true prev _ rest more h (fun _ => hp) hm

private theorem reads_quoted (s : String) : Reads P (quoted s) [s] := by
  intro prev rest more hr hm
  obtain ⟨body, hb, hrd⟩ := quoted_read s rest hr.1
  rw [hb]
  refine .name prev s body rest more hrd (fun _ hdot => absurd hdot hr.2) ?_
  have e : lastOr prev (quoted s).toList = some '"' := by
    rw [quoted_toList]
    exact lastOr_concat _ _ _
  rwa [e] at hm

private theorem reads_lit (lit b : String) (nb : List String) (h : plain false lit.toList = true) (hb : Reads P b nb) :
    Reads P (lit ++ b) nb := by
  intro prev rest more hr hm
  rw [String.toList_append, lastOr_append] at hm
  rw [String.toList_append, List.append_assoc]
  exact placedRead_plain false prev _ _ _ h (by simp) (hb _ rest more hr hm)

private theorem reads_lit_after (lit b : String) (nb : List String) (h : plain false lit.toList = true)
    (hl : lastOk lit.toList = true) (hb : ReadsAfter P b nb) : Reads P (lit ++ b) nb := by
  intro prev rest more hr hm
  rw [String.toList_append, lastOr_append] at hm
  rw [String.toList_append, List.append_assoc]
  exact placedRead_plain false prev _ _ _ h (by simp) (hb _ rest more (lastOk_any _ hl prev) hr hm)

private def Opens (t : String) : Prop := ∀ rest, Free rest → Free (t.toList ++ rest)

private theorem opens_empty : Opens "" := fun _ h => by simpa using h

private theorem opens_lit (lit b : String) (h : plainStart lit.toList = true) : Opens (lit ++ b) := by
  intro rest _
  rw [String.toList_append, List.append_assoc]
  exact plainStart_head _ _ h

private theorem opens_plain (lit : String) (h : plainStart lit.toList = true) : Opens lit :=
  fun _ _ => plainStart_head _ _ h

private theorem reads_then (a t : String) (na nb : List String) (ho : Opens t)
    (ha : Reads P a na) (hb : Reads P t nb) : Reads P (a ++ t) (na ++ nb) := by
  intro prev rest more hr hm
  rw [String.toList_append, lastOr_append] at hm
  rw [String.toList_append, List.append_assoc, List.append_assoc]
  exact ha _ _ _ (ho rest hr) (hb _ rest more hr hm)

private theorem readsAfter_then (a t : String) (na nb : List String) (ho : Opens t)
    (ha : ReadsAfter P a na) (hb : Reads P t nb) : ReadsAfter P (a ++ t) (na ++ nb) := by
  intro prev rest more hp hr hm
  rw [String.toList_append, lastOr_append] at hm
  rw [String.toList_append, List.append_assoc, List.append_assoc]
  exact ha _ _ _ hp (ho rest hr) (hb _ rest more hr hm)

private theorem reads_name (s t : String) (nb : List String) (ho : Opens t) (hb : Reads P t nb) :
    Reads P (quoted s ++ t) (s :: nb) :=
  reads_then (quoted s) t [s] nb ho (reads_quoted s) hb

private theorem placed_digits (ok : Bool) (lit : String) (n : Nat) (b : String) (nb : List String)
    (h : plainDollar ok lit.toList = true) (hc : Colon b) (hb : Reads P b nb)
    (prev : Option Char) (rest : List Char) (more : List String)
    (hok : ok = true → prev = some ' ' ∨ prev = some '(') (hr : Free rest)
    (hm : QualifiedRead P (lastOr prev (lit ++ (toString n ++ b)).toList) rest more) :
    QualifiedRead P prev ((lit ++ (toString n ++ b)).toList ++ rest) (nb ++ more) := by
  rw [String.toList_append, String.toList_append, lastOr_append, lastOr_append] at hm
  rw [String.toList_append, String.toList_append, List.append_assoc, List.append_assoc]
  have e : (toString n).toList = Nat.toDigits 10 n := Nat.toList_repr
  rw [e] at hm ⊢
  refine placedRead_dollar ok prev _ _ _ _ h hok
    (fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc) Nat.toDigits_ne_nil (hc rest) ?_
  rw [lastOr_append]
  exact hb _ rest more hr hm

private theorem reads_dollar (lit : String) (n : Nat) (b : String) (nb : List String)
    (h : plainDollar false lit.toList = true) (hc : Colon b) (hb : Reads P b nb) :
    Reads P (lit ++ (toString n ++ b)) nb :=
  fun prev rest more hr hm => placed_digits false lit n b nb h hc hb prev rest more (by simp) hr hm

private theorem readsAfter_dollar (lit : String) (n : Nat) (b : String) (nb : List String)
    (h : plainDollar true lit.toList = true) (hc : Colon b) (hb : Reads P b nb) :
    ReadsAfter P (lit ++ (toString n ++ b)) nb :=
  fun prev rest more hp hr hm => placed_digits true lit n b nb h hc hb prev rest more (fun _ => hp) hr hm

private theorem reads_intercalate (sep : String) (hs : plainStart sep.toList = true)
    (hp : plain false sep.toList = true)
    (ps : List (String × List String)) (h : ∀ p ∈ ps, Reads P p.1 p.2) :
    Reads P (sep.intercalate (ps.map (·.1))) (ps.flatMap (·.2)) := by
  induction ps with
  | nil => simpa using reads_plain "" rfl
  | cons p ps ih =>
    cases ps with
    | nil => simpa using h p (by simp)
    | cons q ps =>
      rw [List.map_cons, List.map_cons, String.intercalate_cons_cons, String.append_assoc, List.flatMap_cons]
      exact reads_then _ _ _ _ (opens_lit _ _ hs) (h p (by simp))
        (reads_lit _ _ _ hp (ih fun x hx => h x (by simp [hx])))

private theorem readsAfter_intercalate (sep : String) (hs : plainStart sep.toList = true)
    (hp : plain false sep.toList = true) (hl : lastOk sep.toList = true)
    (ps : List (String × List String)) (h : ∀ p ∈ ps, ReadsAfter P p.1 p.2) :
    ReadsAfter P (sep.intercalate (ps.map (·.1))) (ps.flatMap (·.2)) := by
  induction ps with
  | nil => simpa using (reads_plain "" rfl).after
  | cons p ps ih =>
    cases ps with
    | nil => simpa using h p (by simp)
    | cons q ps =>
      rw [List.map_cons, List.map_cons, String.intercalate_cons_cons, String.append_assoc, List.flatMap_cons]
      exact readsAfter_then _ _ _ _ (opens_lit _ _ hs) (h p (by simp))
        (reads_lit_after _ _ _ hp hl (ih fun x hx => h x (by simp [hx])))

private theorem public_eq : "\"public\"." = quoted "public" ++ "." := by decide
private theorem key_eq : "\"_nyxis_id\"" = quoted "_nyxis_id" := by decide
private theorem collate_key : " text COLLATE \"C\" PRIMARY KEY" = " text COLLATE " ++ (quoted "C" ++ " PRIMARY KEY") := by
  decide
private theorem collate_generated : " text COLLATE \"C\" GENERATED ALWAYS AS (" =
    " text COLLATE " ++ (quoted "C" ++ " GENERATED ALWAYS AS (") := by decide
private theorem collate_body : ") COLLATE \"C\"" = ") COLLATE " ++ quoted "C" := by decide

/-- A table name qualified with `ns`: the one place where a `.` is written outside a quoted name. Where `ns` is
    `public`, the table's name has to satisfy `P`. -/
private theorem reads_qualifiedIn (ns : String) (t : Table) (b : String) (nb : List String)
    (hP : ns = "public" → P t.id) (ho : Opens b) (hb : Reads P b nb) :
    Reads P (qualifiedIn ns t ++ b) (ns :: t.id :: nb) := by
  intro prev rest more hr hm
  have hfree := ho rest hr
  have e : (qualifiedIn ns t ++ b).toList ++ rest =
      (quoted ns).toList ++ ('.' :: ((quoted t.id).toList ++ (b.toList ++ rest))) := by
    simp [qualifiedIn, String.toList_append, List.append_assoc]
  obtain ⟨body2, hb2, hrd2⟩ := quoted_read t.id (b.toList ++ rest) hfree.1
  obtain ⟨body1, hb1, hrd1⟩ := quoted_read ns ('.' :: ((quoted t.id).toList ++ (b.toList ++ rest))) (by simp)
  have hq : ∀ x, lastOr x (quoted t.id).toList = some '"' := fun x => by
    rw [quoted_toList]
    exact lastOr_concat _ _ _
  have hlast : lastOr prev (qualifiedIn ns t ++ b).toList = lastOr (some '"') b.toList := by
    simp only [qualifiedIn, String.toList_append, lastOr_append, hq]
  rw [hlast] at hm
  rw [e, hb1]
  show QualifiedRead P prev _ (ns :: (t.id :: (nb ++ more)))
  refine .name prev ns body1 _ _ hrd1 ?_ ?_
  · intro hns _
    exact ⟨t.id, body2, b.toList ++ rest, by rw [hb2], hrd2, hP hns⟩
  · refine .skip (some '"') '.' _ _ (by decide) (by simp [bareNext]) (fun h => absurd h (by decide)) (fun _ => rfl) ?_
    rw [hb2]
    exact .name (some '.') t.id body2 _ _ hrd2 (fun _ hdot => absurd hdot hfree.2) (hb (some '"') rest more hr hm)

private theorem reads_qualified (t : Table) (b : String) (nb : List String) (hP : P t.id) (ho : Opens b)
    (hb : Reads P b nb) : Reads P (qualified t ++ b) ("public" :: t.id :: nb) := by
  rw [← qualifiedIn_public]
  exact reads_qualifiedIn "public" t b nb (fun _ => hP) ho hb

private theorem reads_qualified_end (t : Table) (hP : P t.id) : Reads P (qualified t) ["public", t.id] := by
  have := reads_qualified t "" [] hP opens_empty (reads_plain "" rfl)
  simpa using this

private theorem reads_done (s : String) (ns : List String) (h : Reads P s ns) : QualifiedRead P none s.toList ns := by
  have := h none [] [] (by simp [Free]) (.done _)
  simpa using this

attribute [local irreducible] quoted qualified qualifiedIn

local macro "L! " x:term : term => `(reads_lit _ _ _ (by decide) $x)
local macro "COL!" : term =>
  `((by first | exact colon_lit _ _ (by decide) | exact colon_plain _ (by decide)))
local macro "LD! " x:term : term => `(reads_dollar _ _ _ _ (by decide) COL! $x)
local macro "LA! " x:term : term => `(reads_lit_after _ _ _ (by decide) (by decide) $x)
local macro "N! " x:term : term => `(reads_name _ _ _ (opens_lit _ _ (by decide)) $x)
local macro "Q! " x:term : term => `(reads_qualified _ _ _ (by assumption) (opens_lit _ _ (by decide)) $x)
local macro "QI! " x:term : term => `(reads_qualifiedIn _ _ _ _ (by assumption) (opens_lit _ _ (by decide)) $x)
local macro "P!" : term => `(reads_plain _ (by decide))
local macro "NL!" : term => `(reads_name _ _ _ (opens_plain _ (by decide)) (reads_plain _ (by decide)))
local macro "QL!" : term =>
  `(reads_qualified _ _ _ (by assumption) (opens_plain _ (by decide)) (reads_plain _ (by decide)))

private theorem flatMap_single {α β : Type} (l : List α) (f : α → β) : l.flatMap (fun x => [f x]) = l.map f := by
  induction l <;> simp_all

private theorem flatMap_pairs {α : Type} (l : List α) (f : α → String) (g : α → List String) :
    (l.map fun x => (f x, g x)).flatMap (·.2) = l.flatMap g := by
  induction l <;> simp_all

private theorem reads_map (sep : String) (hs : plainStart sep.toList = true) (hp : plain false sep.toList = true)
    {α : Type} (l : List α) (f : α → String) (g : α → List String) (h : ∀ x ∈ l, Reads P (f x) (g x)) :
    Reads P (sep.intercalate (l.map f)) (l.flatMap g) := by
  have := reads_intercalate sep hs hp (l.map fun x => (f x, g x)) (by
    intro p hp'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp'
    exact h x hx)
  have e1 : (l.map fun x => (f x, g x)).map (·.1) = l.map f := by simp
  have e2 := flatMap_pairs l f g
  rwa [e1, e2] at this

private theorem reads_list (sep : String) (hs : plainStart sep.toList = true) (hp : plain false sep.toList = true)
    (first : String) (nf : List String) (hf : Reads P first nf)
    {α : Type} (l : List α) (f : α → String) (g : α → List String) (h : ∀ x ∈ l, Reads P (f x) (g x)) :
    Reads P (sep.intercalate (first :: l.map f)) (nf ++ l.flatMap g) := by
  have := reads_intercalate sep hs hp ((first, nf) :: l.map fun x => (f x, g x)) (by
    intro p hp'
    rcases List.mem_cons.mp hp' with rfl | hp'
    · exact hf
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp'
      exact h x hx)
  have e1 : (l.map fun x => (f x, g x)).map (·.1) = l.map f := by simp
  have e2 := flatMap_pairs l f g
  rwa [List.map_cons, List.flatMap_cons, e1, e2] at this

private theorem readsAfter_list (sep : String) (hs : plainStart sep.toList = true)
    (hp : plain false sep.toList = true) (hl : lastOk sep.toList = true)
    (first : String) (nf : List String) (hf : ReadsAfter P first nf)
    {α : Type} (l : List α) (f : α → String) (g : α → List String) (h : ∀ x ∈ l, ReadsAfter P (f x) (g x)) :
    ReadsAfter P (sep.intercalate (first :: l.map f)) (nf ++ l.flatMap g) := by
  have := readsAfter_intercalate sep hs hp hl ((first, nf) :: l.map fun x => (f x, g x)) (by
    intro p hp'
    rcases List.mem_cons.mp hp' with rfl | hp'
    · exact hf
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp'
      exact h x hx)
  have e1 : (l.map fun x => (f x, g x)).map (·.1) = l.map f := by simp
  have e2 := flatMap_pairs l f g
  rwa [List.map_cons, List.flatMap_cons, e1, e2] at this

private theorem reads_keyed (columns : List String) :
    Reads P (", ".intercalate ("\"_nyxis_id\"" :: columns.map quoted)) ("_nyxis_id" :: columns) := by
  have := reads_list (P := P) ", " (by decide) (by decide) "\"_nyxis_id\"" ["_nyxis_id"]
    (by have h := reads_quoted (P := P) "_nyxis_id"; rwa [← key_eq] at h) columns quoted (fun c => [c])
    (fun x _ => reads_quoted x)
  rwa [flatMap_single, List.map_id'] at this

private theorem reads_columns (columns : List String) : Reads P (", ".intercalate (columns.map quoted)) columns := by
  have := reads_map (P := P) ", " (by decide) (by decide) columns quoted (fun c => [c]) (fun x _ => reads_quoted x)
  rwa [flatMap_single, List.map_id'] at this

private theorem addColumn_reads (t : Table) (column : String) (ht : P t.id) :
    Reads P ("ALTER TABLE " ++ qualified t ++ " ADD COLUMN " ++ quoted column ++ " jsonb")
      ["public", t.id, column] := by
  simp only [String.append_assoc]
  exact L! Q! L! NL!

private theorem addDefault_reads (t : Table) (column : String) (ht : P t.id) :
    Reads P ("ALTER TABLE " ++ qualified t ++ " ADD COLUMN " ++ quoted column ++ " jsonb DEFAULT ")
      ["public", t.id, column] := by
  simp only [String.append_assoc]
  exact L! Q! L! NL!

private theorem dropDefault_reads (t : Table) (column : String) (ht : P t.id) :
    Reads P ("ALTER TABLE " ++ qualified t ++ " ALTER COLUMN " ++ quoted column ++ " DROP DEFAULT")
      ["public", t.id, column] := by
  simp only [String.append_assoc]
  exact L! Q! L! NL!

private theorem dropColumn_reads (t : Table) (column : String) (ht : P t.id) :
    Reads P ("ALTER TABLE " ++ qualified t ++ " DROP COLUMN " ++ quoted column) ["public", t.id, column] := by
  simp only [String.append_assoc]
  exact L! Q! L! reads_quoted _

private theorem dropTables_reads (tables : List Table) (ht : ∀ t ∈ tables, P t.id) :
    Reads P ("DROP TABLE " ++ String.intercalate ", " (tables.map qualified))
      (tables.flatMap fun t => ["public", t.id]) :=
  L! reads_map ", " (by decide) (by decide) tables qualified _ (fun t hm => reads_qualified_end t (ht t hm))

private theorem lockShare_reads (t : Table) (ht : P t.id) :
    Reads P ("LOCK TABLE " ++ qualified t ++ " IN SHARE MODE") ["public", t.id] := by
  simp only [String.append_assoc]
  exact L! QL!

private theorem unique_reads (columns : List String) (lit : String) (hs : plainStart lit.toList = true)
    (hp : plain false lit.toList = true) :
    Reads P (String.intercalate ", " (columns.map quoted) ++ lit) columns := by
  have := reads_then (P := P) _ lit _ [] (opens_plain _ hs) (reads_columns columns) (reads_plain _ hp)
  simpa using this

private theorem addUnique_reads (u : Unique) (ht : P u.table.id) :
    Reads P ("ALTER TABLE " ++ qualified u.table ++ " ADD UNIQUE (" ++ String.intercalate ", " (u.columns.map quoted) ++
      ")") ("public" :: u.table.id :: u.columns) := by
  simp only [String.append_assoc]
  exact L! Q! L! unique_reads _ _ (by decide) (by decide)

private theorem select_reads (t : Table) (columns : List String) (b : String) (nb : List String) (ho : Opens b)
    (hb : Reads P b nb) (ht : P t.id) :
    Reads P ("SELECT " ++ String.intercalate ", " ("\"_nyxis_id\"" :: columns.map quoted) ++ " FROM " ++
      qualified t ++ b) ("_nyxis_id" :: columns ++ "public" :: t.id :: nb) := by
  simp only [String.append_assoc]
  exact L! reads_then _ _ ("_nyxis_id" :: columns) _ (opens_lit _ _ (by decide)) (reads_keyed columns)
    (L! reads_qualified _ _ _ ht ho hb)

private theorem selectTable_reads (t : Table) (columns : List String) (ht : P t.id) :
    Reads P ("SELECT " ++ String.intercalate ", " ("\"_nyxis_id\"" :: columns.map quoted) ++ " FROM " ++
      qualified t) ("_nyxis_id" :: columns ++ ["public", t.id]) := by
  have := select_reads t columns "" [] opens_empty (reads_plain _ rfl) ht
  simpa using this

private theorem items_reads (ps : List (String × List String)) (h : ∀ p ∈ ps, Reads P p.1 p.2) (lit : String)
    (hs : plainStart lit.toList = true) (hp : plain false lit.toList = true) :
    Reads P (String.intercalate ", " (ps.map (·.1)) ++ lit) (ps.flatMap (·.2)) := by
  have := reads_then (P := P) _ lit _ [] (opens_plain _ hs) (reads_intercalate ", " (by decide) (by decide) ps h)
    (reads_plain _ hp)
  simpa using this

private theorem createTableIn_reads (ns : String) (table : Table) (columns : List Column)
    (references : List Reference) (uniques : List Unique) (ht : ns = "public" → P table.id) :
    Reads P ("CREATE TABLE " ++ qualifiedIn ns table ++ " (" ++ String.intercalate ", " (
        ("\"_nyxis_id\"" ++ " text COLLATE \"C\" PRIMARY KEY") :: columns.map (fun x => quoted x ++ " jsonb") ++
        references.map (fun r =>
          quoted (refColumn r.column) ++ " text COLLATE \"C\" GENERATED ALWAYS AS (" ++ quoted r.column ++
            " ->> 3) STORED") ++
        uniques.map (fun u => "UNIQUE (" ++ String.intercalate ", " (u.columns.map quoted) ++ ")")) ++ ")")
      (ns :: table.id :: "_nyxis_id" :: "C" :: (columns ++
        references.flatMap (fun r => [refColumn r.column, "C", r.column]) ++ uniques.flatMap (·.columns))) := by
  let ps : List (String × List String) :=
    ("\"_nyxis_id\"" ++ " text COLLATE \"C\" PRIMARY KEY", ["_nyxis_id", "C"]) ::
      (columns.map (fun x => (quoted x ++ " jsonb", [x])) ++
      references.map (fun r => (quoted (refColumn r.column) ++ " text COLLATE \"C\" GENERATED ALWAYS AS (" ++
        quoted r.column ++ " ->> 3) STORED", [refColumn r.column, "C", r.column])) ++
      uniques.map (fun u => ("UNIQUE (" ++ String.intercalate ", " (u.columns.map quoted) ++ ")", u.columns)))
  have hps : ∀ p ∈ ps, Reads P p.1 p.2 := by
    intro p hp
    simp only [ps, List.mem_cons, List.mem_append, List.mem_map] at hp
    rcases hp with rfl | (⟨x, -, rfl⟩ | ⟨r, -, rfl⟩) | ⟨u, -, rfl⟩
    · show Reads P ("\"_nyxis_id\"" ++ " text COLLATE \"C\" PRIMARY KEY") ["_nyxis_id", "C"]
      rw [key_eq, collate_key]
      exact N! L! NL!
    · exact NL!
    · show Reads P (quoted (refColumn r.column) ++ " text COLLATE \"C\" GENERATED ALWAYS AS (" ++ quoted r.column ++
        " ->> 3) STORED") [refColumn r.column, "C", r.column]
      simp only [collate_generated, String.append_assoc]
      exact N! L! N! L! NL!
    · show Reads P ("UNIQUE (" ++ String.intercalate ", " (u.columns.map quoted) ++ ")") u.columns
      simp only [String.append_assoc]
      exact L! unique_reads _ _ (by decide) (by decide)
  have e1 : ("\"_nyxis_id\"" ++ " text COLLATE \"C\" PRIMARY KEY") :: columns.map (fun x => quoted x ++ " jsonb") ++
        references.map (fun r =>
          quoted (refColumn r.column) ++ " text COLLATE \"C\" GENERATED ALWAYS AS (" ++ quoted r.column ++
            " ->> 3) STORED") ++
        uniques.map (fun u => "UNIQUE (" ++ String.intercalate ", " (u.columns.map quoted) ++ ")") =
      ps.map (·.1) := by
    simp [ps, List.map_append, List.map_map, Function.comp_def]
  have e2 : "_nyxis_id" :: "C" :: (columns ++
        references.flatMap (fun r => [refColumn r.column, "C", r.column]) ++ uniques.flatMap (·.columns)) =
      ps.flatMap (·.2) := by
    simp [ps, List.flatMap_append, List.flatMap_map]
  rw [e1, e2]
  simp only [String.append_assoc]
  exact L! QI! L! items_reads ps hps _ (by decide) (by decide)

private theorem createTable_reads (table : Table) (columns : List Column) (references : List Reference)
    (uniques : List Unique) (ht : P table.id) :
    Reads P ("CREATE TABLE " ++ qualified table ++ " (" ++ String.intercalate ", " (
        ("\"_nyxis_id\"" ++ " text COLLATE \"C\" PRIMARY KEY") :: columns.map (fun x => quoted x ++ " jsonb") ++
        references.map (fun r =>
          quoted (refColumn r.column) ++ " text COLLATE \"C\" GENERATED ALWAYS AS (" ++ quoted r.column ++
            " ->> 3) STORED") ++
        uniques.map (fun u => "UNIQUE (" ++ String.intercalate ", " (u.columns.map quoted) ++ ")")) ++ ")")
      ("public" :: table.id :: "_nyxis_id" :: "C" :: (columns ++
        references.flatMap (fun r => [refColumn r.column, "C", r.column]) ++ uniques.flatMap (·.columns))) := by
  have := createTableIn_reads "public" table columns references uniques (fun _ => ht)
  rwa [qualifiedIn_public] at this

private theorem referenceIn_reads (ns : String) (r : Reference) (ht : ns = "public" → P r.table.id)
    (hg : ns = "public" → P r.target.id) :
    Reads P ("ALTER TABLE " ++ qualifiedIn ns r.table ++ " ADD CONSTRAINT " ++
        quoted (r.table.id ++ "_" ++ r.column ++ "_fkey") ++ " FOREIGN KEY (" ++ quoted (refColumn r.column) ++
        ") REFERENCES " ++ qualifiedIn ns r.target ++ " (" ++ "\"_nyxis_id\"" ++ ") ON DELETE RESTRICT")
      [ns, r.table.id, r.table.id ++ "_" ++ r.column ++ "_fkey", refColumn r.column, ns, r.target.id,
        "_nyxis_id"] := by
  simp only [key_eq, String.append_assoc]
  exact L! QI! L! N! L! N! L! QI! L! NL!

private theorem indexIn_reads (ns : String) (r : Reference) (ht : ns = "public" → P r.table.id) :
    Reads P ("CREATE INDEX " ++ quoted (r.table.id ++ "_" ++ r.column ++ "_ref_idx") ++ " ON " ++
        qualifiedIn ns r.table ++ " (" ++ quoted (refColumn r.column) ++ ")")
      [r.table.id ++ "_" ++ r.column ++ "_ref_idx", ns, r.table.id, refColumn r.column] := by
  simp only [String.append_assoc]
  exact L! N! L! QI! L! NL!

private theorem keyCondition_reads : Reads P keyCondition ["_nyxis_id"] := by
  rw [keyCondition, key_eq, String.append_assoc]
  exact L! NL!

private theorem keyCondition_opens : Opens keyCondition := by
  rw [keyCondition, String.append_assoc]
  exact opens_lit _ _ (by decide)

/-- The names in the statement for one operation, in the order they are written: for a read the primary-key column, the
    declared columns, the qualifier, the table and the primary-key column of the condition; for a delete the qualifier,
    the table and the primary-key column; for an insert the qualifier, the table, the primary-key column, the row's
    columns and the primary-key column of `ON CONFLICT`; for an update the qualifier, the table, the row's columns and
    the primary-key column of the condition. -/
def operationNames (columns : List Column) : Operation → List String
  | .read t _ => "_nyxis_id" :: columns ++ ["public", t.id, "_nyxis_id"]
  | .delete t _ => ["public", t.id, "_nyxis_id"]
  | .insert t _ row => "public" :: t.id :: "_nyxis_id" :: row.toList.map (·.1) ++ ["_nyxis_id"]
  | .update t _ row => "public" :: t.id :: row.toList.map (·.1) ++ ["_nyxis_id"]

private theorem zipIdx_first {α β : Type} (k : α → β) (l : List α) (n : Nat) :
    (l.zipIdx n).map (fun x => k x.1) = l.map k := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih => simp only [List.zipIdx_cons, List.map_cons, ih]

private theorem flatMap_none {α β : Type} (l : List α) : l.flatMap (fun _ => ([] : List β)) = [] := by
  induction l <;> simp_all

private theorem placeholder_reads (n : Nat) : ReadsAfter P ("$" ++ toString n ++ "::jsonb") [] := by
  simp only [String.append_assoc]
  exact readsAfter_dollar _ _ _ _ (by decide) (colon_plain _ (by decide)) P!

private theorem operationText_reads (columns : List Column) (op : Operation) (ht : P op.target.ty.id) :
    Reads P (operationText columns op) (operationNames columns op) := by
  cases op with
  | read t k => exact select_reads t columns _ _ keyCondition_opens keyCondition_reads ht
  | delete t k =>
    show Reads P ("DELETE FROM " ++ qualified t ++ keyCondition) _
    rw [String.append_assoc]
    exact L! reads_qualified _ _ _ ht keyCondition_opens keyCondition_reads
  | insert t k row =>
    have h1 : Reads P (String.intercalate ", " ("\"_nyxis_id\"" :: row.toList.map (fun kv => quoted kv.1)))
        ("_nyxis_id" :: row.toList.map (·.1)) := by
      have := reads_list (P := P) ", " (by decide) (by decide) "\"_nyxis_id\"" ["_nyxis_id"]
        (by have h := reads_quoted (P := P) "_nyxis_id"; rwa [← key_eq] at h) row.toList (fun kv => quoted kv.1)
        (fun kv => [kv.1]) (fun x _ => reads_quoted x.1)
      rwa [flatMap_single] at this
    have h2 : ReadsAfter P (String.intercalate ", "
        ("$1::text" :: row.toList.zipIdx.map (fun x => "$" ++ toString (x.2 + 2) ++ "::jsonb"))) [] := by
      have := readsAfter_list (P := P) ", " (by decide) (by decide) (by decide) "$1::text" []
        (readsAfter_plain _ (by decide)) row.toList.zipIdx
        (fun x => "$" ++ toString (x.2 + 2) ++ "::jsonb") (fun _ => []) (fun x _ => placeholder_reads _)
      rwa [flatMap_none] at this
    show Reads P ("INSERT INTO " ++ qualified t ++ " (" ++
      String.intercalate ", " ("\"_nyxis_id\"" :: row.toList.map (fun kv => quoted kv.1)) ++ ") VALUES (" ++
      String.intercalate ", " ("$1::text" :: row.toList.zipIdx.map (fun x => "$" ++ toString (x.2 + 2) ++ "::jsonb")) ++
      ") ON CONFLICT (" ++ "\"_nyxis_id\"" ++ ") DO NOTHING")
      ("public" :: t.id :: (("_nyxis_id" :: row.toList.map (·.1)) ++ ([] ++ ["_nyxis_id"])))
    simp only [key_eq, String.append_assoc]
    rw [← key_eq]
    exact L! Q! L! reads_then _ _ _ _ (opens_lit _ _ (by decide)) h1
      (LA! readsAfter_then _ _ _ _ (opens_lit _ _ (by decide)) h2 (by rw [key_eq]; exact L! NL!))
  | update t k row =>
    have h1 : Reads P (String.intercalate ", "
        (row.toList.zipIdx.map (fun x => quoted x.1.1 ++ " = $" ++ toString (x.2 + 2) ++ "::jsonb")))
        (row.toList.map (·.1)) := by
      have := reads_map (P := P) ", " (by decide) (by decide) row.toList.zipIdx
        (fun x => quoted x.1.1 ++ " = $" ++ toString (x.2 + 2) ++ "::jsonb") (fun x => [x.1.1])
        (fun x _ => by simp only [String.append_assoc]; exact N! LD! P!)
      rwa [flatMap_single, zipIdx_first (fun kv : Column × Cell => kv.1)] at this
    show Reads P ("UPDATE " ++ qualified t ++ " SET " ++ String.intercalate ", "
        (row.toList.zipIdx.map (fun x => quoted x.1.1 ++ " = $" ++ toString (x.2 + 2) ++ "::jsonb")) ++ keyCondition)
      ("public" :: t.id :: (row.toList.map (·.1) ++ ["_nyxis_id"]))
    simp only [String.append_assoc] at h1 ⊢
    exact L! Q! L! reads_then _ _ _ _ keyCondition_opens h1 keyCondition_reads

/-- The names in one filter's condition, in the order they are written: an equality whose constant can be stored names
    the column once and one whose constant cannot names nothing (the condition is `false`); an ordering names the column
    twice, and then the collation `C` unless both sides are cast (integers, decimals, datetimes, durations and
    booleans). -/
def filterNames (f : Filter) : List String :=
  match f.comparison with
  | .eq =>
    (match PostgresValue.encode f.value with
      | .ok _ => [f.column]
      | .error _ => [])
  | _ =>
    match f.value with
    | .prim (.int _) | .ext (.decimal _) | .ext (.datetime _) | .ext (.duration _) | .prim (.bool _) =>
      [f.column, f.column]
    | _ => [f.column, f.column, "C"]

private def digits (n : Nat) : String := toString n
private theorem digits_eq (n : Nat) : toString n = digits n := rfl
private theorem reads_dollar_digits (lit : String) (n : Nat) (b : String) (nb : List String)
    (h : plainDollar false lit.toList = true) (hc : Colon b) (hb : Reads P b nb) :
    Reads P (lit ++ (digits n ++ b)) nb :=
  reads_dollar lit n b nb h hc hb
private theorem readsAfter_dollar_digits (lit : String) (n : Nat) (b : String) (nb : List String)
    (h : plainDollar true lit.toList = true) (hc : Colon b) (hb : Reads P b nb) :
    ReadsAfter P (lit ++ (digits n ++ b)) nb :=
  readsAfter_dollar lit n b nb h hc hb
attribute [local irreducible] digits

local macro "LG! " x:term : term => `(reads_dollar_digits _ _ _ _ (by decide) COL! $x)
local macro "LGA! " x:term : term => `(readsAfter_dollar_digits _ _ _ _ (by decide) COL! $x)

local macro "unfold_condition" : tactic => `(tactic|
  simp only [filterCondition, filterNames, String.append_assoc, collate_body, digits_eq,
    show ("" : String).isEmpty = true from rfl, show "::numeric".isEmpty = false from by decide,
    show "::boolean".isEmpty = false from by decide, ↓reduceIte, Bool.false_eq_true])
local macro "cast_shape" : tactic => `(tactic|
  (unfold_condition; exact L! N! LG! L! L! N! L! L! L! L! L! LA! LGA! L! P!))
local macro "collate_shape" : tactic => `(tactic|
  (unfold_condition; exact L! N! LG! L! L! N! L! L! N! L! L! LA! LGA! L! P!))

private theorem filterCondition_reads (index : Nat) (f : Filter) :
    Reads P (filterCondition index f) (filterNames f) := by
  obtain ⟨col, cmp, v⟩ := f
  cases cmp
  · cases he : PostgresValue.encode v <;> simp only [filterCondition, filterNames, he, String.append_assoc]
    · exact P!
    · exact N! LD! P!
  all_goals
    rcases v with (_ | _ | _ | _) | _ | _ | (_ | _ | _ | _)
    · cast_shape
    · cast_shape
    · collate_shape
    · collate_shape
    · collate_shape
    · collate_shape
    · cast_shape
    · collate_shape
    · cast_shape
    · cast_shape

private theorem filterConditions_reads (filters : List Filter) (count : Nat) :
    Reads P (" AND ".intercalate (filterConditions count filters)) (filters.flatMap filterNames) := by
  have : ∀ count, ∃ ps : List (String × List String), filterConditions count filters = ps.map (·.1) ∧
      filters.flatMap filterNames = ps.flatMap (·.2) ∧ ∀ p ∈ ps, Reads P p.1 p.2 := by
    induction filters with
    | nil => exact fun _ => ⟨[], rfl, rfl, by simp⟩
    | cons f fs ih =>
      intro count
      obtain ⟨ps, h1, h2, h3⟩ := ih (count + (filterParameters f).length)
      refine ⟨(filterCondition (count + 1) f, filterNames f) :: ps, by simp [filterConditions, h1], by simp [h2], ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact filterCondition_reads _ _
      · exact h3 p hp
  obtain ⟨ps, h1, h2, h3⟩ := this count
  rw [h1, h2]
  exact reads_intercalate _ (by decide) (by decide) ps h3

private theorem selectFiltered_reads (t : Table) (columns : List Column) (filters : List Filter) (ht : P t.id) :
    Reads P ("SELECT " ++ String.intercalate ", " ("\"_nyxis_id\"" :: columns.map quoted) ++ " FROM " ++
        qualified t ++
        (if filters.isEmpty then "" else " WHERE " ++ " AND ".intercalate (filterConditions 0 filters)))
      ("_nyxis_id" :: columns ++ "public" :: t.id :: filters.flatMap filterNames) := by
  refine select_reads t columns _ _ ?_ ?_ ht
  · split
    · exact opens_empty
    · exact opens_lit _ _ (by decide)
  · split
    · rename_i h
      have : filters = [] := by simpa using h
      subst this
      exact reads_plain _ rfl
    · exact L! filterConditions_reads _ _


/-! The theorems named `_placed` state the reading with `PlacedRead`: besides the names, that outside the quoted
names the text holds no `'`, no `&`, no `--`, no `/*`, and no `$` other than one that comes directly after a space or
`(` and is followed by digits and then `:` (the placeholders `$1::text`, `$2::jsonb`, …). The theorems named `_bare`
are the same statements with `BareRead` (the same without the condition on what is before the `$` and after the
digits), which follow (`PlacedRead.bareRead`), and the theorems named `_read` are the same statements with
`NamesRead`, which follow from those (`BareRead.namesRead`). The `_placed` theorems are proved through the reading
`QualifiedRead` with the condition every name satisfies (`QualifiedRead.placedRead`); the theorems named `_qualified`,
after them, state that reading with the condition `Unreserved`. -/

/-- `addColumn`: the whole text is read by `PlacedRead`, and the names read are the qualifier, the table and the
    column. -/
theorem addColumn_placed (schema : Authz.Schema) (table : Table) (column : Column) (c : Command)
    (h : addColumn schema table column = .ok c) : PlacedRead none c.sql.toList ["public", table.id, column] := by
  obtain ⟨rfl, -⟩ := addColumn_text _ _ _ _ h
  exact (reads_done _ _ (addColumn_reads (P := fun _ => True) _ _ trivial)).placedRead

/-- `addColumn`: the whole text is read by `BareRead`, and the names read are the qualifier, the table and the
    column. -/
theorem addColumn_bare (schema : Authz.Schema) (table : Table) (column : Column) (c : Command)
    (h : addColumn schema table column = .ok c) : BareRead c.sql.toList ["public", table.id, column] :=
  (addColumn_placed _ _ _ _ h).bareRead

/-- `addColumn`: the names read from the whole text are the qualifier, the table and the column. -/
theorem addColumn_read (schema : Authz.Schema) (table : Table) (column : Column) (c : Command)
    (h : addColumn schema table column = .ok c) : NamesRead c.sql.toList ["public", table.id, column] :=
  (addColumn_bare _ _ _ _ h).namesRead

/-- `addColumnWithDefault`: the first statement is a text, then the opening tag `$nyxis$`, the stored default, the
    closing tag `$nyxis$` and the fixed `::jsonb`. The text before the opening tag is read by `PlacedRead` and the names
    read from it are the qualifier, the table and the column; the whole second statement is read by `PlacedRead` to the
    same names. The two tags, the stored default between them and the `::jsonb` after the closing tag are not read:
    the first `$` of each tag is followed by `n` and so does not pass `bareNext`, the default may contain any character
    but NUL, and that the text between the tags is one literal is PostgreSQL's rule for a dollar quote
    (`addColumnWithDefault_closes` says where the quote ends). The `::jsonb` is fixed by the equation of the first
    statement. -/
theorem addColumnWithDefault_placed (schema : Authz.Schema) (table : Table) (column : Column) (stored : String)
    (l : List (Command × String)) (h : addColumnWithDefault schema table column stored = .ok l) :
    ∃ first second, l = [first, second] ∧
      first.1.sql = "ALTER TABLE " ++ qualified table ++ " ADD COLUMN " ++ quoted column ++ " jsonb DEFAULT " ++
        ("$nyxis$" ++ stored ++ "$nyxis$::jsonb") ∧
      PlacedRead none ("ALTER TABLE " ++ qualified table ++ " ADD COLUMN " ++ quoted column ++ " jsonb DEFAULT ").toList
        ["public", table.id, column] ∧
      PlacedRead none second.1.sql.toList ["public", table.id, column] := by
  obtain ⟨rfl, -⟩ := addColumnWithDefault_text _ _ _ _ _ h
  refine ⟨_, _, rfl, ?_, (reads_done _ _ (addDefault_reads (P := fun _ => True) _ _ trivial)).placedRead,
    (reads_done _ _ (dropDefault_reads (P := fun _ => True) _ _ trivial)).placedRead⟩
  show "ALTER TABLE " ++ qualified table ++ " ADD COLUMN " ++ quoted column ++ " jsonb DEFAULT $nyxis$" ++ stored ++
    "$nyxis$::jsonb" = _
  rw [show " jsonb DEFAULT $nyxis$" = " jsonb DEFAULT " ++ "$nyxis$" from by decide]
  simp only [String.append_assoc]

/-- `addColumnWithDefault`: the first statement is a text, then the opening tag `$nyxis$`, the stored default, the
    closing tag `$nyxis$` and the fixed `::jsonb`. The text before the opening tag is read by `BareRead` and the names
    read from it are the qualifier, the table and the column; the whole second statement is read by `BareRead` to the
    same names. The two tags, the stored default between them and the `::jsonb` after the closing tag are not read:
    the first `$` of each tag is followed by `n` and so does not pass `bareNext`, the default may contain any character
    but NUL, and that the text between the tags is one literal is PostgreSQL's rule for a dollar quote
    (`addColumnWithDefault_closes` says where the quote ends). The `::jsonb` is fixed by the equation of the first
    statement. -/
theorem addColumnWithDefault_bare (schema : Authz.Schema) (table : Table) (column : Column) (stored : String)
    (l : List (Command × String)) (h : addColumnWithDefault schema table column stored = .ok l) :
    ∃ first second, l = [first, second] ∧
      first.1.sql = "ALTER TABLE " ++ qualified table ++ " ADD COLUMN " ++ quoted column ++ " jsonb DEFAULT " ++
        ("$nyxis$" ++ stored ++ "$nyxis$::jsonb") ∧
      BareRead ("ALTER TABLE " ++ qualified table ++ " ADD COLUMN " ++ quoted column ++ " jsonb DEFAULT ").toList
        ["public", table.id, column] ∧
      BareRead second.1.sql.toList ["public", table.id, column] := by
  obtain ⟨first, second, hl, hs, h1, h2⟩ := addColumnWithDefault_placed _ _ _ _ _ h
  exact ⟨first, second, hl, hs, h1.bareRead, h2.bareRead⟩

/-- `addColumnWithDefault`: the first statement is a text followed by the dollar-quoted default, and the names read
    from that text — everything before the opening tag — are the qualifier, the table and the column; the same names
    are read from the whole second statement. Nothing is said about reading the dollar-quoted default: the stored
    default may contain `"`, and that it is not read as an identifier there is PostgreSQL's rule for a dollar quote
    (`addColumnWithDefault_closes` says where the quote ends). -/
theorem addColumnWithDefault_read (schema : Authz.Schema) (table : Table) (column : Column) (stored : String)
    (l : List (Command × String)) (h : addColumnWithDefault schema table column stored = .ok l) :
    ∃ first second, l = [first, second] ∧
      first.1.sql = "ALTER TABLE " ++ qualified table ++ " ADD COLUMN " ++ quoted column ++ " jsonb DEFAULT " ++
        ("$nyxis$" ++ stored ++ "$nyxis$::jsonb") ∧
      NamesRead ("ALTER TABLE " ++ qualified table ++ " ADD COLUMN " ++ quoted column ++ " jsonb DEFAULT ").toList
        ["public", table.id, column] ∧
      NamesRead second.1.sql.toList ["public", table.id, column] := by
  obtain ⟨first, second, hl, hs, h1, h2⟩ := addColumnWithDefault_bare _ _ _ _ _ h
  exact ⟨first, second, hl, hs, h1.namesRead, h2.namesRead⟩

/-- `dropColumn`: the whole text is read by `PlacedRead`, and the names read are the qualifier, the table and the
    column. -/
theorem dropColumn_placed (schema : Authz.Schema) (table : Table) (column : Column) (c : Command)
    (h : dropColumn schema table column = .ok c) : PlacedRead none c.sql.toList ["public", table.id, column] := by
  obtain ⟨rfl, -⟩ := dropColumn_text _ _ _ _ h
  exact (reads_done _ _ (dropColumn_reads (P := fun _ => True) _ _ trivial)).placedRead

/-- `dropColumn`: the whole text is read by `BareRead`, and the names read are the qualifier, the table and the
    column. -/
theorem dropColumn_bare (schema : Authz.Schema) (table : Table) (column : Column) (c : Command)
    (h : dropColumn schema table column = .ok c) : BareRead c.sql.toList ["public", table.id, column] :=
  (dropColumn_placed _ _ _ _ h).bareRead

/-- `dropColumn`: the names read from the whole text are the qualifier, the table and the column. -/
theorem dropColumn_read (schema : Authz.Schema) (table : Table) (column : Column) (c : Command)
    (h : dropColumn schema table column = .ok c) : NamesRead c.sql.toList ["public", table.id, column] :=
  (dropColumn_bare _ _ _ _ h).namesRead

/-- `dropTables`: the whole text is read by `PlacedRead`, and the names read are, for each table in the given order, the
    qualifier and the table. -/
theorem dropTables_placed (schema : Authz.Schema) (tables : List Table) (c : Command)
    (h : dropTables schema tables = .ok c) :
    PlacedRead none c.sql.toList (tables.flatMap fun t => ["public", t.id]) := by
  obtain ⟨rfl, -⟩ := dropTables_text _ _ _ h
  exact (reads_done _ _ (dropTables_reads (P := fun _ => True) _ fun _ _ => trivial)).placedRead

/-- `dropTables`: the whole text is read by `BareRead`, and the names read are, for each table in the given order, the
    qualifier and the table. -/
theorem dropTables_bare (schema : Authz.Schema) (tables : List Table) (c : Command)
    (h : dropTables schema tables = .ok c) :
    BareRead c.sql.toList (tables.flatMap fun t => ["public", t.id]) :=
  (dropTables_placed _ _ _ h).bareRead

/-- `dropTables`: the names read from the whole text are, for each table in the given order, the qualifier and the
    table. -/
theorem dropTables_read (schema : Authz.Schema) (tables : List Table) (c : Command)
    (h : dropTables schema tables = .ok c) :
    NamesRead c.sql.toList (tables.flatMap fun t => ["public", t.id]) :=
  (dropTables_bare _ _ _ h).namesRead

/-- `lockShare`: the whole text is read by `PlacedRead`, and the names read are the qualifier and the table. -/
theorem lockShare_placed (schema : Authz.Schema) (table : Table) (c : Command)
    (h : lockShare schema table = .ok c) : PlacedRead none c.sql.toList ["public", table.id] := by
  obtain ⟨rfl, -⟩ := lockShare_text _ _ _ h
  exact (reads_done _ _ (lockShare_reads (P := fun _ => True) _ trivial)).placedRead

/-- `lockShare`: the whole text is read by `BareRead`, and the names read are the qualifier and the table. -/
theorem lockShare_bare (schema : Authz.Schema) (table : Table) (c : Command)
    (h : lockShare schema table = .ok c) : BareRead c.sql.toList ["public", table.id] :=
  (lockShare_placed _ _ _ h).bareRead

/-- `lockShare`: the names read from the whole text are the qualifier and the table. -/
theorem lockShare_read (schema : Authz.Schema) (table : Table) (c : Command)
    (h : lockShare schema table = .ok c) : NamesRead c.sql.toList ["public", table.id] :=
  (lockShare_bare _ _ _ h).namesRead

/-- `addUnique`: the whole text is read by `PlacedRead`, and the names read are the qualifier, the table and the
    declaration's columns in its order. -/
theorem addUnique_placed (schema : Authz.Schema) (unique : Unique) (c : Command)
    (h : addUnique schema unique = .ok c) :
    PlacedRead none c.sql.toList ("public" :: unique.table.id :: unique.columns) := by
  obtain ⟨rfl, -⟩ := addUnique_text _ _ _ h
  exact (reads_done _ _ (addUnique_reads (P := fun _ => True) _ trivial)).placedRead

/-- `addUnique`: the whole text is read by `BareRead`, and the names read are the qualifier, the table and the
    declaration's columns in its order. -/
theorem addUnique_bare (schema : Authz.Schema) (unique : Unique) (c : Command)
    (h : addUnique schema unique = .ok c) :
    BareRead c.sql.toList ("public" :: unique.table.id :: unique.columns) :=
  (addUnique_placed _ _ _ h).bareRead

/-- `addUnique`: the names read from the whole text are the qualifier, the table and the declaration's columns in its
    order. -/
theorem addUnique_read (schema : Authz.Schema) (unique : Unique) (c : Command)
    (h : addUnique schema unique = .ok c) :
    NamesRead c.sql.toList ("public" :: unique.table.id :: unique.columns) :=
  (addUnique_bare _ _ _ h).namesRead

/-- `selectTable`: the whole text is read by `PlacedRead`, and the names read are the primary-key column, the table's
    declared columns in the schema's order, the qualifier and the table. -/
theorem selectTable_placed (schema : Authz.Schema) (table : Table) (c : Command)
    (h : selectTable schema table = .ok c) :
    ∃ columns, Declared schema table columns ∧
      PlacedRead none c.sql.toList ("_nyxis_id" :: columns ++ ["public", table.id]) := by
  obtain ⟨columns, hd, rfl⟩ := selectTable_text _ _ _ h
  exact ⟨columns, hd, (reads_done _ _ (selectTable_reads (P := fun _ => True) _ _ trivial)).placedRead⟩

/-- `selectTable`: the whole text is read by `BareRead`, and the names read are the primary-key column, the table's
    declared columns in the schema's order, the qualifier and the table. -/
theorem selectTable_bare (schema : Authz.Schema) (table : Table) (c : Command)
    (h : selectTable schema table = .ok c) :
    ∃ columns, Declared schema table columns ∧
      BareRead c.sql.toList ("_nyxis_id" :: columns ++ ["public", table.id]) := by
  obtain ⟨columns, hd, hr⟩ := selectTable_placed _ _ _ h
  exact ⟨columns, hd, hr.bareRead⟩

/-- `selectTable`: the names read from the whole text are the primary-key column, the table's declared columns in the
    schema's order, the qualifier and the table. -/
theorem selectTable_read (schema : Authz.Schema) (table : Table) (c : Command)
    (h : selectTable schema table = .ok c) :
    ∃ columns, Declared schema table columns ∧
      NamesRead c.sql.toList ("_nyxis_id" :: columns ++ ["public", table.id]) := by
  obtain ⟨columns, hd, hr⟩ := selectTable_bare _ _ _ h
  exact ⟨columns, hd, hr.namesRead⟩

/-- `createTable`: the whole text is read by `PlacedRead`, and the names read are the qualifier, the table, the
    primary-key column and its collation `C`, the declared columns, then for each reference declared on this table the
    generated column, its collation `C` and the reference column, and then the columns of each uniqueness declaration
    on this table. -/
theorem createTable_placed (schema : Authz.Schema) (table : Table) (c : Command)
    (h : createTable schema table = .ok c) :
    ∃ columns, Declared schema table columns ∧
      PlacedRead none c.sql.toList ("public" :: table.id :: "_nyxis_id" :: "C" :: (columns ++
        (schema.constraints.references.filter (·.table == table)).flatMap
          (fun r => [refColumn r.column, "C", r.column]) ++
        (schema.constraints.uniques.filter (·.table == table)).flatMap (·.columns))) := by
  obtain ⟨columns, hd, rfl⟩ := createTable_text _ _ _ h
  exact ⟨columns, hd, (reads_done _ _ (createTable_reads (P := fun _ => True) _ _ _ _ trivial)).placedRead⟩

/-- `createTable`: the whole text is read by `BareRead`, and the names read are the qualifier, the table, the
    primary-key column and its collation `C`, the declared columns, then for each reference declared on this table the
    generated column, its collation `C` and the reference column, and then the columns of each uniqueness declaration
    on this table. -/
theorem createTable_bare (schema : Authz.Schema) (table : Table) (c : Command)
    (h : createTable schema table = .ok c) :
    ∃ columns, Declared schema table columns ∧
      BareRead c.sql.toList ("public" :: table.id :: "_nyxis_id" :: "C" :: (columns ++
        (schema.constraints.references.filter (·.table == table)).flatMap
          (fun r => [refColumn r.column, "C", r.column]) ++
        (schema.constraints.uniques.filter (·.table == table)).flatMap (·.columns))) := by
  obtain ⟨columns, hd, hr⟩ := createTable_placed _ _ _ h
  exact ⟨columns, hd, hr.bareRead⟩

/-- `createTable`: the names read from the whole text are the qualifier, the table, the primary-key column and its
    collation `C`, the declared columns, then for each reference declared on this table the generated column, its
    collation `C` and the reference column, and then the columns of each uniqueness declaration on this table. -/
theorem createTable_read (schema : Authz.Schema) (table : Table) (c : Command)
    (h : createTable schema table = .ok c) :
    ∃ columns, Declared schema table columns ∧
      NamesRead c.sql.toList ("public" :: table.id :: "_nyxis_id" :: "C" :: (columns ++
        (schema.constraints.references.filter (·.table == table)).flatMap
          (fun r => [refColumn r.column, "C", r.column]) ++
        (schema.constraints.uniques.filter (·.table == table)).flatMap (·.columns))) := by
  obtain ⟨columns, hd, hr⟩ := createTable_bare _ _ _ h
  exact ⟨columns, hd, hr.namesRead⟩

/-- The statement of `createTable` in the namespace `ns` (`createTableIn`, what `inNamespace` makes of the statement
    by `createTable_inNamespace`): the whole text is read by `PlacedRead`, and the names read are those of
    `createTable_placed` with the namespace in the place of `public`. -/
theorem createTableIn_placed (ns : String) (schema : Authz.Schema) (table : Table) (columns : List Column) :
    PlacedRead none (createTableIn ns schema table columns).sql.toList
      (ns :: table.id :: "_nyxis_id" :: "C" :: (columns ++
        (schema.constraints.references.filter (·.table == table)).flatMap
          (fun r => [refColumn r.column, "C", r.column]) ++
        (schema.constraints.uniques.filter (·.table == table)).flatMap (·.columns))) :=
  (reads_done _ _ (createTableIn_reads (P := fun _ => True) _ _ _ _ _ fun _ => trivial)).placedRead

/-- The statement of `createTable` in the namespace `ns` (`createTableIn`, what `inNamespace` makes of the statement
    by `createTable_inNamespace`): the whole text is read by `BareRead`, and the names read are those of
    `createTable_bare` with the namespace in the place of `public`. -/
theorem createTableIn_bare (ns : String) (schema : Authz.Schema) (table : Table) (columns : List Column) :
    BareRead (createTableIn ns schema table columns).sql.toList (ns :: table.id :: "_nyxis_id" :: "C" :: (columns ++
      (schema.constraints.references.filter (·.table == table)).flatMap
        (fun r => [refColumn r.column, "C", r.column]) ++
      (schema.constraints.uniques.filter (·.table == table)).flatMap (·.columns))) :=
  (createTableIn_placed ns schema table columns).bareRead

/-- The statement of `createTable` in the namespace `ns` (`createTableIn`, what `inNamespace` makes of the statement
    by `createTable_inNamespace`): the names read from the whole text are those of `createTable_read` with the
    namespace in the place of `public`. -/
theorem createTableIn_read (ns : String) (schema : Authz.Schema) (table : Table) (columns : List Column) :
    NamesRead (createTableIn ns schema table columns).sql.toList (ns :: table.id :: "_nyxis_id" :: "C" :: (columns ++
      (schema.constraints.references.filter (·.table == table)).flatMap
        (fun r => [refColumn r.column, "C", r.column]) ++
      (schema.constraints.uniques.filter (·.table == table)).flatMap (·.columns))) :=
  (createTableIn_bare ns schema table columns).namesRead

/-- The two statements of a reference in the namespace `ns` (`referenceStatementsIn`): the first, tagged `ALTER TABLE`,
    is the foreign key; its whole text is read by `PlacedRead`, and the names read are the namespace, the table, the
    constraint's name, the generated column, the namespace, the referenced table and the primary-key column. The
    second, tagged `CREATE INDEX`, is the index; its whole text is read by `PlacedRead`, and the names read are the
    index's name, the namespace, the table and the generated column. -/
theorem referenceStatementsIn_placed (ns : String) (r : Reference) :
    ∃ key index, referenceStatementsIn ns r = [(key, "ALTER TABLE"), (index, "CREATE INDEX")] ∧
      PlacedRead none key.sql.toList [ns, r.table.id, r.table.id ++ "_" ++ r.column ++ "_fkey", refColumn r.column,
        ns, r.target.id, "_nyxis_id"] ∧
      PlacedRead none index.sql.toList [r.table.id ++ "_" ++ r.column ++ "_ref_idx", ns, r.table.id,
        refColumn r.column] :=
  ⟨_, _, rfl,
    (reads_done _ _ (referenceIn_reads (P := fun _ => True) ns r (fun _ => trivial) (fun _ => trivial))).placedRead,
    (reads_done _ _ (indexIn_reads (P := fun _ => True) ns r fun _ => trivial)).placedRead⟩

/-- The two statements of a reference in the namespace `ns` (`referenceStatementsIn`): the first, tagged `ALTER TABLE`,
    is the foreign key; its whole text is read by `BareRead`, and the names read are the namespace, the table, the
    constraint's name, the generated column, the namespace, the referenced table and the primary-key column. The
    second, tagged `CREATE INDEX`, is the index; its whole text is read by `BareRead`, and the names read are the
    index's name, the namespace, the table and the generated column. -/
theorem referenceStatementsIn_bare (ns : String) (r : Reference) :
    ∃ key index, referenceStatementsIn ns r = [(key, "ALTER TABLE"), (index, "CREATE INDEX")] ∧
      BareRead key.sql.toList [ns, r.table.id, r.table.id ++ "_" ++ r.column ++ "_fkey", refColumn r.column,
        ns, r.target.id, "_nyxis_id"] ∧
      BareRead index.sql.toList [r.table.id ++ "_" ++ r.column ++ "_ref_idx", ns, r.table.id,
        refColumn r.column] := by
  obtain ⟨key, index, he, hk, hi⟩ := referenceStatementsIn_placed ns r
  exact ⟨key, index, he, hk.bareRead, hi.bareRead⟩

/-- The two statements of a reference in the namespace `ns` (`referenceStatementsIn`): the first, tagged `ALTER TABLE`,
    is the foreign key, and the names read from its whole text are the namespace, the table, the constraint's name, the
    generated column, the namespace, the referenced table and the primary-key column; the second, tagged
    `CREATE INDEX`, is the index, and the names read from its whole text are the index's name, the namespace, the table
    and the generated column. -/
theorem referenceStatementsIn_read (ns : String) (r : Reference) :
    ∃ key index, referenceStatementsIn ns r = [(key, "ALTER TABLE"), (index, "CREATE INDEX")] ∧
      NamesRead key.sql.toList [ns, r.table.id, r.table.id ++ "_" ++ r.column ++ "_fkey", refColumn r.column,
        ns, r.target.id, "_nyxis_id"] ∧
      NamesRead index.sql.toList [r.table.id ++ "_" ++ r.column ++ "_ref_idx", ns, r.table.id,
        refColumn r.column] := by
  obtain ⟨key, index, he, hk, hi⟩ := referenceStatementsIn_bare ns r
  exact ⟨key, index, he, hk.namesRead, hi.namesRead⟩

/-- `foreignKeys`: for every statement there is a reference of the schema such that the statement is tagged
    `ALTER TABLE`, its whole text is read by `PlacedRead` and the names read are the qualifier, the table, the
    constraint's name, the generated column, the qualifier, the referenced table and the primary-key column, or it is
    tagged `CREATE INDEX`, its whole text is read by `PlacedRead` and the names read are the index's name, the
    qualifier, the table and the generated column. Which statements the list has, and in which order, is
    `foreignKeys_text`. -/
theorem foreignKeys_placed (schema : Authz.Schema) (l : List (Command × String))
    (h : foreignKeys schema = .ok l) :
    ∀ p ∈ l, ∃ r ∈ schema.constraints.references,
      (p.2 = "ALTER TABLE" ∧ PlacedRead none p.1.sql.toList ["public", r.table.id,
        r.table.id ++ "_" ++ r.column ++ "_fkey", refColumn r.column, "public", r.target.id, "_nyxis_id"]) ∨
      (p.2 = "CREATE INDEX" ∧ PlacedRead none p.1.sql.toList [r.table.id ++ "_" ++ r.column ++ "_ref_idx", "public",
        r.table.id, refColumn r.column]) := by
  obtain ⟨rfl, -⟩ := foreignKeys_text _ _ h
  intro p hp
  obtain ⟨ss, hss, hps⟩ := List.mem_flatten.mp hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hss
  obtain ⟨key, index, he, hk, hi⟩ := referenceStatementsIn_placed "public" r
  rw [← referenceStatementsIn_public, he] at hps
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hps
  rcases hps with rfl | rfl
  · exact ⟨r, hr, .inl ⟨rfl, hk⟩⟩
  · exact ⟨r, hr, .inr ⟨rfl, hi⟩⟩

/-- `foreignKeys`: for every statement there is a reference of the schema such that the statement is tagged
    `ALTER TABLE`, its whole text is read by `BareRead` and the names read are the qualifier, the table, the
    constraint's name, the generated column, the qualifier, the referenced table and the primary-key column, or it is
    tagged `CREATE INDEX`, its whole text is read by `BareRead` and the names read are the index's name, the qualifier,
    the table and the generated column. Which statements the list has, and in which order, is `foreignKeys_text`. -/
theorem foreignKeys_bare (schema : Authz.Schema) (l : List (Command × String))
    (h : foreignKeys schema = .ok l) :
    ∀ p ∈ l, ∃ r ∈ schema.constraints.references,
      (p.2 = "ALTER TABLE" ∧ BareRead p.1.sql.toList ["public", r.table.id,
        r.table.id ++ "_" ++ r.column ++ "_fkey", refColumn r.column, "public", r.target.id, "_nyxis_id"]) ∨
      (p.2 = "CREATE INDEX" ∧ BareRead p.1.sql.toList [r.table.id ++ "_" ++ r.column ++ "_ref_idx", "public",
        r.table.id, refColumn r.column]) := by
  intro p hp
  obtain ⟨r, hr, h1 | h1⟩ := foreignKeys_placed _ _ h p hp
  · exact ⟨r, hr, .inl ⟨h1.1, h1.2.bareRead⟩⟩
  · exact ⟨r, hr, .inr ⟨h1.1, h1.2.bareRead⟩⟩

/-- `foreignKeys`: for every statement there is a reference of the schema such that the statement is tagged
    `ALTER TABLE` and the names read from its whole text are the qualifier, the table, the constraint's name, the
    generated column, the qualifier, the referenced table and the primary-key column, or it is tagged `CREATE INDEX`
    and the names read are the index's name, the qualifier, the table and the generated column. Which statements the
    list has, and in which order, is `foreignKeys_text`. -/
theorem foreignKeys_read (schema : Authz.Schema) (l : List (Command × String))
    (h : foreignKeys schema = .ok l) :
    ∀ p ∈ l, ∃ r ∈ schema.constraints.references,
      (p.2 = "ALTER TABLE" ∧ NamesRead p.1.sql.toList ["public", r.table.id,
        r.table.id ++ "_" ++ r.column ++ "_fkey", refColumn r.column, "public", r.target.id, "_nyxis_id"]) ∨
      (p.2 = "CREATE INDEX" ∧ NamesRead p.1.sql.toList [r.table.id ++ "_" ++ r.column ++ "_ref_idx", "public",
        r.table.id, refColumn r.column]) := by
  intro p hp
  obtain ⟨r, hr, h1 | h1⟩ := foreignKeys_bare _ _ h p hp
  · exact ⟨r, hr, .inl ⟨h1.1, h1.2.namesRead⟩⟩
  · exact ⟨r, hr, .inr ⟨h1.1, h1.2.namesRead⟩⟩

/-- `operation`: the whole text of the statement is read by `PlacedRead`, and the names read are `operationNames` of
    the target table's declared column list. So every `$` of the statement outside its quoted names comes directly
    after a space or `(` and is followed by digits and then `:` (in the text, the placeholders `$1::text`,
    `$2::jsonb`, …). -/
theorem operation_placed (schema : Authz.Schema) (op : Operation) (c : Command)
    (h : operation schema op = .ok c) :
    ∃ columns, Declared schema op.target.ty columns ∧ PlacedRead none c.sql.toList (operationNames columns op) := by
  obtain ⟨columns, hd, hsql, -⟩ := operation_text _ _ _ h
  exact ⟨columns, hd, hsql ▸ (reads_done _ _ (operationText_reads (P := fun _ => True) _ _ trivial)).placedRead⟩

/-- `operation`: the whole text of the statement is read by `BareRead`, and the names read are `operationNames` of the
    target table's declared column list. -/
theorem operation_bare (schema : Authz.Schema) (op : Operation) (c : Command)
    (h : operation schema op = .ok c) :
    ∃ columns, Declared schema op.target.ty columns ∧ BareRead c.sql.toList (operationNames columns op) := by
  obtain ⟨columns, hd, hr⟩ := operation_placed _ _ _ h
  exact ⟨columns, hd, hr.bareRead⟩

/-- `operation`: the names read from the whole text of the statement are `operationNames` of the target table's
    declared column list. -/
theorem operation_read (schema : Authz.Schema) (op : Operation) (c : Command)
    (h : operation schema op = .ok c) :
    ∃ columns, Declared schema op.target.ty columns ∧ NamesRead c.sql.toList (operationNames columns op) := by
  obtain ⟨columns, hd, hr⟩ := operation_bare _ _ _ h
  exact ⟨columns, hd, hr.namesRead⟩

/-- `selectFiltered`: the whole text is read by `PlacedRead`, and the names read are the primary-key column, the
    table's declared columns in the schema's order, the qualifier, the table, and then the names of each filter's
    condition in the filters' order (`filterNames`). So every `$` of the statement outside its quoted names comes
    directly after a space or `(` and is followed by digits and then `:`. -/
theorem selectFiltered_placed (schema : Authz.Schema) (table : Table) (filters : List Filter) (c : Command)
    (h : selectFiltered schema table filters = .ok c) :
    ∃ columns, Declared schema table columns ∧
      PlacedRead none c.sql.toList ("_nyxis_id" :: columns ++ "public" :: table.id :: filters.flatMap filterNames) := by
  obtain ⟨columns, hd, hsql, -⟩ := selectFiltered_text _ _ _ _ h
  exact ⟨columns, hd, hsql ▸
    (reads_done _ _ (selectFiltered_reads (P := fun _ => True) _ _ _ trivial)).placedRead⟩

/-- `selectFiltered`: the whole text is read by `BareRead`, and the names read are the primary-key column, the table's
    declared columns in the schema's order, the qualifier, the table, and then the names of each filter's condition in
    the filters' order (`filterNames`). -/
theorem selectFiltered_bare (schema : Authz.Schema) (table : Table) (filters : List Filter) (c : Command)
    (h : selectFiltered schema table filters = .ok c) :
    ∃ columns, Declared schema table columns ∧
      BareRead c.sql.toList ("_nyxis_id" :: columns ++ "public" :: table.id :: filters.flatMap filterNames) := by
  obtain ⟨columns, hd, hr⟩ := selectFiltered_placed _ _ _ _ h
  exact ⟨columns, hd, hr.bareRead⟩

/-- `selectFiltered`: the names read from the whole text are the primary-key column, the table's declared columns in
    the schema's order, the qualifier, the table, and then the names of each filter's condition in the filters' order
    (`filterNames`). -/
theorem selectFiltered_read (schema : Authz.Schema) (table : Table) (filters : List Filter) (c : Command)
    (h : selectFiltered schema table filters = .ok c) :
    ∃ columns, Declared schema table columns ∧
      NamesRead c.sql.toList ("_nyxis_id" :: columns ++ "public" :: table.id :: filters.flatMap filterNames) := by
  obtain ⟨columns, hd, hr⟩ := selectFiltered_bare _ _ _ _ h
  exact ⟨columns, hd, hr.namesRead⟩

/-! The eleven theorems named `_qualified` for the generators of the schema's tables state the reading with
`QualifiedRead Unreserved`: besides what the `_placed` theorems say, that outside the quoted names the text has no
`.` other than one directly after a quoted name, and that every name written as `"public".` and a quoted name
directly after it is none of the names of nyxis's reserved tables (`Unreserved`: not `_nyxis_outbox`, not
`_nyxis_received`, not `_nyxis_applied`). Their only premise is the successful result of the actual generator; that the tables written are not reserved comes from the generator's own refusal
(`Declared`, in the `_text` theorems). A column may carry one of those three names; the statement is about the
names written directly after `"public".`, and those are the tables. For the statements in a namespace
(`createTableIn`, `referenceStatementsIn`) the condition is on the caller's `P` and holds for every table when the
namespace is not `public`. These theorems are about the texts the generators of the schema's tables return. They say
nothing about the fixed texts of this file (of which `received`, `applied`, `recordReceived`, `recordApplied`,
`lockApplied`, `selectLatestApplied`, `selectLatestVersion` and `appliedExists` name `receivedName` or `appliedName`
by their definitions), about the dollar-quoted default of `addColumnWithDefault`, about texts built in other files,
or about which of these texts an entry point issues. -/

/-- `addColumn`: the whole text is read by `QualifiedRead Unreserved`, to the names of `addColumn_placed`. -/
theorem addColumn_qualified (schema : Authz.Schema) (table : Table) (column : Column) (c : Command)
    (h : addColumn schema table column = .ok c) :
    QualifiedRead Unreserved none c.sql.toList ["public", table.id, column] := by
  obtain ⟨rfl, _, hd, -⟩ := addColumn_text _ _ _ _ h
  exact reads_done _ _ (addColumn_reads _ _ hd.2)

/-- `addColumnWithDefault`: as `addColumnWithDefault_placed`, with `QualifiedRead Unreserved` for the text before the
    opening tag of the first statement and for the whole second statement. Like that theorem it does not read the two
    tags, the stored default between them or the `::jsonb` after the closing tag; the stored default may contain any
    character but NUL, so also the characters of `"public".` and a reserved name, inside the dollar quote. -/
theorem addColumnWithDefault_qualified (schema : Authz.Schema) (table : Table) (column : Column) (stored : String)
    (l : List (Command × String)) (h : addColumnWithDefault schema table column stored = .ok l) :
    ∃ first second, l = [first, second] ∧
      first.1.sql = "ALTER TABLE " ++ qualified table ++ " ADD COLUMN " ++ quoted column ++ " jsonb DEFAULT " ++
        ("$nyxis$" ++ stored ++ "$nyxis$::jsonb") ∧
      QualifiedRead Unreserved none
        ("ALTER TABLE " ++ qualified table ++ " ADD COLUMN " ++ quoted column ++ " jsonb DEFAULT ").toList
        ["public", table.id, column] ∧
      QualifiedRead Unreserved none second.1.sql.toList ["public", table.id, column] := by
  obtain ⟨first, second, hl, hs, -, -⟩ := addColumnWithDefault_placed _ _ _ _ _ h
  obtain ⟨rfl, ⟨_, hd, -⟩, -⟩ := addColumnWithDefault_text _ _ _ _ _ h
  simp only [List.cons.injEq, and_true] at hl
  obtain ⟨rfl, rfl⟩ := hl
  exact ⟨_, _, rfl, hs, reads_done _ _ (addDefault_reads _ _ hd.2), reads_done _ _ (dropDefault_reads _ _ hd.2)⟩

/-- `dropColumn`: the whole text is read by `QualifiedRead Unreserved`, to the names of `dropColumn_placed`. -/
theorem dropColumn_qualified (schema : Authz.Schema) (table : Table) (column : Column) (c : Command)
    (h : dropColumn schema table column = .ok c) :
    QualifiedRead Unreserved none c.sql.toList ["public", table.id, column] := by
  obtain ⟨rfl, _, hd, -⟩ := dropColumn_text _ _ _ _ h
  exact reads_done _ _ (dropColumn_reads _ _ hd.2)

/-- `dropTables`: the whole text is read by `QualifiedRead Unreserved`, to the names of `dropTables_placed`. -/
theorem dropTables_qualified (schema : Authz.Schema) (tables : List Table) (c : Command)
    (h : dropTables schema tables = .ok c) :
    QualifiedRead Unreserved none c.sql.toList (tables.flatMap fun t => ["public", t.id]) := by
  obtain ⟨rfl, -, hd⟩ := dropTables_text _ _ _ h
  exact reads_done _ _ (dropTables_reads _ fun t ht => by
    obtain ⟨_, hd⟩ := hd t ht
    exact hd.2)

/-- `lockShare`: the whole text is read by `QualifiedRead Unreserved`, to the names of `lockShare_placed`. -/
theorem lockShare_qualified (schema : Authz.Schema) (table : Table) (c : Command)
    (h : lockShare schema table = .ok c) : QualifiedRead Unreserved none c.sql.toList ["public", table.id] := by
  obtain ⟨rfl, _, hd⟩ := lockShare_text _ _ _ h
  exact reads_done _ _ (lockShare_reads _ hd.2)

/-- `addUnique`: the whole text is read by `QualifiedRead Unreserved`, to the names of `addUnique_placed`. -/
theorem addUnique_qualified (schema : Authz.Schema) (unique : Unique) (c : Command)
    (h : addUnique schema unique = .ok c) :
    QualifiedRead Unreserved none c.sql.toList ("public" :: unique.table.id :: unique.columns) := by
  obtain ⟨rfl, -, _, hd, -⟩ := addUnique_text _ _ _ h
  exact reads_done _ _ (addUnique_reads _ hd.2)

/-- `selectTable`: the whole text is read by `QualifiedRead Unreserved`, to the names of `selectTable_placed`. -/
theorem selectTable_qualified (schema : Authz.Schema) (table : Table) (c : Command)
    (h : selectTable schema table = .ok c) :
    ∃ columns, Declared schema table columns ∧
      QualifiedRead Unreserved none c.sql.toList ("_nyxis_id" :: columns ++ ["public", table.id]) := by
  obtain ⟨columns, hd, rfl⟩ := selectTable_text _ _ _ h
  exact ⟨columns, hd, reads_done _ _ (selectTable_reads _ _ hd.2)⟩

/-- `createTable`: the whole text is read by `QualifiedRead Unreserved`, to the names of `createTable_placed`. -/
theorem createTable_qualified (schema : Authz.Schema) (table : Table) (c : Command)
    (h : createTable schema table = .ok c) :
    ∃ columns, Declared schema table columns ∧
      QualifiedRead Unreserved none c.sql.toList ("public" :: table.id :: "_nyxis_id" :: "C" :: (columns ++
        (schema.constraints.references.filter (·.table == table)).flatMap
          (fun r => [refColumn r.column, "C", r.column]) ++
        (schema.constraints.uniques.filter (·.table == table)).flatMap (·.columns))) := by
  obtain ⟨columns, hd, rfl⟩ := createTable_text _ _ _ h
  exact ⟨columns, hd, reads_done _ _ (createTable_reads _ _ _ _ hd.2)⟩

/-- The statement of `createTable` in the namespace `ns` (`createTableIn`): the whole text is read by
    `QualifiedRead P`, to the names of `createTableIn_placed`, for every `P` that the table's name satisfies in case
    `ns` is `public`. For a namespace other than `public` there is no condition: the table's name, whatever it is,
    does not follow `"public".`. -/
theorem createTableIn_qualified (P : String → Prop) (ns : String) (schema : Authz.Schema) (table : Table)
    (columns : List Column) (hP : ns = "public" → P table.id) :
    QualifiedRead P none (createTableIn ns schema table columns).sql.toList
      (ns :: table.id :: "_nyxis_id" :: "C" :: (columns ++
        (schema.constraints.references.filter (·.table == table)).flatMap
          (fun r => [refColumn r.column, "C", r.column]) ++
        (schema.constraints.uniques.filter (·.table == table)).flatMap (·.columns))) :=
  reads_done _ _ (createTableIn_reads _ _ _ _ _ hP)

/-- The two statements of a reference in the namespace `ns` (`referenceStatementsIn`): each whole text is read by
    `QualifiedRead P`, to the names of `referenceStatementsIn_placed`, for every `P` that the names of the
    referencing and the referenced table satisfy in case `ns` is `public`. For a namespace other than `public` there
    is no condition. -/
theorem referenceStatementsIn_qualified (P : String → Prop) (ns : String) (r : Reference)
    (hP : ns = "public" → P r.table.id ∧ P r.target.id) :
    ∃ key index, referenceStatementsIn ns r = [(key, "ALTER TABLE"), (index, "CREATE INDEX")] ∧
      QualifiedRead P none key.sql.toList [ns, r.table.id, r.table.id ++ "_" ++ r.column ++ "_fkey",
        refColumn r.column, ns, r.target.id, "_nyxis_id"] ∧
      QualifiedRead P none index.sql.toList [r.table.id ++ "_" ++ r.column ++ "_ref_idx", ns, r.table.id,
        refColumn r.column] :=
  ⟨_, _, rfl, reads_done _ _ (referenceIn_reads ns r (fun h => (hP h).1) (fun h => (hP h).2)),
    reads_done _ _ (indexIn_reads ns r (fun h => (hP h).1))⟩

/-- `foreignKeys`: as `foreignKeys_placed`, with `QualifiedRead Unreserved` for each statement. -/
theorem foreignKeys_qualified (schema : Authz.Schema) (l : List (Command × String))
    (h : foreignKeys schema = .ok l) :
    ∀ p ∈ l, ∃ r ∈ schema.constraints.references,
      (p.2 = "ALTER TABLE" ∧ QualifiedRead Unreserved none p.1.sql.toList ["public", r.table.id,
        r.table.id ++ "_" ++ r.column ++ "_fkey", refColumn r.column, "public", r.target.id, "_nyxis_id"]) ∨
      (p.2 = "CREATE INDEX" ∧ QualifiedRead Unreserved none p.1.sql.toList
        [r.table.id ++ "_" ++ r.column ++ "_ref_idx", "public", r.table.id, refColumn r.column]) := by
  obtain ⟨rfl, hdecl⟩ := foreignKeys_text _ _ h
  intro p hp
  obtain ⟨ss, hss, hps⟩ := List.mem_flatten.mp hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hss
  obtain ⟨⟨_, hd, -⟩, _, hd'⟩ := hdecl r hr
  obtain ⟨key, index, he, hk, hi⟩ :=
    referenceStatementsIn_qualified Unreserved "public" r (fun _ => ⟨hd.2, hd'.2⟩)
  rw [← referenceStatementsIn_public, he] at hps
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hps
  rcases hps with rfl | rfl
  · exact ⟨r, hr, .inl ⟨rfl, hk⟩⟩
  · exact ⟨r, hr, .inr ⟨rfl, hi⟩⟩

/-- `operation`: the whole text of the statement is read by `QualifiedRead Unreserved`, to the names of
    `operation_placed`. -/
theorem operation_qualified (schema : Authz.Schema) (op : Operation) (c : Command)
    (h : operation schema op = .ok c) :
    ∃ columns, Declared schema op.target.ty columns ∧
      QualifiedRead Unreserved none c.sql.toList (operationNames columns op) := by
  obtain ⟨columns, hd, hsql, -⟩ := operation_text _ _ _ h
  exact ⟨columns, hd, hsql ▸ reads_done _ _ (operationText_reads _ _ hd.2)⟩

/-- `selectFiltered`: the whole text is read by `QualifiedRead Unreserved`, to the names of
    `selectFiltered_placed`. -/
theorem selectFiltered_qualified (schema : Authz.Schema) (table : Table) (filters : List Filter) (c : Command)
    (h : selectFiltered schema table filters = .ok c) :
    ∃ columns, Declared schema table columns ∧ QualifiedRead Unreserved none c.sql.toList
      ("_nyxis_id" :: columns ++ "public" :: table.id :: filters.flatMap filterNames) := by
  obtain ⟨columns, hd, hsql, -⟩ := selectFiltered_text _ _ _ _ h
  exact ⟨columns, hd, hsql ▸ reads_done _ _ (selectFiltered_reads _ _ _ hd.2)⟩

/-- The scratch namespace of adoption is not `public`: for the statements `inNamespace adoptNamespace` makes
    (`createTable_inNamespace`, `referenceStatements_inNamespace`), the condition of `createTableIn_qualified` and
    `referenceStatementsIn_qualified` holds for every `P`. -/
theorem adoptNamespace_ne_public : adoptNamespace ≠ "public" := by decide

/-! The two commands of this file that record a row in `_nyxis_received` and in `_nyxis_applied`, `recordReceived` and
`recordApplied`, have fixed texts whose placeholders stand in a list of values: `$1, $2` and `$1::integer, $2, $3`. A
`,` after the digits does not pass
`placed`, which asks for `:`. The reading below (`ListedRead`) is `PlacedRead` with `,` admitted there as well, and
the two fixed texts are read by it. Like the readings above it is this file's reading and not PostgreSQL's lexer. -/

/-- `placed` with one more character admitted after the digits: the character before the `$` is a space or `(`, and
    the digits after it are followed by `:` or by `,` (`placedListed_iff`). A `,` cannot continue a number or an
    identifier either. -/
def placedListed (prev : Option Char) (rest : List Char) : Bool :=
  (prev == some ' ' || prev == some '(') &&
    ((rest.dropWhile Char.isDigit).head? == some ':' || (rest.dropWhile Char.isDigit).head? == some ',')

private theorem digits_then (x : Char) (hx : x.isDigit = false) (rest : List Char) :
    (rest.dropWhile Char.isDigit).head? = some x ↔
      ∃ ds post, rest = ds ++ x :: post ∧ ∀ d ∈ ds, d.isDigit = true := by
  constructor
  · intro h
    induction rest with
    | nil => simp at h
    | cons c cs ih =>
      simp only [List.dropWhile_cons] at h
      cases hc : c.isDigit with
      | true =>
        simp only [hc, ↓reduceIte] at h
        obtain ⟨ds, post, rfl, hd⟩ := ih h
        exact ⟨c :: ds, post, rfl, fun d hm => by
          rcases List.mem_cons.mp hm with rfl | hm
          · exact hc
          · exact hd d hm⟩
      | false =>
        simp only [hc, Bool.false_eq_true, ↓reduceIte, List.head?_cons, Option.some.injEq] at h
        subst h
        exact ⟨[], cs, rfl, by simp⟩
  · rintro ⟨ds, post, rfl, hd⟩
    induction ds with
    | nil => simp [hx]
    | cons d ds ih =>
      simp only [List.cons_append, List.dropWhile_cons, hd d (by simp), ↓reduceIte]
      exact ih fun c hc => hd c (by simp [hc])

/-- `placedListed` as a statement: the character before is a space or `(`, and the text after is some digits
    (possibly none here; `bareNext` asks for the first) and then `:` or `,`. -/
theorem placedListed_iff (prev : Option Char) (rest : List Char) :
    placedListed prev rest = true ↔ (prev = some ' ' ∨ prev = some '(') ∧
      ∃ ds x post, rest = ds ++ x :: post ∧ (x = ':' ∨ x = ',') ∧ ∀ d ∈ ds, d.isDigit = true := by
  simp only [placedListed, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro (h | h)
    · obtain ⟨ds, post, hr, hd⟩ := (digits_then ':' (by decide) rest).mp h
      exact ⟨ds, ':', post, hr, .inl rfl, hd⟩
    · obtain ⟨ds, post, hr, hd⟩ := (digits_then ',' (by decide) rest).mp h
      exact ⟨ds, ',', post, hr, .inr rfl, hd⟩
  · rintro ⟨ds, x, post, hr, hx | hx, hd⟩
    · subst hx; exact .inl ((digits_then ':' (by decide) rest).mpr ⟨ds, post, hr, hd⟩)
    · subst hx; exact .inr ((digits_then ',' (by decide) rest).mpr ⟨ds, post, hr, hd⟩)

/-- A `$` that passes `placed` passes `placedListed`. -/
theorem placedListed_of_placed (prev : Option Char) (rest : List Char) (h : placed prev rest = true) :
    placedListed prev rest = true := by
  simp only [placed, placedListed, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h ⊢
  exact ⟨h.1, .inl h.2⟩

/-- `PlacedRead` with `placedListed` in the place of `placed`: the text is read to its end by the quoted-identifier
    rule, the names read are exactly `names`, the characters outside those names pass `bareNext`, and every `$`
    outside the quoted names comes directly after a space or `(` with its digits directly followed by `:` or `,`. The
    first argument is the character before the text, as in `PlacedRead`. It is this file's reading and not
    PostgreSQL's lexer: that PostgreSQL reads a `$` and digits so placed as one parameter is not stated here. -/
inductive ListedRead : Option Char → List Char → List String → Prop
  | done (prev : Option Char) : ListedRead prev [] []
  | skip (prev : Option Char) (c : Char) (rest : List Char) (names : List String) (hc : c ≠ '"')
      (hb : bareNext c rest.head? = true) (hp : c = '$' → placedListed prev rest = true)
      (h : ListedRead (some c) rest names) : ListedRead prev (c :: rest) names
  | name (prev : Option Char) (s : String) (body rest : List Char) (names : List String)
      (hread : readQuoted body = some (s.toList, rest)) (h : ListedRead (some '"') rest names) :
      ListedRead prev ('"' :: body) (s :: names)

/-- A text read by `PlacedRead` is read by `ListedRead` to the same names. -/
theorem PlacedRead.listedRead {prev : Option Char} {text : List Char} {names : List String}
    (h : PlacedRead prev text names) : ListedRead prev text names := by
  induction h with
  | done prev => exact .done prev
  | skip prev c rest names hc hb hp _ ih =>
    exact .skip prev c rest names hc hb (fun e => placedListed_of_placed _ _ (hp e)) ih
  | name prev s body rest names hread _ ih => exact .name prev s body rest names hread ih

/-- A text read by `ListedRead` is read by `BareRead` to the same names. -/
theorem ListedRead.bareRead {prev : Option Char} {text : List Char} {names : List String}
    (h : ListedRead prev text names) : BareRead text names := by
  induction h with
  | done => exact .done
  | skip _ c rest names hc hb _ _ ih => exact .skip c rest names hc hb ih
  | name _ s body rest names hread _ ih => exact .name s body rest names hread ih

/-- `ListedRead` as a computation with a bound on the number of steps, for a fixed text. -/
private def listedCheck : Nat → Option Char → List Char → Option (List String)
  | 0, _, _ => none
  | _ + 1, _, [] => some []
  | n + 1, prev, c :: rest =>
    if c = '"' then
      match readQuoted rest with
      | some (name, rest') => (listedCheck n (some '"') rest').map (String.ofList name :: ·)
      | none => none
    else if bareNext c rest.head? && (c != '$' || placedListed prev rest) then listedCheck n (some c) rest
    else none

private theorem listedCheck_sound (n : Nat) (prev : Option Char) (text : List Char) (names : List String)
    (h : listedCheck n prev text = some names) : ListedRead prev text names := by
  induction n generalizing prev text names with
  | zero => simp [listedCheck] at h
  | succ n ih =>
    cases text with
    | nil =>
      simp only [listedCheck, Option.some.injEq] at h
      subst h
      exact .done prev
    | cons c rest =>
      simp only [listedCheck] at h
      by_cases hc : c = '"'
      · subst hc
        simp only [↓reduceIte] at h
        cases hq : readQuoted rest with
        | none => simp [hq] at h
        | some r =>
          obtain ⟨name, rest'⟩ := r
          simp only [hq, Option.map_eq_some_iff] at h
          obtain ⟨more, hm, rfl⟩ := h
          exact .name prev (String.ofList name) rest rest' more (by rw [hq, String.toList_ofList]) (ih _ _ _ hm)
      · simp only [hc, ↓reduceIte] at h
        cases hb : (bareNext c rest.head? && (c != '$' || placedListed prev rest)) with
        | false => simp [hb] at h
        | true =>
          simp only [hb, ↓reduceIte] at h
          simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hb
          exact .skip prev c rest names hc hb.1 (fun e => hb.2.resolve_left (fun hn => hn e)) (ih _ _ _ h)

set_option maxRecDepth 100000 in
/-- `recordReceived`: the whole fixed text is read by `ListedRead`, and the names read are the qualifier, the reserved
    table, its three columns and the two columns of the conflict target. So every `$` of the statement outside its
    quoted names comes directly after a space or `(` and its digits are directly followed by `:` or `,` (in the text,
    `($1, $2, `). -/
theorem recordReceived_listed (service eventId : String) :
    ListedRead none (recordReceived service eventId).sql.toList
      ["public", "_nyxis_received", "service", "event_id", "received_at", "service", "event_id"] := by
  rw [(recordReceived_sql_eq service eventId "" "").1]
  exact listedCheck_sound 200 _ _ _ (by decide)

set_option maxRecDepth 100000 in
/-- `recordApplied`: the whole fixed text is read by `ListedRead`, and the names read are the qualifier, the reserved
    table and its four columns. So every `$` of the statement outside its quoted names comes directly after a space or
    `(` and its digits are directly followed by `:` or `,` (in the text, `($1::integer, $2, $3, `). -/
theorem recordApplied_listed (version : Nat) (schema policies : String) :
    ListedRead none (recordApplied version schema policies).sql.toList
      ["public", "_nyxis_applied", "version", "schema", "policies", "applied_at"] := by
  rw [(recordApplied_sql_eq version 0 schema policies "" "").1]
  exact listedCheck_sound 200 _ _ _ (by decide)

/-! `describeNamespace` has a fixed text too, with the one placeholder `$1` written nine times, each as
`$1::regnamespace` (read from the literal of the definition; no theorem counts them). That text holds string literals
(single quotes) outside a name, so no reading above is stated for it (a `BareRead`, `PlacedRead` or `ListedRead`
statement would be false, since it holds `'` outside a name). The statement below is over every `$` character of the
text instead, wherever it stands, and so needs no rule for string literals. Like the readings above it is a statement
about the characters of the text and not about PostgreSQL's lexer. A reading with a rule for string literals and one
for quoted names (`OutsideRead`) follows it at the end of this section (`describeNamespace_outside`). -/

/-- Every `$` of a text stands as `placed` asks, with a digit directly after it: the character directly before it is a
    space or `(`, the character directly after it is a digit, and the digits after it are directly followed by `:`. The
    statement is over every `$` character of the text, with no rule for quoted names or string literals. -/
def DollarsPlaced (text : List Char) : Prop :=
  ∀ pre rest, text = pre ++ '$' :: rest →
    (pre.getLast? = some ' ' ∨ pre.getLast? = some '(') ∧
      ∃ d ds post, rest = d :: (ds ++ ':' :: post) ∧ d.isDigit = true ∧ ∀ x ∈ ds, x.isDigit = true

/-- A check of `DollarsPlaced` over the characters, given the character before the text (sound when nothing is before
    the text: `dollarsPlaced_of_scan`; for any character before it, `dollarsScan_sound` states the condition with that
    character standing before the text; the converse is not proved).
    It returns `some` of the last character passed (the given character for an empty text), or `none` when some `$`
    fails the check. -/
private def dollarsScan : Option Char → List Char → Option (Option Char)
  | prev, [] => some prev
  | prev, c :: rest =>
    if c != '$' || (placed prev rest && rest.head?.any Char.isDigit) then dollarsScan (some c) rest else none

private theorem dollarsScan_sound (prev q : Option Char) (text : List Char) (h : dollarsScan prev text = some q) :
    ∀ pre rest, text = pre ++ '$' :: rest →
      placed (lastOr prev pre) rest = true ∧ rest.head?.any Char.isDigit = true := by
  induction text generalizing prev with
  | nil => intro pre rest e; simp at e
  | cons c cs ih =>
    intro pre rest e
    simp only [dollarsScan] at h
    split at h
    · rename_i hc
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        simpa [lastOr] using hc
      | cons p ps =>
        simp only [List.cons_append, List.cons.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ih (some c) h ps rest rfl
    · cases h

private theorem placed_append (prev : Option Char) (rest more : List Char) (h : placed prev rest = true) :
    placed prev (rest ++ more) = true := by
  obtain ⟨hp, ds, post, rfl, hd⟩ := (placed_iff prev rest).mp h
  exact (placed_iff prev _).mpr ⟨hp, ds, post ++ more, by simp, hd⟩

private theorem dollarsScan_append (prev p q : Option Char) (a b : List Char) (ha : dollarsScan prev a = some p)
    (hb : dollarsScan p b = some q) : dollarsScan prev (a ++ b) = some q := by
  induction a generalizing prev with
  | nil =>
    simp only [dollarsScan, Option.some.injEq] at ha
    subst ha
    exact hb
  | cons c cs ih =>
    simp only [dollarsScan] at ha
    split at ha
    · rename_i hc
      have hc' : (c != '$' || (placed prev (cs ++ b) && (cs ++ b).head?.any Char.isDigit)) = true := by
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hc ⊢
        rcases hc with hc | ⟨h1, h2⟩
        · exact .inl hc
        · refine .inr ⟨placed_append _ _ _ h1, ?_⟩
          cases cs with
          | nil => simp at h2
          | cons d ds => simpa using h2
      simp only [List.cons_append, dollarsScan, hc', ↓reduceIte]
      exact ih (some c) ha
    · cases ha

/-- A text that passes the scan with nothing before it passes it after any character: with nothing before it, a `$`
    at the very start fails, so the text does not start with one, and the character before is looked at nowhere else. -/
private theorem dollarsScan_any (prev : Option Char) (a : List Char) (h : (dollarsScan none a).isSome = true) :
    (dollarsScan prev a).isSome = true := by
  cases a with
  | nil => rfl
  | cons c cs =>
    simp only [dollarsScan] at h ⊢
    have hn : placed none cs = false := rfl
    simp only [hn, Bool.false_and, Bool.or_false] at h
    split at h
    · rename_i hc
      simpa only [hc, Bool.true_or, ↓reduceIte] using h
    · cases h

/-- Whether every `$` of a text passes the check of `dollarsScan`, with nothing before the text. -/
private def dollarsOk (text : List Char) : Bool := (dollarsScan none text).isSome

/-- One more piece of a text written with `++`: the text before it passes and the piece passes on its own, so the text
    with the piece passes. -/
private theorem dollarsOk_step (x piece : String) (hx : dollarsOk x.toList = true)
    (hpiece : dollarsOk piece.toList = true) : dollarsOk (x ++ piece).toList = true := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (dollarsScan_any p _ hpiece)
  rw [String.toList_append]
  exact Option.isSome_iff_exists.mpr ⟨q, dollarsScan_append none p q _ _ hp hq⟩

private theorem dollarsPlaced_of_scan (text : List Char) (q : Option Char) (h : dollarsScan none text = some q) :
    DollarsPlaced text := by
  intro pre rest e
  obtain ⟨hp, hdigit⟩ := dollarsScan_sound none q text h pre rest e
  obtain ⟨hprev, ds, post, rfl, hd⟩ := (placed_iff _ _).mp hp
  refine ⟨?_, ?_⟩
  · rcases List.eq_nil_or_concat pre with rfl | ⟨init, c, rfl⟩
    · simp [lastOr] at hprev
    · rw [List.concat_eq_append] at hprev ⊢
      rw [lastOr_concat] at hprev
      simpa using hprev
  · cases ds with
    | nil => simp at hdigit
    | cons d ds =>
      refine ⟨d, ds, post, rfl, ?_, fun x hx => hd x (List.mem_cons_of_mem _ hx)⟩
      simpa using hd d (List.mem_cons_self ..)

/-- `describeNamespace`: in the whole fixed text, every `$` comes directly after a space or `(`, is directly followed
    by a digit, and has its digits directly followed by `:`. This is over every `$` character of the literal,
    wherever it stands (inside a string literal or not). Read from the literal and not stated: each `$` is written
    ` $1::regnamespace`.
    That each `$` is passed over outside the string literals and the quoted names of the text follows from
    `describeNamespace_outside` below by the definition of `OutsideRead`, not from this theorem. The theorem does not
    say that the text is read by `PlacedRead`, which would be false, since the text holds single quotes outside a
    name. That PostgreSQL reads a `$` and digits so placed as one parameter is not stated here. -/
theorem describeNamespace_dollars (ns : String) : DollarsPlaced (describeNamespace ns).sql.toList := by
  rw [(describeNamespace_sql_eq ns "").1]
  have h : dollarsOk (describeNamespace "").sql.toList = true := by
    dsimp only [describeNamespace]
    iterate 37 apply dollarsOk_step
    all_goals decide +kernel
  obtain ⟨q, h⟩ := Option.isSome_iff_exists.mp h
  exact dollarsPlaced_of_scan _ q h

/-! The statement above looks at each `$` and its neighbours only. The reading below goes over the whole text of
`describeNamespace` with a rule for string literals and one for quoted names, and passes a `$` only outside both. Like
the readings above it is a statement about the characters of the text and not about PostgreSQL's lexer. -/

/-- Where the reading `OutsideRead` stands in a text: outside every string literal and quoted name, inside a string
    literal (after its opening `'`), or inside a quoted name (after its opening `"`). -/
inductive Region where
  | outside
  | literal
  | name

/-- Reading a whole text from left to right with a rule for string literals and a rule for quoted names.
    `OutsideRead r text` says that `text`, entered in the region `r`, is read to its end and that the end is outside.
    Outside, a `'` opens a string literal and a `"` opens a quoted name; any other character is passed over only if it
    is not `&`, not a `-` directly followed by `-`, and not a `/` directly followed by `*`. Inside a string literal,
    two `'` in a row are passed over together, a `'` not directly followed by `'` closes the literal, and any other
    character is passed over only if it is neither `$` nor `\`. Inside a quoted name, two `"` in a row are passed over
    together, a `"` not directly followed by `"` closes the name, and any other character is passed over only if it
    is not `$`. By the definition: a `$` is passed over by the constructor `pass` alone, so in a text read from
    `Region.outside` every `$` is passed over outside. The reading has no rule for a dollar quote: a `$` outside is
    passed over whatever follows it. It is this file's reading and not PostgreSQL's lexer: that PostgreSQL delimits a
    string literal and a quoted name by these rules, and that it starts a comment only at `--` or `/*` outside them,
    is not stated here. -/
inductive OutsideRead : Region → List Char → Prop
  | done : OutsideRead .outside []
  | pass (c : Char) (rest : List Char) (hl : c ≠ '\'') (hn : c ≠ '"') (ha : c ≠ '&')
      (hm : ¬(c = '-' ∧ rest.head? = some '-')) (hs : ¬(c = '/' ∧ rest.head? = some '*'))
      (h : OutsideRead .outside rest) : OutsideRead .outside (c :: rest)
  | openLiteral (rest : List Char) (h : OutsideRead .literal rest) : OutsideRead .outside ('\'' :: rest)
  | inLiteral (c : Char) (rest : List Char) (hl : c ≠ '\'') (hd : c ≠ '$') (hb : c ≠ '\\')
      (h : OutsideRead .literal rest) : OutsideRead .literal (c :: rest)
  | doubledLiteral (rest : List Char) (h : OutsideRead .literal rest) : OutsideRead .literal ('\'' :: '\'' :: rest)
  | closeLiteral (rest : List Char) (hq : rest.head? ≠ some '\'') (h : OutsideRead .outside rest) :
      OutsideRead .literal ('\'' :: rest)
  | openName (rest : List Char) (h : OutsideRead .name rest) : OutsideRead .outside ('"' :: rest)
  | inName (c : Char) (rest : List Char) (hn : c ≠ '"') (hd : c ≠ '$') (h : OutsideRead .name rest) :
      OutsideRead .name (c :: rest)
  | doubledName (rest : List Char) (h : OutsideRead .name rest) : OutsideRead .name ('"' :: '"' :: rest)
  | closeName (rest : List Char) (hq : rest.head? ≠ some '"') (h : OutsideRead .outside rest) :
      OutsideRead .name ('"' :: rest)

/-- A check of `OutsideRead` over a piece of a text (sound: `outsideScan_sound`; the converse is not proved). With
    `final` the piece is the end of the text. Without it more text follows, and the piece has to end outside with a
    last character that needs no look at the next one (not a closing quote, not `-`, not `/`). -/
private def outsideScan (final : Bool) : Region → List Char → Bool
  | .outside, [] => true
  | .outside, c :: rest =>
    if c == '\'' then outsideScan final .literal rest
    else if c == '"' then outsideScan final .name rest
    else c != '&' && !(c == '-' && rest.head? == some '-') && !(c == '/' && rest.head? == some '*') &&
      (!rest.isEmpty || final || (c != '-' && c != '/')) && outsideScan final .outside rest
  | .literal, [] => false
  | .literal, [c] => c == '\'' && final
  | .literal, c :: d :: rest =>
    if c == '\'' then
      if d == '\'' then outsideScan final .literal rest else outsideScan final .outside (d :: rest)
    else c != '$' && c != '\\' && outsideScan final .literal (d :: rest)
  | .name, [] => false
  | .name, [c] => c == '"' && final
  | .name, c :: d :: rest =>
    if c == '"' then
      if d == '"' then outsideScan final .name rest else outsideScan final .outside (d :: rest)
    else c != '$' && outsideScan final .name (d :: rest)

private theorem outsideScan_sound (final : Bool) (more : List Char) (hfinal : final = true → more = [])
    (hmore : OutsideRead .outside more) (r : Region) (a : List Char) (h : outsideScan final r a = true) :
    OutsideRead r (a ++ more) := by
  suffices hall : ∀ (n : Nat) (r : Region) (a : List Char), a.length ≤ n → outsideScan final r a = true →
      OutsideRead r (a ++ more) from hall a.length r a (Nat.le_refl _) h
  intro n
  induction n with
  | zero =>
    intro r a hn h
    have ha : a = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hn)
    subst ha
    cases r with
    | outside => exact hmore
    | literal => simp [outsideScan] at h
    | name => simp [outsideScan] at h
  | succ n ih =>
    intro r a hn h
    cases r with
    | outside =>
      cases a with
      | nil => exact hmore
      | cons c rest =>
        have hlen : rest.length ≤ n := Nat.le_of_succ_le_succ hn
        simp only [outsideScan] at h
        split at h
        · rename_i hc
          rw [eq_of_beq hc]
          exact .openLiteral _ (ih .literal rest hlen h)
        · rename_i hc
          split at h
          · rename_i hc'
            rw [eq_of_beq hc']
            exact .openName _ (ih .name rest hlen h)
          · rename_i hc'
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
              beq_eq_false_iff_ne, Bool.or_eq_true, List.isEmpty_eq_false_iff] at h
            obtain ⟨⟨⟨⟨ha, hm⟩, hs⟩, he⟩, hr⟩ := h
            have hhead : rest ≠ [] → (rest ++ more).head? = rest.head? := by
              intro hne
              cases rest with
              | nil => exact absurd rfl hne
              | cons d ds => rfl
            have hend : rest = [] → final = false → c ≠ '-' ∧ c ≠ '/' := by
              intro hnil hf
              rcases he with (he | he) | he
              · exact absurd hnil he
              · rw [hf] at he; cases he
              · exact he
            have hnone : rest = [] → final = true → (rest ++ more).head? = none := by
              intro hnil hf
              rw [hnil, hfinal hf]; rfl
            refine .pass c (rest ++ more) (by simpa using hc) (by simpa using hc') ha ?_ ?_ (ih .outside rest hlen hr)
            · rintro ⟨hcm, hnext⟩
              by_cases hnil : rest = []
              · cases hf : final with
                | false => exact (hend hnil hf).1 hcm
                | true => rw [hnone hnil hf] at hnext; cases hnext
              · rw [hhead hnil] at hnext
                rcases hm with hm | hm
                · exact hm hcm
                · exact hm hnext
            · rintro ⟨hcs, hnext⟩
              by_cases hnil : rest = []
              · cases hf : final with
                | false => exact (hend hnil hf).2 hcs
                | true => rw [hnone hnil hf] at hnext; cases hnext
              · rw [hhead hnil] at hnext
                rcases hs with hs | hs
                · exact hs hcs
                · exact hs hnext
    | literal =>
      match a, hn, h with
      | [], _, h => simp [outsideScan] at h
      | [c], _, h =>
        simp only [outsideScan, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨hc, hf⟩ := h
        rw [hc, hfinal hf]
        exact .closeLiteral [] (by simp) .done
      | c :: d :: rest, hn, h =>
        have hlen : (d :: rest).length ≤ n := Nat.le_of_succ_le_succ hn
        have hlen' : rest.length ≤ n := Nat.le_of_succ_le hlen
        rw [outsideScan] at h
        split at h
        · rename_i hc
          rw [eq_of_beq hc]
          split at h
          · rename_i hd
            rw [eq_of_beq hd]
            exact .doubledLiteral _ (ih .literal rest hlen' h)
          · rename_i hd
            exact .closeLiteral _ (by simpa using hd) (ih .outside (d :: rest) hlen h)
        · rename_i hc
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
          obtain ⟨⟨hd, hb⟩, hr⟩ := h
          exact .inLiteral c _ (by simpa using hc) hd hb (ih .literal (d :: rest) hlen hr)
    | name =>
      match a, hn, h with
      | [], _, h => simp [outsideScan] at h
      | [c], _, h =>
        simp only [outsideScan, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨hc, hf⟩ := h
        rw [hc, hfinal hf]
        exact .closeName [] (by simp) .done
      | c :: d :: rest, hn, h =>
        have hlen : (d :: rest).length ≤ n := Nat.le_of_succ_le_succ hn
        have hlen' : rest.length ≤ n := Nat.le_of_succ_le hlen
        rw [outsideScan] at h
        split at h
        · rename_i hc
          rw [eq_of_beq hc]
          split at h
          · rename_i hd
            rw [eq_of_beq hd]
            exact .doubledName _ (ih .name rest hlen' h)
          · rename_i hd
            exact .closeName _ (by simpa using hd) (ih .outside (d :: rest) hlen h)
        · rename_i hc
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
          obtain ⟨hd, hr⟩ := h
          exact .inName c _ (by simpa using hc) hd (ih .name (d :: rest) hlen hr)

/-- A piece of a text after which the reading goes on outside: whatever text read from outside follows it, the piece
    and that text are read from outside. -/
private def OutsidePiece (a : List Char) : Prop :=
  ∀ more, OutsideRead .outside more → OutsideRead .outside (a ++ more)

private theorem outsidePiece_of_scan (x : String) (h : outsideScan false .outside x.toList = true) :
    OutsidePiece x.toList :=
  fun more hmore => outsideScan_sound false more (fun hf => by cases hf) hmore .outside _ h

/-- One more piece of a text written with `++`. -/
private theorem outsidePiece_step (x piece : String) (hx : OutsidePiece x.toList)
    (hpiece : outsideScan false .outside piece.toList = true) : OutsidePiece (x ++ piece).toList := by
  intro more hmore
  rw [String.toList_append, List.append_assoc]
  exact hx _ (outsidePiece_of_scan piece hpiece more hmore)

/-- The last piece of a text written with `++`. -/
private theorem outsideRead_last (x piece : String) (hx : OutsidePiece x.toList)
    (hpiece : outsideScan true .outside piece.toList = true) : OutsideRead .outside (x ++ piece).toList := by
  rw [String.toList_append]
  have h := outsideScan_sound true [] (fun _ => rfl) .done .outside _ hpiece
  rw [List.append_nil] at h
  exact hx _ h

/-- `describeNamespace`: the whole fixed text is read to its end by `OutsideRead` from outside, for every argument.
    These follow from the definition of `OutsideRead` and are not separate theorems: every `$` of the text is passed
    over outside the string literals and the quoted names the reading delimits (in every derivation of `OutsideRead`;
    that there is only one is not stated), no `--` and no `/*` stands outside
    them, no `&` stands outside them, and no string literal holds `\`. Where each `$` stands among its neighbours is
    the statement of `describeNamespace_dollars`, not of this theorem; `OutsideRead` has no rule for a dollar quote,
    and that a digit directly follows each `$` is part of that other statement. The theorem does not say that
    PostgreSQL delimits string literals, quoted names and comments as this reading does, nor what the names and the
    literals are. -/
theorem describeNamespace_outside (ns : String) : OutsideRead .outside (describeNamespace ns).sql.toList := by
  rw [(describeNamespace_sql_eq ns "").1]
  dsimp only [describeNamespace]
  apply outsideRead_last
  iterate 36 apply outsidePiece_step
  apply outsidePiece_of_scan
  all_goals decide +kernel

/-! The fixed texts. Eight of them name `receivedName` or `appliedName` by their definitions (`received`, `applied`,
`recordReceived`, `recordApplied`, `lockApplied`, `selectLatestApplied`, `selectLatestVersion`, `appliedExists`). Three
others (`outbox`, `publicTables`, `describeNamespace`) are shown below not to hold the characters of
`_nyxis_received` or of `_nyxis_applied` anywhere, as a contiguous run (`occursIn`); for `describeNamespace` this
comes from the text having no `n` directly followed by `y`, which both names have. These are statements about the
characters of the literals, whatever PostgreSQL reads them as. `lockApplied_unread` is the converse check on one
of the eight: its text is not read by `QualifiedRead Unreserved`. Nothing is stated here about `outboxIn` and
`receivedIn` (what `inNamespace` makes of `outbox` and `received`): `receivedIn` names `_nyxis_received` in the
namespace it is given. -/

set_option maxRecDepth 100000 in
/-- The two fixed statements of `outbox` hold neither `_nyxis_received` nor `_nyxis_applied` as a run of
    characters. -/
theorem outbox_unnamed : ∀ p ∈ outbox, occursIn receivedTable.toList p.1.sql.toList = false ∧
    occursIn appliedTable.toList p.1.sql.toList = false := by decide +kernel

set_option maxRecDepth 100000 in
/-- The fixed text of `publicTables` holds neither `_nyxis_received` nor `_nyxis_applied` as a run of characters.
    (The names it returns are the catalog's, at run time; this is about the statement.) -/
theorem publicTables_unnamed : occursIn receivedTable.toList publicTables.sql.toList = false ∧
    occursIn appliedTable.toList publicTables.sql.toList = false := by decide +kernel

/-- No `n` is directly followed by `y`. -/
private def nyFree : List Char → Bool
  | c :: d :: cs => !(c == 'n' && d == 'y') && nyFree (d :: cs)
  | _ => true

private theorem nyFree_append (a b : List Char) (ha : nyFree a = true) (hb : nyFree b = true)
    (hs : b.head? ≠ some 'y') : nyFree (a ++ b) = true := by
  induction a with
  | nil => exact hb
  | cons c cs ih =>
    cases cs with
    | nil =>
      cases b with
      | nil => rfl
      | cons d ds =>
        have hd : d ≠ 'y' := by simpa using hs
        simp only [List.cons_append, List.nil_append, nyFree, Bool.and_eq_true, Bool.not_eq_true',
          Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨.inr hd, hb⟩
    | cons d ds =>
      simp only [nyFree, Bool.and_eq_true] at ha
      simp only [List.cons_append, nyFree, Bool.and_eq_true]
      exact ⟨ha.1, ih ha.2⟩

private theorem nyFree_sound (l : List Char) (h : nyFree l = true) : occursIn ['n', 'y'] l = false := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil => simp [occursIn, List.isPrefixOf]
    | cons d ds =>
      simp only [nyFree, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at h
      have ih := ih h.2
      simp only [occursIn, List.isPrefixOf, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
        Bool.and_true] at ih ⊢
      exact ⟨h.1.imp Ne.symm Ne.symm, ih⟩

/-- A piece of a text written with `++`: no `n` directly followed by `y` in it, and it does not start with `y`. -/
private def nyPiece (l : List Char) : Bool := nyFree l && l.head? != some 'y'

private theorem nyPiece_step (x piece : String) (hx : nyPiece x.toList = true) (hp : nyPiece piece.toList = true) :
    nyPiece (x ++ piece).toList = true := by
  simp only [nyPiece, Bool.and_eq_true, bne_iff_ne, ne_eq] at hx hp ⊢
  rw [String.toList_append]
  refine ⟨nyFree_append _ _ hx.1 hp.1 hp.2, ?_⟩
  cases hl : x.toList with
  | nil => simpa using hp.2
  | cons c cs => rw [hl] at hx; simpa using hx.2

/-- `describeNamespace`: nowhere in the fixed text is an `n` directly followed by a `y`. Both `_nyxis_received` and
    `_nyxis_applied` have that pair, so neither occurs in the text as a run of characters
    (`describeNamespace_unnamed`). -/
theorem describeNamespace_ny (ns : String) : occursIn ['n', 'y'] (describeNamespace ns).sql.toList = false := by
  rw [(describeNamespace_sql_eq ns "").1]
  have h : nyPiece (describeNamespace "").sql.toList = true := by
    dsimp only [describeNamespace]
    iterate 37 apply nyPiece_step
    all_goals decide +kernel
  simp only [nyPiece, Bool.and_eq_true] at h
  exact nyFree_sound _ h.1

/-- The fixed text of `describeNamespace` holds neither `_nyxis_received` nor `_nyxis_applied` as a run of
    characters. -/
theorem describeNamespace_unnamed (ns : String) :
    occursIn receivedTable.toList (describeNamespace ns).sql.toList = false ∧
      occursIn appliedTable.toList (describeNamespace ns).sql.toList = false := by
  have key : ∀ pattern : List Char, (∃ a b, pattern = a ++ ['n', 'y'] ++ b) →
      occursIn pattern (describeNamespace ns).sql.toList = false := by
    rintro pattern ⟨a, b, rfl⟩
    cases h : occursIn (a ++ ['n', 'y'] ++ b) (describeNamespace ns).sql.toList with
    | false => rfl
    | true =>
      obtain ⟨pre, post, e⟩ := (occursIn_iff _ _).mp h
      have : occursIn ['n', 'y'] (describeNamespace ns).sql.toList = true :=
        (occursIn_iff _ _).mpr ⟨pre ++ a, b ++ post, by simp [e]⟩
      rw [describeNamespace_ny] at this
      cases this
  exact ⟨key _ ⟨['_'], "xis_received".toList, by decide⟩, key _ ⟨['_'], "xis_applied".toList, by decide⟩⟩

set_option maxRecDepth 100000 in
/-- The converse check on one of the fixed texts that name a reserved table: the text of `lockApplied` is read by
    `QualifiedRead Unreserved` to no list of names, because its first quoted name is `public`, directly followed by `.`
    and the quoted name `_nyxis_applied` (`QualifiedRead.public_table`). -/
theorem lockApplied_unread : ¬ ∃ names, QualifiedRead Unreserved none lockApplied.sql.toList names := by
  rintro ⟨names, h⟩
  have e : lockApplied.sql.toList = "LOCK TABLE ".toList ++ ((quoted "public").toList ++
      '.' :: ((quoted appliedTable).toList ++ " IN SHARE ROW EXCLUSIVE MODE".toList)) := by decide +kernel
  rw [e] at h
  exact (QualifiedRead.public_table _ (by decide) appliedTable _ (by decide) h).2.2 rfl

/-! `ReadUnreserved` is the reading of the `_qualified` theorems as one predicate on a text, so that other files can
say of the commands an entry point generates — those it hands to its driver, or lists in its plan — that their texts
are read this way. The theorems named `_readUnreserved` restate the `_qualified` theorems with it and add nothing to
them: the premise is the generator's successful result. A text whose first quoted names are `"public".` and,
directly after it, the quoted name of one of the three reserved tables is not read (`QualifiedRead.public_table`).
That is shown for one of the fixed texts, `lockApplied` (`lockApplied_unread`); for the other fixed texts that name
those tables nothing is stated here. -/

/-- A text that `QualifiedRead Unreserved` reads, from its first character to its last, to some list of names: outside
    its quoted names it has no `.` other than one directly after a quoted name, and every quoted name written directly
    after `"public".` is none of `_nyxis_outbox`, `_nyxis_received` and `_nyxis_applied`. This is the reading of this
    file, not PostgreSQL's; as `QualifiedRead`, it says nothing of a name qualified with another schema, and that
    PostgreSQL takes a table from `public` only where the text names it so, or through `search_path` where the text
    gives no schema, is not stated. -/
def ReadUnreserved (sql : String) : Prop := ∃ names, QualifiedRead Unreserved none sql.toList names

/-- A text made of a part that is read (`ReadUnreserved`), then the dollar-quoted default
    `$nyxis$…$nyxis$::jsonb` of an added column. The default between the tags is not read, and this predicate asks
    nothing of it. -/
def ReadBeforeDefault (sql : String) : Prop :=
  ∃ pre stored, sql = pre ++ ("$nyxis$" ++ stored ++ "$nyxis$::jsonb") ∧ ReadUnreserved pre

theorem operation_readUnreserved (schema : Authz.Schema) (op : Operation) (c : Command)
    (h : operation schema op = .ok c) : ReadUnreserved c.sql := by
  obtain ⟨_, _, hq⟩ := operation_qualified schema op c h
  exact ⟨_, hq⟩

theorem selectFiltered_readUnreserved (schema : Authz.Schema) (table : Table) (filters : List Filter) (c : Command)
    (h : selectFiltered schema table filters = .ok c) : ReadUnreserved c.sql := by
  obtain ⟨_, _, hq⟩ := selectFiltered_qualified schema table filters c h
  exact ⟨_, hq⟩

theorem selectTable_readUnreserved (schema : Authz.Schema) (table : Table) (c : Command)
    (h : selectTable schema table = .ok c) : ReadUnreserved c.sql := by
  obtain ⟨_, _, hq⟩ := selectTable_qualified schema table c h
  exact ⟨_, hq⟩

theorem createTable_readUnreserved (schema : Authz.Schema) (table : Table) (c : Command)
    (h : createTable schema table = .ok c) : ReadUnreserved c.sql := by
  obtain ⟨_, _, hq⟩ := createTable_qualified schema table c h
  exact ⟨_, hq⟩

theorem foreignKeys_readUnreserved (schema : Authz.Schema) (l : List (Command × String))
    (h : foreignKeys schema = .ok l) : ∀ p ∈ l, ReadUnreserved p.1.sql := by
  intro p hp
  obtain ⟨_, _, ⟨_, hq⟩ | ⟨_, hq⟩⟩ := foreignKeys_qualified schema l h p hp
  · exact ⟨_, hq⟩
  · exact ⟨_, hq⟩

theorem addColumn_readUnreserved (schema : Authz.Schema) (table : Table) (column : Column) (c : Command)
    (h : addColumn schema table column = .ok c) : ReadUnreserved c.sql :=
  ⟨_, addColumn_qualified schema table column c h⟩

/-- `addColumnWithDefault`: the first statement is read up to its dollar-quoted default (`ReadBeforeDefault`), the
    second wholly. -/
theorem addColumnWithDefault_readUnreserved (schema : Authz.Schema) (table : Table) (column : Column)
    (stored : String) (l : List (Command × String)) (h : addColumnWithDefault schema table column stored = .ok l) :
    ∃ first second, l = [first, second] ∧ ReadBeforeDefault first.1.sql ∧ ReadUnreserved second.1.sql := by
  obtain ⟨first, second, hl, hsql, hpre, hsecond⟩ := addColumnWithDefault_qualified schema table column stored l h
  exact ⟨first, second, hl, ⟨_, stored, hsql, _, hpre⟩, _, hsecond⟩

theorem dropColumn_readUnreserved (schema : Authz.Schema) (table : Table) (column : Column) (c : Command)
    (h : dropColumn schema table column = .ok c) : ReadUnreserved c.sql :=
  ⟨_, dropColumn_qualified schema table column c h⟩

theorem dropTables_readUnreserved (schema : Authz.Schema) (tables : List Table) (c : Command)
    (h : dropTables schema tables = .ok c) : ReadUnreserved c.sql :=
  ⟨_, dropTables_qualified schema tables c h⟩

theorem lockShare_readUnreserved (schema : Authz.Schema) (table : Table) (c : Command)
    (h : lockShare schema table = .ok c) : ReadUnreserved c.sql :=
  ⟨_, lockShare_qualified schema table c h⟩

theorem addUnique_readUnreserved (schema : Authz.Schema) (unique : Unique) (c : Command)
    (h : addUnique schema unique = .ok c) : ReadUnreserved c.sql :=
  ⟨_, addUnique_qualified schema unique c h⟩

end Names

end Nyxis.Internal.PostgresSql
