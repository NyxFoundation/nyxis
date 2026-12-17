# Operations — initializing, updating, restoring and monitoring a Nyxis backend

This document is for the person who deploys and runs a backend built with Nyxis. It covers preparing the database (initialization, migration and adoption), the update procedure, going back after a bad migration, destructive changes, what to monitor, and which parts of all this are proven, tested, trusted, or left to you. How the code does it is in [connection.md](connection.md); what is trusted is in [ASSUMPTIONS.md](../ASSUMPTIONS.md).

Every command below reads the database from the environment variable `NYXIS_DATABASE_URL` (the connection string of the backend's dedicated role) and never prints it. The two Cedar files are your approved `schema.cedarschema` and `policies.cedar`, exactly as approved.

## 1. Initialization and migration are different operations

Preparing the database is not request handling. It is an explicit run of the operator's command `nyxisMigrate` (`Nyxis.Internal.MigrateCli`), separate from HTTP: no server links it, and no request or handler can reach it. Build it with `lake build` in the Nyxis package (the executable is then .lake/build/bin/nyxisMigrate), or run it from your application's package with `lake exe nyxisMigrate`.

```sh
# A new, empty database only: tables, reserved tables, and version 1 of the applied history.
nyxisMigrate init schema.cedarschema policies.cedar
# An existing database only: shows each change from the latest applied sources; changes nothing.
nyxisMigrate review schema.cedarschema policies.cedar
# An existing database only: applies the difference and records the new version.
nyxisMigrate migrate schema.cedarschema policies.cedar
# The same, allowing destructive changes (section 4).
nyxisMigrate migrate schema.cedarschema policies.cedar --destructive
# A database whose tables were laid out without applied history: records version 1 if the tables are exactly these sources'.
nyxisMigrate adopt schema.cedarschema policies.cedar
```

- **Initialization** (`Migrate.initializeDatabase`) works only on a database without the tables of the sources. In one transaction it lays out the tables and constraints, creates the reserved tables, and records the schema and policies with the time as version 1 in `_nyxis_applied`. If a table already exists, it fails and changes nothing.
- **Migration** (`Migrate.migrate`) works only on a database with applied history. In one transaction it issues only SQL that Nyxis generates from the difference between the latest applied sources and the new ones, and records the new sources as the next version. Existing rows get a value only for a new required attribute, and only the default declared for it in the Cedar schema (`@default("…")`, `CedarSchema.defaults`). Applying the sources already recorded changes nothing, and two migrations started together apply once. A change of the policies only is a migration too: the table definitions stay, and the history gains a version.
- **Adoption** (`Migrate.adoptDatabase`) is for a database without applied history (for example one laid out by an earlier Nyxis). It records the sources you name as version 1 only when the database's tables, columns, constraints and indexes are exactly what initialization would lay out; otherwise it reports the differences and changes nothing. A database that already has applied history is refused before any table lock is requested. Adoption first reads the names of the tables, then in its transaction locks them (SHARE ROW EXCLUSIVE, so other sessions cannot alter, index or write them) before it reads the catalog, so what it compares includes every change committed before the locks were granted; PostgreSQL's lock and snapshot do this (trusted, not proven). If a table was created in between, it stops with `adoption stopped: the tables changed while the adoption was being prepared (run it again)` (if one was dropped, its lock fails with PostgreSQL's error); in both cases it issues no write and does not send COMMIT; run it again. One thing no lock can prevent is another session creating a new table or other relation (a view, a sequence) in `public` while the adoption runs: such a relation is neither compared nor locked (Nyxis servers issue no DDL, so this is for you to avoid; stopping the servers and other writers first is sensible, but the adoption's checks above do not depend on it).

A command that exits 0 writes `nyxis migrate: `, the mode's word and the reported text on the standard output; that text is one line when the texts copied into it (the reason of a rejection, table and column names, stored defaults) hold no line break. A failed operation writes a text starting with `nyxis migrate failed: ` on the standard error and exits 1 (that text holds a line break only if a text copied into it does: the reason of a rejection, a table or column name of the new or the applied sources, or an item of the database's catalog); a missing or invalid `NYXIS_DATABASE_URL` or an unreadable file writes a fixed line with the same prefix on the standard error and exits 2, and rejected arguments print the usage text on the standard error and exit 2. None of these texts shows the connection string or row data.

A server checks the applied history at startup (`AppliedGuard.start`) and refuses mismatched or missing sources, or unreadable history. If no database connection opens, it starts unchecked and checks the sources when a connection becomes available. Once the running guard detects another applied version, it refuses application requests with the fixed 503 `applied sources changed`, without running the handler or its DB operations (`AppliedGuard.wrap`). Each transaction of a request, an accepted notification and a scheduled job also checks the applied version before any other statement (reading it, unless the server already knows other sources were applied) and fails when it is not the server's own (`AppliedGuard.pin`; a request or notification stopped there by another version gets the same fixed 503 `applied sources changed` as one refused before its transaction, `PostgresRun.changedResponse`, and one whose read of the version failed gets the fixed 503 `backend unavailable` (not a theorem); a scheduled job has no response and its run is discarded). Health, readiness and CORS preflight requests keep their separate responses (§5). See [connection.md — Version checks](connection.md#version-checks) for the request checks and their concurrency boundary. The handler code is not recorded; the theorem holds however the handlers are written.

## 2. Updating to a new version

Updating involves a stop. Downtime, recovery time and availability are not specified or guaranteed.

1. **Stop the servers.** A backup is of a known state only while nothing writes, and application requests and scheduled jobs of the old version fail once the new sources are applied: every transaction of a request, an accepted notification or a scheduled job reads the applied version before any other statement and fails when it is not the server's own (that the read sees the committed record is PostgreSQL's, trusted; `GET /health` still answers, and the outbox loop keeps sending what was recorded). How PostgreSQL orders a transaction that is still running against the migration is trusted, not proved ([connection.md — Version checks](connection.md#version-checks)).
2. **Take a backup** with PostgreSQL's own tools. Nyxis has no backup or restore command.

   ```sh
   pg_dump --format=custom --file=before-update.dump "$NYXIS_DATABASE_URL"
   ```

3. **Review the difference** with the new approved files: `nyxisMigrate review schema.cedarschema policies.cedar`. Each change is shown as `additive` or `destructive`; a change that cannot be migrated at all is shown as `rejected`.
4. **Migrate**: `nyxisMigrate migrate schema.cedarschema policies.cedar` (with `--destructive` only after reading section 4).
5. **Start the new version.** It refuses to start if the database does not carry its sources (`nyxis start refused: …`, section 5).

## 3. When a problem is found after a migration

Restore the backup taken before the migration into a database, and start the previous version on it.

```sh
createdb --template=template0 restored
pg_restore --exit-on-error --no-owner --dbname=restored before-update.dump
```

Use the connection options of your database with both tools (`--host`, `--port`, `--username`, or a connection string). The restored database is the database at the backup, including its applied history, so the previous version starts on it and answers as its policies say, and the new version refuses to start on it.

- **Writes after the backup are lost.** Rows written by the new version are not in the backup.
- **Going back to the previous code does not take the database back.** The previous server refuses to start on the migrated database (its latest applied sources are the new ones). Only a restore takes the database back.

## 4. Destructive changes

A change is destructive when it can lose data or reject existing rows: removing a table or a column, changing a column's type, making an optional attribute required, or adding a uniqueness declaration to an existing table. Additive changes are new tables, new optional attributes, new required attributes with a declared default, and a required attribute that becomes optional.

- A migration with a destructive change is refused before any statement of the plan is issued and without `COMMIT` (only a ROLLBACK is attempted, `Migrate.migrate_refused`; that this changes nothing is PostgreSQL's rollback), unless you pass `--destructive`. `nyxisMigrate review` shows which changes are destructive before you decide.
- Nyxis never deletes a row or makes up a value to make a migration pass. When an existing row does not satisfy the new type or required attribute (`PostgresShape.validateRow`) or a new uniqueness (the `ADD UNIQUE` statement fails), or any statement fails, or the process stops part-way, `COMMIT` is not sent (for a failure the command reports, one ROLLBACK is attempted: `Migrate.migrate_error`), and the whole migration is rolled back by PostgreSQL: rows, table definitions and applied history are as before. The cases this does not cover are a stop of the process once `COMMIT` has been sent, and an error once `COMMIT` has been sent (the command fails, for example its answer is lost, or it is answered with another tag, or reading the connection's status after it fails or shows another state, or the line reporting success cannot be written): the migration may then have been committed although the command did not exit 0; run `nyxisMigrate review` again to see whether a difference remains. Remove the cause through the application's ordinary operations, and run the same migration again.
- When existing rows need different values for a new required attribute, do it in two migrations: add the attribute as optional, fill it through the application's ordinary operations, then make it required in the next migration.
- Some changes are refused even with `--destructive`: a new required attribute without a declared default, removing a uniqueness declaration, changing a referential-integrity declaration of an existing table, and removing every receiving service.

## 5. Monitoring

Nyxis sends no notifications itself. A monitor reads two routes and the log.

- `GET /health` answers the fixed 200 `ok` without touching the database.
- `GET /health/ready` (`AppliedGuard.readiness`; no authentication) reads only the reserved table `_nyxis_applied` and answers one fixed class (`Log.Readiness`): 200 `ok`, 503 `database unreachable` (no connection opens, or the history cannot be read) or 503 `sources mismatch` (the database's latest applied sources are not the server's, or it has no applied history).
- The log is one line per event on the standard error, built only from fixed classes (`Log.Event`):

| Line | When |
| --- | --- |
| `nyxis started: port <port>` | The server listens. |
| `nyxis start refused: <class>` | Startup was refused and the process exits 1 (`Log.Refusal`: a required or invalid setting, named by its variable only; a mismatch or absence of the applied sources; a missing curl; and the other startup checks). |
| `nyxis failed` | The process ended on another error (its message is not written). |
| `nyxis ready: <class>` | One answer of `GET /health/ready`, with the same class. |
| `nyxis outbox failed: <class>` | An outbox row of an `async` call became `failed`: `rejected by destination` (4xx), `attempts exhausted` or `not configured` (`Outbox.tick`). |
| `nyxis database: unreachable` | No connection to the database opened (`Postgres.connect`) for a request, the outbox or scheduled loops, or `nyxisMigrate`; the request is answered 503 `backend unavailable`. The connection string and libpq's message are not written. |
| `nyxis database: statement failed` | A statement failed on an open connection (`Postgres.exec`: an SQL error, a serialization failure, a lost connection) for a request, the readiness route, the outbox or scheduled loops, or `nyxisMigrate`; a request is then answered 503 `backend unavailable` and a migration is rolled back as a whole by PostgreSQL (its `COMMIT` was not sent), unless the failure came once its `COMMIT` had been sent (the migration may then have been committed although the command exits 1; see the migration rules above); likewise a request answered 503 after a failed `COMMIT` may have been committed. The statement, its parameters and PostgreSQL's message are not written. |
| `nyxis jwks: unavailable` | Fetching the JWKS failed; the request's token was treated as absent (`JwksFetch.fetch`). |
| `nyxis receive rejected: <class>` | A notification on a receiving route failed verification: `method`, `missing signature`, `stale`, `bad signature` or `missing event id` (`Receive.verify`). |
| `nyxis request: <METHOD> <action> <status> <ms>ms id <id>` | One HTTP request was answered (`RequestLog.wrap`): the method's token, the name of the approved sources' action the request's handler calls first (`PostgresHttp.actionName`; `-` when the request reached no handler, the handler calls no action, or the name is not a declared identifier; that a request which reached no handler gets `-` is read from the definitions, not stated by a theorem), the status code (`no response` if none was built), the milliseconds until the response was built, and 16 hex digits drawn for this line only. |

A line never carries a value of a setting, a token, a body, a row, a path or a diagnostic. A cause that has been removed stops producing lines. The core writes nothing else to standard error: the pinned PostgreSQL client's own diagnostic lines are switched off by the approved patch (`scripts/patches/README.md`).

Rows of the outbox that became `failed` and the records of processed notifications are kept; Nyxis never deletes them. Cleaning them up is yours.

## 6. What is guaranteed, tested, trusted, and yours

- **What the theorem states.** For any approved schema and policies, any initial database state and any sequence of authenticated requests, every database operation and declared external effect stays within what the policies permit for the request's principal (`Nyxis.Runtime.authorization_safety`; the full list is in [ASSUMPTIONS.md](../ASSUMPTIONS.md)). Because it holds for any initial state, the database after a migration or a restore is simply the initial state of the version that serves it. Initialization, migration, adoption, backup and restore are not request handling and are outside the theorem.
- **What integration tests check about the connection code.** Against a real local PostgreSQL: initialization, review, migration, adoption (including a change another session commits while the adoption waits for its table lock), destructive changes, failed and interrupted migrations and concurrent migrations, with the commands of sections 1 and 2 (`scripts/check-migrate.py`); that a server refuses other sources at startup and answers the fixed 503 after another version is applied (the same script); that a backup taken with the commands of section 2 and restored with those of section 3 brings back the database and its history, serves the previous version and refuses the new one (the same script); the readiness route and the log classes (`scripts/check-monitoring.py`, `scripts/check-outbox.py`, `scripts/check-receive.py`, `scripts/check-sample-jwks.py`); the startup refusals (`scripts/check-sample-startup.py`); and, with markers put into credentials, secrets, tokens, paths, bodies, rows, a destination's answers and a value that makes PostgreSQL raise an error, that every line the real server writes has one of the fixed forms of section 5 and carries no marker (`scripts/check-logging.py`). Passing tests are evidence, not proof.
- **Trusted assumptions.** The migration code, the applied-sources guard and the log are connection code outside the proof (Assumption 1). PostgreSQL behaves as specified (Assumption 2).
- **Your responsibilities as the operator** (Assumption 3). Apply only approved sources, and decide which sources are applied when. Stop the servers before migrating. Do not create tables or other relations in `public` while an adoption runs. Take backups, keep them, and restore them correctly. Keep the secrets in the environment (a missing required secret refuses startup, naming only its variable). Keep the database's dedicated role and the Data API disabled. Clean up `failed` outbox rows and the records of processed notifications. Write updates so that they do not depend on the order of notifications.
- **Not guaranteed.** The correctness of payments or of anything an external service does; whether a sent call or mail is delivered, and in what order; availability (downtime, recovery time, uptime); migration without a stop.
