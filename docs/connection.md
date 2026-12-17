# How the connection code is built — nyxis's responsibilities behind the assumptions

An explanation of what nyxis guarantees by construction in order to support each assumption (Assumptions 1-3) in [ASSUMPTIONS.md](../ASSUMPTIONS.md). What is written here is the implementation's responsibility, not a trusted assumption (where a proved property is mentioned, the theorem name is given). The catalog of proved theorems and of what each of them does not state is [docs/proofs.md](proofs.md). The connection code is trusted for now as Assumption 1, and the parts that have been proved are moved to proofs.md one by one.

## 1. Authentication — determining the principal (Assumptions 1 and 2)

Scope: `Nyxis.Internal.SupabaseJwt` / `JwksFetch` / `HttpAuth` / `Receive`.

- The JWKS is fetched over HTTPS on every verification. The JWKS URL is derived in a fixed way from the issuer (core setting `NYXIS_SUPABASE_ISSUER`; `https://host[:port]/auth/v1`); the request's URL, headers and token are never used as the destination. Transport is curl without a shell (8.4 or later; `ApprovedServer.serve` checks the version once at startup and refuses to start if it cannot be confirmed), with `--disable` first, HTTPS only, no redirect following, 3 seconds to connect and 5 seconds for the whole transfer, a body of at most 64KiB, and only HTTP 200 accepted. No sensitive headers are sent, and stderr is discarded. A failed fetch closes to anonymous and never falls back to old keys.
- ES256 JWTs are verified with the approved implementation (OpenSSL's libcrypto and lean-jose / jose-libcrypto / lean-libcrypto). `alg: none` is rejected, and the signature, issuer, audience `authenticated` and expiry are checked with zero leeway. Only a `sub` that is not empty or whitespace-only and holds no NUL becomes an ID of the entity type in the core settings. Cryptography and JOSE parsing are not hand-written.
- Requests that fail verification and requests without a JWT are treated as anonymous. The Authorization header is accepted only as a single `Bearer` value; duplicates, combined headers, whitespace only, or NUL make the request anonymous (as far as `HttpAuth.principalOf` goes; the decoding of the raw header is the standard library's). The clock is read per request, after the JWKS fetch.
- The same machine clock is also used for the current time among the server-generated values (4. below).
- Receiving notifications from external services (`Nyxis.Internal.Receive`, `PostgresHttp.handleReceiving`): a declared
  receiving path bypasses JWT authentication. Only a verified notification continues with the service's principal
  `<Name>::"<Name>"`; the signature header and secret never reach handlers, logs or responses. Startup refuses a JWT
  user type that is also a receiving service's type. The receiving layer rejects invalid signatures with a fixed 401,
  and missing notification IDs or unreadable bodies with a fixed 400, without running the handler or authorization
  layer or issuing application DB operations. In the real server, CORS and the applied-sources guard run first; the
  latter may read `_nyxis_applied` and refuse with 503. The signature scheme, secret validation and complete request
  flow are in [external-calls.md §3.5](external-calls.md#35-declaring-receiving-entity-side) and
  [§4.4](external-calls.md#44-receiving).
  The integration check is `scripts/check-receive.py` (`Test/Receive.lean`).

## 2. HTTP entry and responses (Assumption 1)

Scope: `Nyxis.Http` (shared components on top of `Std.Http`), `Nyxis.Internal.PostgresHttp`, `Nyxis.Internal.HttpResponse`, `Nyxis.Internal.Cors`.

- The request summary passed to a handler is only the method, the path (without the query string), the query string, the few request headers enumerated in `Nyxis.Http.RequestHeader` (Accept, Accept-Language, Content-Type, If-None-Match, If-Match) and the body; Authorization and Cookie are not in that type (`Http.selectHeaders`). The body is limited to 1 MiB; an oversized or non-UTF-8 body is 400 and the handler is not called.
- Responses are built by `Http.responseBuilder`. A handler can set only the few headers enumerated in `Nyxis.Http.ResponseHeader` (Content-Type, Cache-Control, ETag, Location; Set-Cookie is not in the type). Values that are not valid HTTP header values are dropped, and for a repeated name only the first value is sent. A Cache-Control containing `public` / `s-maxage` / `must-revalidate` is replaced with `no-store`, so the handler's own storage prohibition is never weakened: these directives allow sharing an authenticated response, and `must-revalidate` does not require re-authorization while the response is fresh ([RFC 9111 §3.5](https://www.rfc-editor.org/rfc/rfc9111.html#section-3.5)). Without a Content-Type, `text/plain; charset=utf-8`.
- A DB failure (including fetches that do not cover the decision materials, shape mismatches of fetched rows, and SQL or comparison failures) is a fixed 503 with no details, an unreadable body is a fixed 400, and `GET /health` returns a fixed 200 without touching the DB. Only the failure where a 2xx response of an external API call (`sync`) does not match the declared type becomes a fixed 502 with no details after one ROLLBACK attempt (`PostgresRun.gatewayResponse`), and a transaction that the per-transaction version check refused (other sources were applied) is answered with the fixed 503 `applied sources changed` (`PostgresRun.changedResponse`, see "Version checks" below). Diagnostic strings of the DB connection, JWKS, curl and JWT appear neither in responses nor in logs.
- CORS (`Nyxis.Internal.Cors`) adds Allow-Origin only for an Origin header (when there is exactly one) that matches the core setting `NYXIS_CORS_ORIGINS` (exact matches of comma-separated HTTP(S) origins; unset or empty means none allowed, and an invalid setting refuses startup), additionally adds fixed Allow-Methods / Allow-Headers (`Authorization` and the request headers passed to handlers: `Content-Type`, `Accept`, `Accept-Language`, `If-Match`, `If-None-Match`) to preflight (OPTIONS) responses and a fixed Expose-Headers (the `ETag` and `Location` a handler can set) to every other response (both only for an allowed origin), and adds `Vary: Origin` to every response. OPTIONS returns an empty 204 before reading the body, authentication, the handler and the DB. Cookie credentials are not allowed.
- The real startup `Nyxis.Internal.ApprovedServer.serve` starts only an App built from the declaration (7. below).

## 3. Database execution, preparation and checks (Assumptions 1 and 2)

Scope: `Nyxis.Internal.PostgresRun`, `PostgresMaterials`, `PostgresSql`, `PostgresResult`, `PostgresWrite`, `PostgresShape`, `Migrate`, `AppliedGuard`.

### Staged execution

Each execution of a request's handler uses one new connection and one SERIALIZABLE transaction
(`PostgresRun.handleStaged` / `runStaged`). The real startup is `ApprovedServer.serve`, through
`PostgresHttp.handleVerified` or the receiving path. The applied-sources guard checks the version on a separate
connection before the request, and again in this transaction before any other statement (below).

- For each action call of the handler, only the entities needed for the decision are fetched by primary-key point lookups (`PostgresMaterials.load`). Where the decision looks at rows through a filter — the target table of a list, rows with the same values as a uniqueness tuple, rows referencing rows deleted by a deletion (per cascade stage), and membership rows (`loadMemberships`) — they are fetched by a SELECT with the filter as its WHERE clause (`PostgresSql.selectFiltered`). The only SQL is core-generated SELECTs, and filter constants are passed as parameters too.
- After confirming with executable checks that the fetch covers the decision materials (`Authz.coversStep`: presence of the target row, entities reachable from the request at the policy's level, presence of referenced rows, and the decision materials of each cascaded row and the state after it) and that it recorded as fully fetched every filter the decision looks at (`Authz.coversFilters`: the target table of a list, rows with the same values as a uniqueness tuple, rows referencing rows deleted by a deletion; it also requires the fetched rows to form a canonical map), the decision is made from the fetched rows only (`Authz.step`). A fetch that fails either check closes the whole request. Fetched rows are checked for column types and required attributes against the shape built from the approved source (`PostgresShape`), and proposed values are checked before issuing as well.
- Only the issued operations are turned into SQL (`PostgresSql`; identifiers from the schema, values as parameters), and the result of each operation is compared with the expectation of the preceding `Store.apply` (`PostgresRun` / `PostgresResult` / `PostgresWrite`; writes need commandOk, zero rows and columns, an affected count of 0 or 1, and the per-operation tag). A failed check or SQL execution triggers a rollback attempt and yields a fixed error response (§2). Ordinary handlers return their response only after a checked COMMIT. Receiving handlers commit only for a 2xx response; a non-2xx response is returned unchanged after ROLLBACK ([external-calls.md §4.4](external-calls.md#44-receiving)).
- What is trusted here is that "a point lookup's result is the current row in the DB, and the result of a SELECT with a WHERE clause is all of the current rows in the DB that match the filter (the SQL comparison agrees with the model's `Db.Filter.matches`)" (`PostgresRun.Chain`, which is `Known.Consistent` at each stage and speaks only of the lookups and filters the fetch itself recorded). That the recorded filters include every filter the decision looks at (`Authz.rowFilters`) is not part of this trust: it is checked at run time (`Authz.coversFilters`) and the agreement of the filtered rows is derived from it (`Authz.rowFilters_eq_of_fetched`). This is the trust of Assumption 1, not a new assumption.
- The approved source's constraints are also placed in the DB by the same rules (`UNIQUE (column, …)` in `PostgresSql.createTable`; generated columns `_nyxis_ref_<column>` holding the stored-form ID of reference columns with `FOREIGN KEY … ON DELETE RESTRICT` from `PostgresSql.foreignKeys`; indexes on the referencing side. `PostgresInit.provision` adds them after all tables). The model judges first, and a cascading delete explicitly issues the DELETE of each row the model judged, deepest rows first (the DB's CASCADE is not used). These constraints reject SQL that violates uniqueness or referential integrity, even if the fetched materials missed that violation (rollback, 503). They do not check authorization or establish that the fetched rows are the DB's current rows; that correspondence remains the assumption above.
- The reference path (`PostgresRun.handle`), which reads the current rows of all tables to rebuild the `Store` (`PostgresLoad`), computes the model `Runtime.handleRequest` purely and likewise turns the issued operations into SQL and compares them, is not used by the real startup. A core check (`scripts/check-postgres-values.py`) confirms both paths, each against a separate real DB, against the same expectations (responses, remaining rows). Trusting on this path that the `Store` is the current rows of the DB is the same kind of trust as above, not a new item. The shape check (`PostgresShape`) covers the fetched rows on the staged path and all rows before authorization on the reference path; both check proposed values before issuing.

### Initialization and migration

Database preparation is separate from request handling. The operator's commands and the supported and rejected changes
are in [operations.md §1](operations.md#1-initialization-and-migration-are-different-operations) and
[§4](operations.md#4-destructive-changes).

- `PostgresInit.provision` checks the table plan before connecting and runs it in one SERIALIZABLE transaction. Existing
  tables make it fail; it does not migrate, seed data or create permissions. `Migrate.initializeDatabase` uses the same
  plan and also records the approved schema and policies as version 1 in `_nyxis_applied`, in the same transaction.
- `Migrate.migrate` first reads the latest sources in a READ ONLY transaction of its own, only to know which tables
  its row check will read. Then, in one SERIALIZABLE transaction, it locks `_nyxis_applied`, takes a SHARE lock on each
  of those tables, reads the latest sources again (the transaction's first read), stops if they are no longer the ones
  read before, and executes only SQL generated from their difference with the new sources (`Migrate.plan`). It records
  the new version in that same transaction.
  Existing rows receive only declared defaults (`CedarSchema.defaults`): `ADD COLUMN … DEFAULT` is followed by
  `DROP DEFAULT`. A required new attribute without a declared default is rejected. `Migrate.review` reports the plan
  in a READ ONLY transaction; destructive changes require the operator's explicit designation.
- Existing rows are validated against retyped or newly required columns (`PostgresShape.validateRow`) under the SHARE
  locks taken before the transaction's first read, so the check reads every row committed before the locks were
  granted, and no other transaction writes those tables until the migration ends (PostgreSQL's locks and snapshot,
  trusted under Assumption 2; not a theorem; `scripts/check-migrate.py` checks one such case against a real
  PostgreSQL). A failed constraint, row check or SQL statement aborts the transaction; nyxis does
  not delete rows or invent values to make it pass. The `_nyxis_applied` lock serializes concurrent migrations, and
  applying the already recorded sources changes nothing. A database without applied history must first be adopted.
- `Migrate.adoptDatabase` compares the existing database with a layout generated from the named sources. It first
  reads the names of the `public` tables in a READ ONLY transaction of its own (`Migrate.readTables`, which also
  refuses a database that already has applied sources, before any `LOCK TABLE`). Its transaction then locks those tables in
  SHARE ROW EXCLUSIVE mode as its first statement, before its first read, so its snapshot is taken after the locks
  are granted and the description includes every change committed before then; it reads the names again and stops
  with the fixed `adoption stopped: the tables changed while the adoption was being prepared (run it again)` if they
  are not the names it locked (a table of the first read that was dropped meanwhile makes the lock fail with
  PostgreSQL's own error). PostgreSQL's lock and snapshot semantics are trusted under Assumption 2, not a theorem
  (`scripts/check-migrate.py` checks a column committed while the adoption waits for its lock against a real
  PostgreSQL). One limit remains: PostgreSQL has no lock that stops another session from creating a new table or
  other relation (a view, a sequence) in `public` after the transaction's first read, and such a relation is neither
  described nor locked (trusted: nothing else creates relations in `public` during an adoption; nyxis servers issue
  no DDL). It builds the comparison layout in
  `_nyxis_adopt` inside a savepoint, and always rolls that savepoint back. `PostgresSql.describeNamespace` compares relations, columns, constraints, indexes, triggers,
  rules, row-level security and inheritance, including defaults, generated expressions and collations. Only an exact
  match permits recording version 1; an existing history or any difference ends the run with an error before the record is issued, and one ROLLBACK is then attempted (what PostgreSQL holds afterwards is PostgreSQL's).
  Diagnostics contain catalog descriptions, never row data. Adoption does not validate rows; incompatible rows are
  refused when read.
- These operations cannot be reached from HTTP or a handler, and accept no operator-supplied SQL or expressions.
  They are outside the main theorem, which holds for any initial state. What the actual functions issue, and in what
  order, is proved (`Migrate.migrate_success` / `migrate_error`, `Migrate.initializeDatabase_success`,
  `Migrate.adoptDatabase_success`, `PostgresInit.provision_success`, the `MigrateCli` theorems; see
  [proofs.md](proofs.md)). What PostgreSQL does with those statements remains trusted under Assumption 1.
- `nyxisMigrate` (`Nyxis.Internal.MigrateCli`) reads the approved Cedar files and runs these operations; it is not
  linked into a server. The second sample's `initTeamDocsDatabase` uses `Migrate.initializeDatabase`. The first
  sample's `initSampleDatabase` lays out tables only, so its checks adopt that database before starting the server.

### Version checks
- `AppliedGuard` reads only `_nyxis_applied`. Recorded sources are the server's own when their text parses to exactly
  the declared schema and policies (`Migrate.parse`). `AppliedGuard.start` refuses mismatched or missing sources and
  unreadable history. If no connection opens, it starts unchecked and checks the sources when a connection becomes
  available. What the actual `AppliedGuard.start`, `admit`, `readiness` and `wrap` do on each concrete IO result is
  proved (`start_*`, `admit_*`, `readiness_*`, `wrap_*`; see [proofs.md](proofs.md)). That the history read reflects
  the latest committed record, and the latch under concurrency, remain trusted under Assumption 1.
- During request handling, the guard runs between CORS and the receiving front. It checks the latest recorded version
  (`Migrate.latestVersion`) before application requests. Once a different version is detected, it refuses that request
  and every later application request with 503 `applied sources changed`, without running the handler, authorization
  or further DB work. The server must be replaced by the new version. `GET /health` passes without a check;
  `GET /health/ready` is answered by the guard; OPTIONS is answered by CORS.
- Unreadable history on an open connection gives 503 `backend unavailable`. If no connection opens, the request
  continues to its own DB work, whose connection failure gives the same 503.
- Inside each transaction, the version is checked again. The transaction of an application request, of an accepted
  notification and of a scheduled-job run starts, right after `BEGIN` and before anything else, with
  `AppliedGuard.pin` on the transaction's own connection (`PostgresRun.gated`; `ApprovedServer.serve` passes it to
  `PostgresHttp.handleVerified`, which gives it to `PostgresRun.handleStaged`, and to `PostgresRun.handleReceived`
  and `Jobs.start`). It reads the latest recorded version
  (the latest recorded sources, when the server has not checked yet) and fails unless it is the version the server
  checked; once the guard has recorded a change it fails without reading. A failed pin ends the transaction with that error after one ROLLBACK attempt, without the handler,
  authorization or any other statement of the request. When the pin refused because it found another version, other
  sources or no history, or because the guard had already recorded a change (the fixed error `AppliedGuard.changedError`), the request, or the received notification, gets
  the same fixed response as one refused before its transaction: 503 `applied sources changed`
  (`PostgresRun.changedResponse`; `AppliedGuard.pin_request_changed`, `pin_received_changed`, which compose
  `pin_error_iff` with `PostgresRun.handleStaged_gate_changed`, `handleReceived_gate_changed`; the response is the one
  `AppliedGuard.wrap` builds, `PostgresHttp.respond_changed_wire`; for the actual entry points, `AppliedGuard.pin_verified_changed`
  (`PostgresHttp.handleVerified`) and `pin_notified_changed` (`PostgresHttp.handleReceiving`) state that the whole HTTP computation
  is the one `wrap` builds for `changed`, under premises that the body read completed immediately and that authentication,
  `Generated.fresh`, `note`, the connection and the checked `BEGIN` returned and the pin refused; what the server library
  sends for it is not stated; `scripts/check-migrate.py` compares the two on the wire). The response is chosen from the exception value alone (`PostgresRun.isChanged`); that no other failure of
  a transaction carries the value `applied sources changed` is not a theorem. When the pin's read failed, the request
  gets 503 `backend unavailable`, as for any other failure (that the read's error is neither of the two fixed errors is not a theorem). A scheduled-job run has no response: a refused run ends
  normally and, like every run, is discarded by `Jobs.tick`, which itself writes no line (by its definition, not a theorem). When the pin
  found another version, other sources or no history (not when its read failed), the guard has recorded the change
  and later application requests get `applied sources changed` (that a later read of the guard's reference returns
  what was recorded is not a theorem); a scheduled-job run then still opens its transaction and fails
  at the pin without a read. What the actual `pin` does on each
  concrete IO result is proved (`AppliedGuard.pin_ok_iff`, `pin_error_iff`), and so is its place in the transaction
  (`PostgresRun.gated_ok_iff`, `gated_error_iff`, `handleStaged_success`, `handleReceived_success`,
  `handleStaged_error_iff`, `handleReceived_error_iff`, `handleStaged_ok_iff`, `handleReceived_ok_iff`; see
  [proofs.md](proofs.md)).
- Trusted under Assumption 1, not proved: that the pin's read and the rest of the transaction see one snapshot
  (PostgreSQL's SERIALIZABLE isolation), and how PostgreSQL orders a transaction that overlaps a migration. The
  migration takes its table locks before its first read and records the new version in the same transaction, and a
  request's transaction reads the version first; a request's transaction that begins after the migration commits reads
  the new version and fails at the pin, and one that overlaps the migration either fails (a lock conflict, a
  constraint of the new definition, or PostgreSQL's serialization failure) or commits as PostgreSQL's serializable
  order allows. `scripts/check-migrate.py` runs both cases against a real database: the first shows the pin refusing;
  in the second the pin has already passed, so it shows only that this one overlap ends consistently. A test is not
  a proof.
- The outbox loop is not pinned. It issues statements only on `_nyxis_outbox` and sends what earlier transactions
  recorded there (calls are not judged again when they are sent).

### Monitoring and logs

- The readiness route `GET /health/ready` (`AppliedGuard.readiness`; answered by the guard, so it never reaches the receiving front, the authentication or a handler, and no credential is read) tells a monitor whether the server can serve: it opens one connection and reads only the reserved table `_nyxis_applied` (`Migrate.checkCurrent`), never a table of the sources, and answers one of the fixed classes of `Log.Readiness` — 200 `ok` (the latest applied sources are the server's own and, once checked, the version it checked), 503 `sources mismatch` (the server already knows that other sources were applied, or the database has other sources or no applied history) or 503 `database unreachable` (no connection opens, or the history cannot be read) — writing the same class as one line `nyxis ready: <class>` on the standard error (`Log.Event.ready`). It changes nothing, not even what the guard knows. `GET /health` stays the fixed 200 that never touches the database. Neither path can be a receiving path, and a `GET` to either path never reaches an application route (other methods go the usual way).
- The core's log (`Log.Event`; that `emit` always returns normally and that `refuse` ends with its fixed error after one `emit` is proved — `Log.emit_success`, `Log.refuse_result`, `Log.refuse_error` — while the line is the definition of `Event.line` and its delivery to standard error is trusted under Assumption 1) is one line per event on the standard error, built only from fixed classes: besides `nyxis ready: <class>`, an outbox row that became `failed` writes `nyxis outbox failed: rejected by destination` (4xx), `attempts exhausted` or `not configured` after its update committed (`Outbox.tick`); an HTTPS fetch of the JWKS that failed writes `nyxis jwks: unavailable` (`JwksFetch.fetch`; the Bearer token is then treated as absent; a fetched document with unusable keys writes nothing); and a notification that its verification rejected on a receiving route writes `nyxis receive rejected: method`, `missing signature`, `stale`, `bad signature` or `missing event id` (`Receive.verify`; a body that cannot be read is answered 400 before verification and writes nothing). A line never carries a path, a service or destination name, a header, a body, a token or a diagnostic, and only the per-request line below carries a status code. A successful send, fetch or notification writes nothing, so a cause that has been removed stops producing lines.
- Startup writes to the same log. A server's `main` runs under `Log.run` and reads its settings through `Nyxis.Internal.Startup` (`port`, `required`, `requiredWith`); every refusal, in `main` or in the core's loaders (`CallSend.Config.load`, `Receive.Config.load`, `Outbox.Config.load`, `Outbox.check`, `Jobs.check`, `JwksFetch.requireCurl`, `AppliedGuard.start`, the user-type check of `ApprovedServer.serve`), goes through `Log.refuse` and writes exactly one line `nyxis start refused: <class>` (`Log.Refusal`: `<NAME> is required`, `<NAME> is invalid`, `<NAMES> must be set together`, `<A> and <B> hold the same value`, `arguments are not [port]`, `curl 8.4 or later is required`, the async, `entity Service` and user-type checks, and the applied-sources classes), naming a setting only by its variable name, never its value; the process then exits 1 without listening and writes no other line. Once the listener is bound, `ApprovedServer.serve` writes `nyxis started: port <port>` (`Http.serve`'s `onListening`). Any other error that ends `main` writes only `nyxis failed` (never its message) and exits 1.
- `RequestLog.wrap`, outside CORS, writes one line per request:
  `nyxis request: <METHOD> <action> <status> <ms>ms id <id>`. It contains the method, the first declared action's name,
  response status (or `no response` if the inner layers fail), elapsed milliseconds and 16 random hex digits generated
  only for this log line. The ID is separate from the request's generated ID; no path, query, header, body or principal
  enters the line.
- `PostgresHttp.actionName` inspects the selected handler's first call without running it. It returns a name only if
  that action is declared and its name is an ASCII identifier of at most 64 characters; otherwise it returns `-`.
  `PostgresHttp.noting` passes only this name to the log immediately before either authenticated backend runs.
  A request rejected earlier has `-` (read from the definitions — no layer before the backends calls `note` — and the
  runtime's reference cell; `ApprovedServer.layers_unnamed` proves only that those layers do not depend on `note`);
  a backend denial or duplicate notification retains the name. If the handler
  calls several actions, only the first is named. Other events emitted during the request precede its request line.
- `scripts/check-logging.py` exercises the real `ApprovedServer.serve` with the sources in `Test/Logging.lean`, a
  local DB, mock JWKS and mock API. It puts distinct markers in credentials, tokens, principals, paths, headers,
  bodies, row values and PostgreSQL errors, then sends successful, rejected and failing requests. It checks the exact
  log classes, empty standard output, absence of every marker from logs and readiness responses, and refusal of each
  missing required setting without its value appearing.
- A connection to the database that does not open writes `nyxis database: unreachable` (`Postgres.connect`), for a request (then answered 503 `backend unavailable`), the outbox and scheduled loops, initialization and migration; the connection string and libpq's message are never written. The readiness route and the per-request check of the applied sources (`AppliedGuard`) open their connections without this line (`Postgres.connectQuietly`): the readiness route answers and logs `database unreachable` itself, and a request the check passes on writes the line when its own connection fails, so a request writes it at most once. A statement that fails on an open connection (an SQL error, a serialization failure such as a concurrent delivery of the same notification, a lost connection) writes `nyxis database: statement failed` (`Postgres.exec`) and the failure goes on unchanged (a request is answered 503 `backend unavailable`); the statement, its parameters and PostgreSQL's message are never written. Every statement writes it, the readiness route's and the per-request check's reads of `_nyxis_applied` included (the readiness route then also writes its own `nyxis ready: database unreachable`).
- The PostgreSQL client is lean-pq (a pinned version) with the human-approved `scripts/patches/lean-pq-ownership.patch` applied (ownership and resource-release fixes, and the client's own diagnostic lines on standard error switched off; no added bindings). It is used only inside nyxis; handlers are not given the connection, raw SQL or the client's operation API. A connection is not reused after an error.

## 4. Server-generated values (Assumptions 1 and 2)

Scope: `Nyxis.Internal.Generated.fresh` → `PostgresHttp.dispatch`.

- The unique ID is created exactly once, right after authentication, as a version 4 UUID from 16 bytes of the runtime's randomness (`IO.getRandomBytes`; the OS randomness source), and together with the current time it is passed as `Runtime.AuthenticatedRequest.generated` to the handler (for proposing values) and to the authorization layer (the context of actions whose `context` declares `now` / `id` in the approved source). It is not derived from any part of the request, and the handler cannot replace it (main theorem).
- The ID's uniqueness depends on the runtime's randomness source, and no theorem claims it (even on a collision, the insert closes to 409). There is one set of generated values per request (a handler inserting several rows can use the same ID as the primary key of only one row, and the decision of every row in a list sees the same `now`).
- Using the generated values for insert primary keys and proposed values is up to the handler; nyxis does not enforce it. That a proposed value equals a generated value is judged by the policy writing `context.values.x == context.now` / `== context.id`; primary keys cannot be referenced from Cedar expressions, so using the generated ID as the primary key is the responsibility of the handler's construction (and of the second sample's integration test).

## 5. Declared external effects — Storage, mail, external API calls (Assumptions 1-3)

Scope: `Nyxis.Internal.StorageSign` / `MailSend` / `CallSend` / `ExternalSend` / `Outbox`, `PostgresRun.runStaged`.

- If the decision recorded an external effect (`Authz.External`: principal, generated values, action, target and content, as determined by `Authz.payloadOf` for the permitted row), then for that record only, nyxis asks Storage to issue, sends mail, calls the external API, or writes an `async` call to the outbox (`PostgresRun.sendExternal` → `Driver.external` → `ExternalSend.send` → `StorageSign.sign` / `MailSend.send` / `CallSend.call`; an `async` call goes to `Outbox.enqueue`). That the value of the result (`Authz.ExternalResult`: a signed URL, the response of a `sync` call, or no result) does not change that call's issued operations, external-effect records, or state is `Authz.step_external_indep`. Execution continues with the result obtained; subsequent calls may depend on it and are authorized separately. The handler selects the action and primary key and proposes values, but cannot independently supply the resulting recipient, content, or destination. The primary key may enter the URL through `{key}`; proposed values of an action that takes `context.values` with `call` enter the body after passing the decision.
- Issuance and mail failures, or transport failures of a `sync` call, raise an exception: the transaction attempts
  rollback and the request receives a fixed 503. A 2xx `sync` response that does not match the declared type instead
  produces a fixed 502 (`CallSend.invalidResponse`, `PostgresRun.gatewayResponse`). A non-2xx API response is a value
  for the handler (`Outcome.calledError`), not a transport failure. If COMMIT fails after a successful send, rollback
  is attempted but the external effect cannot be undone (and when the failure is reported once COMMIT has been sent,
  the transaction may have been committed although the request receives the fixed 503). Returning a handler's response, including an issued URL or
  a call's result, follows the commit/rollback rules in §3. Synchronous effects may be repeated after failure; their
  idempotency is the operator's responsibility under Assumption 3.
- Storage: the issuance URL (`{NYXIS_STORAGE_URL}/storage/v1/object/[upload/]sign/{bucket}/{path}`) is built in a fixed form from the core settings (`NYXIS_STORAGE_URL`, `NYXIS_STORAGE_BUCKET`) and the record (the request's URL, headers and body and the handler's values are not used). The path is `table/<primary key>/<name>`, whose segments are limited to alphanumerics, `-` and `_`; nothing is issued for other primary keys or names (`Db.objectPath`). Transport is the same approved curl as for the JWKS (HTTPS only, no redirect following, 3 seconds to connect and 5 seconds for the whole transfer, a body of at most 64KiB), and the credential (`NYXIS_STORAGE_SERVICE_KEY`) is passed in the configuration on standard input, never in arguments. The expiry of a download URL is the core constant `StorageSign.expiresIn` (600 seconds) and cannot be changed by the request (Storage decides the expiry of an upload URL). If Storage answers "no such object" (404, or 400 with `not_found`), the result is `Outcome.notFound`.
- Mail: the relay (`NYXIS_SMTP_URL`) and sender (`NYXIS_MAIL_FROM`) are fixed by the core settings. Recipient and sender are limited to a single address of 1 to 254 printable ASCII characters with exactly one `@`, neither first nor last (whitespace, `<>`, `"`, `\`, `,`, `;` and parentheses are rejected), newlines and control characters are removed from the subject header (a subject that is non-ASCII, long, or contains `=?` becomes encoded-words split on character boundaries and folded so that each line is at most 76 characters), and the body is sent as UTF-8 text/plain in base64 folded at 76 characters (the message is 7-bit and every line stays within the RFC 5322 limit). The message is written to a temporary file readable only by the owner, passed with curl's `upload-file`, and its removal is attempted after sending, a failed removal being ignored (curl's SMTP cannot take both the configuration and the body on standard input at once). `--disable` first, `--proto =smtp,smtps`, no redirect following, 5 seconds to connect and 20 seconds for the whole transfer. Credentials are passed in the configuration on standard input, never in arguments.
- Synchronous API calls (`CallSend.call`) execute only the authorized record, within the request's transaction. The
  approved source determines the destination, body format, response type and any idempotency header; the core supplies
  credentials and the header's value. The detailed transport, decoding and failure rules are in
  [external-calls.md §4.1](external-calls.md#41-sync), with configuration in [§5](external-calls.md#5-core-configuration).
  `scripts/check-external-calls.py` exercises them against a mock API (`Test/ExternalCalls.lean`).
- Asynchronous calls write the authorized record to `_nyxis_outbox` in the request's own transaction
  (`PostgresRun.driver`, `Outbox.enqueue`), so a transaction that fails before COMMIT is sent leaves no
  record; a failure reported once COMMIT has been sent (a lost answer, another tag, a failed status read) may leave a
  committed record although the request is answered 503. After COMMIT, the internal loop started
  by `ApprovedServer.serve` sends stored records without re-authorizing them (`Outbox.loop`). It coordinates concurrent
  workers through row locks; a crash after sending but before committing the state can still cause a resend.
  Delivery and response values are outside the authorization theorem. The delivery rules and reserved table are in
  [external-calls.md §4.2–§4.3](external-calls.md#42-async); retries and limits are in
  [§5](external-calls.md#5-core-configuration). `scripts/check-outbox.py` checks the implementation against a real local
  DB and mock API (`Test/Outbox.lean`).
- Diagnostics appear neither in responses nor in logs.

## 6. Periodic jobs and the service principal (Assumption 3)

Scope: `Nyxis.Internal.Jobs`, `ApprovedServer`.

- The service principal is the entity `Service::"<configured ID>"` of the reserved type `Service` (not a table, with no rows or attributes; `CedarSchema` rejects attributes, parents, tags, membership rows, attachments and being an effect target), used only for periodic job runs (`Authz.Principal.service`).
- From the core settings `NYXIS_SERVICE_PRINCIPAL` (the service principal's ID) and `NYXIS_JOB_INTERVAL_SECONDS` (the interval; the core accepts only 1-86400 seconds and has no default; the second sample's `Main` passes 60 when unset), each periodic job the app declares in `App.jobs` is run in a separate thread of the same process at a fixed interval, as a request with principal `Service::"<ID>"`, fresh server-generated values and `job := some i`, through `PostgresRun.handleStaged` (the same staged path as HTTP, 1 run = 1 transaction). A failed run is discarded and run again at the next interval. Jobs are written in the same type as handlers (no IO).
- The HTTP entry (`PostgresHttp.dispatch`) only builds requests with `job := none`, and, outside the declared receiving paths, builds the principal only from the JWT verification result and the deployment's user type (`HttpAuth.principalOf`); on a receiving path a notification the signature check accepted gets the route's own principal `<name>::"<name>"` (`Receive.Route.principal`, `PostgresHttp.afterVerdict_accepted`), whose type is neither `Service` nor `Anonymous` for a route loaded from a schema `CedarSchema.parse` returned (`Receive.Config.load_unreserved_of_parse`; that the schema the server holds is such a value is the build-time embedding, which no theorem states). The deployment carries a proof that the user type is neither `Anonymous` nor `Service` (`Deployment.user_not_service`), so even if a JWT's `sub` equals the configured ID, that principal is `User::"<sub>"` and never the service principal.
- Startup is refused if the setting is present while the approved source does not declare `entity Service;`, or if periodic jobs are declared while the setting is absent.

## 7. Construction of the approved sources (Assumption 3)

Scope: `Nyxis.Build`, `Nyxis.CedarSchema`, `Nyxis.CedarPolicy`, `Nyxis.Approved`, `Nyxis.Internal.ApprovedServer`.

- The authorization inputs are built at build time from the application-side declaration `nyxis_approved name from "<schema>" and "<policies>"`. `Nyxis.CedarSchema` reads the `.cedarschema` and checks the effect declarations (`@effect` and the parent, membership row, uniqueness, referential integrity and attachment annotations), and `Nyxis.CedarPolicy` builds the `.cedar` into the same abstract syntax as Cedar 4.13's parser. If construction fails, `lake build` fails. Lake's `input_file` / `needs` make changes to the approved sources trigger a rebuild.
- `name.app` accepts only the router (and the periodic jobs); the real startup `Nyxis.Internal.ApprovedServer.serve` accepts a `Deployment` holding the declaration, the shape and the user type, plus the router (and also the port, connection string, issuer, CORS settings, external effect settings and service principal settings), and always builds the App internally from the declaration.
- The construction code is not a proof target; its behavior is confirmed by `Test/Schema.lean`, `Test/Policy.lean` and the sample's `BulletinBoardTest/Model.lean` (agreement between values built from the approved source and hand-written abstract syntax). Validation of the policies by Cedar itself (consistency with the schema) is done by `cedar validate`.

## 8. Auditing the application (Assumption 3)

Scope: `Nyxis.Handler`, `Nyxis.AppCheck` (the command `nyxis_check_app`).

- `Nyxis.Handler` has no constructor that lifts IO or accepts DB operations or state.
- `nyxis_check_app` examines every constant other than those of the trusted modules fixed when the checker was compiled (nyxis and its dependencies such as Lean, Std and Cedar), and rejects references to `dbgTrace*` / `panic*` / `ptrAddrUnsafe` / `unsafeCast` / `sorryAx` / `setImplementedBy`, unsafe declarations, extern and implemented_by attributes, initializers, macro and elaborator attributes, and dependence on axioms other than the standard three (`propext` / `Classical.choice` / `Quot.sound`) (including an `axiom` declared by the app and `native_decide`, since a proof of a false bound would allow reads and writes without bounds checks). Private helper functions and wrappers in other modules are covered too.
- Imports from the app of lean-pq, JOSE and the `Nyxis.Internal.*` modules that use them are rejected by the audit through the dependencies' extern attributes (`Nyxis.Internal.PostgresShapeBuild` is rejected through its elaborator attribute). Imports of internal modules without constants the checks catch, such as `Nyxis.Internal.Generated` / `HttpAuth` / `CallSend`, are not caught by the audit, but their processing is IO and cannot be called from the `Handler` type.
- Limits: the audit inspects the environment after elaboration and imports; it is not a build sandbox. It cannot prevent IO during the build before the check is reached, commands that leave no constants, code added after the check, or builds that delete or replace the check, and it does not restrict the contents of `main`'s IO. The completeness of the deny list is unproved. These are trusted as Assumption 3.

## 9. Properties by types and definitions (not assumptions; mostly from the structure of types and definitions rather than theorem statements)

- A handler cannot specify or replace the principal, the resource or the effect (the `Handler` type and the structure of `Authz.step`; that the principal and generated values cannot be forged is stated as a theorem by the main theorem's `i.principal = r.principal ∧ i.generated = r.generated`). nyxis determines the principal through JWT authentication, the verified receiving route, or the configured service principal for a scheduled job (§1 and §6), the resource from the current DB row, and the effect from the schema's declaration.
- Issued DB operations stay within the declared effect (kind, table, and for updates, columns) (`Db.Operation.withinEffect`).
- The Cedar evaluator called by the authorization layer `Authz.step` is the cedar-spec Lean model itself (`Cedar.Spec.isAuthorized`), and no other implementation is used. Hence no assumption that "the Cedar implementation agrees with the model" is made (the runtime that executes the evaluator is Assumption 1).
- The entities of the decision are the current rows that conform to the schema and the schema's actions, and among the values of parent-pointing columns (`@parents`) and membership rows (`@memberships`), those of the declared parent types become ancestors (`Materials.rowAncestors_ty`). The authorization layer's actual decision (`Authz.permits`) uses only the entities reachable from the request within a finite number of levels (`Authz.materials`, cedar-lean's `sliceAtLevel`). That it agrees with the decision over everything is a theorem (`Authz.permits_authorized`; proofs.md).
- The request headers a handler can read and the response headers it can set are limited to enumerations (2. above). "No name outside the enumeration appears" is a property of types and definitions, not a theorem statement.
- Promises about the decision materials: the principal's entity is always the current row in the DB (no entity if absent). The resource is the current row in the DB, or, for an insert where the row does not exist, the proposed row (except the principal itself). The ancestors taken from membership rows (`@memberships`) are determined from the membership rows before the insert; the proposed membership row only becomes the resource's entity and does not change the ancestors of other entities, the principal included. The proposed values of inserts and updates are `context.values`. A write's `Outcome.ok` returns no row. Even when a permitted operation ends in the DB layer's `conflict` (an insert where a row with the same primary key exists) / `notFound`, the operation is recorded (the state does not change). An operation that violates a constraint of the approved sources (`@unique` / `@references`) is not recorded even if permitted and becomes `conflict`, and a delete with no conflict where one of the rows removed by the cascade is not permitted is not recorded and becomes `denied` (in both cases only that call; conflicts are decided first; `Authz.stepOp`).
