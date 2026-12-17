# External API calls — design

The design of the mechanism for calling external HTTP APIs from the nyxis backend, and for receiving notifications from
external services. It records the decisions finalized on 2026-10-25, the three additions to the sending side decided on
2026-11-14 (D13–D15: the body format, the idempotency header, and `null` in responses), and the receiving side decided on
the same day (D16–D19, §3.5, §4.4).

Related: [ASSUMPTIONS.md](../ASSUMPTIONS.md) Assumptions 2 and 3 (mail and external API destinations, keeping keys secret, and idempotency keys), [docs/proofs.md](proofs.md) (items (6)–(9) of the theorem),
[docs/connection.md](connection.md) 5. (sending external effects).

The implementation and its checks are:

| Part | Implementation | Checks |
|---|---|---|
| Declarations and rejection rules (§3) | `Nyxis/CedarSchema.lean` | `Test/External.lean` |
| Authorization and the theorem (§6) | `EffectKind.call` in `Nyxis/Db.lean`; `Payload.call`, `ExternalResult` and `CallRecorded` in `Nyxis/Authz.lean`; `Nyxis/Runtime.lean` | `Test/Axioms.lean` |
| Synchronous calls (§4.1) | `Nyxis/Internal/CallSend.lean`; `PostgresRun.handleStaged` maps invalid responses to 502 | `Test/ExternalCalls.lean`, `scripts/check-external-calls.py` |
| Outbox and delivery (§4.2–§4.3) | `Nyxis/Internal/Outbox.lean`; `PostgresSql.outbox`; `ApprovedServer.serve` starts the loop | `Test/Outbox.lean`, `scripts/check-outbox.py` |
| Receiving and duplicate detection (§3.5, §4.4) | `Nyxis/Internal/Receive.lean`; `PostgresHttp.handleReceiving`; `PostgresRun.handleReceived`; `PostgresSql.received` | `Test/Receive.lean`, `scripts/check-receive.py` |

The second sample, `examples/team-docs/backend`, shows three uses. `Summarizer` returns a summary through a `sync` call;
`recordSummary` writes it through a separate action whose policy rejects an empty summary. `Audit` receives document
updates through `async` calls. `Billing` combines form-encoded calls with signed notifications: an owner calls
`checkoutPlan`, but only a verified notification can call `setPlan` to change the organization's plan, which controls
permission to call `summarizeDoc`. `scripts/check-team-docs.py` exercises these flows with a local mock service at
`https://localhost:18118`, the fixed destination in the sample sources. The former `webhook` effect was removed (D12).

## 1. State and problems before implementation (as of the 2026-10-25 discussion)

Before implementation, `@effect("webhook T(URL column; body columns…)")` (the former `Nyxis/Internal/WebhookSend.lean`) was fixed as follows.

| Item | Current state |
|---|---|
| Method and format | POST, JSON only |
| Headers | Content-Type only (no authentication header can be added) |
| Destination | The value of a row's column. HTTPS only |
| Response | Only whether it is 2xx is checked; the body is discarded |
| Timing | Synchronous, inside the request's SERIALIZABLE transaction |
| On failure | 503, rolling back the whole request. No retries |

As a result, authenticated APIs cannot be called, responses cannot be used, and if the transaction fails after sending, the external
side has received it while the DB is rolled back, or committed when the failure is reported once COMMIT has been sent
(non-atomicity). External integration can only be used for "fire a
notification" purposes.

## 2. List of decisions

| # | Issue | Decision |
|---|---|---|
| D1 | Destination | Declare named destinations in the sources (`@external` on a reserved-style `entity Stripe;`). The base URL and the authentication scheme are in the sources; the key is an environment variable of the core configuration. Handlers can build neither the URL nor headers |
| D2 | Call | Pass it through the authorization layer as a declared effect `@effect("call …")`. nyxis builds the body from the target row's columns, the proposed values in `context.values`, and the generated values |
| D3 | Where the response goes | Decode the response into the type declared in the sources and pass it to the handler as a value (the alternative of nyxis writing directly to columns was not adopted). To write to the DB, the handler calls a separate action, which goes through the normal decision |
| D4 | Timing | Determined by the sources (the handler does not choose). `sync` returns a response and runs synchronously inside the transaction; `async` has no response, is written to the outbox and COMMITted, and is sent later |
| D5 | Non-atomicity of sync | Accept it and document it. When calling an API with side effects via sync, use the request's unique ID `context.id` as the idempotency key in the body, or declare an idempotency header for the destination (D14) (trusted assumption: Assumption 3) |
| D6 | Where the outbox lives | nyxis's reserved table `_nyxis_outbox`. It does not appear in the sources and is not visible to the application's policies |
| D7 | Sender | nyxis's own internal loop, not a scheduled job of a service principal. No re-decision at send time (permit happens once, at write time) |
| D8 | Final state of failures | Rows exceeding the maximum number of attempts remain as `failed`; nyxis does not delete them. For now there is no effect for the application to read them (operators look at them directly with SQL) |
| D9 | Type checking of responses | Lenient. Of a response that is accepted as JSON, only missing declared keys and type mismatches are rejected; extra keys are dropped. Accepted as JSON: a text in the grammar of RFC 8259 in which no object holds the same key twice, no `\u` escape is an unpaired surrogate (these two as in RFC 7493), and arrays and objects are nested at most 128 deep; any other body is rejected like a body that is not JSON |
| D10 | Non-2xx for sync | Not a 503; the status code and the raw body are passed to the handler (`Outcome.calledError`). The handler can map business failures (402, 422, etc.) to 400, 409, etc. |
| D11 | Limits | The same level as the existing webhook, changeable via the core configuration. The total-transfer limit of sync can be overridden with a shorter one per effect |
| D12 | The existing `webhook` effect | Absorbed into `call` with `async` and removed (the only difference from the current one is that the destination is the value of a row's column, which is kept as `url: column` in §3.3). `mail` is kept because it is a different transport (SMTP) |
| D13 | Body format | Declared per destination in the sources (`body: json \| form` in `@external`; JSON if omitted). nyxis provides the named formats; the handler cannot choose one and still builds neither the URL nor headers. The fields of the body are the same in both formats (D2) |
| D14 | Idempotency header | A destination may declare the name of a header that carries an idempotency key (`idempotency: <header-name>` in `@external`). nyxis determines the value from the request's unique ID so that two calls never share one and every retry of an `async` call repeats the same one; the handler sees and sets neither the header nor its value |
| D15 | `null` in responses | A `null` under a key the response type declares optional is treated as the key being absent. A `null` under a required key remains a type mismatch (502). This is the only distinction between `null` and absence that is supported (§7) |
| D16 | Receiving | Declared per service in the same `@external` (`receive: <path>; signature: <scheme> <ENV_VAR_NAME>; event: …`, §3.5). The sources hold only the path, the scheme's name, the name of the environment variable holding the secret, and where the notification ID is read; the secret's value is a core setting. The scheme is chosen from the named schemes nyxis provides (all HMAC-SHA256); applications write no verification code |
| D17 | Principal of a notification | nyxis's connection code verifies the signature over the raw body in front of the handler, as it verifies JWTs. A verified notification's principal is the service, the entity `<Name>::"<Name>"` of its type; on a receiving path the Authorization header is not consulted, and on every other path the principal is never the service. Policies permit actions to it by naming the type in `appliesTo` and `principal is <Name>`; the handler has the same type as any other and reads the body as a value |
| D18 | Rejected notifications | A notification without a valid signature (no signature, a bad one, a body changed after signing, a signed time outside the tolerance, a method other than `POST`) gets a fixed 401, and one without its ID a fixed 400. Neither calls the handler or the authorization layer nor issues an application DB operation, and neither is passed on as anonymous or as another principal. The layers before verification are described in §4.4 |
| D19 | Duplicates | The notification ID, read from the declared place, is recorded together with the service's name in a nyxis reserved table in the same transaction as the handler's DB operations; an already recorded notification gets a fixed 2xx without calling the handler. A notification whose transaction is rolled back leaves neither updates nor a record and gets a non-2xx, and the service's retry applies it once. nyxis never deletes the records (§4.4) |

## 3. Grammar of the sources

### 3.1 Declaring a destination (entity side)

```
@external("base: https://api.stripe.com; auth: bearer NYXIS_EXT_STRIPE")
entity Stripe;
```

- Reserved-style, like `Service` / `Anonymous`. Not a table, and cannot have attributes, parents, or tags. It can be
  the principal of an action's `appliesTo` only if it declares receiving (§3.5), and can never be the resource.
  Sending-only destinations are named inside `call` effects.
- `base`: a fixed base URL starting with `https://`. It may contain a path. A trailing `/` is normalized.
- `auth`: one of the following 3 kinds. Only the environment variable name appears in the sources; the value is passed via
  the core configuration. If it is not set, startup is refused.
  - `bearer <environment variable name>` — `Authorization: Bearer <value>`
  - `header <header name> <environment variable name>` — any single header (e.g. `header X-API-Key NYXIS_EXT_MAPS`).
    After the surrounding whitespace is trimmed, the value may contain interior spaces (SP) (e.g. passing `Basic …` to
    `header Authorization NYXIS_EXT_LEGACY`). A `bearer` value contains no spaces
  - `none`
- `body` (optional): the format of the bodies sent to this destination, `json` (the default) or `form`
  (`application/x-www-form-urlencoded`). See §3.2 for how the fields are written in each format.
- `idempotency` (optional): the name of a header that carries an idempotency key, e.g.
  `@external("base: https://api.stripe.com; auth: bearer NYXIS_EXT_STRIPE; body: form; idempotency: Idempotency-Key")`.
  The name consists of ASCII letters, digits and `-`, starts with a letter, and is at most 64 characters long. It cannot
  be a header nyxis sets itself (`Authorization`, `Content-Type`, `Content-Length`, `Host`, `Transfer-Encoding`,
  `Connection`, `Cookie`) or the header named by `auth`. Every call to the destination (any method, `sync` or `async`)
  carries the header; nyxis determines its value (§4.1, §4.2).
- Any number of destinations can be declared in one set of sources.
- `receive`, `signature`, `event` (optional, all three or none): receiving notifications from the service (§3.5).

### 3.2 Declaring an operation (action side)

```
entity User;
entity Order = { "amount": Long };

// Stripe is the destination declared in §3.1. Amount comes from the row;
// currency is a proposed value checked by the policy.
@effect("call Stripe POST /v1/charges Order(amount) sync -> { id: String, status: String }")
action "chargeOrder" appliesTo {
  principal: [User],
  resource: [Order],
  context: { "values": { "currency": String }, "id": String }
};
```

Grammar (one effect per action, as before):

```
call <destination> <method> <path> <T>(<column>, …) (sync [<seconds>s] -> <record type> | async)
```

- `<destination>`: the name of a reserved-style type with `@external`. Rejected if absent.
- `<method>`: `GET` / `POST` / `PUT` / `PATCH` / `DELETE`.
- `<path>`: a fixed string. Only `{key}` can be filled in, with the target row's primary key (handler and column values do
  not enter the path). `?` and `#` are rejected. APIs that need a query string cannot be substituted with a body, so they are
  out of scope for now.
- `<T>(<column>, …)`: the target row's columns to put in the body. `T` is the table in the action's `resource`. An empty `T()`
  is also allowed. `GET` / `DELETE` send no body, so no columns can be written.
- For an action that declares `context.values`, the proposed values are also merged into the body (rejected if one has the
  same name as a column). Policies can narrow with `context.values` (e.g. `context.values.currency == "jpy"`).
- The body's fields form a JSON object. The value mapping is the same as `CallSend.jsonOf` (formerly `WebhookSend.jsonOf`) (entity
  references become the ID, datetimes epoch milliseconds, decimals strings, sets arrays, records objects). Generated values
  are included by mapping `context.id` into `values` (nyxis adds no keys to the body on its own).
- A destination declared `body: json` (the default) receives that object with `Content-Type: application/json`. A
  destination declared `body: form` receives the same fields with `Content-Type: application/x-www-form-urlencoded`
  (`CallSend.formOfJson`): `name=value` pairs joined by `&` in ascending order of the field names; strings as they are,
  numbers in decimal, booleans `true` / `false`, an empty value for `null`; a set is written `name[0]`, `name[1]`, …
  and a record `name[key]`, recursively; names and values are percent-encoded as UTF-8 bytes (everything except ASCII
  letters, digits and `-` `.` `_` `~`; a space is `%20`).
- `sync [<seconds>s] -> <record type>`: the response type. A Cedar record type (`{ name: type, name?: type }`; nesting, `Set`,
  and extension types such as `datetime` are allowed). `<seconds>s` shortens the total-transfer limit: the limit used is the
  smaller of it and the configured `NYXIS_CALL_MAX_TIME` (`CallSend.limit`).
- `async`: no response. Goes via the outbox.

### 3.3 When the destination is a row's column (successor of the current webhook)

```
@external("auth: none")
entity Hook;

@effect("call Hook POST url: endpoint T(title, body) async")
```

- A destination whose `@external` has no `base` uses `url: <column>`, a String column of the target row, as the destination.
  Only values starting with `https://` are allowed, and the policy narrows with `resource.endpoint like "https://hooks.example/*"`
  (same as now).
- Combining `base` and `url:` is rejected. A `url:` destination can also be written with `sync`, but that means waiting
  synchronously on an unspecified destination, so `async` is recommended (documented only, not enforced).

### 3.4 What is rejected at build time (added to `CedarSchema.elaborate`)

- `call` names a type without `@external`. The `base` of `@external` is not `https://`, or `auth` is malformed.
- A `body` of `@external` other than `json` / `form`. An `idempotency` header name that is malformed, is a header nyxis
  sets itself, or is the header named by `auth`. A key of `@external` written twice, or an unknown key.
- Placeholders other than `{key}`, paths containing `?` / `#`.
- Body columns on `GET` / `DELETE`. Missing columns, duplicates, columns with the same name as one in `values`.
- A `sync` response type that cannot be built as a Cedar record type. `->` on `async`.
- Writing an `@external` type as the resource of `appliesTo`, or as its principal unless the type declares receiving;
  giving it attributes or parents, or using it in the attribute, tags or parent types of another entity.
- Receiving (§3.5): a signature scheme nyxis does not provide, a secret that is not an environment variable name, a
  receive path that is not a fixed path (`/` followed by non-empty segments of letters, digits, `-`, `_`, `.`, none of
  them `.` or `..`; at most 128 characters; not `/health` or `/health/ready`) or that overlaps another service's receive path, two services naming
  the same secret environment variable, a notification-ID place that is neither `header <header-name>` nor
  `body <key>` (or is malformed), and `receive` without
  `signature` or `event` (or either of them without `receive`).

### 3.5 Declaring receiving (entity side)

```
@external("auth: none; receive: /hooks/billing; signature: stripe-v1 NYXIS_RECV_BILLING; event: body id")
entity Billing;

@effect("update Account(status)")
action "markPaid" appliesTo {
  principal: [Billing],
  resource: [Account],
  context: { "values": { "status"?: String } }
};
```

```
permit (principal is Billing, action == Action::"markPaid", resource is Account)
  when { context.values has status && context.values.status == "paid" };
```

- `receive: <path>`: the fixed path the service sends its notifications to (`POST`). The application's router maps the
  same path to an ordinary handler, which reads the notification body as a value and calls actions; the receiving front
  in nyxis decides whether the handler runs at all and with which principal.
- `signature: <scheme> <ENV_VAR_NAME>`: the scheme nyxis provides and the environment variable holding the secret
  (startup is refused, naming only the variable, if it is unset or blank). Schemes:
  - `stripe-v1` — the header `Stripe-Signature: t=<unix seconds>,v1=<hex>[,v1=<hex>…]` (exactly one such header); a
    `v1` is the 64-digit hex HMAC-SHA256 of `<t>.<raw body>` under the secret (upper- or lowercase). One matching `v1`
    is enough (so a service can sign with an old and a new secret while rotating), and `t` must be within the tolerance
    (`NYXIS_RECEIVE_TOLERANCE_SECONDS`, default 300) of the current time in either direction.
- `event: header <header-name>` or `event: body <key>`: where the notification ID is read. A header must have exactly
  one value, with surrounding whitespace trimmed; a body key is a top-level JSON key. Header and string IDs must be
  non-empty, contain no NUL and be at most 256 characters. A body ID that is a number denoting an integer of at most
  256 digits is converted to that integer's decimal text (`1`, `1.0` and `10e-1` are the same ID); a larger integer is
  not an ID. A body that is not accepted as JSON (D9: also one with
  the same key twice in one object or with an unpaired surrogate escape) has no ID, and the notification is rejected
  like one without its ID.
- The service's type can be written as the principal of `appliesTo` (it is not a table and has no attributes, like
  `Service`); it is still never a resource, an attribute type or a parent. A service may also be a destination of
  `call` (the same `@external` with `base`).

## 4. Execution flow

### 4.1 sync

Performed as one stage of `PostgresRun.runStaged`, at the same position as existing external effects.

1. Fetch the decision materials → check coverage → `Authz.step`. If not permitted, `denied` (mapped to 403). Nothing is sent.
2. If permitted, record `Authz.Payload.call`. Contents: destination name, method, resolved URL, body (a list of column names
   and values). The value of the authentication header is not included in the record (it is added from the core
   configuration at send time).
3. `Driver.external` sends it. Transport follows the same curl policy as the JWKS fetch and Storage signing (`--disable`, HTTPS only, no
   redirect following, `--noproxy *`, `--globoff`). The body is written in the destination's declared format (D13). If
   the destination declares an idempotency header (D14), the header's value is `<the request's unique ID>-s<n>`, where
   `n` is the server process's running count of such calls: two values are equal only when both the request ID and
   the count are (`CallSend.key_inj`), so two calls of one request get different values as long as the counter returns
   different counts (the runtime's reference, trusted), and calls of different requests as long as their unique IDs
   differ (random, trusted; not a theorem). The value is not in the record and is not passed to the handler.
4. Response:
   - Transport failure (connection, TLS, timeout, body limit exceeded): exception → the whole request is 503, the
     transaction is rolled back.
   - 2xx: decode the body as JSON and check it leniently against the declared type (D9; a `null` under an optional key
     is the key being absent, D15). If the body is not accepted as JSON (D9: also a body with the same key twice in
     one object or with an unpaired surrogate escape) or does not match, 502 and rollback. If it matches, continue the
     handler with `Outcome.called (value : Cedar.Spec.Value)`. A number is read as an integer when it denotes one,
     however it is written (`1`, `1.0` and `1e2` are integers; `1.5` is not).
   - Non-2xx: continue the handler with `Outcome.calledError (status : Nat) (body : String)`. `body` is the raw string
     (with the same limit as the response body). The transaction continues.
5. Non-atomicity (D5): COMMIT can fail after sending. nyxis does not prevent this; it is documented as Assumption 3
   (idempotency keys).

### 4.2 async

1. Likewise, decide → if permitted, record `Payload.call`.
2. `Driver.external` does not send; it INSERTs one row into `_nyxis_outbox` (in the same transaction). The handler receives
   `Outcome.ok none`.
3. Finalized by COMMIT. If the transaction fails before COMMIT is sent, the outbox row does not remain either
   (atomicity); if the failure arises once COMMIT has been sent (its answer lost, another tag, or the status read after
   it), the request is answered 503 but the row may have been committed and will then be sent.
4. nyxis's internal loop (separate from `Jobs`; `Outbox.loop`) takes `pending` rows and sends them. The stored body is
   written in the destination's declared format at send time (D13), and a declared idempotency header (D14) carries the
   row's primary key `_nyxis_id` — the same value on every retry of the row, and a different value for every row.
   - Rows are taken one at a time with `FOR UPDATE SKIP LOCKED` (avoiding double sends across multiple instances). The
     loop's transaction is READ COMMITTED (not the request's SERIALIZABLE; for a queue that reads the same predicate and
     updates different rows, under SERIALIZABLE the COMMIT after sending is rolled back by a serialization failure and the
     same row is resent — measured in the integration test). A row whose state update failed after sending, or whose transaction ended before COMMIT was sent (the
     process crashed, for example, or the status check before COMMIT failed) remains `pending` and is resent (delivery is at least once; PostgreSQL's rollback and a later run of the loop, not a theorem); when the failure arose once COMMIT had been
     sent, the settled state may instead have been committed.
   - 2xx: `sent`.
   - 4xx: immediately `failed` (retrying would not change it).
   - Any other status (redirects are not followed) or a transport failure: increment `attempts` and wait
     `base × 2^attempts` (exponent capped at 20) before the next try; when `attempts` reaches the configured maximum:
     `failed`.
5. The response body is discarded unread (`async` has no response type). Once the response has been received and a
   status code returned, the size and encoding of the body do not change the transitions above (a received 2xx or 4xx is
   not resent as a transport failure). A body whose reception exceeds the deadline or is cut short is still a transport
   failure.

### 4.3 Shape of `_nyxis_outbox`

| Column | Type | Contents |
|---|---|---|
| `_nyxis_id` | text PK | The request's unique ID, `-`, and the number of rows the same request wrote earlier (one request can have several `async` calls) |
| `principal` | text | The principal of the record (for auditing; not used for send decisions) |
| `action` | text | The decided action |
| `target` | text | The target `table/<primary key>` |
| `destination` | text | Destination name |
| `method` / `url` | text | Resolved |
| `body` | jsonb | Body |
| `state` | text | `pending` / `sent` / `failed` |
| `attempts` | int | Number of attempts |
| `next_at` | timestamptz | Time of the next attempt |
| `last_status` / `last_error` | int / text | The last response. `last_error` contains no diagnostic strings (only a category) |
| `created_at` / `sent_at` | timestamptz | |

- Same DB and same role as the sources' tables. `PostgresInit` creates it together with the sources' tables (for any
  sources; it stays empty if there is no `async` declaration; a table named `_nyxis_outbox` cannot be written in the
  sources). A partial index on only the `pending` rows, `_nyxis_outbox_pending_idx (next_at) WHERE state = 'pending'`, is
  added (so that the cost of one loop iteration does not depend on the number of sent or failed rows; columns, states, and
  transitions are unchanged).
- `_nyxis_id` is `<the request's unique ID>-<which async call of that request it is>` (the number of rows of the same
  request written earlier in the same transaction). The categories of `last_error` are `status` (a non-2xx response) /
  `transport` (connection, TLS, deadline, interrupted reception) / `config` (the destination is not in the configuration, the URL
  is not HTTPS, or the row's body or key cannot be written in the declared format; not retried) / `attempts` (maximum number of attempts reached).
- Not reachable from the application's handlers or policies (not in `Authz.Schema.tables`). No effect for reading it is
  added for now (D8).
- `body` holds the body's fields as JSON whatever the destination's declared format (D13); the form-encoded text is
  produced from it at send time (in ascending order of the names, whatever order PostgreSQL returns them in). A body
  whose JSON is nested more than 128 deep cannot be read back and is not sent to a `form` destination. The idempotency key (D14) is the row's `_nyxis_id`; no column is added for it.

### 4.4 Receiving

1. The real server (`ApprovedServer.serve`) wraps requests in `RequestLog.wrap`, CORS and `AppliedGuard.wrap`, in that
   order. CORS answers OPTIONS without proceeding. The applied-sources guard may read the reserved table
   `_nyxis_applied` and refuse with a fixed 503 before signature verification; it does not read application tables.
   Requests admitted to `PostgresHttp.handleReceiving` are matched against the declared receive paths
   (`Receive.Config.routeOf`). Any other path continues unchanged to JWT authentication (`handleReceiving_other`),
   where the principal is a user or anonymous
   and never a service.
2. On a receive path the body is read with the same bound as every request. A failed or oversized body read gets a
   fixed 400 (`request body unreadable`) before verification. Otherwise `Receive.verify` checks, with the real
   clock: the method is `POST`; the scheme's signature header is present once and well formed; the signed time is within
   the tolerance; some tag equals HMAC-SHA256 of the signed payload under the secret (libcrypto, compared in constant
   time); the notification ID is present at the declared place.
3. A rejected notification gets the fixed response of D18 (`afterVerdict_rejected` / `afterVerdict_missingEventId`).
   Neither the handler nor the authorization layer runs, and no application DB operation is issued. The earlier
   reserved-table check in step 1 is separate. The receiving layer logs only a fixed class
   (`nyxis receive rejected: <class>`; no service, path, headers or body). The outer `RequestLog.wrap` also writes
   the usual request line, with no action name because the request did not reach the authenticated backend (read from the
   definitions, not a theorem: `ApprovedServer.layers_unnamed` proves only that the layers before the backends do not
   depend on the name passed to the log).
4. An accepted notification continues exactly like an authenticated request (`afterVerdict_accepted`: the same
   `afterBody`, server-generated values and staged backend), with the service's principal instead of a JWT's. The
   signature header is not among the headers passed to handlers (`Http.selectHeaders`), and the secret never leaves
   `Receive`.
5. Duplicates (D19; `PostgresRun.handleReceived`). The accepted notification's backend opens the same SERIALIZABLE
   transaction as every request (`Postgres.withTransactionKeep`, which COMMITs only a 2xx response and otherwise
   rolls back; the proof of what the transaction does is `PostgresRun.handleReceived_success`, see `docs/proofs.md`)
   and first inserts `(service, notification ID)` into the reserved table
   `_nyxis_received` (`PostgresSql.recordReceived`: `INSERT … ON CONFLICT DO NOTHING` on the pair's primary key):
   - If the pair is already recorded, nothing is inserted and the notification gets the fixed `200` with the body
     `notification already processed`; the handler, the authorization layer and every other DB operation are skipped.
   - Otherwise the handler runs on the same connection exactly as in `handleStaged`. Its response is returned after the
     checked COMMIT only when it is 2xx. A non-2xx response (the policies denied, a target was missing, …) rolls back
     the whole transaction — the handler's writes, its `async` outbox rows and the record — and is then returned
     unchanged, so the service's resend is applied as if for the first time. An exception before COMMIT is sent rolls
     back everything as well (the fixed 503 `backend unavailable`; the fixed 502 for an external response that did not
     match its declared type; the fixed 503 `applied sources changed` for a refusal of the version check at the start
     of the transaction); an error that arises once COMMIT has been sent is also a 503, but the transaction, record included, may
     have been committed, and the service's resend then gets the fixed 200. Only the DB is
     rolled back: an external effect performed synchronously inside the transaction before the failure (a `sync`
     call, a mail, an issued signed URL) has already happened, and the resend runs with new server-generated values,
     so it performs the effect again with a new idempotency key. A handler that answers some notifications with a
     non-2xx on purpose (for example a type it ignores) makes the service resend them; answering 2xx for those is
     the application's choice.
   - Concurrent deliveries of the same notification meet on the primary key: at most one commits; another one sees the
     committed pair (the fixed 200) or fails with PostgreSQL's serialization failure before applying anything (the
     fixed 503), and the service resends it.

   The table has the columns `service`, `event_id` (both `text COLLATE "C"`, together the primary key) and
   `received_at` (`timestamptz`, the time of the transaction). It is not a table of the approved sources, so neither
   handlers nor policies can see it, and a source table cannot take its name. nyxis never deletes rows; pruning old
   records is the operator's job (a pruned ID would be applied again if the service resent it). The table is created by
   initialization when the sources declare a receiving service, or by a migration whose new sources add the first one
   (`Migrate.plan`); a DB initialized without one answers every
   verified notification with the fixed 503 (nothing is applied) until the table exists.

## 5. Core configuration

| Environment variable | Contents | Default |
|---|---|---|
| `NYXIS_EXT_<name>` (the name the sources' `auth` refers to) | Key per destination | Required (startup is refused if unset) |
| `NYXIS_CALL_CONNECT_TIMEOUT` | Connection (seconds) | 3 |
| `NYXIS_CALL_MAX_TIME` | Total transfer (seconds). A sync `<seconds>s` can only be shorter than this | 10 |
| `NYXIS_CALL_MAX_RESPONSE_BYTES` | Response body (sync only; async discards the body unread) | 65536 |
| `NYXIS_OUTBOX_INTERVAL_SECONDS` | Interval of the internal loop | 5 |
| `NYXIS_OUTBOX_MAX_ATTEMPTS` | Maximum number of attempts | 8 |
| `NYXIS_OUTBOX_BACKOFF_BASE_SECONDS` | Backoff base (`base × 2^min(attempts, 20)`) | 10 |
| The variable named by `signature:` (e.g. `NYXIS_RECV_BILLING`) | Secret per receiving service | Required (startup is refused if unset or blank, or if two services' variables hold the same value) |
| `NYXIS_RECEIVE_TOLERANCE_SECONDS` | Allowed distance between a signed time and the current time (1–86400) | 300 |

## 6. Additions to the theorem

Items (8) and (9) of `Nyxis.Runtime.authorization_safety` cover external API calls in the pure model:

- **(8)** Every recorded call (`Payload.call`; both sync and async) is permitted, for that request's principal and generated
  values, with the same decision materials as a read of the target row; its destination, method, and path come from the
  sources' declaration, and its body is what nyxis determined from the target row's declared columns and the proposed
  values in `context.values`.
- **(9)** Every API response passed to a handler (`Outcome.called` / `calledError`) has an authorized call record for
  the same action, key and state at decision time. Its value is an arbitrary input (`Runtime.Externals`); the theorem
  does not establish the response's correctness.

The supporting theorem `Authz.step_external_indep` states that changing the external result leaves that call's issued
operations, records and state unchanged. The handler can use the result in later calls, which must each pass their
own authorization decision. This is not a claim that the entire request behaves identically for different responses.

Changes to the pure model:
`call (destination : String) (method : CallMethod) (target : CallTarget) (columns : List Column) (proposes : Bool) (mode : CallMode)`
in `Db.EffectKind`, `call` in `Authz.Payload`, `called` / `calledError` in `Outcome`, and the element type of `Runtime.Externals`. The proven
scope of the connection code is `StagedRun.external`: `Driver.external` is called only for recorded contents, and for an
`async` call that means `Outbox.enqueue` is called only for recorded contents. It is also proven that the production
driver hands each record to exactly one sender by its kind with exactly the record's content, that an `async` call is
only written (never sent) in the request, and that the parameters of the INSERT are exactly the record's fields
(`PostgresRun.driver_external_success`, `ExternalSend.send_sync_success` and its siblings, `Outbox.enqueue_success`), and
the retry transitions of the pure `Outbox.settle` (`settle_sent_iff`, `settle_pending_iff`, `settle_failed_iff`). What
PostgreSQL does with the INSERT is unproven. One iteration of the internal loop is proven (`Outbox.step_success`: it sends
only the taken-out row and writes exactly what `settle` returned for it), and so is the repetition within the loop's
thread for the runs of `tick` that return (`Outbox.tick_success`: a `tick` that returned repeated the iteration until
the first one that found no row or failed; `Outbox.loop_eq`: `loop` is `tick`, the sleep of the configured interval, and `loop` again); which row PostgreSQL
hands out, that the runtime runs the loop's thread, and the outside-world behavior of `Outbox.loop` (the time actually
slept, the retries as seen by a destination; checked by the integration test `scripts/check-outbox.py`) are unproven;
these remain under Assumption 1 (connection code).

## 7. Open questions

- APIs that need a query string (`GET /v1/search?q=…`). They cannot be substituted with a body, so a safe embedding such as
  `{values.q}` will be considered later.
- An effect for handlers to read the outbox's state (deferred under D8).
- Types of external values that cannot be expressed as Cedar record types (arrays of arrays, distinguishing `null` from
  absence beyond D15 — a `null` under an optional key is read as absence, and no declared type accepts `null` as a value).
