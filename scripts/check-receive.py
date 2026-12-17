#!/usr/bin/env python3
"""Receiving signed notifications from an external service, over real HTTP against a real local DB.

Run after `lake build` via `python3 scripts/local-supabase.py --exec python3 scripts/check-receive.py`.
Creates a uniquely named local database and starts the core test server `serveReceive` (Test/Receive.lean: the
services `Billing` (`receive: /hooks/billing; signature: stripe-v1 NYXIS_RECV_BILLING; event: body id`) and
`Shipping` (`receive: /hooks/shipping; …; event: header Shipping-Event-Id`), served by the production composition of receiving in front of the authenticated entry point, with an opaque
test-only credential instead of a JWT and a backend that prints `backend call` per invocation). Then checks:

- a notification signed with the configured secret is accepted and its principal is the service (also when a valid
  user credential is attached), and the permitted update reaches the DB;
- a notification without a signature, signed with another secret, changed after signing, signed too long ago or in
  the future, sent with a method other than POST, or carrying a valid user credential with a bad signature gets a
  fixed 401 without calling the backend (handler, authorization layer, DB), and the table is unchanged; a verified
  notification without its ID gets a fixed 400, likewise (also one whose body holds the ID key twice or an escape
  that is an unpaired surrogate: such a body is not accepted as JSON);
- a notification signed for one service is rejected on the other service's path; a verified notification of a
  service the policies do not permit reaches the handler with that service's principal and is denied;
- a request to an ordinary route (including the receive path with a trailing slash) carrying a valid signature
  header is never the service (anonymous or the user) and is denied;
- each rejected notification writes exactly one log line `nyxis receive rejected: <class>` (method / missing
  signature / stale / bad signature / missing event id) on the server's standard error, in order; accepted
  notifications (also after a rejection, the cause removed) and other requests write none;
- neither the secret nor any signature header value appears in a response, the handler's view (the echoed selected
  headers and body), the server's output, or the DB;
- startup without a secret (absent or blank), with two services sharing a secret value, or with an invalid tolerance
  is refused, naming only the variables;
- duplicates (nyxis's reserved table `_nyxis_received`, written in the notification's own transaction): the same
  notification sent again, and the same notification ID re-signed with a new timestamp, get the fixed 2xx
  `notification already processed` without running the handler (no new `Payment` row, the tables unchanged); the same
  notification sent concurrently is applied exactly once; a notification whose handler fails after its first write
  (a 404 for a missing account) leaves neither that write nor a record, and once the cause is removed the resend is
  applied exactly once; a notification denied by the policies (non-2xx) leaves no record either; the same ID from
  another service is a different notification;
- the service's principal gets no more than the policies permit it: a verified notification whose handler calls
  actions the policies do not permit to the service (changing a column of another table, granting the admin
  attribute) is denied for each call and the rows are unchanged, although the handler answers 2xx and the transaction
  commits (the notification is recorded); the same calls by the account's owner over an ordinary route are permitted.

Drops only the database it created. Credentials and secrets are never printed.
"""
import hashlib
import hmac
import http.client
import json
import os
from pathlib import Path
import socket
import subprocess
import sys
import threading
import time
from urllib.parse import urlsplit, urlunsplit
import uuid

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import nyxis_local  # noqa: E402

DATABASE = 'nyxis_receive_test_' + uuid.uuid4().hex
ENV = nyxis_local.scrub_docker_env(os.environ.copy())
SECRET = 'whsec_' + uuid.uuid4().hex
SHIPPING_SECRET = 'whsec_' + uuid.uuid4().hex
OTHER_SECRET = 'whsec_' + uuid.uuid4().hex
BINARY = ROOT / '.lake/build/bin/serveReceive'
HOOK = '/hooks/billing'
SHIPPING = '/hooks/shipping'
checks = 0
sent_signatures = []


def sql(statement, database='postgres'):
    return nyxis_local.sql(statement, database, env=ENV)


def expect(condition, what):
    global checks
    assert condition, what
    checks += 1


def free_port():
    with socket.socket() as s:
        s.bind(('127.0.0.1', 0))
        return s.getsockname()[1]


def signature(secret, timestamp, body, extra=()):
    tag = hmac.new(secret.encode(), str(timestamp).encode() + b'.' + body, hashlib.sha256).hexdigest()
    value = ','.join([f't={timestamp}'] + [f'v1={t}' for t in extra] + [f'v1={tag}'])
    sent_signatures.append(value)
    sent_signatures.append(tag)
    return value


def notification(event, account):
    return json.dumps({'id': event, 'type': 'invoice.paid', 'account': account}).encode()


class Server:
    def __init__(self, port, env):
        self.port = port
        self.lines = []
        self.proc = subprocess.Popen([str(BINARY), str(port)], env=env, stdout=subprocess.PIPE,
                                     stderr=subprocess.PIPE)
        self.errors = b''
        self.reader = threading.Thread(target=self.read, daemon=True)
        self.reader.start()

    def read(self):
        for line in self.proc.stdout:
            self.lines.append(line.decode(errors='replace').rstrip('\n'))

    def backend_calls(self):
        return sum(1 for line in self.lines if line == 'backend call')

    def stop(self):
        self.proc.terminate()
        try:
            _, self.errors = self.proc.communicate(timeout=10)
        except subprocess.TimeoutExpired:
            self.proc.kill()
            _, self.errors = self.proc.communicate()
        self.reader.join(timeout=5)


def request(port, method, path, body=b'', headers=()):
    conn = http.client.HTTPConnection('127.0.0.1', port, timeout=20)
    try:
        conn.putrequest(method, path, skip_accept_encoding=True)
        conn.putheader('Content-Length', str(len(body)))
        for key, value in headers:
            conn.putheader(key, value)
        conn.endheaders(body)
        res = conn.getresponse()
        return res.status, res.read().decode('utf-8')
    finally:
        conn.close()


def fields(text):
    out = {}
    for line in text.split('\n'):
        key, _, value = line.partition('=')
        out[key] = value
    return out


def accounts():
    return sql('''SELECT coalesce(string_agg(to_jsonb(a)::text, ',' ORDER BY "_nyxis_id"), '')
                  FROM public."Account" a;''', DATABASE)


def payments():
    return int(sql('SELECT count(*) FROM public."Payment";', DATABASE))


def payments_for(account):
    return int(sql(f'''SELECT count(*) FROM public."Payment" WHERE account #>> '{{1}}' = '{account}';''', DATABASE))


def received():
    return sql('''SELECT coalesce(string_agg(service || '/' || event_id, ',' ORDER BY service, event_id), '')
                  FROM public."_nyxis_received";''', DATABASE)


def users():
    return sql('''SELECT coalesce(string_agg(to_jsonb(u)::text, ',' ORDER BY "_nyxis_id"), '')
                  FROM public."User" u;''', DATABASE)


def plan_of(account):
    return sql(f'''SELECT plan #>> '{{1}}' FROM public."Account" WHERE "_nyxis_id" = '{account}';''', DATABASE)


def status_of(account):
    return sql(f'''SELECT status #>> '{{1}}' FROM public."Account" WHERE "_nyxis_id" = '{account}';''', DATABASE)


def startup_refused(env, needle):
    """The server exits non-zero before listening, naming only the variable."""
    port = free_port()
    result = subprocess.run([str(BINARY), str(port)], env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            timeout=60)
    out = result.stdout.decode(errors='replace')
    err = result.stderr.decode(errors='replace')
    expect(result.returncode != 0, 'startup was not refused: ' + needle)
    expect('listening' not in out, 'the server started listening: ' + needle)
    expect(needle in err, 'the refusal does not name the variable: ' + needle)
    expect(all(s not in out + err for s in (SECRET, SHIPPING_SECRET, OTHER_SECRET)), 'secret in the refusal output')


def main():
    endpoint = urlsplit(os.environ.get('NYXIS_DATABASE_URL', ''))
    assert endpoint.scheme in ('postgres', 'postgresql'), 'local DB URL required'
    assert endpoint.hostname in ('127.0.0.1', 'localhost', '::1'), 'local DB required'
    assert endpoint.port == 55322 and endpoint.path == '/postgres', 'nyxis local DB required'
    assert not endpoint.query and not endpoint.fragment, 'unexpected DB URL options'
    assert BINARY.exists(), 'run lake build first'
    env = ENV.copy()
    env['NYXIS_DATABASE_URL'] = urlunsplit(endpoint._replace(path='/' + DATABASE))
    env.pop('NYXIS_RECEIVE_TOLERANCE_SECONDS', None)
    env.pop('NYXIS_RECV_BILLING', None)
    env.pop('NYXIS_RECV_SHIPPING', None)
    created = False
    server = None
    responses = []
    rejections = []
    try:
        sql('CREATE DATABASE "' + DATABASE + '";')
        created = True
        # Startup is refused without a secret (absent or blank), with two services sharing a secret value, and with
        # an invalid tolerance.
        both = dict(env, NYXIS_RECV_BILLING=SECRET, NYXIS_RECV_SHIPPING=SHIPPING_SECRET)
        startup_refused(dict(env, NYXIS_RECV_SHIPPING=SHIPPING_SECRET), 'NYXIS_RECV_BILLING is required')
        startup_refused(dict(env, NYXIS_RECV_BILLING=SECRET), 'NYXIS_RECV_SHIPPING is required')
        startup_refused(dict(both, NYXIS_RECV_BILLING='  '), 'NYXIS_RECV_BILLING is required')
        startup_refused(dict(both, NYXIS_RECV_SHIPPING=SECRET),
                        'NYXIS_RECV_SHIPPING and NYXIS_RECV_BILLING hold the same value')
        startup_refused(dict(both, NYXIS_RECEIVE_TOLERANCE_SECONDS='0'), 'NYXIS_RECEIVE_TOLERANCE_SECONDS')
        startup_refused(dict(both, NYXIS_RECEIVE_TOLERANCE_SECONDS='soon'), 'NYXIS_RECEIVE_TOLERANCE_SECONDS')

        port = free_port()
        server = Server(port, both)
        nyxis_local.wait_ready(server.proc, lambda: request(port, 'GET', '/health')[0] == 200, attempts=400)

        def send(method, path, body=b'', headers=(), *, status, backend, reason=None):
            """One request: its status, and whether it reached the backend (exactly one call or none). A rejected
            notification names the class its rejection must write to the log."""
            expect((reason is not None) == (path in (HOOK, SHIPPING) and status in (400, 401)),
                   f'{method} {path}: a rejection without its log class (or a class without a rejection)')
            if reason is not None:
                rejections.append('nyxis receive rejected: ' + reason)
            before = server.backend_calls()
            got, text = request(port, method, path, body, headers)
            responses.append(text)
            time.sleep(0.1)
            calls = server.backend_calls() - before
            expect(got == status, f'{method} {path}: status {got} (expected {status}): {text[:200]}')
            expect(calls == (1 if backend else 0), f'{method} {path}: {calls} backend calls')
            return text

        alice = [('Authorization', 'Bearer test-alice')]
        for account in ('acc-1', 'acc-2', 'acc-3', 'acc-4'):
            send('POST', '/accounts/' + account, headers=alice, status=201, backend=True)
        expect(all(status_of(a) == 'new' for a in ('acc-1', 'acc-2', 'acc-3', 'acc-4')), 'accounts not created')
        now = int(time.time())

        # A notification signed with the configured secret: the service is the principal, the update is committed,
        # and the handler sees neither the signature header nor the secret (only the selected headers and the body).
        body = notification('evt_1', 'acc-1')
        text = send('POST', HOOK, body, [('Stripe-Signature', signature(SECRET, now, body)),
                                         ('Content-Type', 'application/json')], status=200, backend=True)
        got = fields(text)
        expect(got['principal'] == 'Billing::Billing', 'principal of a verified notification: ' + got['principal'])
        expect(got['outcome'] == 'ok' and got['body'] == body.decode(), 'handler view of a verified notification')
        expect(got['headers'] == 'content-type=application/json', 'headers reaching the handler: ' + got['headers'])
        expect(status_of('acc-1') == 'paid', 'acc-1 not marked paid')

        # A valid user credential on the receiving path does not change the principal (the JWT is not consulted).
        body = notification('evt_2', 'acc-2')
        text = send('POST', HOOK, body, alice + [('Stripe-Signature', signature(SECRET, now, body))],
                    status=200, backend=True)
        expect(fields(text)['principal'] == 'Billing::Billing', 'a user credential changed the principal')
        expect(status_of('acc-2') == 'paid', 'acc-2 not marked paid')

        # Rejected notifications: fixed 401, no backend call, the table unchanged.
        before = accounts()
        body = notification('evt_3', 'acc-3')
        changed = notification('evt_3', 'acc-4')
        rejected = [
            ('no signature', 'POST', body, [], 'missing signature'),
            ('another secret', 'POST', body, [('Stripe-Signature', signature(OTHER_SECRET, now, body))],
             'bad signature'),
            ('body changed after signing', 'POST', changed, [('Stripe-Signature', signature(SECRET, now, body))],
             'bad signature'),
            ('too old', 'POST', body, [('Stripe-Signature', signature(SECRET, now - 400, body))], 'stale'),
            ('in the future', 'POST', body, [('Stripe-Signature', signature(SECRET, now + 400, body))], 'stale'),
            ('timestamp changed after signing', 'POST', body,
             [('Stripe-Signature', signature(SECRET, now, body).replace(f't={now}', f't={now + 1}'))],
             'bad signature'),
            ('bad signature with a user credential', 'POST', body,
             alice + [('Stripe-Signature', signature(OTHER_SECRET, now, body))], 'bad signature'),
            ('two signature headers', 'POST', body, [('Stripe-Signature', signature(SECRET, now, body)),
                                                     ('Stripe-Signature', signature(SECRET, now, body))],
             'missing signature'),
            ('malformed signature header', 'POST', body, [('Stripe-Signature', 'v1=' + 'a' * 64)],
             'missing signature'),
            ('not POST', 'PUT', body, [('Stripe-Signature', signature(SECRET, now, body))], 'method'),
        ]
        for what, method, payload, headers, reason in rejected:
            text = send(method, HOOK, payload, headers, status=401, backend=False, reason=reason)
            expect(text == 'notification rejected', what + ': response body ' + text[:100])
        # A verified notification without its ID: a fixed 400, no backend call.
        no_id = json.dumps({'type': 'invoice.paid', 'account': 'acc-3'}).encode()
        text = send('POST', HOOK, no_id, [('Stripe-Signature', signature(SECRET, now, no_id))],
                    status=400, backend=False, reason='missing event id')
        expect(text == 'notification rejected', 'missing ID: response body ' + text[:100])
        # A verified notification whose body is not accepted as JSON (the ID key twice in the object; a `\u` escape
        # that is an unpaired surrogate) has no ID either: the same fixed 400, no backend call.
        for what, payload in (('ID key twice', b'{"id":"evt_d1","id":"evt_d2","type":"invoice.paid","account":"acc-3"}'),
                              ('unpaired surrogate', b'{"id":"evt_s\\ud83d","type":"invoice.paid","account":"acc-3"}')):
            text = send('POST', HOOK, payload, [('Stripe-Signature', signature(SECRET, now, payload))],
                        status=400, backend=False, reason='missing event id')
            expect(text == 'notification rejected', what + ': response body ' + text[:100])
        expect(accounts() == before, 'a rejected notification changed the table')

        # An ordinary route carrying a valid signature header: never the service, denied, table unchanged.
        body = notification('evt_4', 'acc-4')
        text = send('POST', '/mark/acc-4', body, [('Stripe-Signature', signature(SECRET, now, body))],
                    status=403, backend=True)
        expect(fields(text)['principal'] == 'anonymous', 'a signature header made a principal off the hook path')
        text = send('POST', '/mark/acc-4', body, alice + [('Stripe-Signature', signature(SECRET, now, body))],
                    status=403, backend=True)
        expect(fields(text)['principal'] == 'User::alice', 'principal on an ordinary route with a credential')
        expect(fields(text)['headers'] == '', 'the signature header reached the handler off the hook path')
        # The receive path with a trailing slash is not a receive path: the router still reaches the hook handler,
        # but as an ordinary request (anonymous or the user), so the signature counts for nothing.
        text = send('POST', HOOK + '/', body, [('Stripe-Signature', signature(SECRET, now, body))],
                    status=403, backend=True)
        expect(fields(text)['principal'] == 'anonymous', 'a trailing slash made the service the principal')
        expect(accounts() == before, 'an ordinary route changed the table')

        # Two services: a notification signed for Billing is rejected on Shipping's path; a verified Shipping
        # notification (its ID in the declared header) has Shipping's principal and is denied by the policies; without
        # the ID header it is a fixed 400.
        body = notification('evt_7', 'acc-4')
        send('POST', SHIPPING, body, [('Stripe-Signature', signature(SECRET, now, body)),
                                      ('Shipping-Event-Id', 'ship_1')], status=401, backend=False,
             reason='bad signature')
        text = send('POST', SHIPPING, body, [('Stripe-Signature', signature(SHIPPING_SECRET, now, body)),
                                             ('Shipping-Event-Id', 'ship_1')], status=403, backend=True)
        expect(fields(text)['principal'] == 'Shipping::Shipping' and fields(text)['outcome'] == 'denied',
               'a verified Shipping notification: ' + text[:120])
        expect(fields(text)['headers'] == '', 'the signature or ID header reached the handler')
        send('POST', SHIPPING, body, [('Stripe-Signature', signature(SHIPPING_SECRET, now, body))],
             status=400, backend=False, reason='missing event id')
        send('POST', HOOK, body, [('Stripe-Signature', signature(SHIPPING_SECRET, now, body))],
             status=401, backend=False, reason='bad signature')
        expect(accounts() == before, 'a Shipping notification changed the table')

        # Key rotation: one of several v1 tags matching is enough.
        body = notification('evt_5', 'acc-3')
        bogus = hmac.new(OTHER_SECRET.encode(), b'x', hashlib.sha256).hexdigest()
        text = send('POST', HOOK, body, [('Stripe-Signature', signature(SECRET, now, body, extra=[bogus]))],
                    status=200, backend=True)
        expect(fields(text)['principal'] == 'Billing::Billing' and status_of('acc-3') == 'paid', 'rotation')
        # The policy still decides: the service may only set the status to paid (here the handler always proposes
        # paid), and an account that does not exist is not created.
        body = notification('evt_6', 'acc-none')
        text = send('POST', HOOK, body, [('Stripe-Signature', signature(SECRET, now, body))],
                    status=404, backend=True)
        expect(fields(text)['principal'] == 'Billing::Billing', 'principal for a missing account')
        expect(status_of('acc-4') == 'new', 'acc-4 changed')
        # The owner reads the result through an ordinary route.
        text = send('GET', '/accounts/acc-3', headers=alice, status=200, backend=True)
        expect(text == 'status=paid', 'owner read of acc-3: ' + text)

        # Duplicates. So far the applied notifications are Billing's evt_1, evt_2 and evt_5 (one payment each); the
        # rejected ones, the 404 of evt_6 and the denied Shipping ship_1 left no record.
        expect(received() == 'Billing/evt_1,Billing/evt_2,Billing/evt_5', 'records so far: ' + received())
        expect(payments() == 3, f'payments so far: {payments()}')
        table_before = accounts()
        # The same notification again: the fixed 2xx, no handler (no new payment), nothing changes.
        body = notification('evt_1', 'acc-1')
        text = send('POST', HOOK, body, [('Stripe-Signature', signature(SECRET, now, body))], status=200,
                    backend=True)
        expect(text == 'notification already processed', 'a duplicate ran the handler: ' + text[:120])
        # The same ID re-signed with a new timestamp (a resend) is the same notification.
        text = send('POST', HOOK, body, [('Stripe-Signature', signature(SECRET, now + 5, body))], status=200,
                    backend=True)
        expect(text == 'notification already processed', 'a re-signed duplicate ran the handler: ' + text[:120])
        # The ID decides, not the body: the same ID with another account is still a duplicate.
        other = notification('evt_1', 'acc-4')
        text = send('POST', HOOK, other, [('Stripe-Signature', signature(SECRET, now, other))], status=200,
                    backend=True)
        expect(text == 'notification already processed', 'a duplicate ID with another body: ' + text[:120])
        expect(payments() == 3 and accounts() == table_before, 'a duplicate changed the tables')
        expect(received() == 'Billing/evt_1,Billing/evt_2,Billing/evt_5', 'a duplicate changed the records')

        # A handler that fails after its first write: evt_6 names a missing account, so the payment is inserted and
        # then markPaid finds nothing (404). The payment is rolled back and nothing is recorded.
        body = notification('evt_6', 'acc-5')
        text = send('POST', HOOK, body, [('Stripe-Signature', signature(SECRET, now, body))], status=404,
                    backend=True)
        expect(fields(text)['outcome'] == 'notFound', 'evt_6 for a missing account: ' + text[:120])
        expect(payments_for('acc-5') == 0, 'the first write of a failed notification was kept')
        expect('Billing/evt_6' not in received(), 'a failed notification was recorded')
        # Remove the cause (open the account), then the resend is applied exactly once.
        send('POST', '/accounts/acc-5', headers=alice, status=201, backend=True)
        text = send('POST', HOOK, body, [('Stripe-Signature', signature(SECRET, now + 1, body))], status=200,
                    backend=True)
        expect(fields(text)['outcome'] == 'ok' and status_of('acc-5') == 'paid', 'the resend after the fix')
        expect(payments_for('acc-5') == 1, f'payments for acc-5: {payments_for("acc-5")}')
        text = send('POST', HOOK, body, [('Stripe-Signature', signature(SECRET, now + 2, body))], status=200,
                    backend=True)
        expect(text == 'notification already processed' and payments_for('acc-5') == 1,
               'a resend after success was applied again')
        # A notification the policies deny (non-2xx) is not recorded: the resend is denied again, not a duplicate.
        body = notification('evt_7', 'acc-4')
        for _ in range(2):
            text = send('POST', SHIPPING, body, [('Stripe-Signature', signature(SHIPPING_SECRET, now, body)),
                                                 ('Shipping-Event-Id', 'ship_2')], status=403, backend=True)
            expect(fields(text)['outcome'] == 'denied', 'a denied notification became a duplicate: ' + text[:120])
        expect(not any(r.startswith('Shipping/') for r in received().split(',')), 'a denied notification recorded')
        # The pair is (service, ID): Billing's evt_1 is recorded, but an ID evt_1 from Shipping is not a duplicate of
        # it (here it reaches the handler and is denied by the policies).
        text = send('POST', SHIPPING, body, [('Stripe-Signature', signature(SHIPPING_SECRET, now, body)),
                                             ('Shipping-Event-Id', 'evt_1')], status=403, backend=True)
        expect(fields(text)['principal'] == 'Shipping::Shipping', 'another service with the same ID: ' + text[:120])

        # Concurrent deliveries of one new notification: exactly one is applied; every other one is the fixed 2xx
        # duplicate or a non-2xx that applied nothing (a serialization failure), and a later resend is a duplicate.
        send('POST', '/accounts/acc-6', headers=alice, status=201, backend=True)
        body = notification('evt_8', 'acc-6')
        results = []
        headers = [[('Stripe-Signature', signature(SECRET, now + i, body))] for i in range(8)]

        def deliver(i):
            results.append(request(port, 'POST', HOOK, body, headers[i]))
        threads = [threading.Thread(target=deliver, args=(i,)) for i in range(8)]
        for t in threads:
            t.start()
        for t in threads:
            t.join(timeout=60)
        responses.extend(text for _, text in results)
        applied = [r for r in results if r[0] == 200 and r[1].startswith('principal=')]
        duplicates = [r for r in results if r == (200, 'notification already processed')]
        others = [r for r in results if r not in applied and r not in duplicates]
        expect(len(results) == 8, f'concurrent deliveries answered: {len(results)}')
        expect(len(applied) == 1, f'concurrent deliveries applied {len(applied)} times: {results}')
        expect(all(400 <= code < 600 for code, _ in others), f'concurrent deliveries: {others}')
        expect(payments_for('acc-6') == 1, f'payments for acc-6: {payments_for("acc-6")}')
        text = send('POST', HOOK, body, [('Stripe-Signature', signature(SECRET, now + 9, body))], status=200,
                    backend=True)
        expect(text == 'notification already processed', 'a resend after the concurrent deliveries')
        expect(payments_for('acc-6') == 1, 'a resend after the concurrent deliveries was applied')
        print(f'check-receive: concurrent deliveries: 1 applied, {len(duplicates)} duplicates, '
              f'{len(others)} non-2xx without effect')
        # Each non-2xx delivery failed one statement (a serialization failure) and writes one fixed line for it.
        rejections.extend(['nyxis database: statement failed'] * len(others))
        # The service's principal gets no more than the policies permit it. The handler of a verified notification
        # with "kind": "escalate" changes the plan of an account (another table than the payments) and grants the
        # admin attribute; both are denied for Billing, and the rows stay as they were although the handler answers
        # 2xx and the transaction commits (the record is kept), so the denied operations were never issued.
        bob = [('Authorization', 'Bearer test-bob')]
        send('POST', '/users/alice', headers=alice, status=201, backend=True)
        send('POST', '/users/bob', headers=bob, status=201, backend=True)
        send('POST', '/accounts/acc-7', headers=alice, status=201, backend=True)
        expect(plan_of('acc-7') == 'pro' and users().count('"_nyxis_id"') == 2, 'escalation fixture not created')
        for event, user in (('evt_x1', 'bob'), ('evt_x2', 'alice')):
            before_accounts, before_users, before_payments = accounts(), users(), payments()
            body = json.dumps({'id': event, 'type': 'customer.updated', 'kind': 'escalate', 'account': 'acc-7',
                               'user': user}).encode()
            text = send('POST', HOOK, body, alice + [('Stripe-Signature', signature(SECRET, now + 10, body))],
                        status=200, backend=True)
            got = fields(text)
            expect(got.get('principal') == 'Billing::Billing' and got.get('plan') == 'denied'
                   and got.get('admin') == 'denied', 'an escalating notification: ' + text[:160])
            expect(accounts() == before_accounts, 'an escalating notification changed the Account table')
            expect(users() == before_users, 'an escalating notification changed the User table')
            expect(payments() == before_payments, 'an escalating notification changed the Payment table')
            expect('Billing/' + event in received().split(','),
                   'the escalating notification was not recorded (its transaction did not commit)')
        expect(plan_of('acc-7') == 'pro', 'the plan changed: ' + plan_of('acc-7'))
        # The same calls over an ordinary route: denied for bob (not the owner, not himself) and permitted for the
        # owner alice clearing her own attribute — the actions themselves are reachable.
        text = send('POST', '/escalate/acc-7/alice', headers=bob, status=200, backend=True)
        got = fields(text)
        expect(got.get('principal') == 'User::bob' and got.get('plan') == 'denied' and got.get('admin') == 'denied',
               'escalation by another user: ' + text[:160])
        expect(plan_of('acc-7') == 'pro', 'another user changed the plan')
        text = send('POST', '/escalate/acc-7/alice', headers=alice, status=200, backend=True)
        got = fields(text)
        expect(got.get('principal') == 'User::alice' and got.get('plan') == 'ok' and got.get('admin') == 'ok',
               'the owner over an ordinary route: ' + text[:160])
        expect(plan_of('acc-7') == 'basic', 'the owner could not change the plan: ' + plan_of('acc-7'))
        expect(received() == 'Billing/evt_1,Billing/evt_2,Billing/evt_5,Billing/evt_6,Billing/evt_8,'
               'Billing/evt_x1,Billing/evt_x2', 'records at the end: ' + received())
        expect(payments() == 5, f'payments at the end: {payments()}')
    finally:
        if server is not None:
            server.stop()
        if created:
            try:
                dump = accounts() + users() + received()
            except RuntimeError:
                dump = ''
            sql('DROP DATABASE "' + DATABASE + '";')
    output = '\n'.join(server.lines)
    errors = server.errors.decode(errors='replace')
    leaked = [SECRET, SHIPPING_SECRET, OTHER_SECRET] + sent_signatures
    expect(all(s not in output and s not in errors for s in leaked), 'a secret or signature in the server output')
    expect(all(s not in r for r in responses for s in leaked), 'a secret or signature in a response')
    # The log: each rejected notification wrote exactly one line with its class, in order, each concurrent delivery
    # that failed (a non-2xx: a serialization failure) wrote one `nyxis database: statement failed`, and nothing else
    # did (accepted notifications — including those after a rejection, the cause removed — write no line).
    logged = errors.splitlines()
    expect(logged == rejections, f'the log of the rejections: {logged} (expected {rejections})')
    expect(len([r for r in rejections if r.startswith('nyxis receive rejected: ')]) == 16,
           f'rejections sent: {len(rejections)}')
    expect(all(s not in dump for s in leaked), 'a secret or signature stored in the database')
    print(f'check-receive: {checks} checks passed ({len(responses)} HTTP requests; real local DB; '
          f'{server.backend_calls()} backend calls)')


if __name__ == '__main__':
    try:
        main()
    except KeyboardInterrupt:
        raise SystemExit('check-receive interrupted (cleanup attempted)')
    except Exception as error:
        message = str(error) if isinstance(error, (AssertionError, RuntimeError)) else '(diagnostics withheld)'
        raise SystemExit('check-receive failed: ' + message)
