#!/usr/bin/env python3
"""What the core writes to its log, checked with markers against the real startup, a real local database, a mock JWKS and
a mock API.

Run after `lake build` via `python3 scripts/local-supabase.py --exec python3 scripts/check-logging.py`.

The server is the core executable `serveLogging` (Test/Logging.lean): an application-style `main` on test sources that
ends in the real `ApprovedServer.serve` — the production JWKS verifier, the receiving front, the applied-sources guard,
the outbox's internal loop and the per-request log line. A random marker is put into everything that must never reach a
log:

- the connection string (a role created for this run whose password is a marker, and the database's name),
- the receiving service's signing secret and both destinations' keys,
- ES256 JWTs (the subject = the principal's ID, further claims, and the token itself; signed here with a throwaway key
  whose public half the mock JWKS serves),
- the path, the query string, a request header, request bodies, response bodies, row values (one written over HTTP,
  one seeded), a notification's ID and body,
- the mock API's response bodies (a 2xx that is decoded, a 2xx of the wrong type, a 402, and the 4xx / 5xx of the
  `async` destination),
- a value that makes PostgreSQL raise an error whose message carries that value (a trigger installed by this script).

Then a sequence of requests is sent: permitted and denied ones, conflicts, a request with an unreadable body, verified,
duplicate and rejected notifications, and each failure an operator watches for — a statement failing in PostgreSQL, a
notification with a bad signature, outbox rows becoming `failed` (rejected by the destination, attempts exhausted), the
JWKS endpoint failing, the database refusing connections, and other sources applied under the running server. Positive
controls show that the markers really flowed (the answers, the mock API's records, PostgreSQL's own error message).

Checked on the server's output:

1. The standard output is empty, and every line of the standard error has one of the fixed forms of `Log.Event.line`.
2. No marker (nor a token, a token's segment, a signature header, the connection string) occurs anywhere in the
   standard output, the standard error, or an answer of the readiness route.
3. The request lines are, in order, exactly the (method, declared action or `-`, status) of the requests sent; the
   other lines are exactly the expected classes in order; the outbox lines are the two expected classes; every
   `nyxis database: unreachable` line was written while the database refused connections.
4. Started without each required secret or setting in turn (and with a blank one), the server exits 1 with nothing on
   the standard output and exactly one line naming only the variable; started on a database whose applied sources are
   not its own, it refuses with the fixed class. None of these outputs carries a marker.

Drops only the database and the role it created. Markers and credentials are never printed.
"""
import base64
from contextlib import contextmanager
import hashlib
import hmac
import http.client
import http.server
import json
import os
from pathlib import Path
import re
import socket
import ssl
import subprocess
import sys
import tempfile
import threading
import time
from urllib.parse import urlsplit, urlunsplit
import uuid

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import nyxis_local

ENV = nyxis_local.scrub_docker_env(os.environ.copy())
SERVER = ROOT / '.lake/build/bin/serveLogging'
MIGRATE = ROOT / '.lake/build/bin/nyxisMigrate'
READY = '/health/ready'
HOOK = '/hooks/billing'
checks = 0


def fresh(prefix):
    return prefix + uuid.uuid4().hex


# Every marker, by the name used in failure messages (the values are never printed).
MARKERS = {
    'the database name': fresh('nyxis_logging_test_'),
    'the database role': fresh('nyxis_logging_role_'),
    'the database password': fresh('dbpw'),
    'the receiving secret': fresh('whsec_'),
    'another signing secret': fresh('whsec_'),
    'the key of Pay': fresh('sk_pay_'),
    'the key of Notify': fresh('sk_notify_'),
    'the subject of alice': fresh('alice-'),
    'the subject of bob': fresh('bob-'),
    'a JWT claim': fresh('claim'),
    'the path ID': fresh('item-'),
    'the query string': fresh('query'),
    'a request header': fresh('header'),
    'a request body': fresh('body'),
    'a seeded row value': fresh('seeded'),
    'the seeded row ID': fresh('seed-'),
    'the notification ID': fresh('evt_'),
    'the notification body': fresh('note'),
    'the mock API response': fresh('apiok'),
    'the mock API extra key': fresh('apiextra'),
    'the mock API mistyped response': fresh('apibad'),
    'the mock API refusal': fresh('apirefused'),
    'the mock API outbox response': fresh('apioutbox'),
    'the mock JWKS failure body': fresh('jwksbody'),
    'the PostgreSQL error value': fresh('pgerror'),
    'the unreadable body': fresh('unreadable'),
}
M = MARKERS
DATABASE, ROLE = M['the database name'], M['the database role']

# The fixed forms of `Nyxis.Internal.Log.Event.line`.
NAME = r'[A-Z][A-Z0-9_]*'
FORMS = [re.compile(form) for form in (
    r'nyxis started: port [0-9]{1,5}',
    r'nyxis start refused: ' + NAME + r' is (required|invalid)',
    r"nyxis start refused: the database's latest applied sources \(version [0-9]+\) are not this server's sources",
    r'nyxis start refused: the database has no applied sources',
    r'nyxis failed',
    r'nyxis ready: (ok|database unreachable|sources mismatch)',
    r'nyxis outbox failed: (rejected by destination|attempts exhausted|not configured)',
    r'nyxis jwks: unavailable',
    r'nyxis receive rejected: (method|missing signature|stale|bad signature|missing event id)',
    nyxis_local.REQUEST_LINE.pattern,
    r'nyxis database: (unreachable|statement failed)',
)]
UNREACHABLE = 'nyxis database: unreachable'


def expect(condition, what):
    global checks
    assert condition, what
    checks += 1


def redact(text):
    for name, value in MARKERS.items():
        text = text.replace(value, '<%s>' % name)
    return text


def sql(statement, database='postgres', failure=False):
    """Runs SQL as the local administrator. With `failure`, the statement must fail and its diagnostics are returned."""
    result = subprocess.run(
        ['docker', '--context', 'desktop-linux', 'exec', '-i', 'supabase_db_nyxis',
         'psql', '-X', '-U', 'postgres', '-d', database, '-At', '-v', 'ON_ERROR_STOP=1'],
        input=statement.encode(), stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        env=ENV, timeout=30)
    if failure:
        assert result.returncode, 'local test SQL was expected to fail'
        return result.stderr.decode(errors='replace')
    if result.returncode:
        raise RuntimeError('local test SQL failed (diagnostics withheld)')
    return result.stdout.decode().strip()


def b64u(raw):
    return base64.urlsafe_b64encode(raw).rstrip(b'=').decode()


class Signer:
    """A throwaway P-256 key (openssl) that signs ES256 JWTs; `jwk` is its public half."""

    def __init__(self, directory, kid):
        self.kid = kid
        self.key = Path(directory) / (kid + '.pem')
        subprocess.run(['openssl', 'ecparam', '-name', 'prime256v1', '-genkey', '-noout', '-out', str(self.key)],
                       check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        public = subprocess.run(['openssl', 'ec', '-in', str(self.key), '-pubout', '-outform', 'DER'], check=True,
                                stdout=subprocess.PIPE, stderr=subprocess.DEVNULL).stdout
        point = public[-65:]
        assert point[0] == 4, 'an uncompressed P-256 point'
        self.jwk = {'kty': 'EC', 'crv': 'P-256', 'alg': 'ES256', 'use': 'sig', 'kid': kid,
                    'x': b64u(point[1:33]), 'y': b64u(point[33:])}

    def token(self, claims):
        signing = b64u(json.dumps({'alg': 'ES256', 'typ': 'JWT', 'kid': self.kid}).encode()) + '.' + \
            b64u(json.dumps(claims).encode())
        der = subprocess.run(['openssl', 'dgst', '-sha256', '-sign', str(self.key)], input=signing.encode(), check=True,
                             stdout=subprocess.PIPE, stderr=subprocess.DEVNULL).stdout
        # DER: SEQUENCE { INTEGER r, INTEGER s } -> the 64-byte r || s of JWS.
        assert der[0] == 0x30 and der[1] == len(der) - 2 and der[2] == 2, 'an ECDSA signature'
        r = int.from_bytes(der[4:4 + der[3]], 'big')
        rest = der[4 + der[3]:]
        assert rest[0] == 2 and rest[1] == len(rest) - 2, 'an ECDSA signature'
        s = int.from_bytes(rest[2:], 'big')
        return signing + '.' + b64u(r.to_bytes(32, 'big') + s.to_bytes(32, 'big'))


def claims(issuer, subject, **more):
    now = int(time.time())
    return {'iss': issuer, 'sub': subject, 'aud': 'authenticated', 'role': 'authenticated', 'iat': now - 10,
            'exp': now + 3600, 'email': M['a JWT claim'] + '@example.com', 'marker': M['a JWT claim'], **more}


def mock(state):
    """The mock over TLS: the JWKS of the issuer, the `sync` destination `/pay` and the `async` destination `/notify`."""
    class Handler(http.server.BaseHTTPRequestHandler):
        protocol_version = 'HTTP/1.1'

        def log_message(self, *_):
            pass

        def respond(self, status, body):
            try:
                self.send_response(status)
                self.send_header('Content-Type', 'application/json')
                self.send_header('Content-Length', str(len(body)))
                self.end_headers()
                self.wfile.write(body)
            except (BrokenPipeError, ConnectionResetError, ssl.SSLError):
                pass

        def do_GET(self):
            if self.path != nyxis_local.JWKS_PATH:
                return self.respond(404, b'{}')
            state['jwks'].append(self.headers.get('Authorization'))
            if state['jwks status'] != 200:
                return self.respond(state['jwks status'], json.dumps({'error': M['the mock JWKS failure body']}).encode())
            return self.respond(200, state['jwks document'])

        def do_POST(self):
            body = self.rfile.read(int(self.headers.get('Content-Length') or 0))
            state['calls'].append((self.path, self.headers.get('Authorization'), body.decode(errors='replace')))
            name = self.path.rsplit('/', 1)[-1]
            if self.path.startswith('/pay/v1/charges/'):
                if name.startswith('mistyped-'):
                    return self.respond(200, json.dumps({'id': 7, 'status': M['the mock API mistyped response']}).encode())
                if name.startswith('refused-'):
                    return self.respond(402, json.dumps({'error': M['the mock API refusal']}).encode())
                return self.respond(200, json.dumps({'id': 'ch_' + M['the mock API response'], 'status': 'succeeded',
                                                     'extra': M['the mock API extra key']}).encode())
            if self.path.startswith('/notify/v1/events/'):
                status = 500 if name.startswith('exhausted-') else 400
                return self.respond(status, json.dumps({'error': M['the mock API outbox response']}).encode())
            return self.respond(404, b'{}')
    return Handler


class Server:
    """A running `serveLogging`; both of its output streams are collected line by line."""

    def __init__(self, port, process):
        self.port, self.process, self.out, self.err = port, process, [], []
        self.readers = [threading.Thread(target=self._read, args=(stream, lines), daemon=True)
                        for stream, lines in ((process.stdout, self.out), (process.stderr, self.err))]
        for reader in self.readers:
            reader.start()
        self.requests, self.others, self.answers = [], [], []

    @staticmethod
    def _read(stream, lines):
        for line in stream:
            lines.append(line.decode(errors='replace').rstrip('\n'))

    def request_lines(self):
        found = [nyxis_local.REQUEST_LINE.fullmatch(line) for line in self.err if line.startswith('nyxis request: ')]
        return [(m.group(1), m.group(2), m.group(3)) if m else None for m in found]

    def wait(self, predicate, what, seconds=20):
        deadline = time.time() + seconds
        while time.time() < deadline:
            if predicate():
                return
            time.sleep(0.05)
        raise AssertionError(what)

    def send(self, method, path, status, action=None, headers=None, body=None, logs=()):
        """One request: its status, then its one new request line; `logs` are the other lines it must have caused."""
        connection = http.client.HTTPConnection('127.0.0.1', self.port, timeout=30)
        try:
            connection.request(method, path, body if body is not None else (b'' if method == 'POST' else None),
                               dict(headers or ()))
            response = connection.getresponse()
            text = response.read().decode(errors='replace')
        finally:
            connection.close()
        what = redact('%s %s' % (method, path))
        expect(response.status == status, '%s: %d %r (expected %d)' % (what, response.status, redact(text), status))
        self.requests.append((method, action or '-', str(status)))
        self.others.extend(logs)
        self.wait(lambda: len(self.request_lines()) >= len(self.requests), 'no request line for ' + what)
        expect(self.request_lines() == self.requests,
               'the request lines after %s: %r' % (what, self.request_lines()[-3:]))
        return text

    def probe(self, status, word):
        text = self.send('GET', READY, status, logs=['nyxis ready: ' + word])
        expect(text == word, 'GET %s: %r (expected %r)' % (READY, redact(text), word))
        self.answers.append(text)


def refused(env, message, what):
    """A startup that must be refused: exit 1, nothing on the standard output, exactly the one fixed line."""
    run = subprocess.run([str(SERVER), str(free_port())], env=env, capture_output=True, timeout=60)
    output = run.stdout.decode(errors='replace') + run.stderr.decode(errors='replace')
    expect(run.returncode == 1, 'started (or failed otherwise) %s: exit %d' % (what, run.returncode))
    expect(run.stdout == b'', 'output on the standard output of a startup refused %s' % what)
    expect(run.stderr.decode(errors='replace') == 'nyxis start refused: ' + message + '\n',
           'the refusal %s: %r' % (what, redact(run.stderr.decode(errors='replace'))))
    leaked(output, 'a startup refused ' + what)


def leaked(text, where, more=()):
    """No marker (nor any of `more`, named values) occurs in `text`."""
    lowered = text.lower()
    for name, value in list(MARKERS.items()) + list(more):
        expect(value not in text and value.lower() not in lowered, '%s in the output of %s' % (name, where))


def free_port():
    with socket.socket() as s:
        s.bind(('127.0.0.1', 0))
        return s.getsockname()[1]


def signature(secret, timestamp, body):
    tag = hmac.new(secret.encode(), str(timestamp).encode() + b'.' + body, hashlib.sha256).hexdigest()
    return 't=%d,v1=%s' % (timestamp, tag)


def main():
    endpoint = urlsplit(os.environ.get('NYXIS_DATABASE_URL', ''))
    assert endpoint.scheme in ('postgres', 'postgresql'), 'local DB URL required'
    assert endpoint.hostname in ('127.0.0.1', 'localhost', '::1'), 'local DB required'
    assert endpoint.port == 55322 and endpoint.path == '/postgres', 'nyxis local DB required'
    assert not endpoint.query and not endpoint.fragment, 'unexpected DB URL options'
    assert SERVER.exists() and MIGRATE.exists(), 'run lake build first'
    conninfo = urlunsplit(endpoint._replace(
        netloc='%s:%s@%s:%d' % (ROLE, M['the database password'], endpoint.hostname, endpoint.port),
        path='/' + DATABASE))
    role = database = False
    with tempfile.TemporaryDirectory(prefix='nyxis-logging-') as scratch, \
            nyxis_local.tls_material('nyxis-logging-tls-') as (cert, key):
        signer, stranger = Signer(scratch, 'logging'), Signer(scratch, 'stranger')
        state = {'jwks': [], 'jwks status': 200, 'calls': [],
                 'jwks document': json.dumps({'keys': [signer.jwk]}).encode()}
        with nyxis_local.tls_server(mock(state), cert, key) as tls:
            issuer = 'https://localhost:%d/auth/v1' % tls.server_port
            base = {name: value for name, value in ENV.items()
                    if not name.startswith('NYXIS_') and name not in ('CURL_CA_BUNDLE', 'SSL_CERT_FILE', 'SSL_CERT_DIR')}
            base.update(NYXIS_CHECK_EXTERNAL_PORT=str(tls.server_port), CURL_CA_BUNDLE=str(cert))
            settings = {
                'NYXIS_DATABASE_URL': conninfo,
                'NYXIS_SUPABASE_ISSUER': issuer,
                'NYXIS_EXT_PAY': M['the key of Pay'],
                'NYXIS_EXT_NOTIFY': M['the key of Notify'],
                'NYXIS_RECV_BILLING': M['the receiving secret'],
            }
            tuning = {'NYXIS_OUTBOX_INTERVAL_SECONDS': '1', 'NYXIS_OUTBOX_MAX_ATTEMPTS': '2',
                      'NYXIS_OUTBOX_BACKOFF_BASE_SECONDS': '1'}
            env = {**base, **settings, **tuning}

            def tool(binary, *args):
                run = subprocess.run([str(binary), *args], env=env, capture_output=True, timeout=120)
                expect(run.returncode == 0, redact('%s %s failed' % (binary.name, ' '.join(args[:2]))))

            def token(subject, **more):
                return signer.token(claims(issuer, subject, **more))

            alice_token, bob_token = token(M['the subject of alice']), token(M['the subject of bob'])
            forged = stranger.token(claims(issuer, M['the subject of alice']))
            expired = token(M['the subject of alice'], exp=int(time.time()) - 60)
            tokens = [('a JWT', t) for t in (alice_token, bob_token, forged, expired)]
            tokens += [('a segment of a JWT', part) for _, t in tokens[:4] for part in t.split('.')[1:]]
            alice = {'Authorization': 'Bearer ' + alice_token, 'X-Marker': M['a request header'],
                     'Cookie': 'session=' + M['a request header']}
            bob = {'Authorization': 'Bearer ' + bob_token}
            item, seeded = M['the path ID'], M['the seeded row ID']
            mistyped, declined, rejected, exhausted, failing = (
                fresh('mistyped-'), fresh('refused-'), fresh('rejected-'), fresh('exhausted-'), fresh('failing-'))
            signatures = []
            try:
                sql('CREATE ROLE "%s" LOGIN PASSWORD \'%s\';' % (ROLE, M['the database password']))
                role = True
                sql('GRANT "%s" TO postgres;' % ROLE)
                sql('CREATE DATABASE "%s" OWNER "%s";' % (DATABASE, ROLE))
                database = True
                for name in ('v1', 'v2'):
                    os.mkdir(os.path.join(scratch, name))
                    tool(SERVER, 'sources', name, os.path.join(scratch, name))
                sources = {name: (os.path.join(scratch, name, 'schema.cedarschema'),
                                  os.path.join(scratch, name, 'policies.cedar')) for name in ('v1', 'v2')}
                tool(MIGRATE, 'init', *sources['v1'])
                # The principals' rows, a seeded item, and a trigger that makes PostgreSQL raise an error carrying the
                # value of the row being inserted.
                sql('''INSERT INTO public."User" ("_nyxis_id", "admin") VALUES ('%s', '["bool", false]'), ('%s', '["bool", false]');
                       INSERT INTO public."Item" ("_nyxis_id", "owner", "body", "status") VALUES
                         ('%s', '["entity", [], "User", "%s"]', '["string", "%s"]', '["string", "new"]');
                       CREATE FUNCTION public.logging_reject() RETURNS trigger LANGUAGE plpgsql AS
                         $$ BEGIN RAISE EXCEPTION 'rejected value %%', NEW."body"::text; END $$;
                       CREATE TRIGGER logging_reject BEFORE INSERT ON public."Item" FOR EACH ROW
                         WHEN (NEW."body"::text LIKE '%%%s%%') EXECUTE FUNCTION public.logging_reject();'''
                    % (M['the subject of alice'], M['the subject of bob'], seeded, M['the subject of alice'],
                       M['a seeded row value'], M['the PostgreSQL error value']), DATABASE)
                # Positive control: PostgreSQL's own message for such a value carries the value.
                diagnostics = sql('''INSERT INTO public."Item" ("_nyxis_id", "owner", "body", "status") VALUES
                                       ('control', '["entity", [], "User", "x"]', '["string", "%s"]', '["string", "new"]');'''
                                  % M['the PostgreSQL error value'], DATABASE, failure=True)
                expect(M['the PostgreSQL error value'] in diagnostics and 'rejected value' in diagnostics,
                       "PostgreSQL's message does not carry the value (the control is blind)")

                port = free_port()
                process = subprocess.Popen([str(SERVER), str(port)], env=env, stdout=subprocess.PIPE,
                                           stderr=subprocess.PIPE)
                server = Server(port, process)
                try:
                    server.wait(lambda: process.poll() is not None or server.err, 'the server wrote nothing', 60)
                    expect(process.poll() is None and server.err[:1] == ['nyxis started: port %d' % port],
                           'the server did not start: %r' % redact('\n'.join(server.err[:3])))
                    server.others.append('nyxis started: port %d' % port)

                    # Health and readiness.
                    expect(server.send('GET', '/health', 200) == 'ok', 'GET /health')
                    server.probe(200, 'ok')

                    # Permitted, denied and conflicting requests carrying markers in the path, the query, a header, the
                    # body and the credential.
                    path = '/items/' + item
                    server.send('POST', path + '?q=' + M['the query string'], 201, 'createItem', alice,
                                M['a request body'].encode())
                    text = server.send('GET', path + '?q=' + M['the query string'], 200, 'readItem', alice)
                    expect(M['a request body'] in text, 'the row written over HTTP is not in the answer of its read')
                    text = server.send('GET', '/items/' + seeded, 200, 'readItem', alice)
                    expect(M['a seeded row value'] in text, 'the seeded row is not in the answer of its read')
                    server.send('GET', path, 403, 'readItem', bob)
                    server.send('GET', path, 403, 'readItem')
                    server.send('GET', path, 403, 'readItem', {'Authorization': 'Bearer ' + forged})
                    server.send('GET', path, 403, 'readItem', {'Authorization': 'Bearer ' + expired})
                    server.send('GET', path, 403, 'readItem', {'Authorization': 'Bearer ' + M['a JWT claim']})
                    server.send('POST', path, 409, 'createItem', alice, M['a request body'].encode())
                    server.send('POST', '/items/' + fresh('anonymous-'), 403, 'createItem', None,
                                M['a request body'].encode())
                    server.send('POST', '/items/' + fresh('unreadable-'), 400, None, alice,
                                b'\xff' + M['the unreadable body'].encode())
                    server.send('GET', '/nope/' + M['the path ID'], 404, None, alice)
                    server.send('OPTIONS', path, 204, None, {'Origin': 'https://' + M['a request header'] + '.example'})
                    jwks_fetches = len(state['jwks'])
                    expect(jwks_fetches >= 8 and set(state['jwks']) == {None},
                           'the JWKS was not fetched for the requests carrying a token, or with a credential')

                    # A value that makes PostgreSQL raise an error: the fixed 503 and the fixed line.
                    text = server.send('POST', '/items/' + failing, 503, 'createItem', alice,
                                       M['the PostgreSQL error value'].encode(),
                                       logs=['nyxis database: statement failed'])
                    expect(text == 'backend unavailable', 'the answer of a failing statement: %r' % redact(text))

                    # The `sync` destination: a decoded answer, an answer of the wrong type, a refusal.
                    for name in (mistyped, declined):
                        server.send('POST', '/items/' + name, 201, 'createItem', alice, M['a request body'].encode())
                    text = server.send('POST', path + '/charge', 200, 'chargeItem', alice)
                    expect(M['the mock API response'] in text and M['the mock API extra key'] not in text,
                           'the decoded answer of the destination: %r' % redact(text))
                    server.send('POST', path + '/charge', 403, 'chargeItem', bob)
                    text = server.send('POST', '/items/' + mistyped + '/charge', 502, 'chargeItem', alice)
                    expect(text == 'external response invalid', 'a mistyped answer: %r' % redact(text))
                    text = server.send('POST', '/items/' + declined + '/charge', 402, 'chargeItem', alice)
                    expect(M['the mock API refusal'] in text, "the destination's refusal did not reach the handler")
                    paid = [call for call in state['calls'] if call[0].startswith('/pay/')]
                    expect(len(paid) == 3 and all(call[1] == 'Bearer ' + M['the key of Pay'] and
                                                  M['a request body'] in call[2] for call in paid),
                           'the calls of the sync destination (their key or body)')

                    # Notifications: verified, duplicate, and rejected ones.
                    now = int(time.time())
                    notice = json.dumps({'id': M['the notification ID'], 'item': item,
                                         'note': M['the notification body']}).encode()

                    def signed(secret, at, payload=notice):
                        value = signature(secret, at, payload)
                        signatures.extend([('a signature header', value), ('a signature', value.split('v1=')[1])])
                        return {'Stripe-Signature': value, 'Content-Type': 'application/json'}

                    text = server.send('POST', HOOK, 200, 'markItem', signed(M['the receiving secret'], now), notice)
                    expect(text == 'marked', 'a verified notification: %r' % redact(text))
                    text = server.send('GET', path, 200, 'readItem', alice)
                    expect('status=["string","paid"]' in text.split('\n'), 'the notification did not change the row')
                    text = server.send('POST', HOOK, 200, 'markItem', signed(M['the receiving secret'], now + 1), notice)
                    expect(text == 'notification already processed', 'a duplicate notification: %r' % redact(text))
                    server.send('POST', HOOK, 401, None, signed(M['another signing secret'], now), notice,
                                logs=['nyxis receive rejected: bad signature'])
                    server.send('POST', HOOK, 401, None, {**alice, 'Content-Type': 'application/json'}, notice,
                                logs=['nyxis receive rejected: missing signature'])
                    server.send('POST', HOOK, 401, None, signed(M['the receiving secret'], now - 4000), notice,
                                logs=['nyxis receive rejected: stale'])
                    missing = json.dumps({'item': item, 'note': M['the notification body']}).encode()
                    server.send('POST', HOOK, 400, None, signed(M['the receiving secret'], now, missing), missing,
                                logs=['nyxis receive rejected: missing event id'])

                    # The `async` destination: one row rejected by the destination (4xx), one that exhausts its
                    # attempts (5xx twice).
                    for name in (rejected, exhausted):
                        server.send('POST', '/items/' + name, 201, 'createItem', alice, M['a request body'].encode())
                        text = server.send('POST', '/items/' + name + '/notify', 200, 'notifyItem', alice)
                        expect(text == 'queued', 'an async call: %r' % redact(text))
                    server.send('POST', '/items/' + rejected + '/notify', 403, 'notifyItem', bob)
                    outbox = lambda: sorted(line for line in server.err if line.startswith('nyxis outbox failed: '))
                    wanted = ['nyxis outbox failed: attempts exhausted', 'nyxis outbox failed: rejected by destination']
                    server.wait(lambda: len(outbox()) >= 2, 'the outbox rows did not become failed', 60)
                    time.sleep(1.5)
                    expect(outbox() == wanted, 'the outbox lines: %r' % outbox())
                    notified = [call for call in state['calls'] if call[0].startswith('/notify/')]
                    expect(len(notified) == 3 and all(call[1] == 'Bearer ' + M['the key of Notify'] and
                                                      M['a request body'] in call[2] for call in notified),
                           'the calls of the async destination (their number, key or body)')

                    # The JWKS endpoint fails: the token is treated as absent, and the fixed line is written.
                    state['jwks status'] = 503
                    server.send('GET', path, 403, 'readItem', alice, logs=['nyxis jwks: unavailable'])
                    state['jwks status'] = 200
                    server.send('GET', path, 200, 'readItem', alice)

                    # The database refuses connections.
                    first = len(server.err)
                    sql('ALTER DATABASE "%s" WITH ALLOW_CONNECTIONS false;' % DATABASE)
                    try:
                        server.probe(503, 'database unreachable')
                        text = server.send('GET', path, 503, 'readItem', alice)
                        expect(text == 'backend unavailable', 'a request without the database: %r' % redact(text))
                        server.wait(lambda: UNREACHABLE in server.err[first:], 'no line for the unreachable database')
                    finally:
                        sql('ALTER DATABASE "%s" WITH ALLOW_CONNECTIONS true;' % DATABASE)
                    time.sleep(2.5)
                    last = len(server.err)
                    server.probe(200, 'ok')
                    server.send('GET', path, 200, 'readItem', alice)

                    # Other sources applied under the running server.
                    tool(MIGRATE, 'migrate', *sources['v2'])
                    server.probe(503, 'sources mismatch')
                    text = server.send('GET', path, 503, None, alice)
                    expect(text == 'applied sources changed', 'a request after other sources: %r' % redact(text))
                    expect(server.send('GET', '/health', 200) == 'ok', 'GET /health after other sources')
                    time.sleep(1.5)
                finally:
                    process.terminate()
                    try:
                        process.wait(timeout=10)
                    except subprocess.TimeoutExpired:
                        process.kill()
                        process.wait()
                    for reader in server.readers:
                        reader.join(timeout=10)

                # 1. The forms.
                expect(server.out == [], 'output on the standard output of the server')
                for line in server.err:
                    expect(any(form.fullmatch(line) for form in FORMS),
                           'a line outside the fixed classes: %r' % redact(line)[:200])
                # 2. No marker anywhere.
                secrets = tokens + signatures + [('the connection string', conninfo), ('the issuer', issuer)]
                leaked('\n'.join(server.out + server.err), 'the server', secrets)
                leaked('\n'.join(server.answers), 'the readiness route', secrets)
                for word in ('password', 'postgresql://', 'bearer', 'eyj', 'rejected value', 'error:', 'fatal',
                             'curl', 'localhost', '127.0.0.1', 'stripe'):
                    expect(word not in '\n'.join(server.err).lower(), 'the word %r in the log' % word)
                # 3. The lines.
                expect(server.request_lines() == server.requests, 'the request lines differ from the requests sent')
                ids = [nyxis_local.REQUEST_LINE.fullmatch(line).group(5) for line in server.err
                       if line.startswith('nyxis request: ')]
                expect(len(set(ids)) == len(ids), 'request line IDs repeat')
                others = [line for line in server.err if not line.startswith(('nyxis request: ', 'nyxis outbox failed: '))
                          and line != UNREACHABLE]
                expect(others == server.others, 'the other lines: %r (expected %r)' % (others, server.others))
                expect(outbox() == wanted, 'the outbox lines at the end: %r' % outbox())
                unreachable = [i for i, line in enumerate(server.err) if line == UNREACHABLE]
                expect(unreachable and all(first <= i < last for i in unreachable),
                       'a database unreachable line outside the time the database refused connections')
                print('check-logging: %d requests, %d log lines, %d markers: every line has a fixed form and no marker'
                      % (len(server.requests), len(server.err), len(MARKERS) + len(secrets)))

                # 4. Refused startups: each required setting absent, the secrets blank, and other sources applied.
                for name in settings:
                    refused({k: v for k, v in env.items() if k != name}, name + ' is required', 'without ' + name)
                refused({**env, 'NYXIS_DATABASE_URL': ' '}, 'NYXIS_DATABASE_URL is invalid', 'with a blank connection string')
                refused({**env, 'NYXIS_EXT_PAY': ' '}, 'NYXIS_EXT_PAY is invalid', 'with a blank key')
                refused({**env, 'NYXIS_EXT_NOTIFY': M['the key of Notify'] + ' ' + M['a JWT claim']},
                        'NYXIS_EXT_NOTIFY is invalid', 'with a key containing a space')
                refused({**env, 'NYXIS_RECV_BILLING': ' '}, 'NYXIS_RECV_BILLING is required', 'with a blank signing secret')
                refused({**env, 'NYXIS_SUPABASE_ISSUER': 'https://user:' + M['a JWT claim'] + '@localhost/auth/v1'},
                        'NYXIS_SUPABASE_ISSUER is invalid', 'with an issuer carrying a credential')
                refused(env, "the database's latest applied sources (version 2) are not this server's sources",
                        'on a database with other sources')
                print('check-logging: %d refused startups named only the variable or the fixed class' % (len(settings) + 6))
            finally:
                if database:
                    try:
                        sql('ALTER DATABASE "%s" WITH ALLOW_CONNECTIONS true;' % DATABASE)
                    finally:
                        sql('DROP DATABASE "%s" WITH (FORCE);' % DATABASE)
                if role:
                    sql('DROP ROLE "%s";' % ROLE)
    print('check-logging: %d checks passed' % checks)


if __name__ == '__main__':
    main()
