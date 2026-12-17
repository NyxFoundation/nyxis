#!/usr/bin/env python3
"""The readiness route `GET /health/ready` (`Nyxis.Internal.AppliedGuard.readiness`) against a real local database.

Run after `lake build` via `python3 scripts/local-supabase.py --exec python3 scripts/check-monitoring.py`.
Creates a uniquely named local database, initializes it with the test sources v1 of the core executable
`checkMigrate` (Test/Migrate.lean) and drives its servers (`checkMigrate serve`: the same composition as the real
startup `ApprovedServer.serve`, the per-request log line -> CORS -> the applied-sources guard -> the receiving front ->
`PostgresHttp.handleVerified`; only the credential check is test-only). Every probe is unauthenticated.

1. On the initialized database the v1 server answers 200 `ok` without a credential, with a valid one and with a bogus one.
2. The route reads only nyxis's reserved table: while probes run, `pg_stat_user_tables` counts scans of
   `_nyxis_applied` and none of the tables of the sources (User, Note); a request of the application (positive
   control) is then counted on Note.
3. After v2 is applied under the running v1 server, the route answers 503 `sources mismatch` (before and after a
   request of the application got the fixed 503 `applied sources changed`). The v2 server on that database answers `ok`
   (the cause removed).
4. While the database refuses connections (`ALTER DATABASE ... ALLOW_CONNECTIONS false`), the route of the running v2
   server answers 503 `database unreachable`; once it accepts them again, `ok`. A server started while the database
   refuses connections answers `database unreachable`, then `ok` once it accepts them.
5. While the table Note is renamed away under the running v2 server, a request whose statement fails is the fixed 503
   `backend unavailable` and writes exactly one `nyxis database: statement failed` line (no PostgreSQL message), while
   the readiness route stays `ok`; renamed back, the same request is 200 and writes no line.
6. Each answer writes exactly one log line with the same class (`nyxis ready: <class>`) on the server's standard
   error, in the order of the probes; no output shows the connection details.
7. Every request writes one `nyxis request` line whose action is the declared action its handler calls first:
   `readNote` / `createNote` for permitted and denied requests alike, `-` for a request without a handler, a handler
   that answers without a call, a handler whose call names something the sources do not declare (a marker taken from
   the path), `GET /health`, the readiness route, OPTIONS and an unreadable body. The markers put in the path, the
   body and the credential appear in no line of the standard error, and every `nyxis request` line of every server
   has the fixed form.

Drops only the database it created. Credentials are never printed.
"""
from contextlib import contextmanager
import json
import os
from pathlib import Path
import socket
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.request
from urllib.parse import urlsplit, urlunsplit
import uuid

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import nyxis_local

DATABASE = 'nyxis_monitoring_test_' + uuid.uuid4().hex[:16]
ENV = nyxis_local.scrub_docker_env(os.environ.copy())
BINARY = ROOT / '.lake/build/bin/checkMigrate'
READY = '/health/ready'
checks = 0


def sql(statement, database='postgres'):
    return nyxis_local.sql(statement, database, env=ENV)


def expect(condition, what):
    global checks
    assert condition, what
    checks += 1


def database_url(endpoint):
    return urlunsplit(endpoint._replace(path='/' + DATABASE))


def migrate(endpoint, mode, version):
    env = dict(ENV)
    env['NYXIS_DATABASE_URL'] = database_url(endpoint)
    result = subprocess.run([str(BINARY), mode, version], env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            timeout=120)
    output = result.stdout.decode(errors='replace').strip()
    expect(result.returncode == 0 and output.startswith('check-migrate: '), '%s %s failed' % (mode, version))
    print(output.splitlines()[-1])


def free_port():
    with socket.socket() as s:
        s.bind(('127.0.0.1', 0))
        return s.getsockname()[1]


def request(port, method, path, headers=None, body=None):
    data = body if body is not None else (b'' if method == 'POST' else None)
    req = urllib.request.Request('http://127.0.0.1:%d%s' % (port, path), method=method, headers=headers or {},
                                 data=data)
    try:
        with urllib.request.urlopen(req, timeout=30) as response:
            return response.status, response.read().decode()
    except urllib.error.HTTPError as error:
        return error.code, error.read().decode()


class Server:
    """A running `checkMigrate serve`; its standard error is collected line by line."""

    def __init__(self, port, process):
        self.port, self.process, self.errors, self.expected = port, process, [], []
        self.reader = threading.Thread(target=self._read, daemon=True)
        self.reader.start()

    def _read(self):
        for line in self.process.stderr:
            self.errors.append(line.decode(errors='replace').rstrip('\n'))

    def ready_lines(self):
        return [line for line in self.errors if line.startswith('nyxis ready: ')]

    def database_lines(self):
        return [line for line in self.errors if line.startswith('nyxis database: ')]

    def request_lines(self):
        """The (method, action, status) of the `nyxis request` lines written so far."""
        found = [nyxis_local.REQUEST_LINE.fullmatch(line) for line in self.errors if line.startswith('nyxis request: ')]
        return [(m.group(1), m.group(2), m.group(3)) if m else None for m in found]

    def requests_settled(self, count):
        """The request lines once `count` of them are written (or 10 seconds have passed)."""
        deadline = time.time() + 10
        while len(self.request_lines()) < count and time.time() < deadline:
            time.sleep(0.02)
        time.sleep(0.3)
        return self.request_lines()

    def database_settled(self, count):
        """The `nyxis database: ` lines once `count` of them are written (or 10 seconds have passed)."""
        deadline = time.time() + 10
        while len(self.database_lines()) < count and time.time() < deadline:
            time.sleep(0.02)
        time.sleep(0.3)
        return self.database_lines()

    def probe(self, status, word, headers=None):
        """One probe of the readiness route: the answer and the one new log line must both be `word`."""
        got, text = request(self.port, 'GET', READY, headers)
        expect((got, text) == (status, word), 'GET %s: %d %r (expected %d %r)' % (READY, got, text, status, word))
        self.expected.append('nyxis ready: ' + word)
        deadline = time.time() + 10
        while len(self.ready_lines()) < len(self.expected) and time.time() < deadline:
            time.sleep(0.02)
        expect(self.ready_lines() == self.expected,
               'the log of the probes: %r (expected %r)' % (self.ready_lines(), self.expected))


@contextmanager
def serving(endpoint, version, healthy=True):
    env = dict(ENV)
    env['NYXIS_DATABASE_URL'] = database_url(endpoint)
    port = free_port()
    process = subprocess.Popen([str(BINARY), 'serve', version, str(port)], env=env, stdout=subprocess.PIPE,
                               stderr=subprocess.PIPE)
    server = Server(port, process)
    try:
        first = process.stdout.readline().decode(errors='replace').strip()
        expect(first == 'check-migrate: serving %s on port %d' % (version, port),
               'the %s server did not start: %r' % (version, first))
        nyxis_local.wait_ready(process, lambda: request(port, 'GET', '/health')[0] == 200, '%s server' % version,
                               attempts=400)
        yield server
    finally:
        process.terminate()
        try:
            output, _ = process.communicate(timeout=10)
        except subprocess.TimeoutExpired:
            process.kill()
            output, _ = process.communicate()
        server.reader.join(timeout=10)
    expect(all(line.startswith('nyxis ') for line in server.errors),
           'a line outside the fixed classes in the standard error of the %s server' % version)
    expect(server.request_lines() and None not in server.request_lines(),
           'a request line outside the fixed form in the standard error of the %s server' % version)
    seen = output.decode(errors='replace') + '\n'.join(server.errors)
    expect(env['NYXIS_DATABASE_URL'] not in seen and endpoint.netloc not in seen and 'password' not in seen.lower(),
           'connection details in the output of the %s server' % version)


def scans():
    """Scans counted per table of the test database (read from another database through the statistics views)."""
    text = sql('''SELECT coalesce(json_object_agg(relname, coalesce(seq_scan, 0) + coalesce(idx_scan, 0)), '{}')
                  FROM pg_stat_user_tables WHERE schemaname = 'public';''', DATABASE)
    return json.loads(text)


def settle(predicate, what, seconds=30):
    deadline = time.time() + seconds
    while time.time() < deadline:
        current = scans()
        if predicate(current):
            return current
        time.sleep(0.5)
    raise AssertionError(what)


def stable():
    """The scan counts once two reads 1.5 seconds apart agree (statistics of ended sessions are flushed late)."""
    previous = scans()
    for _ in range(20):
        time.sleep(1.5)
        current = scans()
        if current == previous:
            return current
        previous = current
    raise AssertionError('the statistics did not settle')


def allow_connections(allowed):
    sql('ALTER DATABASE "%s" WITH ALLOW_CONNECTIONS %s;' % (DATABASE, 'true' if allowed else 'false'))


def main():
    endpoint = urlsplit(os.environ.get('NYXIS_DATABASE_URL', ''))
    assert endpoint.scheme in ('postgres', 'postgresql'), 'local DB URL required'
    assert endpoint.hostname in ('127.0.0.1', 'localhost', '::1'), 'local DB required'
    assert endpoint.port == 55322 and endpoint.path == '/postgres', 'nyxis local DB required'
    assert not endpoint.query and not endpoint.fragment, 'unexpected DB URL options'
    assert BINARY.exists(), 'run lake build first'
    created = False
    try:
        sql('CREATE DATABASE "%s";' % DATABASE)
        created = True
        migrate(endpoint, 'init', 'v1')
        sql('''INSERT INTO public."User" ("_nyxis_id", "admin") VALUES ('alice', '["bool", false]');
               INSERT INTO public."Note" ("_nyxis_id", "owner", "body") VALUES
                 ('n1', '["entity", [], "User", "alice"]', '["string", "first"]');''', DATABASE)

        with serving(endpoint, 'v1') as v1:
            # 1. Ready, with or without a credential.
            v1.probe(200, 'ok')
            v1.probe(200, 'ok', {'Authorization': 'Bearer test-alice'})
            v1.probe(200, 'ok', {'Authorization': 'Bearer not-a-token', 'Origin': 'http://127.0.0.1:3000'})

            # 2. Only the reserved table is read.
            before = stable()
            for _ in range(5):
                v1.probe(200, 'ok')
            after = settle(lambda s: s.get('_nyxis_applied', 0) >= before.get('_nyxis_applied', 0) + 5,
                           'the probes were not counted on _nyxis_applied')
            expect({'User', 'Note', '_nyxis_outbox'} <= set(before), 'tables missing from the statistics: %r' % before)
            for table in sorted((set(before) | set(after)) - {'_nyxis_applied'}):
                expect(after.get(table, 0) == before.get(table, 0),
                       'the readiness route read %s: %d -> %d scans' % (table, before.get(table, 0), after.get(table, 0)))
            got, text = request(v1.port, 'GET', '/notes/n1', {'Authorization': 'Bearer test-alice'})
            expect(got == 200 and 'body=["string","first"]' in text.split('\n'), 'positive control: %d %r' % (got, text))
            settle(lambda s: s.get('Note', 0) > after.get('Note', 0),
                   'a request of the application was not counted on Note (the measurement is blind)')
            print('check-monitoring: the readiness route read _nyxis_applied only (%d -> %d scans)'
                  % (before.get('_nyxis_applied', 0), after.get('_nyxis_applied', 0)))

            # 3. Other sources applied under the running server.
            migrate(endpoint, 'migrate', 'v2')
            v1.probe(503, 'sources mismatch')
            got, text = request(v1.port, 'GET', '/notes/n1', {'Authorization': 'Bearer test-alice'})
            expect((got, text) == (503, 'applied sources changed'), 'the v1 server after v2: %d %r' % (got, text))
            v1.probe(503, 'sources mismatch')
            expect(request(v1.port, 'GET', '/health') == (200, 'ok'), 'GET /health after v2')

        with serving(endpoint, 'v2') as v2:
            v2.probe(200, 'ok')
            # 4. The database refuses connections, then accepts them again.
            allow_connections(False)
            try:
                v2.probe(503, 'database unreachable')
                v2.probe(503, 'database unreachable')
                expect(request(v2.port, 'GET', '/health') == (200, 'ok'), 'GET /health without the database')
            finally:
                allow_connections(True)
            v2.probe(200, 'ok')

            # 5. A statement that fails on an open connection (the table Note renamed away): the request is the fixed
            # 503 and writes exactly one `nyxis database: statement failed` line, without PostgreSQL's message; the
            # readiness route (which reads only `_nyxis_applied`) stays ok. Renamed back (the cause removed), the same
            # request is 200 and writes no line.
            alice = {'Authorization': 'Bearer test-alice'}
            expect(v2.database_lines() == [], 'database lines before step 5: %r' % v2.database_lines())
            sql('ALTER TABLE public."Note" RENAME TO "NoteAway";', DATABASE)
            try:
                got, text = request(v2.port, 'GET', '/notes/n1', alice)
                expect((got, text) == (503, 'backend unavailable'), 'a failing statement: %d %r' % (got, text))
                v2.probe(200, 'ok')
            finally:
                sql('ALTER TABLE public."NoteAway" RENAME TO "Note";', DATABASE)
            lines = v2.database_settled(1)
            expect(lines == ['nyxis database: statement failed'], 'the log of a failing statement: %r' % lines)
            got, text = request(v2.port, 'GET', '/notes/n1', alice)
            expect(got == 200 and 'body=["string","first"]' in text.split('\n'), 'after the rename back: %d %r' % (got, text))
            lines = v2.database_settled(2)
            expect(lines == ['nyxis database: statement failed'], 'the log after the cause was removed: %r' % lines)
            expect(not any('NoteAway' in line or 'relation' in line or 'does not exist' in line for line in v2.errors),
                   "PostgreSQL's message in the server's standard error")
            print('check-monitoring: a failing statement answered 503 and logged one statement failed line')

            # 7. The action of each request's line. The line is written before the response is sent, so the lines so
            # far are those of the requests so far.
            marker = 'mark' + uuid.uuid4().hex
            before = len(v2.requests_settled(0))
            cases = [
                ('GET', '/notes/n1', alice, None, 200, 'readNote'),
                ('GET', '/notes/n1', {'Authorization': 'Bearer test-bob'}, None, 403, 'readNote'),
                ('GET', '/notes/n1', None, None, 403, 'readNote'),
                ('GET', '/notes/' + marker + '?q=' + marker, alice, None, 403, 'readNote'),
                ('POST', '/notes/' + marker, alice, json.dumps({'body': marker}).encode(), 201, 'createNote'),
                ('POST', '/notes/' + marker, alice, json.dumps({'body': marker}).encode(), 409, 'createNote'),
                ('POST', '/notes/other' + marker, None, json.dumps({'body': marker}).encode(), 403, 'createNote'),
                # `readTag` is not declared by v2: the handler's call names nothing of the sources.
                ('GET', '/tags/t1', alice, None, 403, '-'),
                ('GET', '/probe/readNote', alice, None, 200, 'readNote'),
                ('GET', '/probe/' + marker, alice, None, 403, '-'),
                ('GET', '/fixed', {'Authorization': 'Bearer ' + marker}, None, 200, '-'),
                ('GET', '/nope/' + marker, alice, None, 404, '-'),
                ('GET', '/health', alice, None, 200, '-'),
                ('OPTIONS', '/notes/n1', {'Origin': 'http://127.0.0.1:3000'}, None, 204, '-'),
                ('POST', '/notes/unreadable', alice, b'\xff' + marker.encode(), 400, '-'),
            ]
            for method, path, headers, body, status, action in cases:
                got, text = request(v2.port, method, path, headers, body)
                expect(got == status, '%s %s: %d %r (expected %d)' % (method, path.replace(marker, '<marker>'), got,
                                                                     text.replace(marker, '<marker>'), status))
                expect(marker not in text, 'the marker in the answer of %s %s' % (method, path.replace(marker, '<marker>')))
            v2.probe(200, 'ok')
            wanted = [(method, action, str(status)) for method, _, _, _, status, action in cases] + [('GET', '-', '200')]
            lines = v2.requests_settled(before + len(wanted))[before:]
            expect(lines == wanted, 'the request lines: %r (expected %r)' % (lines, wanted))
            expect(not any(marker in line or 'test-alice' in line or 'test-bob' in line for line in v2.errors),
                   "a marker or a credential in the server's standard error")
            print('check-monitoring: %d requests logged their declared action (or none) and no marker' % len(wanted))

        allow_connections(False)
        try:
            with serving(endpoint, 'v2') as late:
                late.probe(503, 'database unreachable')
                allow_connections(True)
                late.probe(200, 'ok')
        finally:
            allow_connections(True)
        print('check-monitoring: the readiness route answered and logged ok, sources mismatch and database unreachable')
    finally:
        if created:
            try:
                sql('ALTER DATABASE "%s" WITH ALLOW_CONNECTIONS true;' % DATABASE)
            finally:
                sql('DROP DATABASE "%s" WITH (FORCE);' % DATABASE)
    print('check-monitoring: %d checks passed' % checks)


if __name__ == '__main__':
    main()
