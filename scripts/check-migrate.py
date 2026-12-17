#!/usr/bin/env python3
"""Initialization and migration of a database (`Nyxis.Internal.Migrate`) against a real local database.

Run after `lake build` via `python3 scripts/local-supabase.py --exec python3 scripts/check-migrate.py`.
Creates uniquely named local databases. Initialization, review, migration and adoption run the operator's command
`nyxisMigrate` (exactly as docs/operations.md shows it) on the approved files of each test version; the core executable
`checkMigrate` (Test/Migrate.lean) writes those files and provisions and serves the versions. The
test sources are a series of versions (v1: User and Note; v2: an optional column Note.title; v3: a new table Tag;
v4: the policies only; v5: two required columns with declared defaults; v6-v10: one destructive change each - a removed
column (with a new table), an optional column made required, a retyped column, a new uniqueness, a removed table) and
three variants (a required new column without a declared default, which is rejected; a removed column and a retyped
column, which are destructive).

1. Initialization writes the tables, the reserved tables and the first applied record (version 1) in one transaction;
   initializing the same database again fails and changes nothing; a database that already has a table of the
   sources cannot be initialized either (nothing is created).
2. With rows in place, migrating to v2, v3 and v4 in turn keeps every row, adds the new column (missing for the
   existing rows) and the new table, records each version exactly once with its sources, and the policies-only
   version changes no table definition. Migrating to the applied sources again changes nothing.
3. The rejected variants fail with the reason (the destructive ones because the explicit designation is missing), and
   the database (rows, table definitions, applied history) is exactly as before.
4. Migrating to v5 adds the required columns Note.pinned (`@default("false")`) and Note.kind (`@default("it's a
   \"note\" \\ x")`): every existing row gets exactly the declared values, the other cells are unchanged, and the database
   keeps no column default.
5. A database provisioned without applied history cannot be migrated (nothing changes). Adoption
   (`Migrate.adoptDatabase`) records the named sources as version 1 only when the database's tables, columns,
   constraints and indexes are exactly what initialization would lay out: other sources (a missing column, table or
   reserved table), an extra column, an extra or a missing constraint, an extra trigger and row-level security are refused with the first difference and change
   nothing (no scratch namespace remains); after the difference is removed, adoption writes version 1 without touching
   a table or a row, a second adoption and the adoption of an initialized database are refused, and the adopted
   database migrates. Sources with a foreign key and with a receiving service are adopted the same way. An adoption
   reads the names of the tables before its transaction and takes its table locks first, so its snapshot is taken
   after them: a column that another session commits while the adoption waits for its lock is described and the
   adoption is refused with it; a table created in that session too makes the adoption stop with the fixed
   `the tables changed while the adoption was being prepared` text and change nothing, and after the additions are
   removed the same adoption succeeds. A database that already has applied sources is refused without waiting for a
   lock on an application table.

After initialization and after each migration (v2, v3, v4, v5), the server of that version (`checkMigrate serve`: the
production authenticated real-DB entry point `PostgresHttp.handleVerified`, only the credential check is test-only) starts
on the migrated database and answers over real HTTP exactly as that version's policies say, for the rows from before
the migration and for rows it writes itself: the owner reads and writes their notes, another user and anonymous
requests are denied, the administrator reads every note and every tag only from v4 on (a missing tag is then 404,
not 403), a new optional column reads as missing on old
rows, the declared defaults read back on old rows, and a write that lacks a required column of its version is denied
and writes nothing. The v2 server also serves the adopted database after its migration.

6. Destructive changes. Reviewing a migration shows each change as additive or destructive and changes nothing
   (rejected and up-to-date sources are reported too). Each destructive version is rejected without the explicit
   designation (`--destructive`) and changes nothing. With it: a migration stopped mid-way (the process is killed while
   its transaction waits for a table lock, after it has already created a table) leaves the database exactly as before
   and the same migration then applies; making Note.title required and retyping Note.pinned fail while an existing row
   does not satisfy them, and a new uniqueness fails while two tags collide - each time the database is exactly as
   before, nothing is deleted or made up, and after the cause is removed (by direct SQL, standing in for the application's
   ordinary operations) the same migration applies. Two migrations to the same sources started together apply it once (one reports up to date). A row that
   another session commits into a checked table (v7 makes Note.title required) while the migration waits for its table lock is
   read by the row check: the migration fails and the database stays at the old version (it takes every table lock
   before its first read). Running an
   applied destructive migration again changes nothing, and the server of the last version answers as its policies say.

7. A server serves only the applied sources. Each server (`checkMigrate serve`) checks at startup that the database's
   latest applied sources are exactly its own and otherwise exits 1 without listening and without changing the
   database: a server of the version before a migration on the migrated database (v1 on v3, v9 on v10), a server of
   the version after a migration on the database before it (v2 on v1), a server whose version differs only in its
   policies (v4 on v3, v3 on v4), and a server on a database without applied history (provisioned). A running v3 server
   answers until v4 (policies only) is applied under it; from then on every request (reads, writes, anonymous or not)
   gets the fixed 503 `applied sources changed`, the database (rows, definitions, history) does not change, and after
   the first such answer no request opens a database session (`pg_stat_database.sessions`, with a positive control
   before the migration); `GET /health` still answers 200. The v4 server then starts on that database.
   Each transaction also checks the version itself, before any other statement: a v3 server without the per-request
   layer of the guard (`checkMigrate serve-unguarded`, standing in for a request whose check finished just before a
   migration committed) writes until v4 is applied under it; from then on every application request gets the fixed 503
   `applied sources changed`, identical on the wire (status, body, and the set of headers other than `Date`) to the answer
   of a guarded server (`GET /health` still answers 200) and the database does not change. A request of such a v6 server that is already inside its
   transaction (it waits for a table lock) while v7 (Note.title required) is applied never leaves a note without a
   title in the migrated table: the request writing and the migration applying never both happen (whether one
   or both fail is PostgreSQL's; the request's own check has already passed here, so this case does not show the check
   refusing).

8. Backup and restore use PostgreSQL's own tools (`pg_dump --format=custom`, `pg_restore` into a database created from
   `template0`); nyxis has no command for them. A database at v5 with rows (one written by the v5 server) is backed up,
   then migrated destructively to v6 (Note.kind dropped, Memo added) and written by the v6 server. The backup restored
   into another database equals the database at the backup (definitions, every row, the applied history [1..5]); the
   v6 server refuses to start on it, and the v5 server starts and answers as its policies say for the rows of the
   backup (the declared default and the written kind are back), finds no row written after the backup, and writes new
   notes. The migrated database itself stays at version 6.

Drops only the databases it created. Credentials are never printed.
"""
from contextlib import contextmanager
import json
import os
from pathlib import Path
import shutil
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

PREFIX = 'nyxis_migrate_test_' + uuid.uuid4().hex[:16]
ENV = nyxis_local.scrub_docker_env(os.environ.copy())
BINARY = ROOT / '.lake/build/bin/checkMigrate'
checks = 0

# The operator's commands, exactly as docs/operations.md shows them (scripts/check-operations-doc.py compares the two).
# Initialization, review, migration and adoption run the core executable `nyxisMigrate` with the approved files of a
# version (written by `checkMigrate sources`); backup and restore are PostgreSQL's own tools (in the local database
# container; the connection options are added where they run).
OPERATOR = ROOT / '.lake/build/bin/nyxisMigrate'
OPERATOR_MODES = ('init', 'review', 'migrate', 'adopt')
DESTRUCTIVE = '--destructive'
BACKUP = ('pg_dump', '--format=custom')
RESTORE_TARGET = ('createdb', '--template=template0')
RESTORE = ('pg_restore', '--exit-on-error', '--no-owner')
SOURCES = Path(os.environ.get('TMPDIR', '/tmp')) / (PREFIX + '_sources')


def sql(statement, database='postgres'):
    return nyxis_local.sql(statement, database, env=ENV)


def docker_tool(command, data=b''):
    """A PostgreSQL client tool (pg_dump, pg_restore) in the local database container; its standard output as bytes."""
    result = subprocess.run(
        ['docker', '--context', 'desktop-linux', 'exec', '-i', 'supabase_db_nyxis', *command],
        input=data, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=ENV, timeout=120)
    if result.returncode:
        raise RuntimeError('local %s failed (diagnostics withheld)' % command[0])
    return result.stdout


def expect(condition, what):
    global checks
    assert condition, what
    checks += 1


def sources_of(version):
    """The approved files of `version` (`<dir>/schema.cedarschema`, `<dir>/policies.cedar`), written once."""
    directory = SOURCES / version
    if not directory.exists():
        directory.mkdir(parents=True)
        result = subprocess.run([str(BINARY), 'sources', version, str(directory)], stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE, env=ENV, timeout=60)
        if result.returncode:
            raise RuntimeError('writing the sources of %s failed' % version)
    return directory / 'schema.cedarschema', directory / 'policies.cedar'


def start(endpoint, database, mode, version, *extra):
    env = dict(ENV)
    env['NYXIS_DATABASE_URL'] = urlunsplit(endpoint._replace(path='/' + database))
    if mode in OPERATOR_MODES:
        assert all(e == DESTRUCTIVE for e in extra) and (not extra or mode == 'migrate')
        schema, policies = sources_of(version)
        command = [str(OPERATOR), mode, str(schema), str(policies), *extra]
    else:
        command = [str(BINARY), mode, version, *extra]
    return subprocess.Popen(command, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE), \
        env['NYXIS_DATABASE_URL']


def as_test_line(text, mode, version):
    """`nyxisMigrate` writes `nyxis migrate: <mode>: …` / `nyxis migrate failed: <mode>: …`; the checks read them in the
    form of `checkMigrate` (`check-migrate: <mode> <version>: …`), naming the version whose files were given."""
    if mode not in OPERATOR_MODES:
        return text
    for ours, theirs in (('nyxis migrate: %s: ' % mode, 'check-migrate: %s %s: ' % (mode, version)),
                         ('nyxis migrate failed: %s: ' % mode, 'check-migrate failed: %s %s: ' % (mode, version))):
        if text.startswith(ours):
            return theirs + text[len(ours):]
    return text


def run(endpoint, database, mode, version, ok=True, extra=(), process=None):
    result, url = process or start(endpoint, database, mode, version, *extra)
    try:
        out, err = result.communicate(timeout=120)
    except subprocess.TimeoutExpired:
        result.kill()
        result.communicate()
        raise
    output = out.decode(errors='replace').strip()
    errors = err.decode(errors='replace').strip()
    # The PostgreSQL client library writes handle diagnostics (addresses only) to stderr; the summary is the last line.
    last = as_test_line(errors.splitlines()[-1] if errors else '', mode, version)
    output = '\n'.join(as_test_line(line, mode, version) for line in output.splitlines())
    expect(url not in output + errors and endpoint.netloc not in output + errors and
           'password' not in (output + errors).lower(), 'connection details in the output of %s %s' % (mode, version))
    if ok:
        expect(result.returncode == 0 and output.startswith('check-migrate: '),
               '%s %s failed: %s' % (mode, version, last or '(no output)'))
        print(output.splitlines()[-1])
        return output.splitlines()[-1]
    expect(result.returncode == 1 and last.startswith('check-migrate failed: '),
           '%s %s should fail (exit %d)' % (mode, version, result.returncode))
    print(last)
    return last


def wait_for(predicate, what, attempts=600):
    for _ in range(attempts):
        if predicate():
            return
        time.sleep(0.05)
    raise AssertionError(what)


def hold(database, statement):
    """A session that runs `statement` (a table lock or a write) in an open transaction until `release`."""
    session = subprocess.Popen(
        ['docker', '--context', 'desktop-linux', 'exec', '-i', 'supabase_db_nyxis',
         'psql', '-X', '-U', 'postgres', '-d', database, '-At', '-v', 'ON_ERROR_STOP=1'],
        stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=ENV)
    session.stdin.write(("BEGIN;\n%s\nSELECT 'held';\n" % statement).encode())
    session.stdin.flush()
    while True:
        line = session.stdout.readline()
        if not line:
            raise RuntimeError('local test lock failed (diagnostics withheld)')
        if line.strip() == b'held':
            return session


def release(session):
    session.stdin.write(b'COMMIT;\n')
    session.stdin.close()
    session.wait(timeout=30)


def waiting(database):
    """The statements of the sessions on `database` that wait for a lock."""
    text = sql('''SELECT coalesce(json_agg(query ORDER BY pid), '[]') FROM pg_stat_activity
                  WHERE datname = '%s' AND wait_event_type = 'Lock';''' % database)
    return json.loads(text)


def sessions(database):
    return int(sql("SELECT count(*) FROM pg_stat_activity WHERE datname = '%s';" % database))


def free_port():
    with socket.socket() as s:
        s.bind(('127.0.0.1', 0))
        return s.getsockname()[1]


def request(port, method, path, user=None, body=None):
    headers = {'Authorization': 'Bearer test-' + user} if user else {}
    data = body.encode() if body is not None else (b'' if method == 'POST' else None)
    req = urllib.request.Request('http://127.0.0.1:%d%s' % (port, path), method=method, headers=headers, data=data)
    try:
        with urllib.request.urlopen(req, timeout=30) as response:
            return response.status, response.read().decode()
    except urllib.error.HTTPError as error:
        return error.code, error.read().decode()


def wire(port, method, path, user=None, body=None):
    """(status, body, headers) of a response, the headers without `Date`, as the client received them."""
    headers = {'Authorization': 'Bearer test-' + user} if user else {}
    data = body.encode() if body is not None else (b'' if method == 'POST' else None)
    req = urllib.request.Request('http://127.0.0.1:%d%s' % (port, path), method=method, headers=headers, data=data)
    try:
        with urllib.request.urlopen(req, timeout=30) as response:
            status, text, received = response.status, response.read().decode(), response.headers
    except urllib.error.HTTPError as error:
        status, text, received = error.code, error.read().decode(), error.headers
    return status, text, sorted((k.lower(), v) for k, v in received.items() if k.lower() != 'date')


def observe(endpoint, database, version, cases):
    """Send (method, path, user, body, status, lines) cases to a temporary server of `version`."""
    with running(endpoint, database, version) as port:
        for method, path, user, body, status, lines in cases:
            got, text = request(port, method, path, user, body)
            expect(got == status and all(line in text.split('\n') for line in lines),
                   '%s server: %s %s as %s: %d %r (expected %d %r)' % (version, method, path, user or 'anonymous',
                                                                       got, text, status, lines))
    print('check-migrate: the %s server answered %d requests as its policies say' % (version, len(cases)))


@contextmanager
def running(endpoint, database, version, mode='serve'):
    """A server of `version` on `database` for the duration of the block (its port is yielded). `mode` is `serve`, or
    `serve-unguarded` for the same server without the per-request layer of the applied-sources guard."""
    env = dict(ENV)
    env['NYXIS_DATABASE_URL'] = urlunsplit(endpoint._replace(path='/' + database))
    port = free_port()
    server = subprocess.Popen([str(BINARY), mode, version, str(port)], env=env, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE)
    try:
        first = server.stdout.readline().decode(errors='replace').strip()
        expect(first == 'check-migrate: serving %s on port %d' % (version, port),
               'the %s server did not start: %r' % (version, first))
        nyxis_local.wait_ready(server, lambda: request(port, 'GET', '/health')[0] == 200, '%s server' % version,
                               attempts=400)
        yield port
    finally:
        server.terminate()
        try:
            output, errors = server.communicate(timeout=10)
        except subprocess.TimeoutExpired:
            server.kill()
            output, errors = server.communicate()
    seen = (output + errors).decode(errors='replace')
    expect(env['NYXIS_DATABASE_URL'] not in seen and endpoint.netloc not in seen and 'password' not in seen.lower(),
           'connection details in the output of the %s server' % version)


def refused(endpoint, database, version, reason):
    """The server of `version` must refuse to start on `database`: exit 1 with `reason`, no listening, no change."""
    before = snapshot(database), history(database) if '_nyxis_applied' in tables(database) else None
    port = free_port()
    line = run(endpoint, database, 'serve', version, ok=False, extra=(str(port),))
    expect(reason in line, 'the %s server was refused for another reason: %r' % (version, line))
    with socket.socket() as probe:
        probe.settimeout(2)
        expect(probe.connect_ex(('127.0.0.1', port)) != 0, 'the refused %s server listened' % version)
    after = snapshot(database), history(database) if '_nyxis_applied' in tables(database) else None
    expect(after == before, 'a refused %s server changed the database' % version)


def database_sessions(database):
    """Sessions ever opened on `database` (`pg_stat_database`, read from another database), once the count is stable."""
    previous = None
    for _ in range(40):
        time.sleep(0.5)
        current = int(sql("SELECT sessions FROM pg_stat_database WHERE datname = '%s';" % database))
        if current == previous:
            return current
        previous = current
    raise AssertionError('the session count of %s did not settle' % database)


OWNER = {'alice': 'owner=["entity",[],"User","alice"]', 'root': 'owner=["entity",[],"User","root"]'}
DEFAULT_KIND = r'kind=["string","it' "'" r's a \"note\" \\ x"]'


def tables(database):
    text = sql('''SELECT string_agg(table_name, ',' ORDER BY table_name COLLATE "C")
                  FROM information_schema.tables WHERE table_schema = 'public';''', database)
    return text.split(',') if text else []


def snapshot(database):
    """Table definitions, every row of every public table, and the applied history."""
    definitions = sql('''SELECT coalesce(json_agg(table_name || '.' || column_name || ':' || data_type || ':' ||
                                 coalesce(column_default, '') ORDER BY table_name COLLATE "C", ordinal_position), '[]')
                         FROM information_schema.columns WHERE table_schema = 'public';''', database)
    constraints = sql('''SELECT coalesce(json_agg(conname || ':' || pg_get_constraintdef(oid) ORDER BY conname), '[]')
                         FROM pg_constraint WHERE connamespace = 'public'::regnamespace;''', database)
    rows = {}
    for table in tables(database):
        rows[table] = sql('SELECT coalesce(json_agg(t ORDER BY t::text), \'[]\') FROM public."%s" t;'
                          % table.replace('"', '""'), database)
    return json.loads(definitions), json.loads(constraints), rows


def history(database):
    text = sql('''SELECT coalesce(json_agg(json_build_object('version', version, 'schema', schema,
                                                             'policies', policies) ORDER BY version), '[]')
                  FROM public."_nyxis_applied";''', database)
    return json.loads(text)


def columns(database, table):
    return sql('''SELECT string_agg(column_name, ',' ORDER BY ordinal_position) FROM information_schema.columns
                  WHERE table_schema = 'public' AND table_name = '%s';''' % table, database).split(',')


def main():
    endpoint = urlsplit(os.environ.get('NYXIS_DATABASE_URL', ''))
    assert endpoint.scheme in ('postgres', 'postgresql'), 'local DB URL required'
    assert endpoint.hostname in ('127.0.0.1', 'localhost', '::1'), 'local DB required'
    assert endpoint.port == 55322 and endpoint.path == '/postgres', 'nyxis local DB required'
    assert not endpoint.query and not endpoint.fragment, 'unexpected DB URL options'
    assert BINARY.exists(), 'run lake build first'
    main_db, legacy_db, taken_db = PREFIX + '_a', PREFIX + '_b', PREFIX + '_c'
    linked_db, received_db = PREFIX + '_d', PREFIX + '_e'
    created = []
    try:
        for name in (main_db, legacy_db, taken_db, linked_db, received_db):
            sql('CREATE DATABASE "%s";' % name)
            created.append(name)

        # 1. Initialization.
        run(endpoint, main_db, 'init', 'v1')
        expect(tables(main_db) == ['Note', 'User', '_nyxis_applied', '_nyxis_outbox'],
               'unexpected tables after init: %s' % tables(main_db))
        applied = history(main_db)
        main_history_v1 = applied[0]
        expect([h['version'] for h in applied] == [1], 'init must record version 1 only')
        expect('"body": String' in applied[0]['schema'] and 'title' not in applied[0]['schema'],
               'the recorded schema must be v1')
        expect('principal.admin' not in applied[0]['policies'] and 'resource.owner == principal'
               in applied[0]['policies'], 'the recorded policies must be v1')
        sql('''INSERT INTO public."User" ("_nyxis_id", "admin") VALUES
                 ('alice', '["bool", false]'), ('root', '["bool", true]'), ('bob', '["bool", false]');
               INSERT INTO public."Note" ("_nyxis_id", "owner", "body") VALUES
                 ('n1', '["entity", [], "User", "alice"]', '["string", "first"]'),
                 ('n2', '["entity", [], "User", "root"]', '["string", "second"]');''', main_db)
        before = snapshot(main_db)
        line = run(endpoint, main_db, 'init', 'v1', ok=False)
        expect('n1' not in line and 'first' not in line, 'row data in the failure line')
        expect(snapshot(main_db) == before, 'a second initialization changed the database')
        line = run(endpoint, main_db, 'migrate', 'v1')
        expect(line.endswith('up to date at version 1'), 'migrating to the applied sources must change nothing')
        expect(snapshot(main_db) == before, 'migrating to the applied sources changed the database')

        sql('CREATE TABLE public."Note" ("_nyxis_id" text PRIMARY KEY);', taken_db)
        taken = snapshot(taken_db)
        run(endpoint, taken_db, 'init', 'v1', ok=False)
        expect(snapshot(taken_db) == taken and tables(taken_db) == ['Note'],
               'initializing a database with an existing table must create nothing')

        # The v1 server on the initialized database: owners only.
        observe(endpoint, main_db, 'v1', [
            ('GET', '/notes/n1', 'alice', None, 200, [OWNER['alice'], 'body=["string","first"]', 'title=missing']),
            ('GET', '/notes/n2', 'alice', None, 403, ['denied']),
            ('GET', '/notes/n1', 'bob', None, 403, ['denied']),
            ('GET', '/notes/n1', 'root', None, 403, ['denied']),
            ('GET', '/notes/n1', None, None, 403, ['denied']),
            ('POST', '/notes/n3', 'alice', '{"body": "third"}', 201, ['ok']),
            ('POST', '/notes/x1', None, '{"body": "anonymous"}', 403, ['denied']),
            ('POST', '/notes/x2', 'alice', '{"body": "early", "title": "not yet"}', 403, ['denied']),
            ('GET', '/notes/n3', 'alice', None, 200, [OWNER['alice'], 'body=["string","third"]']),
            ('GET', '/notes/n3', 'bob', None, 403, ['denied']),
        ])
        expect(sql('SELECT string_agg("_nyxis_id", \',\' ORDER BY "_nyxis_id") FROM public."Note";', main_db) == 'n1,n2,n3',
               'the v1 server must write exactly the permitted note')

        # 2. Additive migrations, one version at a time.
        line = run(endpoint, main_db, 'migrate', 'v2')
        expect(line.endswith('applied version 2: add column Note.title'), 'unexpected v2 result')
        expect(columns(main_db, 'Note') == ['_nyxis_id', 'owner', 'body', 'title'], 'Note.title not added')
        expect(sql('''SELECT string_agg("_nyxis_id" || '=' || coalesce("title"::text, 'missing') || '/' || "body"::text,
                      ',' ORDER BY "_nyxis_id") FROM public."Note";''', main_db)
               == 'n1=missing/["string", "first"],n2=missing/["string", "second"],n3=missing/["string", "third"]',
               'existing rows must be kept with the new column missing')
        observe(endpoint, main_db, 'v2', [
            ('GET', '/notes/n1', 'alice', None, 200, [OWNER['alice'], 'body=["string","first"]', 'title=missing']),
            ('GET', '/notes/n3', 'alice', None, 200, ['body=["string","third"]', 'title=missing']),
            ('POST', '/notes/n4', 'alice', '{"body": "fourth", "title": "t4"}', 201, ['ok']),
            ('GET', '/notes/n4', 'alice', None, 200, [OWNER['alice'], 'body=["string","fourth"]', 'title=["string","t4"]']),
            ('GET', '/notes/n4', 'bob', None, 403, ['denied']),
            ('GET', '/notes/n4', 'root', None, 403, ['denied']),
            ('GET', '/notes/n2', 'alice', None, 403, ['denied']),
            ('POST', '/notes/x3', None, '{"body": "anonymous"}', 403, ['denied']),
        ])
        line = run(endpoint, main_db, 'migrate', 'v3')
        expect(line.endswith('applied version 3: add table Tag'), 'unexpected v3 result')
        expect(tables(main_db) == ['Note', 'Tag', 'User', '_nyxis_applied', '_nyxis_outbox'], 'Tag not added')
        expect(columns(main_db, 'Tag') == ['_nyxis_id', 'note', 'label'], 'unexpected Tag columns')
        sql('''INSERT INTO public."Tag" ("_nyxis_id", "note", "label") VALUES
                 ('t1', '["entity", [], "Note", "n1"]', '["string", "mine"]');''', main_db)
        observe(endpoint, main_db, 'v3', [
            ('GET', '/notes/n1', 'alice', None, 200, ['body=["string","first"]', 'title=missing']),
            ('GET', '/notes/n4', 'alice', None, 200, ['title=["string","t4"]']),
            ('GET', '/notes/n1', 'root', None, 403, ['denied']),
            ('GET', '/tags/t1', 'alice', None, 403, ['denied']),
            ('GET', '/tags/t1', 'root', None, 403, ['denied']),
        ])
        definitions_v3 = snapshot(main_db)[:2]
        line = run(endpoint, main_db, 'migrate', 'v4')
        expect(line.endswith('applied version 4 (no table changes)'), 'unexpected v4 result')
        after_v4 = snapshot(main_db)
        expect(after_v4[:2] == definitions_v3, 'a policies-only version changed a table definition')
        applied = history(main_db)
        expect([h['version'] for h in applied] == [1, 2, 3, 4], 'each version must be recorded once')
        expect('"title"?: String' in applied[1]['schema'] and 'entity Tag' not in applied[1]['schema'],
               'version 2 must record v2')
        expect('entity Tag' in applied[2]['schema'] and 'principal.admin' not in applied[2]['policies'],
               'version 3 must record v3')
        expect(applied[3]['schema'] == applied[2]['schema'] and 'principal.admin' in applied[3]['policies'],
               'version 4 must record the new policies with the same schema')
        expect(after_v4[2]['Note'] != '[]' and after_v4[2]['User'] == before[2]['User'], 'rows were lost')
        observe(endpoint, main_db, 'v4', [
            ('GET', '/notes/n1', 'root', None, 200, [OWNER['alice'], 'body=["string","first"]', 'title=missing']),
            ('GET', '/notes/n3', 'root', None, 200, ['body=["string","third"]']),
            ('GET', '/notes/n4', 'root', None, 200, ['title=["string","t4"]']),
            ('GET', '/notes/n2', 'root', None, 200, [OWNER['root'], 'body=["string","second"]']),
            ('GET', '/notes/n1', 'alice', None, 200, ['body=["string","first"]']),
            ('GET', '/notes/n2', 'alice', None, 403, ['denied']),
            ('GET', '/notes/n1', 'bob', None, 403, ['denied']),
            ('GET', '/notes/n1', None, None, 403, ['denied']),
            ('GET', '/tags/t1', 'root', None, 200, []),
            ('GET', '/tags/t9', 'root', None, 404, ['notFound']),
            ('GET', '/tags/t1', 'alice', None, 403, ['denied']),
        ])
        expect(snapshot(main_db) == after_v4, 'reading through the v4 server changed the database')
        line = run(endpoint, main_db, 'migrate', 'v4')
        expect(line.endswith('up to date at version 4'), 'migrating to v4 again must change nothing')
        expect(snapshot(main_db) == after_v4, 'migrating to v4 again changed the database')

        # 3. Rejected changes leave the database as it was.
        for variant, reason in (('required', 'adds required column Note.pinned without a declared default'),
                                ('removed', 'destructive changes need the explicit designation: drop column Note.body'),
                                ('retyped', 'destructive changes need the explicit designation: '
                                            'change the type of column Note.body')):
            line = run(endpoint, main_db, 'migrate', variant, ok=False)
            expect(line.endswith('migration rejected: ' + reason), 'unexpected reason for ' + variant)
            expect(snapshot(main_db) == after_v4, variant + ' changed the database')

        # 4. Required columns with declared defaults.
        line = run(endpoint, main_db, 'migrate', 'v5')
        expect(line.endswith('applied version 5: add column Note.pinned (existing rows: ["bool",false]); '
                             r'add column Note.kind (existing rows: ["string","it' "'" r's a \"note\" \\ x"])'), 'unexpected v5 result')
        expect(columns(main_db, 'Note') == ['_nyxis_id', 'owner', 'body', 'title', 'pinned', 'kind'],
               'Note.pinned / Note.kind not added')
        expect(sql('''SELECT string_agg("_nyxis_id" || '=' || "pinned"::text || '/' || "kind"::text, ','
                      ORDER BY "_nyxis_id") FROM public."Note";''', main_db)
               == ','.join(n + r'=["bool", false]/["string", "it' "'" r's a \"note\" \\ x"]'
                           for n in ('n1', 'n2', 'n3', 'n4')),
               'existing rows must get exactly the declared defaults')
        after_v5 = snapshot(main_db)
        expect(after_v5[2]['User'] == after_v4[2]['User'] and after_v5[2]['Tag'] == after_v4[2]['Tag'],
               'other tables changed')
        expect(sql('''SELECT string_agg("_nyxis_id" || '=' || "owner"::text || '/' || "body"::text || '/' ||
                             coalesce("title"::text, 'missing'), ',' ORDER BY "_nyxis_id") FROM public."Note";''', main_db)
               == 'n1=["entity", [], "User", "alice"]/["string", "first"]/missing,'
                  'n2=["entity", [], "User", "root"]/["string", "second"]/missing,'
                  'n3=["entity", [], "User", "alice"]/["string", "third"]/missing,'
                  'n4=["entity", [], "User", "alice"]/["string", "fourth"]/["string", "t4"]', 'existing cells changed')
        expect([d for d in after_v5[0] if d.startswith('Note.')] ==
               ['Note.%s:%s:' % (c, t) for c, t in (('_nyxis_id', 'text'), ('owner', 'jsonb'), ('body', 'jsonb'),
                                                   ('title', 'jsonb'), ('pinned', 'jsonb'), ('kind', 'jsonb'))],
               'the database must keep no column default')
        applied = history(main_db)
        expect([h['version'] for h in applied] == [1, 2, 3, 4, 5] and '@default("false") "pinned": Bool'
               in applied[4]['schema'], 'version 5 must record v5 once')
        line = run(endpoint, main_db, 'migrate', 'v5')
        expect(line.endswith('up to date at version 5'), 'migrating to v5 again must change nothing')
        expect(snapshot(main_db) == after_v5, 'migrating to v5 again changed the database')
        observe(endpoint, main_db, 'v5', [
            ('GET', '/notes/n1', 'alice', None, 200, ['body=["string","first"]', 'pinned=["bool",false]', DEFAULT_KIND]),
            ('GET', '/notes/n4', 'root', None, 200, ['title=["string","t4"]', 'pinned=["bool",false]', DEFAULT_KIND]),
            ('POST', '/notes/n5', 'alice', '{"body": "fifth", "pinned": true, "kind": "k5"}', 201, ['ok']),
            ('GET', '/notes/n5', 'alice', None, 200, [OWNER['alice'], 'title=missing', 'pinned=["bool",true]',
                                                      'kind=["string","k5"]']),
            ('GET', '/notes/n5', 'root', None, 200, ['pinned=["bool",true]']),
            ('GET', '/notes/n5', 'bob', None, 403, ['denied']),
            ('GET', '/notes/n2', 'alice', None, 403, ['denied']),
            ('POST', '/notes/x4', 'alice', '{"body": "no pinned"}', 403, ['denied']),
            ('POST', '/notes/x5', None, '{"body": "anonymous", "pinned": false, "kind": "k"}', 403, ['denied']),
        ])
        expect(sql('SELECT string_agg("_nyxis_id", \',\' ORDER BY "_nyxis_id") FROM public."Note";', main_db)
               == 'n1,n2,n3,n4,n5', 'the servers must write exactly the permitted notes')
        expect([h['version'] for h in history(main_db)] == [1, 2, 3, 4, 5], 'a server changed the applied history')
        after_v5 = snapshot(main_db)

        # 5. No applied history: migration is refused; adoption writes version 1 only for the matching sources.
        run(endpoint, legacy_db, 'provision', 'v1')
        sql('''INSERT INTO public."User" ("_nyxis_id", "admin") VALUES ('alice', '["bool", false]');
               INSERT INTO public."Note" ("_nyxis_id", "owner", "body") VALUES
                 ('n1', '["entity", [], "User", "alice"]', '["string", "first"]');''', legacy_db)
        legacy = snapshot(legacy_db)
        expect('_nyxis_applied' not in tables(legacy_db), 'provision must not write applied history')
        run(endpoint, legacy_db, 'migrate', 'v2', ok=False)
        expect(snapshot(legacy_db) == legacy, 'a refused migration changed the database')
        for variant, reason in (('v2', 'missing column "Note".title jsonb'),
                                ('v3', 'missing relation r "Tag"'),
                                ('received', 'missing relation r _nyxis_received')):
            line = run(endpoint, legacy_db, 'adopt', variant, ok=False)
            expect('adoption rejected: the database does not match the sources: ' in line and reason in line,
                   'unexpected reason for adopting %s: %s' % (variant, line))
            expect(snapshot(legacy_db) == legacy, 'a refused adoption (%s) changed the database' % variant)
        expect('_nyxis_adopt' not in sql("SELECT string_agg(nspname, ',') FROM pg_namespace;", legacy_db),
               'the scratch namespace remained')
        # One extra column, then one extra constraint: refused; after removing them, adoption succeeds (a dropped
        # column leaves no live column behind).
        sql('ALTER TABLE public."Note" ADD COLUMN "extra" jsonb;', legacy_db)
        extra = snapshot(legacy_db)
        line = run(endpoint, legacy_db, 'adopt', 'v1', ok=False)
        expect(line.endswith('unexpected column "Note".extra jsonb collate= generated= identity= default='),
               'unexpected reason for an extra column: ' + line)
        expect(snapshot(legacy_db) == extra, 'a refused adoption (extra column) changed the database')
        sql('ALTER TABLE public."Note" DROP COLUMN "extra"; '
            'ALTER TABLE public."Note" ADD CONSTRAINT "Note_body_key" UNIQUE ("body");', legacy_db)
        unique = snapshot(legacy_db)
        line = run(endpoint, legacy_db, 'adopt', 'v1', ok=False)
        expect('unexpected ' in line and '"Note_body_key"' in line, 'unexpected reason for an extra constraint: ' + line)
        expect(snapshot(legacy_db) == unique, 'a refused adoption (extra constraint) changed the database')
        sql('ALTER TABLE public."Note" DROP CONSTRAINT "Note_body_key"; '
            'CREATE FUNCTION public.nyxis_test_noop() RETURNS trigger LANGUAGE plpgsql AS $f$BEGIN RETURN NEW; END$f$; '
            'CREATE TRIGGER "noop" BEFORE INSERT ON public."Note" FOR EACH ROW '
            'EXECUTE FUNCTION public.nyxis_test_noop();', legacy_db)
        line = run(endpoint, legacy_db, 'adopt', 'v1', ok=False)
        expect(line.endswith('unexpected trigger "Note" noop'), 'unexpected reason for an extra trigger: ' + line)
        sql('DROP TRIGGER "noop" ON public."Note"; DROP FUNCTION public.nyxis_test_noop(); '
            'ALTER TABLE public."Note" ENABLE ROW LEVEL SECURITY;', legacy_db)
        line = run(endpoint, legacy_db, 'adopt', 'v1', ok=False)
        expect('unexpected relation r "Note" persistence=p rls=true' in line,
               'unexpected reason for row-level security: ' + line)
        sql('ALTER TABLE public."Note" DISABLE ROW LEVEL SECURITY;', legacy_db)
        expect(snapshot(legacy_db) == legacy, 'the test could not restore the provisioned layout')
        line = run(endpoint, legacy_db, 'adopt', 'v1')
        expect(line.endswith('adopted as version 1'), 'unexpected adoption result')
        applied = history(legacy_db)
        expect([h['version'] for h in applied] == [1] and applied[0]['schema'] == main_history_v1['schema'] and
               applied[0]['policies'] == main_history_v1['policies'], 'adoption must record the named sources as version 1')
        adopted = snapshot(legacy_db)
        expect([d for d in adopted[0] if not d.startswith('_nyxis_applied.')] == legacy[0] and
               [c for c in adopted[1] if not c.startswith('_nyxis_applied')] == legacy[1] and
               {t: r for t, r in adopted[2].items() if t != '_nyxis_applied'} == legacy[2],
               'adoption changed a table or a row')
        expect(tables(legacy_db) == ['Note', 'User', '_nyxis_applied', '_nyxis_outbox'], 'adoption created a table')
        run(endpoint, legacy_db, 'adopt', 'v1', ok=False)
        expect(snapshot(legacy_db) == adopted, 'adopting twice changed the database')
        line = run(endpoint, legacy_db, 'migrate', 'v2')
        expect(line.endswith('applied version 2: add column Note.title'), 'an adopted database must migrate')
        expect([h['version'] for h in history(legacy_db)] == [1, 2], 'unexpected history after adoption and migration')
        observe(endpoint, legacy_db, 'v2', [
            ('GET', '/notes/n1', 'alice', None, 200, [OWNER['alice'], 'body=["string","first"]', 'title=missing']),
            ('GET', '/notes/n1', 'root', None, 403, ['denied']),
            ('POST', '/notes/n2', 'alice', '{"body": "adopted", "title": "t"}', 201, ['ok']),
            ('GET', '/notes/n2', 'alice', None, 200, ['title=["string","t"]']),
        ])
        line = run(endpoint, main_db, 'adopt', 'v5', ok=False)
        expect(line.endswith('the database already has applied sources'), 'adopting an initialized database: ' + line)
        expect(snapshot(main_db) == after_v5, 'adopting an initialized database changed it')

        # Foreign keys, their indexes and the reserved table of processed notifications compare equal too.
        run(endpoint, linked_db, 'provision', 'linked')
        run(endpoint, received_db, 'provision', 'received')
        line = run(endpoint, received_db, 'adopt', 'v4', ok=False)
        expect('unexpected relation r _nyxis_received' in line and 'missing' not in line, 'unexpected reason for v4 over received: ' + line)
        line = run(endpoint, received_db, 'adopt', 'received')
        expect(line.endswith('adopted as version 1'), 'adopting received failed')
        sql('ALTER TABLE public."Link" DROP CONSTRAINT "Link_note_fkey";', linked_db)
        dropped = snapshot(linked_db)
        line = run(endpoint, linked_db, 'adopt', 'linked', ok=False)
        expect('missing constraint "Link" "Link_note_fkey" f FOREIGN KEY' in line, 'unexpected reason for a missing key: ' + line)
        expect(snapshot(linked_db) == dropped, 'a refused adoption (missing key) changed the database')
        sql('ALTER TABLE public."Link" ADD CONSTRAINT "Link_note_fkey" FOREIGN KEY ("_nyxis_ref_note") '
            'REFERENCES public."Note" ("_nyxis_id") ON DELETE RESTRICT;', linked_db)
        line = run(endpoint, linked_db, 'adopt', 'linked')
        expect(line.endswith('adopted as version 1') and [h['version'] for h in history(linked_db)] == [1],
               'adopting linked failed')

        # A change another session commits while the adoption waits for its table lock is described: the adoption reads
        # the names of the tables before its transaction, locks them first, and its snapshot is taken after the lock.
        raced_db = PREFIX + '_m'
        sql('CREATE DATABASE "%s";' % raced_db)
        created.append(raced_db)
        run(endpoint, raced_db, 'provision', 'v1')
        raced = snapshot(raced_db)

        def adopt_behind(statement):
            """`adopt v1` started while another session's open transaction has run `statement` on the application
            tables; once the adoption's lock request waits, that transaction commits. The adoption's last line."""
            holder = hold(raced_db, statement)
            pending = start(endpoint, raced_db, 'adopt', 'v1')
            try:
                wait_for(lambda: len(waiting(raced_db)) == 1, 'the adoption did not wait for its table lock')
                blocked = waiting(raced_db)[0]
                expect(blocked.startswith('LOCK TABLE public."Note", ') and blocked.endswith(' IN SHARE ROW EXCLUSIVE MODE'),
                       'the adoption waits elsewhere: %r' % blocked)
            except BaseException:
                pending[0].kill()
                pending[0].communicate()
                raise
            finally:
                release(holder)
            return run(endpoint, raced_db, 'adopt', 'v1', ok=False, process=pending)

        line = adopt_behind('ALTER TABLE public."Note" ADD COLUMN "extra" jsonb;')
        expect('adoption rejected: the database does not match the sources: ' in line and
               'unexpected column "Note".extra jsonb' in line,
               'an adoption must describe a column committed while it waited for its lock: ' + line)
        expect('_nyxis_applied' not in tables(raced_db), 'a refused adoption (column committed under it) recorded history')
        line = adopt_behind('ALTER TABLE public."Note" ADD COLUMN "extra2" jsonb; '
                            'CREATE TABLE public."Extra" ("_nyxis_id" text PRIMARY KEY);')
        expect(line.endswith('adoption stopped: the tables changed while the adoption was being prepared (run it again)'),
               'an adoption must stop when the tables changed under it: ' + line)
        expect(tables(raced_db) == ['Extra', 'Note', 'User', '_nyxis_outbox'],
               'a stopped adoption (table committed under it) changed the tables: %s' % tables(raced_db))
        expect('_nyxis_adopt' not in sql("SELECT string_agg(nspname, ',') FROM pg_namespace;", raced_db),
               'a stopped adoption left its scratch namespace')
        sql('ALTER TABLE public."Note" DROP COLUMN "extra"; ALTER TABLE public."Note" DROP COLUMN "extra2"; '
            'DROP TABLE public."Extra";', raced_db)
        expect(snapshot(raced_db) == raced, 'the test could not restore the provisioned layout')
        line = run(endpoint, raced_db, 'adopt', 'v1')
        expect(line.endswith('adopted as version 1') and [h['version'] for h in history(raced_db)] == [1],
               'adopting after the changes were removed failed')
        # A database that already has applied sources is refused by the read before the transaction, which takes no
        # table lock: the refusal does not wait for a conflicting lock on an application table.
        holder = hold(raced_db, 'LOCK TABLE public."Note" IN ACCESS EXCLUSIVE MODE;')
        try:
            pending = start(endpoint, raced_db, 'adopt', 'v1')
            try:
                wait_for(lambda: pending[0].poll() is not None or waiting(raced_db) != [],
                         'the refusal of an adoption did not end')
                expect(waiting(raced_db) == [], 'the refusal of an adoption waited for a lock')
            except BaseException:
                pending[0].kill()
                pending[0].communicate()
                raise
            line = run(endpoint, raced_db, 'adopt', 'v1', ok=False, process=pending)
            expect(line.endswith('the database already has applied sources'),
                   'adopting a database with applied sources behind a lock: ' + line)
        finally:
            release(holder)

        # 6. Destructive changes (main_db is at v5 with the notes n1-n5 and the tag t1).
        expect(snapshot(main_db) == after_v5, 'main_db changed since v5')
        for version, shown in (
                ('v5', 'up to date at version 5'),
                ('v6', 'from version 5: additive: add table Memo | destructive: drop column Note.kind'),
                ('v9', 'from version 5: additive: add table Memo | destructive: make column Note.title required; '
                       'change the type of column Note.pinned; drop column Note.kind; add uniqueness Tag(label)'),
                ('v10', 'from version 5: additive: add table Memo | destructive: drop table Tag; '
                        'make column Note.title required; change the type of column Note.pinned; drop column Note.kind'),
                ('reference', 'from version 5: rejected: changes a referential-integrity declaration of an existing table')):
            line = run(endpoint, main_db, 'review', version)
            expect(line == 'check-migrate: review %s: %s' % (version, shown), 'unexpected review of %s: %s' % (version, line))
            expect(snapshot(main_db) == after_v5, 'reviewing %s changed the database' % version)

        def designation_required(version, shown):
            current = snapshot(main_db)
            line = run(endpoint, main_db, 'migrate', version, ok=False)
            expect(line.endswith('migration rejected: destructive changes need the explicit designation: ' + shown),
                   'unexpected rejection of %s: %s' % (version, line))
            expect(snapshot(main_db) == current, 'a rejected %s changed the database' % version)

        designation_required('v6', 'drop column Note.kind')
        # Stopped mid-way: the migration's transaction creates Memo and then waits for the lock on Note held here; the
        # process is killed, the lock released, and the database must be exactly as before.
        holder = hold(main_db, 'LOCK TABLE public."Note" IN ACCESS SHARE MODE;')
        try:
            child, _ = start(endpoint, main_db, 'migrate', 'v6', '--destructive')
            wait_for(lambda: len(waiting(main_db)) == 1, 'the v6 migration did not wait for the lock')
            expect(waiting(main_db)[0].startswith('ALTER TABLE "public"."Note" DROP COLUMN'),
                   'the v6 migration waits elsewhere: %r' % waiting(main_db))
            child.kill()
            child.communicate(timeout=30)
            expect(child.returncode != 0, 'the stopped migration exited normally')
        finally:
            release(holder)
        wait_for(lambda: sessions(main_db) == 0, "the stopped migration's session did not end")
        expect(snapshot(main_db) == after_v5 and 'Memo' not in tables(main_db),
               'a migration stopped mid-way changed the database')
        expect([h['version'] for h in history(main_db)] == [1, 2, 3, 4, 5], 'a stopped migration was recorded')
        line = run(endpoint, main_db, 'migrate', 'v6', extra=('--destructive',))
        expect(line.endswith('applied version 6: add table Memo; drop column Note.kind'), 'unexpected v6 result: ' + line)
        expect(columns(main_db, 'Note') == ['_nyxis_id', 'owner', 'body', 'title', 'pinned'] and 'Memo' in tables(main_db),
               'v6 did not drop Note.kind and add Memo')
        expect(sql('''SELECT string_agg("_nyxis_id" || '=' || "body"::text || '/' || "pinned"::text, ','
                      ORDER BY "_nyxis_id") FROM public."Note";''', main_db)
               == 'n1=["string", "first"]/["bool", false],n2=["string", "second"]/["bool", false],'
                  'n3=["string", "third"]/["bool", false],n4=["string", "fourth"]/["bool", false],'
                  'n5=["string", "fifth"]/["bool", true]', 'v6 changed other cells')
        after_v6 = snapshot(main_db)
        line = run(endpoint, main_db, 'migrate', 'v6', extra=('--destructive',))
        expect(line.endswith('up to date at version 6') and snapshot(main_db) == after_v6,
               'running the applied destructive migration again changed the database')

        def fails_then_applies(version, shown, failure, fix):
            designation_required(version, shown)
            current = snapshot(main_db)
            line = run(endpoint, main_db, 'migrate', version, ok=False, extra=('--destructive',))
            expect(line.endswith(failure), 'unexpected failure of %s: %s' % (version, line))
            expect(snapshot(main_db) == current, 'a failed %s changed the database' % version)
            sql(fix, main_db)
            line = run(endpoint, main_db, 'migrate', version, extra=('--destructive',))
            expect(line.endswith('applied version %s: %s' % (version[1:], shown)), 'unexpected %s result: %s' % (version, line))

        row_failed = 'migration failed: an existing row of Note does not satisfy the new sources'
        statement_failed = ('migration failed: a statement of the migration failed '
                            '(the existing rows may not satisfy the new sources)')
        fails_then_applies('v7', 'make column Note.title required', row_failed,
                           '''UPDATE public."Note" SET "title" = '["string", "filled"]' WHERE "title" IS NULL;''')
        fails_then_applies('v8', 'change the type of column Note.pinned', row_failed,
                           '''UPDATE public."Note" SET "pinned" = CASE WHEN "pinned" = '["bool", true]'
                                  THEN '["int", "1"]'::jsonb ELSE '["int", "0"]'::jsonb END;''')
        sql('''INSERT INTO public."Tag" ("_nyxis_id", "note", "label") VALUES
                 ('t2', '["entity", [], "Note", "n4"]', '["string", "mine"]');''', main_db)
        fails_then_applies('v9', 'add uniqueness Tag(label)', statement_failed,
                           '''DELETE FROM public."Tag" WHERE "_nyxis_id" = 't2';''')
        expect('Tag_label_key:UNIQUE (label)' in snapshot(main_db)[1], 'v9 did not add the uniqueness')
        expect(sql('''SELECT string_agg("_nyxis_id" || '=' || "title"::text || '/' || "pinned"::text, ','
                      ORDER BY "_nyxis_id") FROM public."Note";''', main_db)
               == 'n1=["string", "filled"]/["int", "0"],n2=["string", "filled"]/["int", "0"],'
                  'n3=["string", "filled"]/["int", "0"],n4=["string", "t4"]/["int", "0"],'
                  'n5=["string", "filled"]/["int", "1"]', 'the destructive migrations changed cells')

        # Two migrations to v10 started together (both wait for the lock on the applied history held here).
        designation_required('v10', 'drop table Tag')
        holder = hold(main_db, 'LOCK TABLE public."_nyxis_applied" IN ACCESS EXCLUSIVE MODE;')
        try:
            pair = [start(endpoint, main_db, 'migrate', 'v10', '--destructive') for _ in range(2)]
            wait_for(lambda: len(waiting(main_db)) == 2, 'the two v10 migrations did not both wait')
        finally:
            release(holder)
        lines = sorted(run(endpoint, main_db, 'migrate', 'v10', process=p) for p in pair)
        expect(lines == ['check-migrate: migrate v10: applied version 10: drop table Tag',
                         'check-migrate: migrate v10: up to date at version 10'], 'concurrent v10: %r' % lines)
        expect([h['version'] for h in history(main_db)] == list(range(1, 11)), 'each version must be recorded once')
        expect(tables(main_db) == ['Memo', 'Note', 'User', '_nyxis_applied', '_nyxis_outbox'], 'v10 did not drop Tag')
        after_v10 = snapshot(main_db)
        line = run(endpoint, main_db, 'migrate', 'v10', extra=('--destructive',))
        expect(line.endswith('up to date at version 10') and snapshot(main_db) == after_v10,
               'running v10 again changed the database')
        observe(endpoint, main_db, 'v10', [
            ('GET', '/notes/n1', 'alice', None, 200, [OWNER['alice'], 'body=["string","first"]',
                                                      'title=["string","filled"]', 'pinned=["int","0"]', 'kind=missing']),
            ('GET', '/notes/n5', 'root', None, 200, ['pinned=["int","1"]']),
            ('GET', '/notes/n1', 'bob', None, 403, ['denied']),
            ('GET', '/notes/n1', None, None, 403, ['denied']),
        ])

        # A row committed while the migration waits for its table lock is read by the row check: the migration takes
        # every table lock before its first read, so its snapshot is taken after them (a fresh database at v6 without
        # rows, so that only the late row violates v7, which makes Note.title required).
        early_db = PREFIX + '_j'
        sql('CREATE DATABASE "%s";' % early_db)
        created.append(early_db)
        run(endpoint, early_db, 'init', 'v1')
        for version in ('v2', 'v3', 'v4', 'v5'):
            run(endpoint, early_db, 'migrate', version)
        run(endpoint, early_db, 'migrate', 'v6', extra=('--destructive',))
        expect([h['version'] for h in history(early_db)] == [1, 2, 3, 4, 5, 6], 'the early-lock database must be at v6')
        holder = hold(early_db, '''INSERT INTO public."Note" ("_nyxis_id", "owner", "body", "pinned") VALUES
                                 ('late', '["entity", [], "User", "alice"]', '["string", "late"]', '["bool", false]');''')
        pending = start(endpoint, early_db, 'migrate', 'v7', '--destructive')
        try:
            wait_for(lambda: len(waiting(early_db)) == 1, 'the v7 migration did not wait for the table lock')
            expect(waiting(early_db)[0].startswith('LOCK TABLE "public"."Note" IN SHARE MODE'),
                   'the v7 migration waits elsewhere: %r' % waiting(early_db))
        except BaseException:
            pending[0].kill()
            pending[0].communicate()
            raise
        finally:
            release(holder)
        line = run(endpoint, early_db, 'migrate', 'v7', ok=False, process=pending)
        expect(line.endswith('migration failed: an existing row of Note does not satisfy the new sources'),
               'the v7 migration did not read the row committed while it waited: ' + line)
        expect([h['version'] for h in history(early_db)] == [1, 2, 3, 4, 5, 6] and
               sql('SELECT string_agg("_nyxis_id", \',\') FROM public."Note";', early_db) == 'late',
               'the rejected v7 migration changed the database')

        # 7. A server serves only the applied sources.
        refused(endpoint, main_db, 'v9', 'latest applied sources (version 10) are not this server')
        served_db, bare_db = PREFIX + '_f', PREFIX + '_g'
        for name in (served_db, bare_db):
            sql('CREATE DATABASE "%s";' % name)
            created.append(name)
        run(endpoint, served_db, 'init', 'v1')
        sql('''INSERT INTO public."User" ("_nyxis_id", "admin") VALUES
                 ('alice', '["bool", false]'), ('root', '["bool", true]'), ('bob', '["bool", false]');
               INSERT INTO public."Note" ("_nyxis_id", "owner", "body") VALUES
                 ('n1', '["entity", [], "User", "alice"]', '["string", "first"]');''', served_db)
        refused(endpoint, served_db, 'v2', 'latest applied sources (version 1) are not this server')
        run(endpoint, served_db, 'migrate', 'v2')
        run(endpoint, served_db, 'migrate', 'v3')
        refused(endpoint, served_db, 'v1', 'latest applied sources (version 3) are not this server')
        refused(endpoint, served_db, 'v4', 'latest applied sources (version 3) are not this server')
        run(endpoint, bare_db, 'provision', 'v1')
        refused(endpoint, bare_db, 'v1', 'the database has no applied sources')

        with running(endpoint, served_db, 'v3') as port:
            got = request(port, 'GET', '/notes/n1', 'alice')
            expect(got[0] == 200 and 'body=["string","first"]' in got[1].split('\n'), 'v3 server before v4: %r' % (got,))
            expect(request(port, 'GET', '/tags/t1', 'root') == (403, 'denied'), 'v3 denies tags to the administrator')
            opened = database_sessions(served_db)
            expect(request(port, 'GET', '/notes/n1', 'bob') == (403, 'denied'), 'v3 server denies bob')
            expect(database_sessions(served_db) > opened, 'positive control: a request must open a database session')
            run(endpoint, served_db, 'migrate', 'v4')
            after_v4 = snapshot(served_db), history(served_db)
            expect([h['version'] for h in after_v4[1]] == [1, 2, 3, 4], 'v4 must be applied under the running server')
            changed = (503, 'applied sources changed')
            got = request(port, 'GET', '/notes/n1', 'alice')
            expect(got == changed, 'the first request after v4: %r' % (got,))
            quiet = database_sessions(served_db)
            for method, path, user, body in [
                    ('GET', '/notes/n1', 'alice', None), ('GET', '/tags/t1', 'root', None),
                    ('POST', '/notes/n9', 'alice', '{"body": "late", "title": "late"}'),
                    ('POST', '/notes/n1', 'alice', '{"body": "again"}'), ('GET', '/notes/n1', None, None),
                    ('GET', '/nope', 'bob', None)]:
                got = request(port, method, path, user, body)
                expect(got == changed, 'after v4: %s %s as %s: %r' % (method, path, user or 'anonymous', got))
            guarded_wire = wire(port, 'GET', '/notes/n1', 'alice')
            expect(guarded_wire[:2] == changed, 'the guarded server on the wire: %r' % (guarded_wire,))
            expect(any(k == 'content-type' for k, _ in guarded_wire[2]), 'the guarded 503 has a content type: %r' % (guarded_wire,))
            expect(request(port, 'GET', '/health') == (200, 'ok'), 'GET /health after v4')
            expect(database_sessions(served_db) == quiet, 'a request after v4 opened a database session')
            expect((snapshot(served_db), history(served_db)) == after_v4, 'a request after v4 changed the database')
        print('check-migrate: the running v3 server answered the fixed 503 after v4 was applied')
        refused(endpoint, served_db, 'v3', 'latest applied sources (version 4) are not this server')
        observe(endpoint, served_db, 'v4', [
            ('GET', '/notes/n1', 'root', None, 200, [OWNER['alice'], 'body=["string","first"]']),
            ('GET', '/notes/n1', 'bob', None, 403, ['denied']),
        ])

        # Each transaction checks the applied version itself, before any other statement. `serve-unguarded` is the same
        # server without the per-request layer of the guard, so a request reaches its transaction the way one does
        # whose own check finished just before a migration committed.
        pinned_db, overlap_db = PREFIX + '_k', PREFIX + '_l'
        for name in (pinned_db, overlap_db):
            sql('CREATE DATABASE "%s";' % name)
            created.append(name)
            run(endpoint, name, 'init', 'v1')
            sql('''INSERT INTO public."User" ("_nyxis_id", "admin") VALUES
                     ('alice', '["bool", false]'), ('root', '["bool", true]'), ('bob', '["bool", false]');''', name)
        for version in ('v2', 'v3'):
            run(endpoint, pinned_db, 'migrate', version)
        with running(endpoint, pinned_db, 'v3', mode='serve-unguarded') as port:
            got = request(port, 'POST', '/notes/p1', 'alice', '{"body": "before", "title": "before"}')
            expect(got == (201, 'ok'), 'positive control: the unguarded v3 server must write before v4: %r' % (got,))
            got = request(port, 'GET', '/notes/p1', 'alice')
            expect(got[0] == 200 and 'body=["string","before"]' in got[1].split('\n'), 'unguarded v3 read: %r' % (got,))
            run(endpoint, pinned_db, 'migrate', 'v4')
            after_v4 = snapshot(pinned_db), history(pinned_db)
            expect([h['version'] for h in after_v4[1]] == [1, 2, 3, 4], 'v4 must be applied under the unguarded server')
            changed = (503, 'applied sources changed')
            for method, path, user, body in [
                    ('POST', '/notes/p2', 'alice', '{"body": "late", "title": "late"}'),
                    ('GET', '/notes/p1', 'alice', None), ('GET', '/tags/t1', 'root', None),
                    ('POST', '/notes/p1', 'alice', '{"body": "again"}'), ('GET', '/notes/p1', None, None),
                    ('GET', '/fixed', None, None), ('GET', '/nope', 'bob', None)]:
                got = request(port, method, path, user, body)
                expect(got == changed, 'unguarded, after v4: %s %s as %s: %r' % (method, path, user or 'anonymous', got))
            stopped_wire = wire(port, 'GET', '/notes/p1', 'alice')
            expect(stopped_wire == guarded_wire,
                   'the request stopped by the pin differs on the wire from the guarded server\'s answer: %r vs %r'
                   % (stopped_wire, guarded_wire))
            expect(request(port, 'GET', '/health') == (200, 'ok'), 'GET /health of the unguarded server after v4')
            expect((snapshot(pinned_db), history(pinned_db)) == after_v4,
                   'a transaction after v4 changed the database')
        print('check-migrate: the transactions of a v3 server without the per-request check stopped after v4 was applied')

        for version in ('v2', 'v3', 'v4', 'v5'):
            run(endpoint, overlap_db, 'migrate', version)
        run(endpoint, overlap_db, 'migrate', 'v6', extra=('--destructive',))
        with running(endpoint, overlap_db, 'v6', mode='serve-unguarded') as port:
            got = request(port, 'POST', '/notes/o1', 'alice', '{"body": "titled", "title": "t", "pinned": false}')
            expect(got == (201, 'ok'), 'positive control: the unguarded v6 server must write: %r' % (got,))
            # The request passes its version check and then waits for the lock on User, inside its transaction.
            holder = hold(overlap_db, 'LOCK TABLE public."User" IN ACCESS EXCLUSIVE MODE;')
            answer, pending = {}, None
            sender = threading.Thread(target=lambda: answer.update(
                got=request(port, 'POST', '/notes/o2', 'alice', '{"body": "untitled", "pinned": false}')))
            sender.start()
            try:
                wait_for(lambda: len(waiting(overlap_db)) == 1, 'the request did not wait inside its transaction')
                pending = start(endpoint, overlap_db, 'migrate', 'v7', '--destructive')
                wait_for(lambda: pending[0].poll() is not None or len(waiting(overlap_db)) == 2,
                         'the v7 migration neither ended nor waited')
            except BaseException:
                if pending is not None:
                    pending[0].kill()
                    pending[0].communicate()
                raise
            finally:
                release(holder)
                sender.join(60)
            try:
                pending[0].communicate(timeout=120)
            except subprocess.TimeoutExpired:
                pending[0].kill()
                pending[0].communicate()
                raise
            migrated = pending[0].returncode == 0
            written = sql('SELECT count(*) FROM public."Note" WHERE "_nyxis_id" = \'o2\';', overlap_db) == '1'
            expect('got' in answer and written == (answer['got'] == (201, 'ok')),
                   'the overlapping request: %r, written %r' % (answer.get('got'), written))
            unavailable = (503, 'backend unavailable')
            expect(written or answer['got'] == unavailable, 'the overlapping request: %r' % (answer['got'],))
            expect([h['version'] for h in history(overlap_db)] == [1, 2, 3, 4, 5, 6] + ([7] if migrated else []),
                   'the history after the overlapping v7 migration (exit %d)' % pending[0].returncode)
            expect(not (migrated and written), 'a note without a title was committed into the migrated table')
        print('check-migrate: a request inside its transaction while v7 was applied: request %d, migration %s'
              % (answer['got'][0], 'applied' if migrated else 'failed'))

        # 8. Backup and restore with PostgreSQL's own tools (nyxis has no command for them).
        backed_db, restored_db = PREFIX + '_h', PREFIX + '_i'
        sql('CREATE DATABASE "%s";' % backed_db)
        created.append(backed_db)
        run(endpoint, backed_db, 'init', 'v1')
        sql('''INSERT INTO public."User" ("_nyxis_id", "admin") VALUES
                 ('alice', '["bool", false]'), ('root', '["bool", true]'), ('bob', '["bool", false]');
               INSERT INTO public."Note" ("_nyxis_id", "owner", "body") VALUES
                 ('n1', '["entity", [], "User", "alice"]', '["string", "first"]'),
                 ('n2', '["entity", [], "User", "root"]', '["string", "second"]');''', backed_db)
        for version in ('v2', 'v3', 'v4', 'v5'):
            run(endpoint, backed_db, 'migrate', version)
        observe(endpoint, backed_db, 'v5', [
            ('POST', '/notes/n3', 'alice', '{"body": "third", "pinned": true, "kind": "k3"}', 201, ['ok'])])
        at_backup = snapshot(backed_db), history(backed_db)
        expect([h['version'] for h in at_backup[1]] == [1, 2, 3, 4, 5], 'the backed-up database must be at version 5')
        dump = docker_tool([*BACKUP, '-U', 'postgres', '-d', backed_db])
        expect(len(dump) > 0 and (snapshot(backed_db), history(backed_db)) == at_backup, 'pg_dump changed the database')
        # After the backup: a destructive migration (v6 drops Note.kind) and a write by the v6 server.
        line = run(endpoint, backed_db, 'migrate', 'v6', extra=('--destructive',))
        expect(line.endswith('applied version 6: add table Memo; drop column Note.kind'), 'unexpected v6 result: ' + line)
        observe(endpoint, backed_db, 'v6', [
            ('POST', '/notes/n7', 'alice', '{"body": "after the backup", "pinned": false}', 201, ['ok']),
            ('GET', '/notes/n7', 'alice', None, 200, ['body=["string","after the backup"]', 'kind=missing']),
            ('GET', '/notes/n3', 'alice', None, 200, ['kind=missing'])])
        expect(sql('SELECT string_agg("_nyxis_id", \',\' ORDER BY "_nyxis_id") FROM public."Note";', backed_db)
               == 'n1,n2,n3,n7', 'the v6 server must have written n7')
        # Restore into another database (created from template0, as a restore target should be).
        docker_tool([*RESTORE_TARGET, '-U', 'postgres', restored_db])
        created.append(restored_db)
        docker_tool([*RESTORE, '-U', 'postgres', '-d', restored_db], dump)
        restored = snapshot(restored_db), history(restored_db)
        expect(restored == at_backup, 'the restored database differs from the database at the backup')
        expect([h['version'] for h in restored[1]] == [1, 2, 3, 4, 5] and 'Memo' not in tables(restored_db) and
               'kind' in columns(restored_db, 'Note'), 'the restore must undo the v6 migration and its record')
        refused(endpoint, restored_db, 'v6', 'latest applied sources (version 5) are not this server')
        observe(endpoint, restored_db, 'v5', [
            ('GET', '/notes/n1', 'alice', None, 200, [OWNER['alice'], 'body=["string","first"]', 'pinned=["bool",false]',
                                                      DEFAULT_KIND]),
            ('GET', '/notes/n3', 'alice', None, 200, ['body=["string","third"]', 'pinned=["bool",true]',
                                                      'kind=["string","k3"]']),
            ('GET', '/notes/n2', 'root', None, 200, [OWNER['root'], 'body=["string","second"]']),
            ('GET', '/notes/n2', 'alice', None, 403, ['denied']),
            ('GET', '/notes/n1', 'bob', None, 403, ['denied']),
            ('GET', '/notes/n1', None, None, 403, ['denied']),
            ('GET', '/notes/n7', 'root', None, 404, ['notFound']),
            ('POST', '/notes/n8', 'alice', '{"body": "restored", "pinned": false, "kind": "k8"}', 201, ['ok']),
            ('POST', '/notes/x6', 'alice', '{"body": "no pinned"}', 403, ['denied']),
            ('GET', '/notes/n8', 'alice', None, 200, ['kind=["string","k8"]'])])
        expect(sql('SELECT string_agg("_nyxis_id", \',\' ORDER BY "_nyxis_id") FROM public."Note";', restored_db)
               == 'n1,n2,n3,n8', 'the restored database must hold no write after the backup')
        expect(history(restored_db) == at_backup[1], 'the v5 server changed the restored history')
        # The migrated database itself is untouched by the restore: still version 6 with n7.
        expect([h['version'] for h in history(backed_db)] == [1, 2, 3, 4, 5, 6], 'the restore changed the migrated database')
        refused(endpoint, backed_db, 'v5', 'latest applied sources (version 6) are not this server')
        print('check-migrate: the restored backup serves version 5 and refuses the version 6 server')
    finally:
        for name in created:
            sql('DROP DATABASE "%s" WITH (FORCE);' % name)
        shutil.rmtree(SOURCES, ignore_errors=True)
    print('check-migrate: %d checks passed' % checks)


if __name__ == '__main__':
    main()
