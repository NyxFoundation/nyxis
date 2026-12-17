#!/usr/bin/env python3
"""Checks docs/operations.md against the code and the integration tests.

Run after `lake build` (the Lean identifiers are resolved with `lake env lean`): `python3 -B scripts/check-operations-doc.py`.

1. The six parts are there: initialization versus migration, the update procedure in order (stop, back up, review,
   migrate, start), going back after a migration (restore and start the previous version; later writes are lost; the
   code alone does not take the database back), destructive changes, monitoring (the readiness route with every class
   of `Log.Readiness`, and every line of `Log.Event` as `Nyxis/Internal/Log.lean` writes it), and the distinction of
   guarantees (the theorem, the integration tests, the trusted assumptions, the operator's part, and what is not
   guaranteed: payments, delivery and order, availability, migration without a stop).
2. The commands in the document's shell blocks are exactly the commands that scripts/check-migrate.py runs for
   initialization, review, migration, adoption, backup and restore: the `nyxisMigrate` modes (and `--destructive`),
   and the programs and options of `pg_dump`, `createdb` and `pg_restore` (connection and file options aside).
3. Every path in backquotes exists, every Lean identifier in backquotes resolves in an environment importing every
   module of Nyxis (a module name or a name under any namespace prefix of Nyxis), and every lower-case word with `_`
   in backquotes appears in the Lean sources or in scripts/.
"""
import importlib.util
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
DOC = ROOT / 'docs/operations.md'
failures = []
checks = 0


def expect(condition, what):
    global checks
    checks += 1
    if not condition:
        failures.append(what)


def sections(text):
    """`## ` sections: heading → body."""
    parts = re.split(r'^## ', text, flags=re.M)[1:]
    return {p.split('\n', 1)[0].strip(): p.split('\n', 1)[1] if '\n' in p else '' for p in parts}


def section(found, prefix):
    names = [name for name in found if name.startswith(prefix)]
    expect(len(names) == 1, 'exactly one section starting with %r (found %r)' % (prefix, names))
    return found[names[0]] if names else ''


def in_order(text, words, what):
    positions = [text.find(w) for w in words]
    expect(all(p >= 0 for p in positions) and positions == sorted(positions),
           '%s: %r must appear in this order (positions %r)' % (what, words, positions))


def check_parts(text):
    found = sections(text)
    first = section(found, '1. Initialization and migration')
    for word in ('**Initialization**', '**Migration**', '**Adoption**', 'new, empty database only',
                 'existing database only', 'one transaction', 'declared'):
        expect(word in first, 'initialization versus migration: missing %r' % word)
    update = section(found, '2. Updating')
    in_order(update, ['**Stop the servers.**', '**Take a backup**', '**Review the difference**', '**Migrate**',
                      '**Start the new version.**'], 'the update procedure')
    back = section(found, '3. When a problem is found after a migration')
    for word in ('Restore the backup', 'start the previous version', '**Writes after the backup are lost.**',
                 '**Going back to the previous code does not take the database back.**'):
        expect(word in back, 'after a migration: missing %r' % word)
    destructive = section(found, '4. Destructive changes')
    for word in ('`--destructive`', 'never deletes a row or makes up a value', 'rolled back', 'two migrations'):
        expect(word in destructive, 'destructive changes: missing %r' % word)
    monitoring = section(found, '5. Monitoring')
    log = (ROOT / 'Nyxis/Internal/Log.lean').read_text()
    readiness = re.search(r'def Readiness\.label.*?\n\n', log, re.S).group(0)
    labels = re.findall(r'=> "([^"]+)"', readiness)
    expect(len(labels) == 3, 'the readiness classes of Log.lean: %r' % labels)
    expect('`GET /health/ready`' in monitoring and '`GET /health`' in monitoring, 'monitoring: the two routes')
    for label in labels:
        expect('`%s`' % label in monitoring, 'monitoring: the readiness class %r' % label)
    line = re.search(r'def Event\.line.*?\n\n', log, re.S).group(0)
    prefixes = [re.split(r'\{', s)[0].rstrip() for s in re.findall(r's?!?"(nyxis [^"]*)"', line)]
    expect(len(prefixes) == line.count('\n  | .'), 'every case of Event.line writes a fixed nyxis line: %r' % prefixes)
    table = [row for row in monitoring.splitlines() if row.startswith('| `nyxis ')]
    for prefix in prefixes:
        expect(any(row.startswith('| `' + prefix) for row in table), 'monitoring: the log line %r' % prefix)
    expect(len(table) == len(prefixes), 'monitoring: the table has %d log lines, Log.lean %d' % (len(table), len(prefixes)))
    guarantees = section(found, '6. What is guaranteed')
    in_order(guarantees, ['**What the theorem states.**', '**What integration tests check about the connection code.**',
                          '**Trusted assumptions.**', '**Your responsibilities as the operator**', '**Not guaranteed.**'],
             'the distinction of guarantees')
    not_guaranteed = guarantees.split('**Not guaranteed.**', 1)[-1]
    for word in ('payments', 'delivered', 'order', 'availability', 'migration without a stop'):
        expect(word in not_guaranteed, 'not guaranteed: missing %r' % word)


CONNECTION_OPTIONS = ('--host', '--port', '--username', '--dbname', '--maintenance-db', '--file')


def form(argv):
    """The comparable form of a command: the program, then the `nyxisMigrate` mode or nothing, then the options other
    than connection and file options (operands, such as files and database names, aside)."""
    if argv[:2] == ['lake', 'exe']:
        argv = argv[2:]
    program = Path(argv[0]).name
    rest = argv[1:]
    mode = (rest[0],) if program == 'nyxisMigrate' and rest else ()
    options = sorted(a for a in rest if a.startswith('--') and not a.startswith(CONNECTION_OPTIONS))
    return (program, *mode, *options)


TOOLS = ('nyxisMigrate', 'pg_dump', 'createdb', 'pg_restore')


def documented_forms(text):
    forms = set()
    for block in re.findall(r'^ *```sh\n(.*?)^ *```', text, re.S | re.M):
        for raw in block.splitlines():
            raw = raw.strip()
            if not raw or raw.startswith('#'):
                continue
            argv = shlex.split(raw)
            if form(argv)[0] in TOOLS:
                forms.add(form(argv))
    # Commands written inline in the steps (`nyxisMigrate review …`) must be among those of the blocks.
    for inline in re.findall(r'`((?:lake exe )?nyxisMigrate [^`]+|pg_dump [^`]+|createdb [^`]+|pg_restore [^`]+)`', text):
        expect(form(shlex.split(inline)) in forms, 'an inline command not shown in a block: %r' % inline)
    return forms


def tested_forms():
    spec = importlib.util.spec_from_file_location('check_migrate', ROOT / 'scripts/check-migrate.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    forms = {('nyxisMigrate', mode) for mode in module.OPERATOR_MODES}
    forms.add(('nyxisMigrate', 'migrate', module.DESTRUCTIVE))
    for argv in (module.BACKUP, module.RESTORE_TARGET, module.RESTORE):
        forms.add(form(list(argv)))
    expect(Path(module.OPERATOR).name == 'nyxisMigrate', 'check-migrate.py runs %s' % module.OPERATOR)
    return forms


def check_commands(text):
    documented = documented_forms(text)
    tested = tested_forms()
    expect(documented == tested, 'the commands differ: only documented %r, only tested %r'
           % (sorted(documented - tested), sorted(tested - documented)))
    return len(tested)


LEAN_RE = re.compile(r"^[A-Z][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_'?!]*)+$|^[A-Z][a-z][A-Za-z0-9]*$")
SNAKE_RE = re.compile(r'^_?[a-z][a-z0-9]*(_[a-z0-9]+)+$')
ROOTS = ('Nyxis/', 'Test/', 'scripts/', 'docs/', 'examples/')


def lean_unresolved(idents):
    modules = ['Nyxis'] + ['.'.join(p.relative_to(ROOT).with_suffix('').parts)
                           for p in sorted((ROOT / 'Nyxis').rglob('*.lean'))]
    header = 'import Lean\n' + ''.join('import %s\n' % m for m in modules) + '''
open Lean Elab Command in
elab "check_ident " s:str : command => do
  let env ← getEnv
  let name := s.getString.toName
  if env.contains name || env.header.moduleNames.contains name then return
  let mut prefixes : Std.HashSet Name := {}
  for (c, _) in env.constants.toList do
    if c.getRoot == `Nyxis then
      let mut p := c.getPrefix
      while !p.isAnonymous do
        prefixes := prefixes.insert p
        p := p.getPrefix
  for p in prefixes.toList do
    if env.contains (p ++ name) then return
  throwError "unknown identifier: {s.getString}"

'''
    body = ''.join('check_ident "%s"\n' % i for i in idents)
    with tempfile.TemporaryDirectory(prefix='nyxis-operations-') as tmp:
        source = Path(tmp) / 'idents.lean'
        source.write_text(header + body)
        result = subprocess.run(['lake', 'env', 'lean', str(source)], cwd=ROOT, capture_output=True, text=True)
    output = result.stdout + result.stderr
    unknown = set(re.findall(r'unknown identifier: (\S+)', output))
    other = [l for l in output.splitlines() if 'error' in l and 'unknown identifier:' not in l]
    expect(not other, 'lake env lean failed: %r' % other[:3])
    return unknown


def check_references(text):
    prose = re.sub(r'^ *```.*?^ *```', '', text, flags=re.S | re.M)
    tokens = sorted(set(re.findall(r'`([^`\n]+)`', prose)))
    paths = [t for t in tokens if t.startswith(ROOTS) and ' ' not in t]
    idents = [t for t in tokens if LEAN_RE.match(t) and not t.endswith(('.md', '.py', '.lean', '.cedar', '.cedarschema'))]
    snakes = [t for t in tokens if SNAKE_RE.match(t)]
    for p in paths:
        expect((ROOT / p).exists(), 'a path that does not exist: %s' % p)
    unknown = lean_unresolved(idents) if idents else set()
    expect(not unknown, 'Lean identifiers that do not resolve: %r' % sorted(unknown))
    texts = [p.read_text(errors='replace') for d in ('Nyxis', 'Test') for p in (ROOT / d).rglob('*.lean')]
    texts += [p.read_text(errors='replace') for p in (ROOT / 'scripts').iterdir() if p.suffix in ('.py', '.sh')]
    for s in snakes:
        expect(any(re.search(r'(?<![A-Za-z0-9_])%s(?![A-Za-z0-9_])' % re.escape(s), t) for t in texts),
               'a word found in no source: %s' % s)
    return len(paths), len(idents), len(snakes)


def main():
    expect(DOC.exists(), 'docs/operations.md does not exist')
    if not DOC.exists():
        print('check-operations-doc: FAIL: docs/operations.md does not exist')
        sys.exit(1)
    text = DOC.read_text()
    check_parts(text)
    commands = check_commands(text)
    paths, idents, snakes = check_references(text)
    if failures:
        for f in failures:
            print('check-operations-doc: FAIL: ' + f)
        sys.exit(1)
    print('check-operations-doc: %d checks passed (%d commands match scripts/check-migrate.py; %d paths, '
          '%d Lean identifiers, %d reserved words resolve)' % (checks, commands, paths, idents, snakes))


if __name__ == '__main__':
    main()
