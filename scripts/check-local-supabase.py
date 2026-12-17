#!/usr/bin/env python3
"""Credential/endpoint regression checks; no Docker or database mutations."""
import contextlib
import io
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

if not __debug__:
    raise SystemExit('assertions disabled')
HOOK = Path(__file__).resolve().parent / "local-supabase.py"
namespace = runpy.run_path(str(HOOK))
scope = namespace["status"].__globals__
SECRET = "not-for-logs"
GOOD = [["supabase", "--version"], ["cedar", "--version"], ["node", "--version"]]
GOOD_OUTPUT = {"supabase": b"3.4.0\n", "cedar": b"cedar-policy-cli 4.13.0\n", "node": b"v26.13.1\n"}
REQUIRED = {"supabase": "Supabase CLI 3.x", "cedar": "cedar CLI 4.13.x", "node": "Node 22 or later"}


class HookChecks(unittest.TestCase):
    def test_cloud_dotenv_refresh_and_exec_without_docker(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            path = root / '.env'
            for key in ('first-key', 'second-key'):
                path.write_text('export NYXIS_SUPABASE_URL="https://example.supabase.co"\n'
                                f"NYXIS_SUPABASE_ANON_KEY='{key}' # comment\n"
                                'UNRELATED=$(do-not-execute)\n')
                with patch.dict(scope, ROOT=root), \
                     patch.object(sys, 'argv', [str(HOOK), '--exec-cloud', 'sample']), \
                     patch('os.chdir'), \
                     patch('os.execvpe', side_effect=SystemExit(0)) as execute, \
                     patch('shutil.which', side_effect=AssertionError('Docker not needed')):
                    with self.assertRaises(SystemExit):
                        namespace['main']()
                env = execute.call_args.args[2]
                self.assertEqual(env['NYXIS_SUPABASE_ANON_KEY'], key)
                self.assertEqual(env['NYXIS_SUPABASE_URL'], 'https://example.supabase.co')
                self.assertNotIn('UNRELATED', env)

    def test_bad_cloud_settings_do_not_leak(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for content in (f'NYXIS_SUPABASE_ANON_KEY="{SECRET}\n',
                            f'NYXIS_SUPABASE_URL=http://localhost/{SECRET}\n'):
                (root / '.env').write_text(content)
                with patch.dict(scope, ROOT=root), \
                     patch.dict('os.environ', {}, clear=True), \
                     contextlib.redirect_stderr(io.StringIO()) as err:
                    with self.assertRaises(SystemExit):
                        namespace['cloud_environment']()
                self.assertNotIn(SECRET, err.getvalue())

    def data(self, db="postgresql://postgres:password@127.0.0.1:55322/postgres"):
        return {"DB_URL": db, "API_URL": "http://127.0.0.1:55321",
                "SERVICE_ROLE_KEY": SECRET}

    def status(self, data):
        with patch.dict(scope, run=lambda *a, **k: (0, json.dumps(data).encode())):
            return namespace["status"]()

    def test_local_status(self):
        self.assertEqual(self.status(self.data()), self.data())

    def test_reject_remote_wrong_port_and_database(self):
        for url in ("postgresql://u:secret@remote.test:55322/postgres",
                    "postgresql://u:secret@127.0.0.1:54322/postgres",
                    "postgresql://u:secret@127.0.0.1:55322/production",
                    "https://127.0.0.1:55322/postgres"):
            with self.subTest(url=url), contextlib.redirect_stderr(io.StringIO()) as err:
                with self.assertRaises(SystemExit) as result:
                    self.status(self.data(url))
                self.assertEqual(result.exception.code, 75)
                self.assertNotIn("secret", err.getvalue())

    def test_invalid_status_is_private(self):
        with patch.dict(scope, run=lambda *a, **k: (0, SECRET.encode())):
            with contextlib.redirect_stderr(io.StringIO()) as err:
                with self.assertRaises(SystemExit):
                    namespace["status"]()
            self.assertNotIn(SECRET, err.getvalue())

    def test_failed_command_hides_both_streams(self):
        with contextlib.redirect_stderr(io.StringIO()) as err:
            with self.assertRaises(SystemExit) as result:
                namespace["run"]([sys.executable, "-c",
                    "import sys; print('not-for-logs'); print('not-for-logs', file=sys.stderr); sys.exit(9)"])
        self.assertEqual(result.exception.code, 75)
        self.assertNotIn(SECRET, err.getvalue())
        self.assertIn("exit 9", err.getvalue())

    def test_timeout_is_bounded(self):
        with contextlib.redirect_stderr(io.StringIO()):
            with self.assertRaises(SystemExit) as result:
                namespace["run"]([sys.executable, "-c", "import time; time.sleep(30)"], timeout=0.05)
        self.assertEqual(result.exception.code, 75)

    def test_exec_passes_credentials_only_in_environment(self):
        calls = []
        def fake_run(argv, **kwargs):
            calls.append(argv)
            if argv in GOOD:
                return 0, GOOD_OUTPUT[argv[0]]
            return 0, b'[{"Endpoints":{"docker":{"Host":"unix:///tmp/docker.sock"}}}]'
        with patch.dict(scope, run=fake_run, status=lambda: self.data()), \
             patch.object(sys, "argv", [str(HOOK), "--exec", "sample", "8080"]), \
             patch("shutil.which", return_value="/bin/tool"), \
             patch("os.chdir"), patch("os.execvpe", side_effect=SystemExit(0)) as execute:
            with self.assertRaises(SystemExit):
                namespace["main"]()
        command, argv, env = execute.call_args.args
        self.assertEqual((command, argv), ("sample", ["sample", "8080"]))
        self.assertEqual(env["NYXIS_DATABASE_URL"], self.data()["DB_URL"])
        self.assertEqual(env["NYXIS_SUPABASE_SERVICE_ROLE_KEY"], SECRET)
        self.assertFalse(any("start" in command for command in calls))
        # The three version commands come first, in order, before any other command.
        self.assertEqual(calls[:3], GOOD)

    def test_version_lines_are_read_despite_other_lines(self):
        notice = b"A new version of Supabase CLI is available: v4.0.0 (currently installed v3.4.0)\n"
        patterns = {argv[0]: pattern for _, argv, pattern, _ in scope["TOOLS"]}
        for tool, raw, version in (
                ("supabase", b"3.4.0\n", (3, 4)), ("supabase", b"v3.10.2\r\n", (3, 10)),
                ("supabase", notice + b"3.4.0\n", (3, 4)), ("supabase", b"3.4.0\n" + notice, (3, 4)),
                ("supabase", b"3.5.0-beta.1\n", (3, 5)), ("supabase", b"2.90.0\n", (2, 90)),
                ("supabase", notice, None), ("supabase", b"", None),
                ("supabase", b"supabase version three\n", None), ("supabase", b"\xff\xfe", None),
                ("cedar", b"cedar-policy-cli 4.13.0\n", (4, 13)), ("cedar", b"cedar-policy-cli 4.14.1\n", (4, 14)),
                ("cedar", b"4.13.0\n", None), ("cedar", b"cedar 4.13\n", None), ("cedar", b"", None),
                ("node", b"v26.13.1\n", (26, 13)), ("node", b"v22.0.0\n", (22, 0)),
                ("node", b"26.13.1\n", None), ("node", b"node\n", None), ("node", b"", None)):
            with self.subTest(tool=tool, raw=raw):
                self.assertEqual(namespace["tool_version"](patterns[tool], raw), version)

    def guard(self, outputs, argv):
        """Run main with fake tools; return (exit code, stderr + stdout, commands that were run).

        `outputs` maps a tool to (exit code, output) or to an exception; other tools report a
        supported version. Any command that is not a version command ends the run as "passed".
        """
        calls = []
        def fake_run(command, **kwargs):
            calls.append(command)
            if command in GOOD:
                result = outputs.get(command[0], (0, GOOD_OUTPUT[command[0]]))
                if isinstance(result, BaseException):
                    raise result
                return result
            raise SystemExit("passed the guard")
        with patch.dict(scope, run=fake_run, cloud_environment=lambda: None), \
             patch.object(sys, "argv", argv), \
             patch("shutil.which", return_value="/bin/tool"), \
             contextlib.redirect_stderr(io.StringIO()) as err, \
             contextlib.redirect_stdout(io.StringIO()) as out:
            with self.assertRaises(SystemExit) as result:
                namespace["main"]()
        return result.exception.code, err.getvalue() + out.getvalue(), calls

    ARGVS = ([str(HOOK)], [str(HOOK), "--exec", "sample"])

    def test_supported_versions_proceed(self):
        for tool, raw in (("supabase", b"3.0.0\n"), ("supabase", b"3.99.7\n"),
                          ("cedar", b"cedar-policy-cli 4.13.9\n"),
                          ("node", b"v22.0.0\n"), ("node", b"v30.1.0\n")):
            for argv in self.ARGVS:
                with self.subTest(tool=tool, raw=raw, argv=argv):
                    code, shown, calls = self.guard({tool: (0, raw)}, argv)
                    self.assertEqual(code, "passed the guard")
                    self.assertEqual(calls[:3], GOOD)
                    self.assertEqual(len(calls), 4)
                    self.assertNotIn("is required", shown)

    def rejected(self, tool, result, argv):
        code, shown, calls = self.guard({tool: result}, argv)
        position = [command[0] for command in GOOD].index(tool)
        self.assertEqual(code, 75)
        # Nothing runs after the rejected tool: no `supabase start`, no `supabase status`, no Docker.
        self.assertEqual(calls, GOOD[:position + 1])
        self.assertEqual(shown, "local-supabase: " + REQUIRED[tool] + " is required.\n")
        return shown

    def test_unsupported_versions_stop_before_start_and_status(self):
        for tool, raw in (("supabase", b"2.90.0\n"), ("supabase", b"4.0.0\n"),
                          ("cedar", b"cedar-policy-cli 4.12.0\n"), ("cedar", b"cedar-policy-cli 4.14.0\n"),
                          ("cedar", b"cedar-policy-cli 5.13.0\n"),
                          ("node", b"v21.9.0\n"), ("node", b"v20.19.0\n")):
            for argv in self.ARGVS:
                with self.subTest(tool=tool, raw=raw, argv=argv):
                    self.rejected(tool, (0, raw), argv)

    def test_unreadable_versions_stop_and_are_private(self):
        mark = SECRET.encode()
        for tool in ("supabase", "cedar", "node"):
            good = GOOD_OUTPUT[tool]
            for result in ((0, mark), (0, mark + b"\n" + mark), (1, good + mark), (0, b""),
                           (0, b"\xff\xfe" + mark), FileNotFoundError(SECRET)):
                for argv in self.ARGVS:
                    with self.subTest(tool=tool, result=result, argv=argv):
                        self.assertNotIn(SECRET, self.rejected(tool, result, argv))

    def test_marker_next_to_a_version_is_not_shown(self):
        mark = SECRET.encode()
        for tool, raw in (("supabase", b"2.90.0\n"), ("cedar", b"cedar-policy-cli 4.12.0\n"),
                          ("node", b"v20.19.0\n")):
            with self.subTest(tool=tool):
                self.assertNotIn(SECRET, self.rejected(tool, (0, mark + b"\n" + raw + mark + b"\n"), [str(HOOK)]))
        # A supported version with extra output proceeds, and the extra output is still not shown.
        for tool in ("supabase", "cedar", "node"):
            with self.subTest(tool=tool, supported=True):
                code, shown, _ = self.guard({tool: (0, mark + b"\n" + GOOD_OUTPUT[tool])}, [str(HOOK)])
                self.assertEqual(code, "passed the guard")
                self.assertNotIn(SECRET, shown)

    def test_real_fake_tools_on_path(self):
        """End to end: fake executables on PATH, the real script in a child process."""
        with tempfile.TemporaryDirectory() as directory:
            fake = Path(directory)
            log = fake / "calls.log"
            def install(tool, body):
                path = fake / tool
                path.write_text("#!/bin/sh\necho \"$0 $*\" >> " + str(log) + "\n" + body + "\n")
                path.chmod(0o755)
            def reset(overrides):
                install("supabase", 'echo 3.4.0')
                install("cedar", 'echo "cedar-policy-cli 4.13.0"')
                install("node", 'echo v22.11.0')
                install("docker", 'echo ' + SECRET + '; exit 7')
                for tool, body in overrides.items():
                    install(tool, body)
                log.write_text("")
            def launch(*arguments):
                env = {"PATH": str(fake) + ":/usr/bin:/bin", "HOME": directory}
                done = subprocess.run([sys.executable, "-B", str(HOOK), *arguments], env=env,
                                      stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=60)
                return done.returncode, done.stdout + done.stderr, log.read_text().splitlines()
            leak = "echo " + SECRET + "; echo " + SECRET + " >&2; "
            cases = (("supabase", leak + "echo 2.90.0", "Supabase CLI 3.x", 1),
                     ("supabase", leak + "exit 3", "Supabase CLI 3.x", 1),
                     ("cedar", leak + "echo 'cedar-policy-cli 4.12.0'", "cedar CLI 4.13.x", 2),
                     ("cedar", leak, "cedar CLI 4.13.x", 2),
                     ("node", leak + "echo v20.19.0", "Node 22 or later", 3),
                     ("node", leak + "echo v22.11.0; exit 1", "Node 22 or later", 3))
            for tool, body, required, count in cases:
                for arguments in ((), ("--exec", "true")):
                    with self.subTest(tool=tool, body=body, arguments=arguments):
                        reset({tool: body})
                        code, shown, calls = launch(*arguments)
                        self.assertEqual(code, 75)
                        self.assertNotIn(SECRET, shown)
                        self.assertIn("local-supabase: " + required + " is required.\n", shown)
                        self.assertEqual(len(calls), count)
                        self.assertTrue(all(call.endswith(" --version") for call in calls))
            # Supported versions: the run goes on to Docker (which this fake fails) and stays private.
            for arguments in ((), ("--exec", "true")):
                with self.subTest(supported=True, arguments=arguments):
                    reset({"supabase": leak + "echo 3.4.0"})
                    code, shown, calls = launch(*arguments)
                    self.assertEqual(code, 75)
                    self.assertNotIn(SECRET, shown)
                    self.assertNotIn("is required", shown)
                    self.assertIn("docker failed (exit 7)", shown)
                    self.assertEqual([call.split("/")[-1] for call in calls[:3]],
                                     ["supabase --version", "cedar --version", "node --version"])
                    self.assertTrue(calls[3].split("/")[-1].startswith("docker "))
            # A missing tool is reported the same way as an unreadable one.
            reset({})
            (fake / "cedar").unlink()
            code, shown, calls = launch()
            self.assertEqual((code, len(calls)), (75, 1))
            self.assertIn("local-supabase: cedar CLI 4.13.x is required.\n", shown)

    def test_exec_cloud_does_not_check_tools(self):
        def fake_run(command, **kwargs):
            raise AssertionError("--exec-cloud runs no local tool")
        cloud = {"NYXIS_SUPABASE_URL": "https://example.supabase.co", "NYXIS_SUPABASE_ANON_KEY": "k"}
        with patch.dict(scope, run=fake_run, cloud_environment=lambda: cloud), \
             patch.object(sys, "argv", [str(HOOK), "--exec-cloud", "sample"]), \
             patch("os.chdir"), patch("os.execvpe", side_effect=SystemExit(0)) as execute:
            with self.assertRaises(SystemExit):
                namespace["main"]()
        self.assertEqual(execute.call_args.args[0], "sample")

    def test_remote_docker_context_rejected(self):
        def fake_run(argv, **kwargs):
            if argv in GOOD:
                return 0, GOOD_OUTPUT[argv[0]]
            return 0, b'[{"Endpoints":{"docker":{"Host":"tcp://remote:2375"}}}]'
        with patch.dict(scope, run=fake_run), \
             patch.object(sys, "argv", [str(HOOK)]), \
             patch("shutil.which", return_value="/bin/tool"), \
             contextlib.redirect_stderr(io.StringIO()) as err:
            with self.assertRaises(SystemExit) as result:
                namespace["main"]()
        self.assertEqual(result.exception.code, 75)
        self.assertIn("local Unix socket", err.getvalue())


if __name__ == "__main__":
    unittest.main()
