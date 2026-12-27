"""実際の依存ビルドを起動せず、出力・引数・終了コードを検証する。"""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parent.parent


class AgentBuildTest(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        (self.root / "scripts").mkdir()
        shutil.copy(ROOT / "lean-build.sh", self.root)
        shutil.copy(ROOT / "scripts/lean-build-agent.py", self.root / "scripts")
        lake = self.root / "lake"
        lake.write_text("""#!/usr/bin/env python3
import json, os, sys, time
from pathlib import Path
Path('args.json').write_text(json.dumps(sys.argv[1:]))
print('✔ [1/2] Replayed Mathlib.Example', flush=True)
print('warning: DkMath/Test.lean:1:2: declaration uses sorry', flush=True)
print('warning continuation', flush=True)
print('error: Mathlib/Test.lean:2:3: unsolved goals', file=sys.stderr, flush=True)
print('case test\\n⊢ True', file=sys.stderr, flush=True)
print('info: finished diagnostics', flush=True)
time.sleep(float(os.environ.get('MOCK_DELAY', '0')))
sys.exit(int(os.environ.get('MOCK_EXIT', '0')))
""")
        lake.chmod(0o755)
        self.env = dict(os.environ, PATH=f"{self.root}:{os.environ['PATH']}")

    def run_build(self, *args, **env):
        return subprocess.run(["bash", "lean-build.sh", "--agent", *args],
                              cwd=self.root, env=dict(self.env, **env),
                              capture_output=True, text=True, timeout=10)

    def test_summary_raw_log_arguments_and_exit_code(self):
        result = self.run_build("DkMath.Target with spaces", MOCK_EXIT="7")
        self.assertEqual(result.returncode, 7)
        self.assertEqual(result.stderr, "")
        self.assertIn("STATUS=FAILED\nEXIT_CODE=7\n", result.stdout)
        self.assertIn("ERRORS=1\nWARNINGS=1\n", result.stdout)
        self.assertEqual(len(result.stdout.splitlines()), 6)
        self.assertIn("Mathlib/Test.lean", (self.root / "__build.log").read_text())
        import json
        self.assertEqual(json.loads((self.root / "args.json").read_text()),
                         ["--quiet", "--no-ansi", "build", "DkMath.Target with spaces"])

    def test_diagnostics_preserve_goals_and_bound_output(self):
        self.run_build()
        result = self.run_build("--errors")
        self.assertIn("case test\n⊢ True", result.stdout)
        self.assertNotIn("finished diagnostics", result.stdout)
        self.assertNotIn("warning", result.stdout)
        result = self.run_build("--errors", "--max-lines", "1")
        self.assertIn("TRUNCATED=true", result.stdout)
        self.assertNotIn("⊢ True", result.stdout)
        self.assertIn("warning continuation", self.run_build("--warnings").stdout)

    def test_rotation_and_query_does_not_rotate(self):
        self.run_build()
        first = (self.root / "__build.log").read_bytes()
        self.run_build("--errors")
        self.assertFalse((self.root / "__build.log.1").exists())
        self.run_build()
        self.assertEqual((self.root / "__build.log.1").read_bytes(), first)

    def test_modes_and_lake_separator(self):
        import json
        for mode, expected in (("--test", ["--quiet", "--no-ansi", "test"]),
                               ("--check", ["build", "-v", "--no-ansi", "--log-level=info"])):
            self.run_build(mode, "--", "--help")
            self.assertEqual(json.loads((self.root / "args.json").read_text()), expected + ["--help"])

    def test_idle_help_and_invalid_limit_do_not_build(self):
        self.assertEqual(self.run_build("--errors").stdout, "STATUS=IDLE\n")
        self.assertEqual(self.run_build("--help").returncode, 0)
        self.assertEqual(self.run_build("--errors", "--limit", "0").returncode, 2)
        self.assertFalse((self.root / "args.json").exists())

    def test_busy_does_not_touch_logs(self):
        import fcntl
        state = self.root / ".build-agent"
        state.mkdir()
        with (state / "build.lock").open("a") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            result = self.run_build()
            self.assertEqual(result.returncode, 75)
            self.assertEqual(result.stdout, "STATUS=BUSY\n")
            self.assertFalse((self.root / "__build.log").exists())

    def test_clean_success_has_five_lines(self):
        (self.root / "lake").write_text("#!/bin/sh\necho 'Build completed successfully.'\n")
        result = self.run_build()
        self.assertEqual(result.returncode, 0)
        self.assertEqual(len(result.stdout.splitlines()), 5)
        self.assertIn("ERRORS=0\nWARNINGS=0\n", result.stdout)
        self.assertNotIn("LOG=", result.stdout)

    def test_missing_lake_is_reported_without_traceback(self):
        (self.root / "lake").unlink()
        # 他の Lake インストールを PATH から除外する。
        binary = self.root / "bin"
        binary.mkdir()
        import sys
        (binary / "python3").symlink_to(sys.executable)
        (binary / "dirname").symlink_to(shutil.which("dirname"))
        result = subprocess.run(["/bin/bash", "lean-build.sh", "--agent"],
                                cwd=self.root, env=dict(self.env, PATH=str(binary)),
                                capture_output=True, text=True, timeout=10)
        self.assertEqual(result.returncode, 127)
        self.assertIn("STATUS=FAILED\nEXIT_CODE=127", result.stdout)
        self.assertEqual(result.stderr, "")

    def test_diagnostic_limit_ansi_and_long_lines(self):
        (self.root / "__build.log").write_text(
            "\x1b[31mTest.lean:1:2: error: first\x1b[0m\n" + "x" * 5000 +
            "\nwarning: unrelated\nerror: second\nsecond body\n")
        result = self.run_build("--errors", "--limit", "1")
        self.assertIn("Test.lean:1:2: error: first", result.stdout)
        self.assertIn("[line truncated]", result.stdout)
        self.assertIn("TRUNCATED=true", result.stdout)
        self.assertNotIn("second", result.stdout)
        self.assertNotIn("\x1b", result.stdout)


if __name__ == "__main__":
    unittest.main()
