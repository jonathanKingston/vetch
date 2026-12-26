"""Run the documented short circuit with inert tools and a disposable Git checkout."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

import upstream_toolchain_watch as watch


class ToolchainWatch(unittest.TestCase):
    def run_watch(self, *flags, after=None):
        pins = watch.local_pins()
        newer = dict(pins, charon_version="next")
        with (
            mock.patch.object(sys, "argv", ["watch", "--aeneas-tag", "next", *flags]),
            mock.patch.object(watch, "local_pins", side_effect=[pins, after or newer]),
            mock.patch.object(watch, "upstream_pins", return_value=newer),
            mock.patch.object(watch, "apply_bump", return_value=["file"]) as apply,
            mock.patch.object(sys, "stdout"), mock.patch.object(sys, "stderr"),
        ):
            result = watch.main()
            self.assertEqual(apply.called, "--apply" in flags)
            return result

    def test_report_signals_update_but_successful_apply_exits_zero(self):
        self.assertEqual(self.run_watch(), watch.UPDATE_AVAILABLE)
        self.assertEqual(self.run_watch("--apply"), 0)

    def test_incomplete_apply_still_fails(self):
        with self.assertRaisesRegex(SystemExit, "pins do not match"):
            self.run_watch("--apply", after=watch.local_pins())


class Preflight(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.bin = self.root / "bin"
        self.bin.mkdir()
        (self.bin / "git").symlink_to(shutil.which("git"))
        self.write("rust-toolchain.toml", '[toolchain]\nchannel="nightly-test"\ncomponents=["rustc-dev"]\ntargets=["wasm"]')
        self.write("lean-toolchain", "leanprover/lean4:v1.2.3")
        self.write("tools/setup_ci.sh", "aeneas/releases/download/test-tag/archive")
        self.write("tools/build.sh", 'charon" version) != *' + "a" * 40 + "*")
        self.write("emitter/src/compilation.rs", 'charon_version != "1.2.0"')
        self.write("emitter/src/shared_aeneas.rs", 'source.charon_version != "1.2.0"')
        self.cargo_pins = ('const VERSION: &str = "1.2.0 (' + "a" * 40 + ')";\n'
                           'const RUST: &str = "nightly-test";\n'
                           'doc["charon_version"] != "1.2.0"')
        self.write("emitter/src/cargo_roots.rs", self.cargo_pins)
        self.write(".github/workflows/verify.yml", "  node-version: 1.0.0\n  python-version: 0.0.0")
        self.write("emitter/Cargo.lock", "locked")
        self.write("package-lock.json", "{}")
        for name in ("toolchain_preflight.py", "upstream_toolchain_watch.py"):
            shutil.copyfile(Path(__file__).with_name(name), self.root / "tools" / name)
        self.git("init", "-q")
        self.git("add", ".")
        self.git("-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                 "-c", "commit.gpgsign=false", "commit", "-qm", "fixture")

        self.write("bin/backends/lean/lean-toolchain", "leanprover/lean4:v1.2.3")
        self.write("bin/backends/lean/lake-manifest.json", "{}")
        self.tool("rustup", """case "$1" in
show) echo nightly-test-host ;;
which) echo "$2" ;;
component) echo rustc-dev-host ;;
target) echo wasm ;;
esac""")
        self.tool("rustc", "echo 'host: host'")
        self.tool("cargo", 'test "$1" = -vV && echo cargo')
        self.tool("lean", "echo 'Lean (version 1.2.3, host)'")
        self.tool("lake", "echo 'Lake version test (Lean version 1.2.3)'")
        self.tool("node", "echo v1.0.0")
        self.tool("charon-driver", "exit 1")
        self.tool("aeneas", "echo 'aeneas test-tag'")
        self.tool("charon", 'if [ "$1" = version ]; then echo "1.2.0 (' + "a" * 40 +
                  ')"; else echo nightly-test; fi')

    def write(self, path, text):
        file = self.root / path
        file.parent.mkdir(exist_ok=True, parents=True)
        file.write_text(text)

    def tool(self, name, body):
        self.write("bin/" + name, "#!/bin/sh\n" + body + "\n")
        (self.bin / name).chmod(0o755)

    def git(self, *args):
        subprocess.run(["git", "-c", "core.hooksPath=/dev/null", *args], cwd=self.root, check=True)

    def probe(self, success=False):
        result = subprocess.run(
            ["/bin/sh", "-c", '"$1" -B tools/toolchain_preflight.py bin && echo PROOF_STARTED',
             "preflight", sys.executable], cwd=self.root, env=dict(os.environ, PATH=str(self.bin)),
            capture_output=True, text=True)
        self.assertEqual(result.returncode, 0 if success else 1, result.stdout + result.stderr)
        self.assertEqual("PROOF_STARTED" in result.stdout, success)
        self.assertNotIn("Traceback", result.stderr)
        return result.stdout + result.stderr

    def test_reader_disagreement_precedes_any_build(self):
        for name, text in (
            ("compilation.rs", 'source.charon_version != "1.2.0"\nsource.charon_version != "1.1.0"'),
            ("shared_aeneas.rs", 'source.charon_version != "1.1.0"'),
            ("cargo_roots.rs", self.cargo_pins.replace("a" * 40, "b" * 40)),
            ("cargo_roots.rs", self.cargo_pins.replace("nightly-test", "nightly-other")),
            ("cargo_roots.rs", self.cargo_pins.replace('!= "1.2.0"', '!= "1.1.0"')),
        ):
            with self.subTest(name=name, text=text):
                path = "emitter/src/" + name
                original = (self.root / path).read_text()
                self.write(path, text)
                report = self.probe()
                self.assertIn("Inconsistent compiler pins", report)
                self.assertIn(name, report)
                self.write(path, original)
        self.probe(success=True)

    def test_matching_compiler_reports_host_versions(self):
        self.assertIn("[info] CI python", self.probe(success=True))

    def test_wrong_release_and_lean_patch(self):
        self.tool("aeneas", "echo 'aeneas older'")
        self.tool("lean", "echo 'Lean (version 1.2.30, host)'")
        report = self.probe()
        self.assertIn("expected aeneas test-tag, actual aeneas older", report)
        self.assertIn("expected 1.2.3, actual 1.2.30", report)

    def test_missing_and_stale_dependencies(self):
        (self.bin / "lake").unlink()
        self.tool("charon", "echo stale")
        self.tool("rustup", "echo stable")
        report = self.probe()
        for name in ("Rust nightly", "Rust components", "Rust targets", "Charon nightly",
                     "Charon LLBC", "Lake's Lean"):
            self.assertIn("[FAIL] " + name, report)

    def test_staged_lock_and_missing_lock_left_alone(self):
        self.write("emitter/Cargo.lock", "edited")
        self.git("add", "emitter/Cargo.lock")
        package = self.root / "package-lock.json"
        package.unlink()
        report = self.probe()
        for path in ("emitter/Cargo.lock", "package-lock.json"):
            self.assertIn("[FAIL] " + path, report)
        self.assertIn("emitter/Cargo.lock has staged changes", report)
        self.assertFalse(package.exists())
        self.assertEqual((self.root / "emitter/Cargo.lock").read_text(), "edited")


if __name__ == "__main__":
    unittest.main()
