import fcntl
import hashlib
import json
import os
from pathlib import Path
import selectors
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from install_backend import CERTIFICATES, ORACLE, REFERENCE, RUNTIME, TODO, install


class InstallBackend(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.app = Path(temp.name) / "app"
        self.stage = Path(temp.name) / "stage"
        self.revised = self.stage / "revised-app"
        self.names = (*ORACLE,
                      "counter-shared-llbc.mjs", "counter-shared-llbc.d.mts")
        for path in ("dist", REFERENCE, "shared", "proof/generated", "revised-app/dist"):
            (self.stage / path).mkdir(parents=True)
        for name in self.names:
            (self.stage / "dist" / name).write_text(name)
        for name in ORACLE:
            (self.stage / REFERENCE / name).write_text(name)
        for module in ("host", "scanner", "todo"):
            for ext in ("mjs", "d.mts"):
                name = f"{module}.{ext}"
                (self.stage / "shared" / name).write_text("shared-" + name)
        (self.stage / "Counter.lean").write_text("model")
        for name in CERTIFICATES:
            (self.stage / "proof/generated" / f"{name}.lean").write_text(name)
        files = {}
        for name in (*TODO, *RUNTIME):
            data = ("shared-" + name if name in TODO else name).encode()
            (self.revised / "dist" / name).write_bytes(data)
            files["dist/" + name] = hashlib.sha256(data).hexdigest()
        (self.revised / "build.json").write_text(json.dumps(
            dict(complete=True, frontend="llbc", files=files)))

    def run_install(self, mode="shared"):
        install(mode, self.app, self.stage, self.revised, self.names)

    def next_build(self):
        for name in ("counter-shared-llbc.mjs", "counter-shared-llbc.d.mts"):
            path = self.stage / "dist" / name
            path.write_bytes(path.read_bytes() + b"!")
        model = self.stage / "Counter.lean"
        model.write_bytes(model.read_bytes() + b"!")

    def snapshot(self):
        return {p.relative_to(self.app): (p.read_bytes(), p.stat().st_mode)
                for p in self.app.rglob("*") if p.is_file()}

    def test_read_only_declaration_preserves_pair_and_reference(self):
        self.run_install()
        self.next_build()
        decl = self.app / "dist/counter.d.mts"
        decl.chmod(0o444)
        before = self.snapshot()
        try:
            with self.assertRaises(PermissionError):
                self.run_install()
            self.assertEqual(self.snapshot(), before)
        finally:
            decl.chmod(0o644)

    def test_publication_failure(self):
        for upgrade in (False, True):
            for fault in ("second", "declaration", "proof", "reference", "interrupt"):
                with self.subTest(upgrade=upgrade, fault=fault):
                    self.run_install()
                    if upgrade:
                        (self.app / "dist/default").mkdir()
                        (self.app / "dist/default/counter.mjs").write_text("retired")
                    self.next_build()
                    before = self.snapshot()
                    replace = os.replace
                    calls = []
                    interrupted = False

                    def inject(src, dst):
                        nonlocal interrupted
                        calls.append(dst)
                        if fault == "second" and len(calls) == 2:
                            raise OSError("second rename")
                        if fault == "declaration" and dst == self.app / "dist/counter.d.mts":
                            raise OSError("declaration rename")
                        if fault == "proof" and dst == self.app / "proof/generated/Counter.lean":
                            raise OSError("proof rename")
                        replace(src, dst)
                        if fault == "interrupt" and dst == self.app / "dist/counter.mjs" and not interrupted:
                            interrupted = True
                            raise KeyboardInterrupt
                        if fault == "reference" and self.app / REFERENCE in (src, dst):
                            # Simulate an interrupt after the syscall but before return.
                            if not interrupted:
                                interrupted = True
                                raise KeyboardInterrupt

                    with patch("install_backend.os.replace", inject):
                        with self.assertRaises(KeyboardInterrupt if fault in ("reference", "interrupt") else OSError):
                            self.run_install()
                    self.assertEqual(self.snapshot(), before)
                    self.assertEqual((self.app / "dist/default").exists(), upgrade)
                    self.run_install()

    def test_interrupted_reference_recovery(self):
        # Signal the real command on its first line handling a failed swap.
        # Select the event rather than a source line number. Exercise a second
        # interrupt too, when the initial failure itself is a signal.
        driver = """
import os, runpy, signal, sys
from pathlib import Path

signal.signal(signal.SIGINT, signal.default_int_handler)
first = sys.argv[1]
sys.argv = sys.argv[2:]
app = Path(sys.argv[2])
replace = os.replace
def stop_swap(src, dest):
    if dest != app / 'target/legacy-reference/dist':
        return replace(src, dest)
    assert not dest.exists()
    if first == 'interrupt':
        os.kill(os.getpid(), signal.SIGINT)
    src.parent.chmod(0o555)
    try:
        if os.access(src.parent, os.W_OK):  # elevated test runner
            raise PermissionError('simulated denial')
        replace(src, dest)
    finally:
        src.parent.chmod(0o755)

def trace(frame, event, arg):
    if frame.f_code.co_name == 'publish_locked':
        if event == 'exception' and isinstance(arg[1], (PermissionError, KeyboardInterrupt)):
            return interrupt_recovery
    return trace

def interrupt_recovery(frame, event, arg):
    if event == 'line':
        os.kill(os.getpid(), signal.SIGTERM)
    return interrupt_recovery

os.replace = stop_swap
sys.settrace(trace)
runpy.run_path(sys.argv[0], run_name='__main__')
"""
        self.run_install()
        before = self.snapshot()
        for name in ("counter-shared-llbc.mjs", "counter-shared-llbc.d.mts"):
            (self.stage / "dist" / name).write_text("next")
        for first in ("denial", "interrupt"):
            with self.subTest(first=first):
                app = self.app.with_name(first)
                shutil.copytree(self.app, app)
                result = subprocess.run(
                    [sys.executable, "-c", driver, first, Path(__file__).with_name("install_backend.py"),
                     "shared", app, self.stage, self.revised, *self.names],
                    capture_output=True, text=True, timeout=30)
                self.assertEqual(result.returncode, 143, result.stderr)
                retained = list(app.glob(".install-*"))
                self.assertEqual(len(retained), 1, result.stderr)
                work = retained[0]
                self.assertIn(str(work), result.stderr)
                for rel, (data, mode) in before.items():
                    if rel.parent == REFERENCE:
                        path = work / "reference" / rel.name
                    else:
                        path = work / "old" / rel
                        if not path.exists():
                            path = app / rel
                    self.assertEqual((path.read_bytes(), path.stat().st_mode), (data, mode))

    def test_rollback_failure_retains_recovery_files(self):
        self.run_install()
        before = self.snapshot()
        self.next_build()
        js = self.app / "dist/counter.mjs"
        replace = os.replace

        def fail(src, dst):
            if dst == js.with_suffix(".d.mts") or (dst == js and src.parent.parent.name == "old"):
                raise OSError("injected failure")
            replace(src, dst)

        with patch("install_backend.os.replace", fail):
            with self.assertRaisesRegex(RuntimeError, "Rollback incomplete"):
                self.run_install()
        work, = self.app.glob(".install-*")
        self.assertEqual((work / "old/dist/counter.mjs").read_bytes(), before[Path("dist/counter.mjs")][0])
        self.assertEqual((self.app / REFERENCE / "counter.mjs").read_text(), "counter.mjs")

    def test_failed_stage_preserves_package(self):
        self.run_install()
        before = self.snapshot()
        self.next_build()
        write = Path.write_bytes
        calls = []

        def fail_second(path, data):
            calls.append(path)
            if len(calls) == 2:
                raise OSError("full disk")
            return write(path, data)

        with patch.object(Path, "write_bytes", fail_second):
            with self.assertRaisesRegex(OSError, "full disk"):
                self.run_install()
        self.assertEqual(self.snapshot(), before)

    def test_preserve_modes_and_unrelated_files(self):
        self.run_install()
        js = self.app / "dist/counter.mjs"
        js.chmod(0o640)
        other = self.app / "proof/generated/GenericAeneasCounter.lean"
        other.write_text("checked elsewhere")
        for _ in range(2):
            self.next_build()
            self.run_install()
            self.assertEqual(js.stat().st_mode & 0o777, 0o640)
            self.assertEqual(other.read_text(), "checked elsewhere")

    def cli_args(self, mode):
        return [str(Path(__file__).with_name("install_backend.py")),
                mode, self.app, self.stage, self.revised, *self.names]

    def test_cli_serializes_publication_with_another_installer(self):
        # Use the real directory lock in a second process. The probe proves
        # that process hit a held lock before the parent checks the old package.
        driver = """
import fcntl, runpy, sys
flock = fcntl.flock
def signal_contention(fd, operation):
    assert operation == fcntl.LOCK_EX
    try:
        flock(fd, operation | fcntl.LOCK_NB)
    except BlockingIOError:
        print('contended', flush=True)
        return flock(fd, operation)
    raise AssertionError('the parent did not hold the install lock')
fcntl.flock = signal_contention
sys.argv = sys.argv[1:]
runpy.run_path(sys.argv[0], run_name='__main__')
"""
        self.run_install()
        (self.app / "dist/counter.mjs").write_text("previous")
        before = self.snapshot()
        fd = os.open(self.app, os.O_RDONLY | os.O_DIRECTORY)
        process = None
        try:
            fcntl.flock(fd, fcntl.LOCK_EX)
            process = subprocess.Popen(
                [sys.executable, "-B", "-c", driver, *self.cli_args("shared")],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
            )
            with selectors.DefaultSelector() as selector:
                selector.register(process.stdout, selectors.EVENT_READ)
                self.assertTrue(selector.select(timeout=10), "installer never attempted lock")
                self.assertEqual(process.stdout.readline().strip(), "contended")
            self.assertEqual(self.snapshot(), before)
            self.assertEqual(list(self.app.glob(".install-*")), [])
        finally:
            os.close(fd)
            if process is not None:
                try:
                    _, stderr = process.communicate(timeout=10)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.communicate()
                    raise
        self.assertEqual(process.returncode, 0, stderr)
        dist = self.app / "dist"
        self.assertEqual((dist / "counter.mjs").read_text(), "counter-shared-llbc.mjs")
        self.assertEqual((dist / "counter.d.mts").read_text(), "counter-shared-llbc.d.mts")
        self.assertEqual((self.app / REFERENCE / "counter.mjs").read_text(), "counter.mjs")
        self.assertFalse((dist / "default").exists())
        self.assertEqual(list(self.app.glob(".install-*")), [])

    def test_cli_rejects_revised_tree_without_touching_warm_package(self):
        subprocess.run([sys.executable, "-B", *self.cli_args("shared")],
                       check=True, capture_output=True, timeout=10)
        before = self.snapshot()
        (self.revised / "dist/todo-app.mjs").write_text("changed after building")
        failure = subprocess.run([sys.executable, "-B", *self.cli_args("shared")],
                                 capture_output=True, text=True, timeout=10)
        self.assertNotEqual(failure.returncode, 0)
        self.assertIn("Revised artifact changed: todo-app.mjs", failure.stderr)
        self.assertEqual(self.snapshot(), before)
        self.assertEqual(list(self.app.glob(".install-*")), [])

    def test_shared_install_retires_old_fallback_and_keeps_oracles_outside_dist(self):
        dist = self.app / "dist"
        (dist / "default").mkdir(parents=True)
        (dist / "default/counter.mjs").write_text("old legacy")
        self.run_install()
        self.assertFalse((dist / "default").exists())
        self.assertEqual({f.name for f in dist.iterdir()}, set(self.names))
        self.assertEqual({f.name for f in (self.app / REFERENCE).iterdir()}, set(ORACLE))
        for name in ORACLE:
            self.assertEqual((self.app / REFERENCE / name).read_text(), name)
            if name in (*RUNTIME, "scalar-add.mjs"):
                expected = name
            elif name.startswith(("counter.", "counter-core.")):
                expected = "counter-shared-llbc." + name.split(".", 1)[1]
            else:
                expected = "shared-" + name
            self.assertEqual((dist / name).read_text(), expected)

    def test_rollback_modes_rejected_before_publication(self):
        self.run_install()
        before = self.snapshot()
        self.next_build()
        for mode in ("", "default", "counter", "unknown"):
            with self.subTest(mode=mode), self.assertRaisesRegex(ValueError, "JS_BACKEND must be shared"):
                self.run_install(mode)
            self.assertEqual(self.snapshot(), before)

    def test_oracle_drift_cannot_publish(self):
        self.run_install()
        before = self.snapshot()
        self.next_build()
        (self.stage / REFERENCE / "scanner.mjs").write_text("other scanner")
        with self.assertRaisesRegex(ValueError, "Oracle mismatch: scanner.mjs"):
            self.run_install()
        self.assertEqual(self.snapshot(), before)

    def test_rejection_preserves_live_package(self):
        self.run_install()
        def snapshot():
            return {p: p.read_bytes() for p in self.app.rglob("*") if p.is_file()}
        before = snapshot()
        for name in ("dist/counter.d.mts", "revised-app/dist/todo-dom.d.mts", "proof/generated/CounterArtifact.lean",
                     "shared/scanner.mjs", "shared/host.d.mts", "shared/todo.mjs", REFERENCE / "scalar.mjs"):
            with self.subTest(name=name):
                path = self.stage / name
                data = path.read_bytes()
                path.unlink()
                with self.assertRaises(FileNotFoundError):
                    self.run_install()
                self.assertEqual(snapshot(), before)
                path.write_bytes(data)
        (self.revised / "dist/todo-app.mjs").write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "changed"):
            self.run_install()
        self.assertEqual(snapshot(), before)


if __name__ == "__main__":
    unittest.main()
