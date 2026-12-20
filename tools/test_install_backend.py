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

from install_backend import CERTIFICATES, RUNTIME, TODO, install


class InstallBackend(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.app = Path(temp.name) / "app"
        self.stage = Path(temp.name) / "stage"
        self.revised = self.stage / "revised-app"
        self.names = (*TODO, *RUNTIME, "counter.mjs", "counter.d.mts",
                      "counter-shared-llbc.mjs", "counter-shared-llbc.d.mts")
        for path in ("dist/default", "proof/generated", "revised-app/dist"):
            (self.stage / path).mkdir(parents=True)
        for name in self.names:
            (self.stage / "dist" / name).write_text(name)
        for name in ("counter.mjs", "scalar.mjs"):
            (self.stage / "dist/default" / name).write_text(name)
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

    def run_install(self, mode):
        install(mode, self.app, self.stage, self.revised, self.names)

    def snapshot(self):
        return {p.relative_to(self.app): (p.read_bytes(), p.stat().st_mode)
                for p in self.app.rglob("*") if p.is_file()}

    def test_read_only_declaration_preserves_pair_and_fallback(self):
        for old, new in (("default", "shared"), ("shared", "default")):
            with self.subTest(old=old):
                self.run_install(old)
                decl = self.app / "dist/counter.d.mts"
                decl.chmod(0o444)
                before = self.snapshot()
                try:
                    with self.assertRaises(PermissionError):
                        self.run_install(new)
                    self.assertEqual(self.snapshot(), before)
                finally:
                    decl.chmod(0o644)

    def test_publication_failure(self):
        for old, new in (("default", "shared"), ("shared", "default"), ("shared", "shared")):
            for fault in ("second", "declaration", "proof", "fallback", "interrupt"):
                with self.subTest(old=old, new=new, fault=fault):
                    self.run_install(old)
                    # Force both files and the last proof to change on same-mode rebuilds too.
                    for name in ("counter-shared-llbc.mjs", "counter-shared-llbc.d.mts"):
                        path = self.stage / "dist" / name
                        path.write_bytes(path.read_bytes() + b"!")
                    model = self.stage / "Counter.lean"
                    model.write_bytes(model.read_bytes() + b"!")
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
                        if fault == "fallback" and self.app / "dist/default" in (src, dst):
                            # Simulate an interrupt after the syscall but before return.
                            if not interrupted:
                                interrupted = True
                                raise KeyboardInterrupt

                    with patch("install_backend.os.replace", inject):
                        with self.assertRaises(KeyboardInterrupt if fault in ("fallback", "interrupt") else OSError):
                            self.run_install(new)
                    self.assertEqual(self.snapshot(), before)
                    self.assertEqual((self.app / "dist/default").exists(), old == "shared")
                    self.run_install(new)

    def test_interrupted_fallback_recovery(self):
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
    if dest != app / 'dist/default':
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
        self.run_install("shared")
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
                    if rel.parts[:2] == ("dist", "default"):
                        path = work / "fallback" / rel.name
                    else:
                        path = work / "old" / rel
                        if not path.exists():
                            path = app / rel
                    self.assertEqual((path.read_bytes(), path.stat().st_mode), (data, mode))

    def test_rollback_failure_retains_recovery_files(self):
        self.run_install("shared")
        before = self.snapshot()
        js = self.app / "dist/counter.mjs"
        replace = os.replace

        def fail(src, dst):
            if dst == js.with_suffix(".d.mts") or (dst == js and src.parent.parent.name == "old"):
                raise OSError("injected failure")
            replace(src, dst)

        with patch("install_backend.os.replace", fail):
            with self.assertRaisesRegex(RuntimeError, "Rollback incomplete"):
                self.run_install("default")
        work, = self.app.glob(".install-*")
        self.assertEqual((work / "old/dist/counter.mjs").read_bytes(), before[Path("dist/counter.mjs")][0])
        self.assertEqual((self.app / "dist/default/counter.mjs").read_text(), "counter.mjs")

    def test_failed_stage_preserves_package(self):
        self.run_install("shared")
        before = self.snapshot()
        write = Path.write_bytes
        calls = []

        def fail_second(path, data):
            calls.append(path)
            if len(calls) == 2:
                raise OSError("full disk")
            return write(path, data)

        with patch.object(Path, "write_bytes", fail_second):
            with self.assertRaisesRegex(OSError, "full disk"):
                self.run_install("default")
        self.assertEqual(self.snapshot(), before)

    def test_preserve_modes_and_unrelated_files(self):
        self.run_install("default")
        js = self.app / "dist/counter.mjs"
        js.chmod(0o640)
        other = self.app / "proof/generated/GenericAeneasCounter.lean"
        other.write_text("checked elsewhere")
        for mode in ("shared", "shared", "default", "default"):
            self.run_install(mode)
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
        self.run_install("default")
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
        self.assertEqual((dist / "default/counter.mjs").read_text(), "counter.mjs")
        self.assertEqual(list(self.app.glob(".install-*")), [])

        subprocess.run([sys.executable, "-B", *self.cli_args("default")],
                       check=True, capture_output=True, timeout=10)
        self.assertFalse((dist / "default").exists())
        self.assertEqual(self.snapshot(), before)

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

    def test_shared_then_default(self):
        self.run_install("shared")
        dist = self.app / "dist"
        for name in (*TODO, *RUNTIME, "counter.mjs", "counter.d.mts"):
            self.assertEqual((dist / "default" / name).read_text(), name)
        for ext in ("mjs", "d.mts"):
            self.assertEqual((dist / f"counter.{ext}").read_text(), f"counter-shared-llbc.{ext}")
        for name in TODO:
            self.assertEqual((dist / name).read_text(), "shared-" + name)
        self.run_install("default")
        self.assertFalse((dist / "default").exists())
        for name in self.names:
            self.assertEqual((dist / name).read_text(), name)

    def test_counter_only_and_rollback(self):
        self.run_install("shared")
        (self.revised / "build.json").unlink()
        self.run_install("counter")
        dist = self.app / "dist"
        saved = {"counter.mjs", "counter.d.mts", "scalar.mjs"}
        self.assertEqual({p.name for p in (dist / "default").iterdir()}, saved)
        for name in saved:
            self.assertEqual((dist / "default" / name).read_text(), name)
        for name in self.names:
            expected = name.replace("counter.", "counter-shared-llbc.")
            self.assertEqual((dist / name).read_text(), expected)
        self.run_install("default")
        self.assertFalse((dist / "default").exists())
        for name in self.names:
            self.assertEqual((dist / name).read_text(), name)

    def test_rejection_preserves_live_package(self):
        self.run_install("shared")
        def snapshot():
            return {p: p.read_bytes() for p in self.app.rglob("*") if p.is_file()}
        before = snapshot()
        for mode, name in [("default", "dist/counter.d.mts"),
                           ("shared", "revised-app/dist/todo-dom.d.mts"),
                           ("shared", "proof/generated/CounterArtifact.lean"),
                           ("shared", "dist/default/scalar.mjs")]:
            with self.subTest(name=name):
                path = self.stage / name
                data = path.read_bytes()
                path.unlink()
                with self.assertRaises(FileNotFoundError):
                    self.run_install(mode)
                self.assertEqual(snapshot(), before)
                path.write_bytes(data)
        (self.revised / "dist/todo-app.mjs").write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "changed"):
            self.run_install("shared")
        self.assertEqual(snapshot(), before)


if __name__ == "__main__":
    unittest.main()
