"""Stage and roll back one installation on a local POSIX filesystem.

A cooperating writer holds the app directory lock throughout publication. Each
rename is atomic, the whole set is not. A reader opening several paths can see
mixed generations. Hard crashes and failures during recovery require inspection
of the retained .install-* directory. Preserve rwx bits, not inode identity,
ownership, ACLs or extended attributes.
"""
import fcntl
import hashlib
import json
import os
from pathlib import Path
import shutil
import signal
import stat
import sys
import tempfile

CERTIFICATES = ("CounterArtifact", "ScannerArtifact", "CoreCounterArtifact",
                "AeneasScalarArtifact", "AeneasCounterArtifact", "SharedLlbcCounterArtifact")
TODO = ("todo-dom.mjs", "todo-dom.d.mts", "todo-app.mjs")
RUNTIME = ("scalar.mjs", "dom-checked.mjs", "dom-idl.mjs", "todo-entry.mjs")


def required(path):
    data = path.read_bytes()
    if not data:
        raise ValueError(f"Empty staged file: {path}")
    return data


def writable_mode(path):
    try:
        info = path.lstat()
    except FileNotFoundError:
        return None
    if not stat.S_ISREG(info.st_mode) or info.st_nlink != 1:
        raise ValueError(f"Expected a regular file with one link: {path}")
    if not info.st_mode & 0o222 or not os.access(path, os.W_OK):
        raise PermissionError(f"Read-only install target: {path}")
    return info.st_mode & 0o777


def publish(app, outputs):
    """Serialize cooperating installers. Readers can still observe individual renames."""
    app.mkdir(parents=True, exist_ok=True)
    directory = os.open(app, os.O_RDONLY | os.O_DIRECTORY)
    try:
        fcntl.flock(directory, fcntl.LOCK_EX)
        publish_locked(app, outputs)
    finally:
        os.close(directory)


def publish_locked(app, outputs):
    fallback = app / "dist/default"
    for folder in (app / "dist", app / "proof", app / "proof/generated", fallback):
        if folder.is_symlink() or (folder.exists() and not folder.is_dir()):
            raise ValueError(f"Invalid install directory: {folder}")

    work = Path(tempfile.mkdtemp(prefix=".install-", dir=app))
    keep = False
    try:
        pending = []
        # Prepare every byte, mode and rollback copy before the first overwrite.
        for root, entries in outputs:
            root.mkdir(parents=True, exist_ok=True)
            for name, data in entries.items():
                dest = root / name
                mode = writable_mode(dest)
                if dest.parent != fallback and mode is not None and dest.read_bytes() == data:
                    continue
                staged = work / "new" / dest.relative_to(app)
                staged.parent.mkdir(parents=True, exist_ok=True)
                staged.write_bytes(data)
                if mode is not None:
                    staged.chmod(mode)
                if dest.parent == fallback:
                    continue
                backup = None
                if mode is not None:
                    backup = work / "old" / dest.relative_to(app)
                    backup.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copy2(dest, backup)
                pending.append((staged, dest, backup))

        # Move the fallback as a whole, last. Reverse both moves on failure.
        if fallback.exists():
            pending.append((fallback, work / "fallback", None))
        replacement = work / "new/dist/default"
        if replacement.exists():
            if fallback.exists():
                replacement.chmod(fallback.stat().st_mode & 0o777)
            pending.append((replacement, fallback, None))

        undo = []
        # An interrupt can arrive before the first line of the exception
        # handler. Protect the old generation before any rename is attempted.
        keep = True
        try:
            for src, dest, backup in pending:
                # Register before the syscall so an interrupt just after it is safe.
                undo.append((src, dest, backup))
                os.replace(src, dest)
        except BaseException:
            failures = []
            for src, dest, backup in reversed(undo):
                try:
                    if src.exists():
                        continue  # The forward rename did not run.
                    if backup is None:
                        os.replace(dest, src)
                    else:
                        os.replace(backup, dest)
                except OSError as error:
                    failures.append(str(error))
            if failures:
                raise RuntimeError(f"Rollback incomplete, retained {work}: {failures}")
            keep = False
            raise
        else:
            keep = False
    finally:
        if keep:
            print(f"Installation interrupted, recovery files retained at {work}", file=sys.stderr)
        else:
            shutil.rmtree(work, ignore_errors=True)


def install(backend, app, stage, revised, artifacts):
    if backend not in ("default", "counter", "shared"):
        raise ValueError("JS_BACKEND must be default, counter or shared")
    artifacts = tuple(artifacts)
    if any(Path(name).name != name or name in ("", ".", "..", "default") for name in artifacts):
        raise ValueError("Expected artifact basenames")
    files = {name: required(stage / "dist" / name) for name in artifacts}
    proofs = {f"{name}.lean": required(stage / "proof/generated" / f"{name}.lean")
              for name in CERTIFICATES}
    proofs["Counter.lean"] = required(stage / "Counter.lean")
    if backend in ("counter", "shared"):
        # Keep the legacy counter and its relative import at their checked paths.
        for name in ("counter.mjs", "scalar.mjs"):
            if required(stage / "dist/default" / name) != files[name]:
                raise ValueError(f"Oracle mismatch: {name}")
        for name in ("counter.mjs", "counter.d.mts", "scalar.mjs"):
            files["default/" + name] = files[name]
        for ext in ("mjs", "d.mts"):
            files["counter." + ext] = files["counter-shared-llbc." + ext]
    if backend == "shared":
        for name in (*TODO, *RUNTIME):
            files["default/" + name] = files[name]
        report = json.loads(required(revised / "build.json"))
        if report.get("complete") is not True or report.get("frontend") != "llbc":
            raise ValueError("Incomplete revised LLBC build")
        for name in (*TODO, *RUNTIME):
            data = required(revised / "dist" / name)
            if hashlib.sha256(data).hexdigest() != report["files"]["dist/" + name]:
                raise ValueError(f"Revised artifact changed: {name}")
            if name in RUNTIME and files[name] != data:
                raise ValueError(f"Runtime mismatch: {name}")
            files[name] = data

    publish(app, ((app / "dist", files), (app / "proof/generated", proofs)))
    if backend == "counter":
        print("Shipped only the counter from the shared Core IR -> Oxc backend")
    if backend == "shared":
        print("Shipped TodoMVC and the counter from the shared Core IR -> Oxc backend")


if __name__ == "__main__":
    def stop(signum, frame):
        raise SystemExit(128 + signum)

    signal.signal(signal.SIGTERM, stop)
    signal.signal(signal.SIGHUP, stop)
    install(sys.argv[1], *map(Path, sys.argv[2:5]), sys.argv[5:])
