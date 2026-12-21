"""Compare local certificate inputs with this checkout before starting a build."""
import argparse
import hashlib
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import tomllib

from upstream_toolchain_watch import ROOT, local_pins


def check_reader_pins(pins):
    """Compare the independently built shared frontends before extraction."""
    # local_pins reads the first compilation.rs comparison. After a merge
    # a later projection or a separate command can still expect an older
    # LLBC version. Check every literal comparison in these readers.
    source = ROOT / "emitter/src"
    mismatches = []
    for name in ("compilation.rs", "shared_aeneas.rs", "cargo_roots.rs"):
        text = (source / name).read_text()
        versions = re.findall(r'\bcharon_version(?:"\])?\s*[!=]=\s*"([^"]+)"', text)
        if set(versions) != {pins["charon_version"]}:
            mismatches.append(f"{name} expects {sorted(set(versions))}, need {pins['charon_version']}")
        if name == "cargo_roots.rs":
            expected = {"RUST": pins["rust"],
                        "VERSION": f"{pins['charon_version']} ({pins['charon_commit']})"}
            for key, value in expected.items():
                literals = re.findall(rf'^const\s+{key}:\s*&str\s*=\s*"([^"]+)"\s*;', text, re.M)
                if literals != [value]:
                    mismatches.append(f"{name} {key} expects {literals}, need {value}")
    if mismatches:
        raise SystemExit("Inconsistent compiler pins\n" + "\n".join(mismatches))


def extraction_env(bundle, *, aeneas=False):
    """Check the extractors used for a focused run without a full Git/lock audit."""
    pins = local_pins()
    check_reader_pins(pins)
    env = dict(os.environ, RUSTUP_TOOLCHAIN=pins["rust"])
    probes = [
        ("charon", "toolchain-version", pins["rust"]),
        ("charon", "version", f"{pins['charon_version']} ({pins['charon_commit']})"),
    ]
    if aeneas:
        probes.append(("aeneas", "-version", "aeneas " + pins["aeneas"]))
    for tool, flag, expected in probes:
        actual = subprocess.check_output([bundle / tool, flag], cwd=ROOT, env=env,
                                         text=True, timeout=15).strip()
        if actual != expected:
            raise SystemExit(f"{tool.capitalize()} {flag}: expected {expected}, found {actual}")
    return env


def run(*args):
    return subprocess.check_output(
        args, cwd=ROOT, text=True, stderr=subprocess.PIPE, timeout=15,
        env=dict(os.environ, RUSTUP_AUTO_INSTALL="0"),
    ).strip()


def check(label, expected, probe, *, required=True):
    try:
        actual = probe()
    except subprocess.CalledProcessError as error:
        actual = f"exit {error.returncode} {error.stderr.strip()}"
    except (OSError, subprocess.TimeoutExpired, ValueError) as error:
        actual = str(error)
    status = "ok" if actual == expected else "FAIL" if required else "info"
    print(f"[{status}] {label}: expected {expected}, actual {actual}")
    return status != "FAIL"


def check_locks():
    # Compare bytes with HEAD, including staged edits. No dependency resolution.
    paths = set(run("git", "ls-tree", "-rz", "--name-only", "HEAD").split("\0"))
    staged = set(run("git", "diff", "--cached", "--no-renames", "--name-only", "-z", "HEAD").split("\0"))
    paths.update(staged)
    locks = sorted(p for p in paths if Path(p).name in {"Cargo.lock", "package-lock.json"})
    if not {"emitter/Cargo.lock", "package-lock.json"} <= set(locks):
        raise ValueError("missing compiler lockfiles in Git")
    ok = True
    for path in locks:
        if path in staged:
            print(f"[FAIL] {path} has staged changes relative to HEAD")
            ok = False
        try:
            data = subprocess.check_output(["git", "show", "HEAD:" + path], cwd=ROOT,
                                           stderr=subprocess.PIPE)
        except subprocess.CalledProcessError:
            print(f"[FAIL] {path} missing from HEAD")
            ok = False
            continue
        ok &= check(path + " SHA-256", hashlib.sha256(data).hexdigest(),
                    lambda: hashlib.sha256((ROOT / path).read_bytes()).hexdigest())
    return ok


def preflight(bundle):
    pins = local_pins()  # Same local reader as the upstream watch. No upstream lookup.
    check_reader_pins(pins)
    rust = tomllib.loads((ROOT / "rust-toolchain.toml").read_text())["toolchain"]
    lean = bundle / "backends/lean"
    lean_version = pins["lean"].split(":v")[1]
    checks = [
        check("Rust nightly", pins["rust"], active_rust),
        check("Charon driver executable", True, lambda: (bundle / "charon-driver").is_file()
              and os.access(bundle / "charon-driver", os.X_OK)),
        check("Charon nightly", pins["rust"], lambda: run(bundle / "charon", "toolchain-version")),
        check("Charon LLBC and revision", f"{pins['charon_version']} ({pins['charon_commit']})",
              lambda: run(bundle / "charon", "version")),
        check("Aeneas", "aeneas " + pins["aeneas"], lambda: run(bundle / "aeneas", "-version")),
        check("Aeneas Lean", pins["lean"], lambda: (lean / "lean-toolchain").read_text().strip()),
        check("Lean", lean_version, lambda: probe_lean("lean")),
        check("Lake's Lean", lean_version, lambda: probe_lean("lake")),
    ]
    for kind in ("component", "target"):
        required = set(rust[kind + "s"])
        checks.append(check("Rust " + kind + "s", sorted(required),
                            lambda: installed(kind, required)))

    # Local certificate generation does not require the CI browser job's host tools.
    workflow = (ROOT / ".github/workflows/verify.yml").read_text()
    for name, probe in (("node", lambda: run("node", "--version").removeprefix("v")),
                        ("python", platform.python_version)):
        versions = set(re.findall(rf"^ +{name}-version: (\S+)", workflow, re.M))
        if len(versions) != 1:
            raise ValueError(f"missing or inconsistent {name} pin in verify.yml")
        check(f"CI {name} (context)", versions.pop(), probe, required=False)

    manifest = lean / "lake-manifest.json"
    print("Aeneas lake-manifest.json SHA-256:", hashlib.sha256(manifest.read_bytes()).hexdigest())
    return check_locks() and all(checks)


def active_rust():
    active = run("rustup", "show", "active-toolchain").split()[0]
    versions = {tool: run(tool, "-vV") for tool in ("rustc", "cargo")}
    for tool, version in versions.items():
        if version != run(run("rustup", "which", tool), "-vV"):
            raise ValueError(f"{tool} on PATH differs from rustup's active toolchain")
    host = re.search(r"^host: (\S+)", versions["rustc"], re.M)
    if not host:
        raise ValueError("missing rustc host")
    print("Rust host:", host[1])
    return active.removesuffix("-" + host[1])


def installed(kind, required):
    entries = run("rustup", kind, "list", "--installed").splitlines()
    return sorted(item for item in required if any(
        entry == item or (kind == "component" and entry.startswith(item + "-"))
        for entry in entries
    ))


def probe_lean(tool):
    output = run(tool, "--version")
    match = re.search(r"Lean \(?version ([^ ,)]+)", output)
    if not match:
        raise ValueError(f"unexpected {tool} version: {output}")
    return match[1]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path)
    args = parser.parse_args()
    try:
        ok = preflight(args.bundle.resolve())
    except (OSError, subprocess.SubprocessError, ValueError, AttributeError, KeyError,
            IndexError) as error:
        sys.exit(f"Cannot read pinned inputs: {error}")
    if not ok:
        sys.exit("Preflight failed. Resolve the mismatch before generating certificates.")
