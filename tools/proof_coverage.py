"""Measure and enforce how much of the compiler's feature corpus Lean certifies.

usage: proof_coverage.py [--base REV] [--json]

A *feature function* is a top-level `pub fn` in a Rust fixture that tests a
compiler feature:

- every `tools/NAME.rs` that `tools/verify.py` compiles with the default
  emitter (`emit_fixture("NAME", ...)`),
- every `tools/NAME.rs` that has a native differential test `tools/NAME_native.rs`,
- every fixture the generic Lean checker certifies (`FIXTURES` in
  `tools/certify_aeneas_units.py`).

A feature function is *certified* when it is listed as an export in
`certify_aeneas_units.py`: the build then compiles it, emits it and requires a
Lean certificate that passes the kernel (and is refuted for every mutation).

Every other feature function must be named in `tools/proof_coverage.json`
under `unproved`. That list is a ratchet:

- an entry that is now certified, or whose function no longer exists, fails
  until it is removed, so the list only shrinks;
- with `--base REV` (CI passes the pull request's base commit), an entry that
  is not in the base's list fails: new feature functions must ship certified;
- with `--base REV`, the certified percentage may not drop below the base's.

It also checks that every `dom_*` host import in js-dom has a Lean-guarded
call in `proof/BrowserBoundary.lean`.

A commit between --base and HEAD whose message has a `Proof-exempt: <reason>`
trailer (or PROOF_EXEMPT=1 in the environment) turns ratchet failures into
warnings. Ledger consistency errors still fail. Use it for renames and other
changes that add no behaviour, and say why in the reason.
"""
import argparse
import ast
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
LEDGER = "tools/proof_coverage.json"
PUB_FN = re.compile(r"^pub (?:const )?fn (\w+)", re.M)
EMIT_FIXTURE = re.compile(r'\bemit_fixture\(\s*"(\w+)"')
HOST_FN = re.compile(r"\bfn (dom_\w+)\s*\(")
LEAN_CALL = re.compile(r'⟨"(dom_\w+)"')


def read(rev, path):
    """File text at a git revision, or in the working tree when rev is None."""
    if rev is None:
        file = ROOT / path
        return file.read_text() if file.exists() else None
    result = subprocess.run(["git", "show", f"{rev}:{path}"], cwd=ROOT, capture_output=True, text=True)
    return result.stdout if result.returncode == 0 else None


def certified_exports(text):
    """(source, fn) pairs from certify_aeneas_units.py's FIXTURES."""
    for node in ast.parse(text).body:
        if isinstance(node, ast.Assign) and any(getattr(t, "id", None) == "FIXTURES" for t in node.targets):
            fixtures = ast.literal_eval(node.value)
            return {(source, fn) for _, source, _, _, exports, *_ in fixtures for fn in exports}
    raise SystemExit("certify_aeneas_units.py has no FIXTURES list")


def feature_sources():
    sources = {f"tools/{name}.rs" for name in EMIT_FIXTURE.findall((ROOT / "tools/verify.py").read_text())}
    for native in (ROOT / "tools").glob("*_native.rs"):
        fixture = native.with_name(native.name.removesuffix("_native.rs") + ".rs")
        if fixture.exists():
            sources.add(fixture.relative_to(ROOT).as_posix())
    return sources


def measure():
    certified = certified_exports(read(None, "tools/certify_aeneas_units.py"))
    sources = feature_sources() | {source for source, _ in certified}
    functions = set()
    for source in sorted(sources):
        text = read(None, source)
        if text is None:
            raise SystemExit(f"{source}: feature fixture is missing")
        functions |= {(source, fn) for fn in PUB_FN.findall(text)}
    hosts = set()
    for rust in (ROOT / "browser-rust/js-dom/src").glob("*.rs"):
        hosts |= set(HOST_FN.findall(rust.read_text()))
    guarded = set(LEAN_CALL.findall((ROOT / "proof/BrowserBoundary.lean").read_text()))
    return functions, certified, hosts, guarded


def ledger_entries(text):
    if text is None:
        return None
    return {(source, fn) for source, fns in json.loads(text)["unproved"].items() for fn in fns}


def percent(part, whole):
    return 100.0 * part / whole if whole else 100.0


def base_percent(base):
    """Certified percentage at the base revision, from its ledger, or None."""
    text = read(base, LEDGER)
    data = json.loads(text) if text else None
    return data.get("certified_percent") if data else None


def exemption(base):
    """The reason in the first `Proof-exempt:` trailer between base and HEAD, if any."""
    log = subprocess.run(["git", "log", "--format=%B", f"{base}..HEAD"], cwd=ROOT,
                         capture_output=True, text=True, check=True).stdout
    found = re.search(r"^Proof-exempt:[ \t]*(\S.*)$", log, re.M | re.I)
    if found:
        print(f"Proof-exempt: {found.group(1)}", file=sys.stderr)
    return found is not None


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--base", help="git revision whose ledger new work is compared against")
    parser.add_argument("--json", action="store_true", help="print the measurement as JSON")
    parser.add_argument("--write", action="store_true",
                        help="rewrite the ledger's unproved list and percentage from the tree "
                             "(for removing entries; CI still refuses additions)")
    args = parser.parse_args(argv)

    functions, certified, hosts, guarded = measure()
    proved = functions & certified
    missing_certified = sorted(certified - functions)
    unproved_now = functions - certified
    pct = round(percent(len(proved), len(functions)), 1)

    if args.write:
        grouped = {}
        for source, fn in sorted(unproved_now):
            grouped.setdefault(source, []).append(fn)
        (ROOT / LEDGER).write_text(json.dumps({"certified_percent": pct, "unproved": grouped}, indent=2) + "\n")

    ledger = ledger_entries(read(None, LEDGER)) or set()
    stored = json.loads(read(None, LEDGER) or "{}").get("certified_percent")

    errors, ratchet = [], []
    for source, fn in missing_certified:
        errors.append(f"{source}: certify_aeneas_units.py certifies `{fn}`, which is not a pub fn there")
    for source, fn in sorted(unproved_now - ledger):
        ratchet.append(f"{source}: `{fn}` is not certified by the Lean checker. Add it to "
                       f"tools/certify_aeneas_units.py FIXTURES (see docs/translation-validation.md)")
    for source, fn in sorted(ledger - unproved_now):
        state = "is now certified" if (source, fn) in certified else "no longer exists"
        errors.append(f"{source}: `{fn}` {state}; remove it from {LEDGER} "
                      f"(python3 tools/proof_coverage.py --write)")
    if stored != pct:
        errors.append(f"{LEDGER}: certified_percent is {stored}, measured {pct}; "
                      f"run python3 tools/proof_coverage.py --write")
    if args.base:
        before = ledger_entries(read(args.base, LEDGER))
        if before is not None:
            for source, fn in sorted(ledger - before):
                ratchet.append(f"{source}: `{fn}` was added to the unproved list; new feature "
                               f"functions must ship with a Lean certificate")
        previous = base_percent(args.base)
        if previous is not None and pct < previous:
            ratchet.append(f"certified share fell from {previous}% to {pct}%")
    for host in sorted(hosts - guarded):
        ratchet.append(f"js-dom host `{host}` has no Lean-guarded call in proof/BrowserBoundary.lean")

    report = {
        "feature_functions": len(functions),
        "certified": len(proved),
        "certified_percent": pct,
        "dom_hosts": len(hosts),
        "dom_hosts_guarded": len(hosts & guarded),
    }
    if args.json:
        print(json.dumps(report, indent=2))
    else:
        print(f"Lean-certified feature functions: {len(proved)}/{len(functions)} ({pct}%)")
        print(f"js-dom host calls with Lean-proved guards: {len(hosts & guarded)}/{len(hosts)}")

    exempt = os.environ.get("PROOF_EXEMPT") == "1" or (args.base and exemption(args.base))
    for message in errors:
        print(f"error: {message}", file=sys.stderr)
    for message in ratchet:
        print(f"{'warning' if exempt else 'error'}: {message}", file=sys.stderr)
    if errors or (ratchet and not exempt):
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
