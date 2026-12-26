"""Measure and enforce how much of the compiler's feature corpus Lean certifies.

usage: proof_coverage.py [--base REV] [--json]

A *feature function* is a top-level `pub fn` in a Rust fixture that tests a
compiler feature:

- every `tools/NAME.rs` that `tools/verify.py` compiles with the default
  emitter (`emit_fixture("NAME", ...)`),
- every `tools/NAME.rs` that has a native differential test `tools/NAME_native.rs`,
- every fixture the generic Lean checker certifies (`FIXTURES` in
  `tools/certify_aeneas_units.py`).

The ledger counts functions registered in `certify_aeneas_units.py`. This
inventory reads the fixture definitions. The DOM check evaluates Lean. See tools/certificate_report.py for
the inventory of a completed kernel run and its mutation tests.

`--json` groups registrations by source. The historical `default` and
`compact` keys distinguish the shared LLBC and shared Aeneas inputs.
A function registered for both contributes to each profile and to `overlap`.
It contributes only once to `unique` and the ledger percentage.

Every other feature function must be named in `tools/proof_coverage.json`
under `unproved`. That list is a ratchet:

- an entry that is now certified, or whose function no longer exists, fails
  until it is removed, so the list only shrinks;
- with `--base REV` (CI passes the pull request's base commit), an entry that
  is not in the base's list fails: new feature functions must ship certified;
- with `--base REV`, the certified percentage may not drop below the base's.

The pinned Lean toolchain must be on PATH. Each js-dom host import must have
a signature and a guard module in the evaluated BrowserBoundary registry.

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
import tempfile

ROOT = Path(__file__).resolve().parent.parent
LEDGER = "tools/proof_coverage.json"
ROADMAP = "SYNTAX-ROADMAP.md"
BEGIN = "<!-- begin proof inventory -->"
END = "<!-- end proof inventory -->"
PUB_FN = re.compile(r"^pub (?:const )?fn (\w+)", re.M)
EMIT_FIXTURE = re.compile(r'\bemit_fixture\(\s*"(\w+)"')
HOST_FN = re.compile(r"\bfn (dom_\w+)\s*\(")
LEAN_IMPORT = re.compile(r"^import\s+([A-Za-z_]\w*)\s*$", re.M)


def read(rev, path):
    """File text at a git revision, or in the working tree when rev is None."""
    if rev is None:
        file = ROOT / path
        return file.read_text() if file.exists() else None
    result = subprocess.run(["git", "show", f"{rev}:{path}"], cwd=ROOT, capture_output=True, text=True)
    return result.stdout if result.returncode == 0 else None


def registered_exports():
    """Read the fixture table and its dispatch policy without running the checker."""
    keys = {"FIXTURES", "DEFAULT_EMITTER", "PER_EXPORT_AENEAS"}
    values = {}
    for node in ast.parse(read(None, "tools/certify_aeneas_units.py")).body:
        if not isinstance(node, ast.Assign):
            continue
        for target in node.targets:
            if not isinstance(target, ast.Name) or target.id not in keys:
                continue
            if target.id in values:
                raise SystemExit(f"duplicate fixture setting: {target.id}")
            values[target.id] = ast.literal_eval(node.value)
    if missing := keys - values.keys():
        raise SystemExit(f"missing fixture settings: {sorted(missing)}")
    fixtures, defaults = values["FIXTURES"], values["DEFAULT_EMITTER"]
    names = {fixture[0] for fixture in fixtures}
    if len(names) != len(fixtures) or not names or not all(names):
        raise SystemExit("fixture names must be nonempty and unique")
    if unknown := defaults - names:
        raise SystemExit(f"DEFAULT_EMITTER contains unknown fixtures: {sorted(unknown)}")
    if wrong := values["PER_EXPORT_AENEAS"] - defaults:
        raise SystemExit(f"PER_EXPORT_AENEAS requires DEFAULT_EMITTER: {sorted(wrong)}")

    default, compact = set(), set()
    for name, source, _, _, exports, *_ in fixtures:
        profile = default if name in defaults else compact
        for fn in exports:
            if (source, fn) in profile:
                raise SystemExit(f"{source}: duplicate registration of `{fn}` for the same emitter")
            profile.add((source, fn))
    return default, compact


def registration_counts(functions, default, compact):
    def counts(group):
        in_default, in_compact = group & default, group & compact
        unique = len(in_default | in_compact)
        return {"feature_functions": len(group), "default": len(in_default), "compact": len(in_compact),
                "overlap": len(in_default & in_compact), "unique": unique, "unregistered": len(group) - unique}

    sources = {}
    for source, fn in sorted(functions):
        sources.setdefault(source, set()).add((source, fn))
    return {**counts(functions), "by_source": {src: counts(group) for src, group in sources.items()}}


def feature_sources():
    sources = {f"tools/{name}.rs" for name in EMIT_FIXTURE.findall((ROOT / "tools/verify.py").read_text())}
    for native in (ROOT / "tools").glob("*_native.rs"):
        fixture = native.with_name(native.name.removesuffix("_native.rs") + ".rs")
        if fixture.exists():
            sources.add(fixture.relative_to(ROOT).as_posix())
    return sources


def proof_dependencies(module):
    """Local proof modules `module` imports, in an order Lean can compile them."""
    order, seen = [], set()

    def visit(name):
        path = ROOT / "proof" / f"{name}.lean"
        if name in seen or not path.exists():
            return
        seen.add(name)
        for imported in LEAN_IMPORT.findall(path.read_text()):
            visit(imported)
        order.append(name)

    visit(module)
    return order[:-1]


def lean_bindings_manifest():
    """Compile BrowserBoundary's local imports and evaluate its real registry."""
    proof = ROOT / "proof"
    with tempfile.TemporaryDirectory(prefix="vetch-host-coverage-") as directory:
        out = Path(directory)
        env = dict(os.environ, LEAN_PATH=str(out))
        lean = ["lean", "-DwarningAsError=true"]
        try:
            for name in proof_dependencies("BrowserBoundary"):
                subprocess.run([*lean, f"--root={proof}", "-o", str(out / f"{name}.olean"),
                                str(proof / f"{name}.lean")], env=env, cwd=ROOT, check=True,
                               capture_output=True, text=True)
            completed = subprocess.run([*lean, "--run", str(proof / "BrowserBoundary.lean"), "bindings"],
                                       env=env, cwd=ROOT, check=True, capture_output=True, text=True)
            return json.loads(completed.stdout)
        except subprocess.CalledProcessError as exc:
            raise SystemExit(f"Cannot verify the Lean DOM binding registry: {exc.stderr}\n{exc.stdout}") from exc
        except (OSError, ValueError) as exc:
            raise SystemExit(f"Cannot verify the Lean DOM binding registry: {exc}") from exc


def guarded_host_names(manifest):
    """Recognize only entries with the emitted guard module and a signature."""
    if not isinstance(manifest, dict):
        raise SystemExit("Invalid Lean DOM binding registry")
    imports, signatures = manifest.get("imports"), manifest.get("host_signatures")
    if not isinstance(imports, dict) or not isinstance(signatures, dict) or imports.keys() != signatures.keys():
        raise SystemExit("Lean DOM binding registry imports and signatures do not match")
    for name, binding in imports.items():
        sig = signatures[name]
        if (binding != ["./dom-checked.mjs", name] or not isinstance(sig, list) or len(sig) != 2
                or not isinstance(sig[0], list) or not all(isinstance(v, str) and v for v in sig[0])
                or not isinstance(sig[1], str) or not sig[1]):
            raise SystemExit(f"Invalid Lean DOM binding registry entry: {name}")
    return set(imports)


def fixture_functions(profiles=None):
    default, compact = profiles if profiles is not None else registered_exports()
    certified = default | compact
    sources = feature_sources() | {source for source, _ in certified}
    functions = set()
    for source in sorted(sources):
        text = read(None, source)
        if text is None:
            raise SystemExit(f"{source}: feature fixture is missing")
        functions |= {(source, fn) for fn in PUB_FN.findall(text)}
    return functions


def measure(profiles=None):
    profiles = profiles if profiles is not None else registered_exports()
    functions = fixture_functions(profiles)
    hosts = set()
    for rust in (ROOT / "browser-rust/js-dom/src").glob("*.rs"):
        hosts |= set(HOST_FN.findall(rust.read_text()))
    guarded = guarded_host_names(lean_bindings_manifest())
    return functions, profiles[0] | profiles[1], hosts, guarded


def ledger_entries(text):
    if text is None:
        return None
    return {(source, fn) for source, fns in json.loads(text)["unproved"].items() for fn in fns}


def percent(part, whole):
    return 100.0 * part / whole if whole else 100.0


def roadmap_inventory(text, counts):
    """Replace just the marked inventory, leaving the editorial priorities intact."""
    if text.count(BEGIN) != 1 or text.count(END) != 1 or text.index(END) < text.index(BEGIN):
        raise ValueError(f"{ROADMAP} requires one ordered pair of inventory markers")
    registered, total = counts["unique"], counts["feature_functions"]
    lines = [
        f"The local ledger registers **{registered} of {total}** public fixture functions "
        f"({percent(registered, total):.1f}%).",
        f"It includes {counts['default']} shared LLBC entries and {counts['compact']} shared Aeneas scalar-unit",
        f"entries. The count excludes {counts['overlap']} duplicate registrations.",
        f"The number of unregistered functions is **{counts['unregistered']}**.",
    ]
    remaining = [(row["unregistered"], path) for path, row in counts["by_source"].items()
                 if row["unregistered"]]
    if remaining:
        lines.extend(["", "| Largest gaps by source | Unregistered |", "| --- | ---: |"])
        for n, path in sorted(remaining, key=lambda item: (-item[0], item[1]))[:5]:
            lines.append(f"| [`{Path(path).name}`]({path}) | {n} |")
    return text.partition(BEGIN)[0] + BEGIN + "\n\n" + "\n".join(lines) + "\n\n" + END + text.partition(END)[2]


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
    parser.add_argument("--json", action="store_true", help="include registrations by source and shared input format")
    parser.add_argument("--write", action="store_true",
                        help="refresh the ledger and the marked proof inventory in the syntax roadmap "
                             "(for removing entries; CI still refuses additions)")
    args = parser.parse_args(argv)

    profiles = registered_exports()
    functions, certified, hosts, guarded = measure(profiles)
    proved = functions & certified
    missing_certified = sorted(certified - functions)
    unproved_now = functions - certified
    pct = round(percent(len(proved), len(functions)), 1)

    if args.write:
        roadmap = read(None, ROADMAP)
        if roadmap is not None:
            refreshed = roadmap_inventory(roadmap, registration_counts(functions, *profiles))
            if refreshed != roadmap:
                (ROOT / ROADMAP).write_text(refreshed)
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
        ratchet.append(f"js-dom host `{host}` is absent from the Lean DOM guard registry")

    report = {
        "feature_functions": len(functions),
        "certified": len(proved),
        "certified_percent": pct,
        "dom_hosts": len(hosts),
        "dom_hosts_guarded": len(hosts & guarded),
    }
    if args.json:
        report["registrations"] = registration_counts(functions, *profiles)
        print(json.dumps(report, indent=2))
    else:
        print(f"Registered {len(proved)}/{len(functions)} feature functions for Lean checking ({pct}%).")
        print(f"Lean guard entries match {len(hosts & guarded)}/{len(hosts)} js-dom host names.")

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
