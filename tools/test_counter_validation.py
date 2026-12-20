"""Mutation tests for the counter and scanner builds and their JsCore certificates.

usage: test_counter_validation.py BUILD DIST DRIVER
  BUILD   llbc (counter.mjs + scalar.mjs), core (counter-core.mjs), aeneas (counter-aeneas.mjs),
          shared-llbc (counter-shared-llbc.mjs) or scanner (scanner.mjs + scalar-add.mjs)
  DIST    folder holding the shipped modules
  DRIVER  proof/ValidateCounterJsMain.lean, or proof/ValidateScannerJsMain.lean for the scanner

Each mutated build must be refused: either the untrusted driver cannot parse
it, or Lean's kernel refutes the certificate's claim that the symbolic executor
computes the expected tree (the counter or the scanner tree) from it. The semantic mutations are checked against
their own mutated bytes. An additional stale-certificate control changes the
file after generation and must fail at the exact-bytes theorem. Run inside
the Aeneas `lake env` with the build's oleans on LEAN_PATH.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from test_validation import require_rejection

SHARED = "counter-shared-llbc.mjs"

BUILDS = {
    "shared-llbc": {
        "namespace": "SharedLlbcCounterArtifact",
        "modules": [(SHARED, SHARED)],
        "changes": {
            "lost-write": (SHARED, "$s79_argument[0] = $s85_value;", "$s79_argument[0] = $s81_value;"),
            "wrong-slot": (SHARED, "$s79_argument[0] = $s85_value;", "$s79_argument[1] = $s85_value;"),
            "wrong-alias": (SHARED, "$s10_kernel($s74_value, $s75_value)",
                             "$s10_kernel($s73_value, $s75_value)"),
            "wrong-callee": (SHARED, "$s10_kernel($s74_value, $s75_value)",
                              "$s8_kernel($s74_value, $s75_value)"),
            "guard-missing": (SHARED, "$s2_checkBool($s93_argument);", ""),
            "wrong-return": (SHARED, "return $s78_value;", "return $s72_value;"),
            "wrong-bound": (SHARED, "$s41_value = 10;", "$s41_value = 11;"),
            "hole": (SHARED, "[$s72_value]", "[,$s72_value]"),
            "effectful-void": (SHARED, "void 0;", "void $s8_kernel(1, true);"),
            "reserved-key": (SHARED, '["count"]:', '["__proto__"]:'),
        },
    },
    "llbc": {
        "namespace": "CounterArtifact",
        "modules": [("counter.mjs", "counter.mjs"), ("./scalar.mjs", "scalar.mjs")],
        "changes": {
            "arithmetic": ("counter.mjs", "$add(v6, 1)", "$sub(v6, 1)"),
            "comparison": ("counter.mjs", "$lt(v5, 10)", "$gt(v5, 10)"),
            "bound": ("counter.mjs", "$lt(v5, 10)", "$lt(v5, 11)"),
            "branch": ("counter.mjs", "if (v4) {", "if (v2) {"),
            "record-write": ("counter.mjs", "v1.count = v3;", "v1.count = v4;"),
            "record-alias": ("counter.mjs", "v6 = v3;", "v6 = { count: v4 };"),
            "callee": ("counter.mjs", "$f27(v6, v7)", "$f20(v6, v7)"),
            "guard": ("counter.mjs", "value > 0xffffffff", "value > 10"),
            "import": ("counter.mjs", 'from "./scalar.mjs"', 'from "./other.mjs"'),
            "helper-bound": ("scalar.mjs", "value > 4294967295", "value > 10"),
            "helper-swap": ("scalar.mjs", "return y < x;", "return x < y;"),
            "return-newline": ("counter.mjs", "return v0;", "return\nv0;"),
            "literal-leading-zero": ("counter.mjs", "$lt(v5, 10)", "$lt(v5, 010)"),
            "extra-statement": ("counter.mjs", "v3 = v2;", "v3 = v2; v1 = 0;"),
        },
    },
    "core": {
        "namespace": "CoreCounterArtifact",
        "modules": [("counter-core.mjs", "counter-core.mjs")],
        "changes": {
            "add-to-sub": ("counter-core.mjs", "$s0_checkedAddU32($s14_value, $s15_value)",
                           "$s4_checkedSubU32($s14_value, $s15_value)"),
            "comparison": ("counter-core.mjs", "$s29_value < $s30_value", "$s29_value > $s30_value"),
            "bound": ("counter-core.mjs", "$s30_value = 10", "$s30_value = 11"),
            "branch": ("counter-core.mjs", "if ($s59_value)", "if (!$s59_value)"),
            "transfer": ("counter-core.mjs", "$s25_block($s57_argument, $s58_argument",
                         "$s25_block($s58_argument, $s57_argument"),
            "helper-bound": ("counter-core.mjs", "$s3_sum > 0xffffffff", "$s3_sum > 10"),
            "record-write": ("counter-core.mjs", "v1.count = v3;", "v1.count = v4;"),
            "guard": ("counter-core.mjs", "value > 0xffffffff", "value > 10"),
            "return-newline": ("counter-core.mjs", "return $s17_value;", "return\n$s17_value;"),
            "legacy-name-alias": ("counter-core.mjs", "const $s14_value = $s9_argument",
                                  "const $s14_value = v1009"),
            "extra-statement": ("counter-core.mjs", "const $s14_value = $s9_argument;",
                                "const $s14_value = $s9_argument; globalThis.bad = 1;"),
        },
    },
    "aeneas": {
        "namespace": "AeneasCounterArtifact",
        "modules": [("counter-aeneas.mjs", "counter-aeneas.mjs")],
        "changes": {
            "add-to-sub": ("counter-aeneas.mjs", "$s4_checkedAddU32($s29_argument, $s31_value)",
                           "$s8_checkedSubU32($s29_argument, $s31_value)"),
            "comparison": ("counter-aeneas.mjs", "$s34_argument < $s36_value", "$s34_argument > $s36_value"),
            "bound": ("counter-aeneas.mjs", "$s36_value = 10", "$s36_value = 11"),
            "branch": ("counter-aeneas.mjs", "if ($s40_argument)", "if ($s39_argument)"),
            "transfer": ("counter-aeneas.mjs", "$s33_block($s39_argument, $s40_argument)",
                         "$s33_block($s40_argument, $s39_argument)"),
            "helper-bound": ("counter-aeneas.mjs", "$s7_sum > 0xffffffff", "$s7_sum > 10"),
            "guard-definition": ("counter-aeneas.mjs", "$s1_value > 0xffffffff", "$s1_value > 10"),
            "guard-call": ("counter-aeneas.mjs", "$s0_checkU32($s42_argument);", "$s2_checkBool($s42_argument);"),
            "guard-missing": ("counter-aeneas.mjs", "$s2_checkBool($s46_argument);\n", ""),
            "return-newline": ("counter-aeneas.mjs", "return $s13_argument;", "return\n$s13_argument;"),
            "function-name-alias": ("counter-aeneas.mjs", "return $s12_block(", "return $f12("),
            "extra-statement": ("counter-aeneas.mjs", "const $s36_value = 10;",
                                "const $s36_value = 10; globalThis.bad = 1;"),
        },
    },
    "scanner": {
        "namespace": "ScannerArtifact",
        "modules": [("scanner.mjs", "scanner.mjs"), ("./scalar-add.mjs", "scalar-add.mjs")],
        "changes": {
            "loop-bound": ("scanner.mjs", "offset < chunk.length", "offset <= chunk.length"),
            "loop-label": ("scanner.mjs", "$loop0: while", "$loop1: while"),
            "index": ("scanner.mjs", "byte = chunk[offset];", "byte = chunk[phase];"),
            "increment": ("scanner.mjs", "offset += 1;", "offset += 2;"),
            "start": ("scanner.mjs", "offset = 0;", "offset = 1;"),
            "case-label": ("scanner.mjs", "case 35:", "case 36:"),
            "newline-continue": ("scanner.mjs", "phase = 0;\n        continue $loop0;", "phase = 0;"),
            "fall-through": ("scanner.mjs", "continue $loop0;\n        }\n        break;", "continue $loop0;\n        }"),
            "loose-equality": ("scanner.mjs", "phase === 1", "phase == 1"),
            "unchecked-add": ("scanner.mjs", "($add(headings, 1))", "(headings + 1)"),
            "phase-reset": ("scanner.mjs", "phase = 2;", "phase = 1;"),
            "byte-guard": ("scanner.mjs", "value.length > 0xffffffff", "value.length > 0xfffffffe"),
            "guard-missing": ("scanner.mjs", "  $u32(headings);\n", ""),
            "import": ("scanner.mjs", 'from "./scalar-add.mjs"', 'from "./scalar.mjs"'),
            "export": ("scanner.mjs", "as scan }", "as scanner }"),
            "return-record": ("scanner.mjs", "headings: headings", "headings: phase"),
            "return-newline": ("scanner.mjs", "return {", "return\n{"),
            "literal-leading-zero": ("scanner.mjs", "case 10:", "case 010:"),
            "undeclared-local": ("scanner.mjs", "let v0, offset, byte;", "let v0, offset;"),
            "extra-statement": ("scanner.mjs", "phase = 2;", "phase = 2; headings = 0;"),
            "helper-bound": ("scalar-add.mjs", "value > 4294967295", "value > 10"),
        },
    },
}
# Exporting `update` as `update_mut` (or the reverse) is not a mutation: both
# exports implement the same Aeneas tree, so the executor rightly accepts it.

PARSE_REJECTION = "translation validation rejected"
# A false `Computes` claim is refused either by `decide` itself or, when the
# kernel does the evaluation, by a type mismatch on `decide (Computes ...)`.
# Anything else (a missing lemma, a timeout) is a test failure.
KERNEL_REJECTION = re.compile(
    r"Tactic `decide` proved that the proposition\s+Computes program"
    r"|\(kernel\) application type mismatch.*?decide \(Computes program", re.S)


def run_mutations(build, mutations, check):
    # Both the LLBC and Core counter batches have lost Linux runners
    # (exit 143) with three concurrent kernel evaluations. Bound their
    # overlap without changing any proof budget or rejection criterion.
    serial_counter = build in ("llbc", "core")
    workers = 1 if serial_counter or build in ("shared-llbc", "scanner") else 3

    def run(item):
        label, files = item
        if serial_counter:
            print(f"{build} mutation {label}: start", flush=True)
        outcome = check(label, files)
        if serial_counter:
            print(f"{build} mutation {label}: rejected by {outcome}", flush=True)
        return outcome

    with ThreadPoolExecutor(max_workers=workers) as pool:
        return dict(zip(mutations, pool.map(run, mutations.items()), strict=True))


def main():
    build, dist, driver = sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3])
    config = BUILDS[build]
    entry = config["modules"][0][1]
    sources = {name: (dist / name).read_text() for _, name in config["modules"]}
    mutations = {}
    for label, (name, old, new) in config["changes"].items():
        assert old in sources[name], f"{build} mutation {label} no longer matches {name}"
        mutations[label] = {**sources, name: sources[name].replace(old, new, 1)}
    mutations["trailing"] = {**sources, entry: sources[entry] + "globalThis.bad = 1;\n"}
    mutations["duplicate"] = {**sources, entry: sources[entry] + sources[entry]}

    if build == "shared-llbc":
        mutations["stale-bytes"] = sources

    def check(folder, label, files):
        root = folder / label
        (root / "dist").mkdir(parents=True)
        (root / "proof" / "generated").mkdir(parents=True)
        certificate = root / "proof" / "generated" / f"{config['namespace']}.lean"
        args = [config["namespace"], certificate, entry]
        for specifier, name in config["modules"]:
            (root / "dist" / name).write_text(files[name])
            args += [specifier, root / "dist" / name, f"../../dist/{name}"]
        flags = ["-j1", "-M8192", "-DElab.async=false"] if build == "shared-llbc" else []
        result = subprocess.run(["lean", *flags, "-DwarningAsError=true", "--run", driver, *args],
                                capture_output=True, text=True, timeout=90)
        if result.returncode != 0:
            if label == "stale-bytes":
                raise AssertionError("Original shared module must parse before the bytes change")
            require_rejection(result, f"{build} mutation {label}", diagnostic=PARSE_REJECTION)
            if certificate.exists():
                raise AssertionError(f"{label}: rejected module produced a certificate")
            return "parser"
        if label == "stale-bytes":
            # A trailing newline leaves parsing and both computed trees unchanged.
            (root / "dist" / entry).write_text(files[entry] + "\n")
        if build in ("llbc", "core"):
            print(f"{build} mutation {label}: checking certificate", flush=True)
        result = subprocess.run(["lean", *flags, "-DwarningAsError=true", f"--root={certificate.parent}", certificate],
                                capture_output=True, text=True, timeout=600)
        if label == "stale-bytes":
            diagnostic = require_rejection(result, f"{build} stale certificate", mode="kernel-false-claim")
            line = next(i for i, text in enumerate(certificate.read_text().splitlines(), 1)
                        if text.startswith("theorem bytes_match0 "))
            if not re.search(rf":{line}:\d+: error:", diagnostic):
                raise AssertionError(f"Stale bytes failed outside bytes_match0\n{diagnostic}")
            return "bytes"
        require_rejection(result, f"{build} mutation {label} certificate")
        if not KERNEL_REJECTION.search(result.stdout + result.stderr):
            raise AssertionError(f"{label}: certificate failed for a reason other than the executor\n{result.stdout}")
        return "kernel"

    with tempfile.TemporaryDirectory() as folder:
        folder = Path(folder)
        outcomes = run_mutations(build, mutations, lambda label, files: check(folder, label, files))
    if build == "shared-llbc":
        parser_cases = {"hole", "effectful-void", "reserved-key", "trailing", "duplicate"}
        for label, how in outcomes.items():
            expected = "bytes" if label == "stale-bytes" else "parser" if label in parser_cases else "kernel"
            if how != expected:
                raise AssertionError(f"{label}: expected {expected} refusal, got {how}")
    parsed = sum(1 for how in outcomes.values() if how == "parser")
    stale = sum(1 for how in outcomes.values() if how == "bytes")
    extra = f", {stale} by the exact-bytes theorem" if stale else ""
    print(f"{build}: {len(mutations)} mutations rejected ({parsed} by the parser, "
          f"{len(mutations) - parsed - stale} by the kernel-checked symbolic executor{extra}).", flush=True)


if __name__ == "__main__":
    main()
