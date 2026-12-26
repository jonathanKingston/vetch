"""Mutation tests for the counter and scanner builds and their JsCore certificates.

usage: test_counter_validation.py BUILD DIST DRIVER
  BUILD   llbc (counter.mjs), core (counter-core.mjs), aeneas (counter-aeneas.mjs),
          shared-llbc (counter-shared-llbc.mjs) or scanner (scanner.mjs)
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
from certify_crate import parser_checked, reflected_binding
from test_validation import require_rejection

LLBC = "counter.mjs"
CORE = "counter-core.mjs"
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
        "modules": [(LLBC, LLBC)],
        "changes": {
            "arithmetic": (LLBC, "$s15_checkedSubU32($s49_value, $s50_value)",
                           "$s11_checkedAddU32($s49_value, $s50_value)"),
            "comparison": (LLBC, "$s40_value < $s41_value", "$s40_value > $s41_value"),
            "bound": (LLBC, "$s41_value = 10", "$s41_value = 11"),
            "branch": (LLBC, "if ($s42_value)", "if ($s39_argument)"),
            "record-write": (LLBC, "$s79_argument[0] = $s85_value;", "$s79_argument[0] = $s82_value;"),
            "record-alias": (LLBC, "$s77_value = $s74_value[0]", "$s77_value = $s73_value[0]"),
            "callee": (LLBC, "$s10_kernel($s74_value, $s75_value)", "$s6_recordCopy($s74_value)"),
            "guard": (LLBC, "$s1_value > 0xffffffff", "$s1_value > 10"),
            # The shared module is self-contained. Inject an unresolved import
            # and mutate the checked arithmetic and comparison in the module.
            "import": (LLBC, "function $s0_checkU32",
                       'import { addU32 as $add } from "./other.mjs";\nfunction $s0_checkU32'),
            "helper-bound": (LLBC, "$s14_sum > 0xffffffff", "$s14_sum > 10"),
            "helper-swap": (LLBC, "$s64_value > $s65_value", "$s65_value > $s64_value"),
            "return-newline": (LLBC, "return $s78_value;", "return\n$s78_value;"),
            "literal-leading-zero": (LLBC, "$s41_value = 10;", "$s41_value = 010;"),
            "extra-statement": (LLBC, "$s79_argument[0] = $s85_value;",
                                "$s79_argument[0] = $s85_value; $s79_argument[0] = 0;"),
        },
    },
    "core": {
        "namespace": "CoreCounterArtifact",
        "modules": [(CORE, CORE)],
        "changes": {
            "add-to-sub": (CORE, "$s11_checkedAddU32($s25_value, $s26_value)",
                           "$s15_checkedSubU32($s25_value, $s26_value)"),
            "comparison": (CORE, "$s64_value > $s65_value", "$s64_value < $s65_value"),
            "bound": (CORE, "$s65_value = 0", "$s65_value = 1"),
            "branch": (CORE, "if ($s69_value)", "if (!$s69_value)"),
            "transfer": (CORE, "$s36_block($s67_argument, $s68_argument",
                         "$s36_block($s68_argument, $s67_argument"),
            "helper-bound": (CORE, "$s18_sum < 0", "$s18_sum < 1"),
            "record-write": (CORE, "$s79_argument[0] = $s85_value;", "$s79_argument[0] = $s83_value;"),
            "guard": (CORE, "$s1_value < 0", "$s1_value < 1"),
            "return-newline": (CORE, "return $s28_value;", "return\n$s28_value;"),
            "legacy-name-alias": (CORE, "const $s25_value = $s20_argument", "const $s25_value = v1020"),
            "extra-statement": (CORE, "const $s25_value = $s20_argument;",
                                "const $s25_value = $s20_argument; globalThis.bad = 1;"),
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
        "modules": [("scanner.mjs", "scanner.mjs")],
        "changes": {
            "loop-bound": ("scanner.mjs", "$q < $r", "$q <= $r"),
            "loop-label": ("scanner.mjs", "continue;", "continue $missing;"),
            "index": ("scanner.mjs", "$n[$t]", "$n[$o]"),
            "increment": ("scanner.mjs", "$f($q, 1)", "$f($q, 2)"),
            "start": ("scanner.mjs", "let $q = 0;", "let $q = 1;"),
            "case-label": ("scanner.mjs", "$u === 35", "$u === 36"),
            "newline-continue": ("scanner.mjs", "$o = 0;\n\t\t\t$q = $v;\n\t\t\tcontinue;", "$o = 0;"),
            "fall-through": ("scanner.mjs", "$o = 1;\n\t\t\t\t$q = $v;\n\t\t\t\tcontinue;", "$o = 1;"),
            "loose-equality": ("scanner.mjs", "$o === 1", "$o == 1"),
            "unchecked-add": ("scanner.mjs", "$f($p, 1)", "$p + 1"),
            "phase-reset": ("scanner.mjs", "$o = 2;", "$o = 1;"),
            "byte-guard": ("scanner.mjs", "$A.length > 0xffffffff", "$A.length > 0xfffffffe"),
            "guard-missing": ("scanner.mjs", "\t$a($C);\n", ""),
            "import": ("scanner.mjs", "function $f($g, $h) {",
                       'import { addU32 as $f } from "./scalar-add.mjs";\nfunction $unused($g, $h) {'),
            "export": ("scanner.mjs", "as scan }", "as scanner }"),
            "return-record": ("scanner.mjs", '["headings"]: $e[1]', '["headings"]: $e[0]'),
            "return-newline": ("scanner.mjs", "return {", "return\n{"),
            "literal-leading-zero": ("scanner.mjs", "$u === 10", "$u === 010"),
            "undeclared-local": ("scanner.mjs", "let $q = 0;", "$q = 0;"),
            "extra-statement": ("scanner.mjs", "$o = 2;", "$o = 2; $p = 0;"),
            "helper-bound": ("scanner.mjs", "$i > 0xffffffff", "$i > 10"),
            "index-guard": ("scanner.mjs", "$t >= 0xffffffff", "$t >= 0xfffffffe"),
            "result-order": ("scanner.mjs", "return [$o, $p];", "return [$p, $o];"),
            "unchecked-offset": ("scanner.mjs", "$f($q, 1)", "$q + 1"),
        },
    },
}
# Exporting `update` as `update_mut` (or the reverse) is not a mutation: both
# exports implement the same Aeneas tree, so the executor rightly accepts it.

# These modules are standalone shared outputs. Check the precise rejection
# layer for each edit, including a separate exact-byte failure after parsing.
PARSER_CASES = {
    "llbc": {"import", "literal-leading-zero", "return-newline", "trailing", "duplicate"},
    "core": {"extra-statement", "return-newline", "trailing", "duplicate"},
    "shared-llbc": {"hole", "effectful-void", "reserved-key", "trailing", "duplicate"},
    "scanner": {"import", "literal-leading-zero", "loop-label", "loose-equality",
                "return-newline", "trailing", "duplicate"},
}

PARSE_REJECTION = "translation validation rejected"


def check_refusal(result, proof, namespace, entry, label):
    """The parser proof must succeed even when the bytes or the executor claim fail."""
    diagnostic = require_rejection(result, f"{namespace} {label}", mode="kernel-false-claim")
    if not reflected_binding(proof, namespace, entry, f"../../dist/{entry}") or not parser_checked(result, namespace):
        raise AssertionError(f"{label}: missing kernel-checked parser equality for {entry}\n{diagnostic}")

    stale = label == "stale-bytes"
    allowed = {i for i, text in enumerate(proof.splitlines(), 1)
               if (text.startswith("theorem bytes_match0 ") if stale else " : Computes program " in text)}
    errors = re.findall(r"^(.+\.lean):(\d+):\d+: error:", diagnostic, re.M)
    if (not errors or len(errors) != diagnostic.count("error:")
            or any(Path(file).name != f"{namespace}.lean" or int(line) not in allowed for file, line in errors)):
        raise AssertionError(f"{label}: certificate failed outside the expected theorem\n{diagnostic}")
    if stale:
        return "bytes"
    if not re.search(r"\(kernel\) application type mismatch.*?decide \(Computes program", diagnostic, re.S):
        raise AssertionError(f"{label}: expected a refuted executor claim\n{diagnostic}")
    return "kernel"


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
        if build in ("llbc", "core") and sources[name].count(old) != 1:
            raise AssertionError(f"{build} mutation {label} no longer has a unique site")
        mutations[label] = {**sources, name: sources[name].replace(old, new, 1)}
    mutations["trailing"] = {**sources, entry: sources[entry] + "globalThis.bad = 1;\n"}
    mutations["duplicate"] = {**sources, entry: sources[entry] + sources[entry]}

    if build in PARSER_CASES:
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
        flags = ["-j1", "-M8192", "-DElab.async=false"] if build in PARSER_CASES else []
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
        return check_refusal(result, certificate.read_text(), config["namespace"], entry, label)

    with tempfile.TemporaryDirectory() as folder:
        folder = Path(folder)
        outcomes = run_mutations(build, mutations, lambda label, files: check(folder, label, files))
    if build in PARSER_CASES:
        parser_cases = PARSER_CASES[build]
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
