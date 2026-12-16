"""Certify Aeneas fixture units with the generic checker, as emitted by the
compact-control emitter and by the default emitter.

usage: certify_aeneas_units.py ROOT BUNDLE OUT EMITTER DEFAULT_EMITTER_PATH SCALAR_MJS [--only NAME[,NAME...]]

For each fixture below, compiles the Rust source with Charon and Aeneas,
exports each listed function with proof/RunAeneasScalar.lean, emits it with
EMITTER (the compact-control scalar-unit-emit) and runs
proof/ValidateAeneasJsMain.lean. Every listed export must be certified and its
certificate must pass Lean's kernel. Then each applicable edit in MUTATIONS is
applied to each module, and the kernel must refute the edited certificate.

Each fixture in DEFAULT_EMITTER is instead emitted by DEFAULT_EMITTER_PATH
(llbc-emit-js, as tools/compile_crate.sh compiles a user's crate), one module per
export: Charon starts from that function, so the module holds it and what it
calls, and imports SCALAR_MJS (the Lean-generated scalar runtime). Every listed
export must be certified against its Aeneas tree in the same way, and the edits
in DEFAULT_MUTATIONS must be refuted.

--only certifies just the named fixtures, so one construct can be checked alone.
Run with the build's oleans and the Aeneas library on LEAN_PATH.
"""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from time import monotonic

# name, Rust source, crate, Aeneas namespace, exports that must certify[, extra exporter flags]
FIXTURES = [
    ("Loops", "tools/aeneas_loop_fixture.rs", "loop_proof_source", "LoopProof",
     ["rotate", "flip", "classify", "record", "calls", "captured", "nested", "guarded"]),
    ("Options", "tools/llbc_optional_scalar_fixture.rs", "optional_scalar_fixture", "OptionSource",
     ["read", "wrap", "either"]),
    ("ByteMatches", "tools/aeneas_byte_matches_fixture.rs", "aeneas_byte_matches_fixture", "ByteMatchSource",
     ["boundary", "grouped", "returning", "looping", "local"]),
    ("DefaultLoops", "tools/default_emitter_fixture.rs", "default_emitter_fixture", "DefaultSource",
     ["pick", "clamp", "rotate", "captured", "flip", "classify", "calls", "nested"]),
    ("Branching", "tools/branching.rs", "branching", "BranchingSource",
     ["equal_u32", "different_u32", "equal_bool", "different_bool"]),
    ("GuardOrder", "tools/guard_order.rs", "guard_order", "GuardOrderSource",
     ["comparison_order", "false_only"]),
    ("VecMacro", "tools/vec_macro.rs", "vec_macro", "VecMacroSource", ["list", "repeated", "empty"]),
    ("CheckedAdd", "tools/checked_add.rs", "checked_add", "CheckedAddSource", ["checked_add"]),
    ("CompareNot", "tools/compare_not.rs", "compare_not", "CompareNotSource",
     ["le_u32", "ge_u32", "not", "outside", "clamp"]),
    ("ConstItems", "tools/const_items.rs", "const_items", "ConstItemsSource", ["capped", "enabled", "tier"]),
    ("Enums", "tools/llbc_fieldless_enum_fixture.rs", "fieldless_enum_fixture", "EnumSource",
     ["zero", "empty_filter", "owned_zero", "refuse_drop"]),
    ("Unsigned", "tools/aeneas_unsigned_fixture.rs", "aeneas_unsigned_fixture", "UnsignedSource",
     ["byte_identity", "byte_constant", "widen", "narrow", "byte_equal", "byte_different", "byte_less",
      "byte_less_equal", "byte_greater", "byte_greater_equal", "call_narrow", "snapshot"]),
    ("Nested", "tools/aeneas_nested_record_fixture.rs", "aeneas_nested_record_fixture", "NestedSource",
     ["pair", "choose"]),
    # Field-less enum matches are exported only on request (--scalar-enum-match).
    ("EnumMatches", "tools/llbc_fieldless_enum_fixture.rs", "fieldless_enum_fixture", "EnumSource",
     ["dispatch"], ["--scalar-enum-match"]),
    ("Results", "tools/aeneas_result_fixture.rs", "aeneas_result_fixture", "ResultSource",
     ["or_zero", "code", "either"]),
    # The u8 comparisons of a default-emitter fixture (#437 certifies the rest
    # through the default emitter).
    ("CompareNotU8", "tools/compare_not.rs", "compare_not", "CompareNotSource",
     ["le_u8", "lt_u8"]),
    ("Generics", "tools/generics.rs", "generics", "GenericsModel",
     ["pick_u32", "pick_bool", "sides_total", "square_total", "rect_total", "mixed", "scores", "chosen_total"],
     ["--inline-record-calls"]),
    ("GenericDispatch", "tools/aeneas_generics_fixture.rs", "aeneas_generics_fixture", "GenericDispatch",
     ["sizes", "padded"]),
]

# Fixtures above emitted by the default emitter (llbc-emit-js) instead of the compact-control one.
DEFAULT_EMITTER = {"VecMacro", "DefaultLoops", "Branching", "GuardOrder", "CheckedAdd", "CompareNot", "ConstItems"}

# Default-emitter exports whose edits are not run: refuting a false claim about
# nested loops makes the kernel exhaust memory (rotate and calls cover loop edits).
NO_MUTATIONS = {"nested"}

# Default-emitter fixtures that Aeneas translates only one export at a time (`const_items.rs`
# has `f64` constants, which Aeneas refuses).
PER_EXPORT_AENEAS = {"ConstItems"}

KERNEL_REJECTION = re.compile(
    r"Tactic `decide` proved that the proposition\s+(Option\.map Tree\.canon \(symExport|AeneasJsCoreCheck\.chkT)"
    r"|\(kernel\) application type mismatch.*?decide\s*\((Option\.map Tree\.canon|AeneasJsCoreCheck\.chkT)", re.S)

# label: (pattern, replacement); applied once, to the first match, where the pattern matches.
MUTATIONS = {
    "negation flipped": (r"=== false", "=== true"),
    "loop bound": (r"> 0\b", "> 1"),
    "assigned state": (r"(\$\w+ = )(\d+);(\s*continue)", lambda m: f"{m.group(1)}{int(m.group(2)) + 1};{m.group(3)}"),
    "result order": (r"\[(\$\w+), (\$\w+)\];\n(\s*)return", r"[\2, \1];\n\3return"),
    "constant changed": (r"(const \$\w+ = )(\d+);", lambda m: f"{m.group(1)}{int(m.group(2)) + 1};"),
    "state updates swapped": (r"(\$\w+) = (\$\w+);\n(\s*)(\$\w+) = (\$\w+);\n(\s*)continue",
                              r"\1 = \5;\n\3\4 = \2;\n\6continue"),
    "null test flipped": (r"([!=])== null", lambda m: ("===" if m.group(1) == "!" else "!==") + " null"),
    "payload field renamed": (r'\["value"\]:', '["other"]:'),
    "none made some": (r"(const \$\w+ = )null;", r'\1{ ["value"]: 0 };'),
    "u8 guard widened": (r"> 255\b", "> 256"),
    "unit made a number": (r"(const \$\w+ = )void 0;(\s*return)", r"\g<1>0;\2"),
    "join break dropped": (r"\n\s*break \$\w+_join;", ""),
    "u8 cast narrowed": (r"% 256;", "% 255;"),
    "nested field renamed": (r'\["before"\]:', '["first"]:'),
    "nested fields swapped": (r"(\$\w+_record)\[0\]\),\n", r"\1[1]),\n"),
    "enum arm result": (r"= 71;", "= 72;"),
    "result arm flipped": (r"\[true, ", "[false, "),
    "result test inverted": (r"if \((!?)(\$\w+)\[0\]\)", lambda m: f"if ({'' if m.group(1) else '!'}{m.group(2)}[0])"),
    "result payload slot": (r"(\$\w+)\[1\];", r"\1[0];"),
    "comparison changed": (r"(= \$\w+ )(<=|>=|===|!==|<|>)( \$\w+;)", lambda m: m.group(1) + {
        "<=": "<", ">=": ">", "===": "!==", "!==": "===", "<": "<=", ">": ">="}[m.group(2)] + m.group(3)),
    "branch arms swapped": (r"return (\$\w+);\n(\s*)\} else \{\n(\s*)return (\$\w+);",
                            r"return \4;\n\2} else {\n\3return \1;"),
    "trait instances swapped": (r"(\$\w+_kernel)\((\$\w+)\);\n(\s*const \$\w+ = )(\$\w+_kernel)\((\$\w+)\);",
                                r"\4(\2);\n\3\1(\5);"),
    "sum operand repeated": (r"checkedAddU32\((\$\w+), (\$\w+)\)", r"checkedAddU32(\1, \1)"),
}


# Edits that keep the module's meaning, so the kernel rightly accepts them.
EQUIVALENT = {
    # Both fields of `Snapshot` hold the argument, so swapping them changes nothing.
    ("Unsigned", "snapshot", "result order"),
    # `flag` returns Ok(true) or Err(false): each payload equals its tag.
    ("Results", "either", "result payload slot"),
}

# The default emitter's spellings: checked helpers from scalar.mjs and numbered locals.
DEFAULT_MUTATIONS = {
    "vector order": (r"(v\d+ = \[)(v\d+), (v\d+), (v\d+)\];", r"\1\3, \2, \4];"),
    "repeat value": (r"Array\(n\).fill\(v\)", "Array(n).fill(0)"),
    "empty vector": (r"v0 = \[\];", "v0 = [0];"),
    "loop bound": (r"\$gt\((\w+), 0\)", r"$gt(\1, 1)"),
    "step changed": (r"\$sub\((\w+), 1\)", r"$sub(\1, 2)"),
    "checked add dropped": (r"\$add\((\w+), 1\)", r"\1"),
    "negation dropped": (r"= !\((\w+)\);", r"= \1;"),
    "literal changed": (r"(\bv\d+ = )(\d+);", lambda m: f"{m.group(1)}{int(m.group(2)) + 1};"),
    "condition negated": (r"if \((v\d+)\) \{", r"if (!\1) {"),
    "returned a constant": (r"(v0 = )(v\d+);(\s*return v0;\n\})", r"\g<1>12345;\3"),
}


def run(cmd, env=None, check=True):
    result = subprocess.run([str(c) for c in cmd], env=env, capture_output=True, text=True)
    if check and result.returncode != 0:
        raise AssertionError(f"{cmd[0]} failed\n{result.stdout[-2000:]}\n{result.stderr[-2000:]}")
    return result


def driver(root, env, out, fn, js, extra=()):
    """Write the certificate for export `fn` of module `js`, which imports the modules in `extra`."""
    certificate = out / f"G{fn}.lean"
    modules = [js.name, js, js.name]
    for spec, file in extra:
        modules += [spec, file, file.name]
    result = run(["lean", "-DwarningAsError=true", "--run", root / "proof/ValidateAeneasJsMain.lean", f"G{fn}",
                  certificate, f"{fn}Artifact", out / f"{fn}Artifact.lean", out / f"{fn}.json",
                  out / f"{fn}.manifest.json", js.name, *modules], env, check=False)
    return result, certificate


def kernel(env, out, certificate):
    return run(["lean", "-j1", "-M8192", "-DElab.async=false", "-DwarningAsError=true", f"--root={out}",
                certificate], env, check=False)


def prepare(root, bundle, rust_env, out, name, source, crate, namespace, exports, flags=(), start_from=None):
    """Compile `source` with Charon and Aeneas and export each listed function's tree.
    With `start_from`, Charon translates only that function and what it calls.
    Returns the LLBC and the Lean environment that sees the artifacts."""
    out.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=f"{out}:{os.environ.get('LEAN_PATH', '')}")
    llbc = out / f"{name}.llbc"
    start = [f"--start-from=crate::{start_from}"] if start_from else []
    run([bundle / "charon", "rustc", "--preset=aeneas", "--sysroot=default", "--no-dedup-serialized-ast", *start,
         f"--dest-file={llbc}", "--", f"--crate-name={crate}", "--crate-type=lib", "--edition=2024",
         "-C", "overflow-checks=on", root / source], rust_env)
    run([bundle / "aeneas", "-backend", "lean", llbc, "-dest", out, "-namespace", namespace], rust_env)
    run(["lean", "-DwarningAsError=true", f"--root={out}", "-o", out / f"{name}.olean", out / f"{name}.lean"], env)
    for fn in exports:
        unit, artifact = out / f"{fn}.json", out / f"{fn}Artifact.lean"
        run(["lean", "-DwarningAsError=true", "--run", root / "proof/RunAeneasScalar.lean", name,
             f"{namespace}.{fn}", unit, artifact, unit.name, "--closed-calls", *flags], env)
        run(["lean", "-j1", "-M8192", "-DElab.async=false", "-DwarningAsError=true", f"--root={out}",
             "-o", out / f"{fn}Artifact.olean", artifact], env)
        (out / f"{fn}.manifest.json").write_text(json.dumps({
            "roots": [f"{namespace}.{fn}"], "exports": [{"name": fn, "function": 0}],
            "boundary": "checked_rust_scalars"}))
    return llbc, env


def certify(root, env, out, label, fn, js, extra=()):
    result, certificate = driver(root, env, out, fn, js, extra)
    if result.returncode != 0 or f"certified: 1 ({fn})" not in result.stdout:
        raise AssertionError(f"{label} was not certified\n{result.stdout}\n{result.stderr}")
    checked = kernel(env, out, certificate)
    if checked.returncode != 0:
        raise AssertionError(f"{label} certificate failed\n{checked.stdout[-3000:]}")
    print(f"{label}: certified", flush=True)


def refuted(root, env, out, label, fn, js, text, mutated, extra=()):
    """The kernel must refute the certificate of the edited module."""
    js.write_text(mutated)
    try:
        result, certificate = driver(root, env, out, fn, js, extra)
        if result.returncode == 0:
            checked = kernel(env, out, certificate)
            if checked.returncode == 0 or not KERNEL_REJECTION.search(checked.stdout + checked.stderr):
                raise AssertionError(f"{fn} mutation {label} was not refused by the kernel\n"
                                     f"{checked.stdout[-3000:]}")
    finally:
        js.write_text(text)
    print(f"  {label}: refused", flush=True)


def certify_fixture(root, bundle, out_root, emitter, default_emitter, scalar, rust_env, fixture):
    name, source, crate, namespace, exports, *flags = fixture
    certified, refused = [], []
    if name not in DEFAULT_EMITTER:
        out = out_root / name
        _, env = prepare(root, bundle, rust_env, out, name, source, crate, namespace, exports, *flags)
        for fn in exports:
            js = out / f"{fn}.mjs"
            run([emitter, "aeneas", out / f"{fn}.json", out / f"{fn}.manifest.json", js])
            certify(root, env, out, f"{name}.{fn}", fn, js)
            certified.append(fn)
            text = js.read_text()
            for label, (pattern, replacement) in MUTATIONS.items():
                mutated, count = re.subn(pattern, replacement, text, count=1)
                if count == 0 or mutated == text or (name, fn, label) in EQUIVALENT:
                    continue
                refuted(root, env, out, label, fn, js, text, mutated)
                refused.append([fn, label])
    else:
        if name not in PER_EXPORT_AENEAS:
            _, env = prepare(root, bundle, rust_env, out_root / name, name, source, crate, namespace, exports)
        for fn in exports:
            out = out_root / name
            if name in PER_EXPORT_AENEAS:
                out = out / fn
                llbc, env = prepare(root, bundle, rust_env, out, name, source, crate, namespace, [fn], start_from=fn)
            else:
                # The export and what it calls, as compile_crate.sh would compile a crate holding only those.
                llbc = out / f"{fn}.llbc"
                run([bundle / "charon", "rustc", "--preset=aeneas", "--sysroot=default", "--no-dedup-serialized-ast",
                     f"--start-from=crate::{fn}", f"--dest-file={llbc}", "--", f"--crate-name={crate}",
                     "--crate-type=lib", "--edition=2024", "-C", "overflow-checks=on", root / source], rust_env)
            runtime = out / "scalar.mjs"
            runtime.write_bytes(scalar.read_bytes())
            extra = [("./scalar.mjs", runtime)]
            bindings = out / f"{fn}.bindings.json"
            bindings.write_text(json.dumps({"exports": {fn: fn}, "imports": {}}))
            js = out / f"{fn}.mjs"
            run([default_emitter, llbc, js, bindings])
            certify(root, env, out, f"{name}.{fn} (default emitter)", fn, js, extra)
            certified.append(fn)
            text = js.read_text()
            for label, (pattern, replacement) in ({} if fn in NO_MUTATIONS else DEFAULT_MUTATIONS).items():
                mutated, count = re.subn(pattern, replacement, text, count=1)
                if count == 0:
                    continue
                refuted(root, env, out, label, fn, js, text, mutated, extra)
                refused.append([fn, label])
    return {"fixture": name, "exports": certified, "mutations": refused}


def main():
    root, bundle, out_root, emitter, default_emitter, scalar = map(Path, sys.argv[1:7])
    only = None
    if sys.argv[7:8] == ["--only"] and len(sys.argv) == 9:
        only = set(sys.argv[8].split(","))
        unknown = only - {fixture[0] for fixture in FIXTURES}
        if unknown:
            raise SystemExit(f"unknown fixtures: {', '.join(sorted(unknown))}")
    elif len(sys.argv) != 7:
        raise SystemExit(__doc__)
    toolchain = re.search(r'channel = "([^"]+)"', (root / "rust-toolchain.toml").read_text()).group(1)
    rust_env = dict(os.environ, RUSTUP_TOOLCHAIN=toolchain)
    # Preserve the serial order even when several fixtures complete out of order.
    selected = [f for default in (False, True) for f in FIXTURES
                if (f[0] in DEFAULT_EMITTER) == default and (only is None or f[0] in only)]
    names = [f[0] for f in selected]
    if not names or len(names) != len(set(names)):
        raise AssertionError("fixture names must be nonempty and unique")
    workers = int(os.environ.get("VETCH_AENEAS_FIXTURE_WORKERS", "1"))
    if workers not in (1, 2):
        raise ValueError("VETCH_AENEAS_FIXTURE_WORKERS must be 1 or 2")
    manifest = os.environ.get("VETCH_AENEAS_FIXTURE_MANIFEST")
    if manifest and Path(manifest).exists():
        raise FileExistsError(manifest)

    def check(fixture):
        return certify_fixture(root, bundle, out_root, emitter, default_emitter, scalar, rust_env, fixture)

    started = monotonic()
    if workers == 1:
        results = list(map(check, selected))
    else:
        # Each fixture writes to its own directory; all cross-fixture inputs
        # are read-only. Wait for both workers and propagate every failure.
        with ThreadPoolExecutor(max_workers=workers) as pool:
            results = list(pool.map(check, selected))
    if [(r["fixture"], r["exports"]) for r in results] != [(f[0], list(f[4])) for f in selected]:
        raise AssertionError("fixture export inventory is incomplete or reordered")
    if manifest:
        with Path(manifest).open("x") as output:
            output.write(json.dumps(results, indent=2) + "\n")
    certified = sum(len(r["exports"]) for r in results)
    refused = sum(len(r["mutations"]) for r in results)
    print(f"aeneas units: {certified} exports certified, {refused} mutations refused.", flush=True)
    print(f"aeneas fixtures: {monotonic() - started:.1f}s with {workers} worker(s).", flush=True)



if __name__ == "__main__":
    main()
