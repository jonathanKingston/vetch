"""Compare Vetch with native Rust on unmodified packages from Cargo's cache."""

from llbc import llbc_decls, llbc_path
from functools import partial
import json
import subprocess

from shared_range_rejections import _changes, _check_mutations, _statements
from validation_timing import TIMINGS
from verify_byte_folds import verify as verify_byte_folds
from verify_byte_tables import verify as verify_byte_tables
from verify_char_predicates import verify_char_predicates
from verify_text_tables import verify as verify_text_tables

NOM_PREDICATES = ("is_alphabetic", "is_digit", "is_hex_digit", "is_oct_digit",
                  "is_alphanumeric", "is_space", "is_newline")
MASKS = ("lower_n_halfway", "lower_n_mask", "nth_bit")


def _signatures(llbc, package, roots):
    """Resolve each requested Rust path to one error-free local definition."""
    data = json.loads(llbc.read_bytes())
    source = data["translated"]
    if data["has_errors"] is not False or source["crate_name"] != package.replace("-", "_"):
        raise ValueError(f"Invalid extraction for {package}")
    functions = [f for f in llbc_decls(source["fun_decls"]) if f and f["item_meta"]["is_local"] is True]
    expected = {}
    for path in roots:
        name = [{"Ident": [part, 0]} for part in path.split("::")]
        matches = [f for f in functions if llbc_path(f["item_meta"]["name"]) == name]
        if len(matches) != 1 or matches[0]["item_meta"]["has_errors"] is not False:
            raise ValueError(f"Expected one error-free local definition of {path}")
        export = path.split("::")[-1]
        if export in expected:
            raise ValueError(f"Duplicate export name for {path}")
        expected[export] = matches[0]["signature"]
    return expected


def extraction_arities(llbc, package, roots):
    return {name: len(sig["inputs"]) for name, sig in _signatures(llbc, package, roots).items()}


VISIBILITY_REFUSAL = "LLBC emission failed: missing public module or same-name re-export evidence\n"


def emit_registry_roots(run, emitter, charon, package, paths, llbc, js, bindings, arities):
    """Resolve exactly one locked registry package. The compiler owns both extractions."""
    metadata = run(["cargo", "metadata", "--locked", "--offline", "--format-version=1"],
                   stdout=subprocess.PIPE)
    matches = [p["id"] for p in json.loads(metadata.stdout)["packages"]
               if p["name"] == package and (p["source"] or "").startswith("registry+")]
    if len(matches) != 1:
        raise ValueError(f"Expected one locked registry package for {package}")
    return run([emitter, llbc, js, bindings, "--cargo-roots", charon, matches[0],
                "--locked", "--offline", "--export-arities", arities,
                *(f"crate::{path}" for path in paths)],
               check=False, capture_output=True, text=True)


def check_arity_report(report, expected, roots):
    def unique(pairs):
        if len(dict(pairs)) != len(pairs):
            raise ValueError(f"Duplicate export arities for {roots}")
        return dict(pairs)

    exports = json.loads(report.read_bytes(), object_pairs_hook=unique)
    if exports != expected or any(type(n) is not int for n in exports.values()):
        raise ValueError(f"Unexpected export arities for {roots}")


def _verify_ptrhash(run, bundle, emitter, temp):
    from test_validation import require_rejection

    paths = ("ptrhash::fast_reduct32", "ptrhash::hash_pilot")
    roots = [f"phf_shared::{path}" for path in paths]
    expected = {"fast_reduct32": 2, "hash_pilot": 2}
    llbc, js = temp / "ptrhash.llbc", temp / "ptrhash.mjs"
    bindings, arities = temp / "ptrhash.json", temp / "ptrhash-arities.json"
    bindings.write_text(json.dumps({"export_only": list(expected)}))
    result = emit_registry_roots(run, emitter, bundle / "charon", "phf_shared", paths,
                                 llbc, js, bindings, arities)
    if result.returncode or result.stdout or result.stderr:
        raise ValueError(f"Unexpected guarded emission result: {result}")

    def signature(left, right):
        def word(width):
            return {"Untagged": {"Scalar": {"Integer": {"Unsigned": width}}}}
        return {"is_unsafe": False, "is_variadic": False, "abi": "Rust",
                "inputs": [word(left), word(right)], "output": word(left)}

    if _signatures(llbc, "phf_shared", roots) != {
        "fast_reduct32": signature("U32", "U32"), "hash_pilot": signature("U64", "U8"),
    }:
        raise ValueError("Unexpected ptrhash Rust signatures")
    check_arity_report(arities, expected, roots)
    if js.with_suffix(".d.mts").read_text().splitlines() != [
        "export function fast_reduct32(p0: number, p1: number): number;",
        "export function hash_pilot(p0: bigint, p1: number): bigint;",
    ]:
        raise ValueError("Unexpected ptrhash declaration types")

    # The exact same bytes, without the compiler-owned Cargo unit, cannot
    # distinguish a gated module from a private macro-generated substitute.
    rejected = temp / "ptrhash-raw.mjs"
    raw = run([emitter, llbc, rejected, bindings, "--selected-roots", *(f"crate::{p}" for p in paths)],
              check=False, capture_output=True, text=True)
    require_rejection(raw, "detached guarded extraction", diagnostic=VISIBILITY_REFUSAL.strip())
    if (raw.stdout or raw.stderr != VISIBILITY_REFUSAL
            or rejected.exists() or rejected.with_suffix(".d.mts").exists()):
        raise ValueError("Unexpected detached ptrhash admission result")


def _verify_bytecount_reexports(run, bundle, emitter, temp, bindings, expected):
    """The public Rust spellings must select the exact native-tested program."""
    output = temp / "public-bytecount"
    report = temp / "public-bytecount-arities.json"
    result = emit_registry_roots(run, emitter, bundle / "charon", "bytecount", tuple(expected),
                                 output.with_suffix(".llbc"), output.with_suffix(".mjs"), bindings, report)
    if result.returncode or result.stdout or result.stderr:
        raise ValueError(f"Bytecount public path selection failed: {result}")
    check_arity_report(report, expected, list(expected))
    for suffix in (".llbc", ".mjs", ".d.mts"):
        if output.with_suffix(suffix).read_bytes() != (temp / f"bytecount{suffix}").read_bytes():
            raise ValueError(f"Bytecount public and definition paths disagree on {suffix}")


def _hint_subset(run, bundle, emitter, temp):
    """Keep the hint proof independent of the unrelated text implementation."""
    roots = [f"oxc_data_structures::branch_hints::{fn}" for fn in ("likely", "unlikely")]
    llbc = temp / "oxc-hints.llbc"
    bindings = temp / "oxc-hints.json"
    run([bundle / "charon", "cargo", "--preset=aeneas", "--sysroot=default",
         "--no-dedup-serialized-ast", *(f"--start-from={r}" for r in roots), f"--dest-file={llbc}",
         "--", "--lib", "-p", "oxc_data_structures", "--locked", "--offline"])
    if extraction_arities(llbc, "oxc_data_structures", roots) != {"likely": 1, "unlikely": 1}:
        raise ValueError("Unexpected Oxc branch hint signatures")
    bindings.write_text(json.dumps({"export_only": ["likely", "unlikely"]}))
    run([emitter, llbc, temp / "oxc-hints.mjs", bindings])


def _hint_mutations(document):
    """A call spelled cold_path is insufficient evidence to discard its effects."""
    table = document["translated"]
    functions = llbc_decls(table["fun_decls"])
    switch, = (s["Switch"] for s in _statements(functions, "likely") if "Switch" in s)
    site, = (s["kind"]["Call"] for b in switch["branches"] for s in b["statements"] if "Call" in s["kind"])
    target = site["call"]["func"]["Regular"]
    index = target["kind"]["Fun"]
    declaration = functions[index]
    dest = site["dest"]["ty"]["Untagged"]["Adt"]
    unit = table["type_decls"][dest["id"]]["Ok"]
    yield from _changes((
        ("identity", llbc_path(declaration["item_meta"]["name"])[-1]["Ident"], 0, "spin_loop"),
        ("disambiguator", llbc_path(declaration["item_meta"]["name"])[-1]["Ident"], 1, 1),
        ("unsafe", declaration["signature"], "is_unsafe", True),
        ("input", declaration["signature"], "inputs", [site["dest"]["ty"]]),
        ("abi", declaration["signature"], "abi", "C"),
        ("generic", target["generics"], "types", [site["dest"]["ty"]]),
        ("dispatch", declaration, "src", "Global"),
        ("unit", unit, "src", "Normal"),
        ("argument", site["call"], "args", [{"Move": site["dest"]}]),
    ))


def _wrapping_mutations(document):
    """Challenge private Wrapping<u32> identity, dispatch and repeated calls."""
    table = document["translated"]
    functions = llbc_decls(table["fun_decls"])
    multiply, add, repeated = (s["Call"] for s in _statements(functions, "displace") if "Call" in s)
    wrapper = table["type_decls"][multiply["dest"]["ty"]["Untagged"]["Adt"]["id"]]["Ok"]
    operator = functions[multiply["call"]["func"]["Regular"]["kind"]["Fun"]]["src"]["TraitImpl"]
    owner = table["trait_decls"][operator["trait_ref"]["id"]]["Ok"]
    implementation = table["trait_impls"][operator["impl_ref"]["id"]]["Ok"]
    operand = repeated["call"]["args"][1]["Move"]["ty"]["Untagged"]["Adt"]
    yield from _changes((
        ("representation", wrapper["layout"][0]["value"]["repr"], "transparent", False),
        ("trait", owner["generics"], "types", []),
        ("dispatch", implementation["methods"][0]["skip_binder"],
         "id", add["call"]["func"]["Regular"]["kind"]["Fun"]),
        ("width", operand["generics"]["types"][0]["Untagged"]["Scalar"]["Integer"], "Unsigned", "U64"),
    ))


def verify(root, bundle, rust_env, temp, *, emitter=None):
    """Run the same shared compiler used by the syntax or certificate batch."""
    harness = root / "tools/crate-parity"
    emitter = emitter or root / "target/emitter/debug/llbc-emit-js"
    env = dict(rust_env, CARGO_TARGET_DIR=str(root / "target/crate-parity"),
               CARGO_PROFILE_DEV_OVERFLOW_CHECKS="true", CARGO_PROFILE_DEV_DEBUG_ASSERTIONS="true",
               CARGO_NET_OFFLINE="true")
    run = partial(TIMINGS.run, cwd=harness, env=env, check=True)
    verify_char_predicates(root, bundle, env, temp, emitter, extraction_arities)
    native = run(["cargo", "run", "--quiet", "--locked", "--offline", "--bin", "vetch-crate-parity"],
                 stdout=subprocess.PIPE)

    _verify_ptrhash(run, bundle, emitter, temp)

    # Only Oxc's str + branch_hints build is extracted in full. Keep all
    # three public definitions together. No extraction includes the native oracle.
    for package, module, expected in (
        ("nom", "nom::character", dict.fromkeys(NOM_PREDICATES, 1)),
        ("oxc_data_structures", "oxc_data_structures",
         {"str::const_str_eq": 2, "branch_hints::likely": 1, "branch_hints::unlikely": 1}),
        ("minimal-lexical", "minimal_lexical::mask", dict.fromkeys(MASKS, 1)),
        ("phf_shared", "phf_shared", {"displace": 4}),
        ("bytecount", "bytecount::naive", {"naive_count": 2, "naive_count_32": 2, "naive_num_chars": 1}),
        ("unicode-ident", "unicode_ident", {"is_xid_start": 1, "is_xid_continue": 1}),
        ("vsimd", "vsimd::hex", {"unhex": 1}),
        ("percent-encoding", "percent_encoding", {"percent_encode_byte": 1}),
    ):
        llbc = temp / f"{package}.llbc"
        bindings = temp / f"{package}.json"
        roots = [f"{module}::{name}" for name in expected]
        expected = {path.split("::")[-1]: arity for path, arity in expected.items()}
        selectors = [] if package == "oxc_data_structures" else [f"--start-from={r}" for r in roots]
        run([bundle / "charon", "cargo", "--preset=aeneas", "--sysroot=default",
             "--no-dedup-serialized-ast", *selectors, f"--dest-file={llbc}",
             "--", "--lib", "-p", package, "--locked", "--offline"])
        if extraction_arities(llbc, package, roots) != expected:
            raise ValueError(f"Unexpected Rust signatures for {package}")
        bindings.write_text(json.dumps({"exports": {n: n for n in expected}, "imports": {}}))
        run([emitter, llbc, temp / f"{package}.mjs", bindings])
        if package == "oxc_data_structures":
            _hint_subset(run, bundle, emitter, temp)
            folder = temp / "hint-mutations"
            folder.mkdir()
            _check_mutations(root, env, folder, llbc, bindings, _hint_mutations,
                             emitter=emitter, kind="branch hint", diagnostic="invalid core::hint::cold_path evidence",
                             diagnostics={"identity": "scalar Core requires local normal callees"})
        if package == "percent-encoding":
            verify_text_tables(root, bundle, env, temp, emitter, extraction_arities)
        if package == "vsimd":
            verify_byte_tables(root, bundle, env, temp, emitter, extraction_arities)
        if package == "bytecount":
            _verify_bytecount_reexports(run, bundle, emitter, temp, bindings, expected)
            verify_byte_folds(root, env, temp / "byte-folds", llbc, bindings, emitter)
        if package == "phf_shared":
            folder = temp / "wrapping-mutations"
            folder.mkdir()
            _check_mutations(root, env, folder, llbc, bindings, _wrapping_mutations,
                             emitter=emitter, kind="Wrapping", diagnostic="invalid standard Wrapping<u32> evidence")
    run(["node", harness / "check.mjs", temp], input=native.stdout, timeout=60)
