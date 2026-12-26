"""Compare scalar traversals and locked Oxc, syn and unicode-ident sources against Rust."""

from llbc import llbc_decls
from functools import partial
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
import tarfile
import tomllib

from shared_range_rejections import _changes, _check_mutations, _statements
from validation_timing import TIMINGS
from verify_trie_calls import mutations as trie_mutations, verify_changed_trie


def _module(cache, package, path):
    """Read one original file without resolving another Cargo dependency tree."""
    stem = f'{package["name"]}-{package["version"]}'
    for archive in cache.glob(f"*/{stem}.crate"):
        data = archive.read_bytes()
        if hashlib.sha256(data).hexdigest() != package["checksum"]:
            continue
        with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as source:
            return source.extractfile(f"{stem}/src/{path}").read()
    raise ValueError(f"Missing checksum-matched {stem} in {cache}")


def _syn_next_chr(cache, packages):
    """Both locked syn releases currently contain the same private helper."""
    copies = set()
    for package in packages:
        if package["name"] == "syn":
            source = _module(cache, package, "lit.rs")
            matches = re.findall(rb"(?m)^ +(fn next_chr\(s: &str\) -> char \{[^{}]+\})$", source)
            if len(matches) != 1:
                raise ValueError(f"Review syn {package['version']} next_chr extraction")
            copies.add(matches[0])
    if len(copies) != 1:
        raise ValueError("Expected one common next_chr implementation in the locked syn sources")
    return copies.pop() + b"\n"


def _xid_sources(cache, packages, folder, run):
    """Compile the unmodified crate and retain both isolated ASCII controls."""
    package, = (p for p in packages if p["name"] == "unicode-ident")
    source = _module(cache, package, "lib.rs")
    tables = _module(cache, package, "tables.rs")
    (folder / "lib.rs").write_bytes(source)
    (folder / "tables.rs").write_bytes(tables)
    run(["rustc", "--edition=2021", "--crate-name=unicode_ident", "--crate-type=rlib",
         "-C", "overflow-checks=on", "lib.rs"])
    constants = []
    arms = []
    for kind in (b"start", b"continue"):
        label = b"ASCII_" + kind.upper()
        constant, = re.findall(rb"(?m)^pub\(crate\) const " + label + rb": u128 = 0x[0-9a-f]+;$", tables)
        arm, = re.findall(
            rb"(?m)^pub fn is_xid_" + kind + rb"\(ch: char\) -> bool \{\n"
            rb"    if ch\.is_ascii\(\) \{\n        return " + label + rb" & [^;\n]+;\n    \}$",
            source,
        )
        constants.append(constant)
        arms.append(arm + b"\n    false\n}")
    # The controls return false outside ASCII. The full roots are extracted
    # directly from lib.rs, including their original table reads.
    isolated = folder / "xid_ascii.rs"
    isolated.write_bytes(b"\n".join([b"#![forbid(unsafe_code)]", b"mod tables {", *constants,
                                     b"}", b"use tables::*;", *arms, b""]))
    return isolated, folder / "lib.rs"


def _mutations(document):
    functions = llbc_decls(document["translated"]["fun_decls"])
    switch, = (s["Switch"] for s in _statements(functions, "is_regular_line_terminator") if "Switch" in s)
    data = switch["data"]
    call, = (s["Call"] for s in _statements(functions, "is_line_terminator") if "Call" in s)
    yield from _changes((
        ("copy", data["scrutinee"]["Value"]["Copy"], 1, {}),
        ("literal", data["branches"][0][0]["Untagged"]["kind"], "Char", "ab"),
        ("call", call["call"], "safety", "Unsafe"),
    ))


def verify_char_predicates(root, bundle, env, temp, emitter, extraction_arities):
    # Compile the self-contained modules and helper directly. This avoids
    # rebuilding parser dependencies in every native and certificate batch.
    folder = temp / "char-predicates"
    folder.mkdir()
    cache = Path(env.get("CARGO_HOME", Path.home() / ".cargo")) / "registry/cache"
    packages = tomllib.loads((root / "emitter/Cargo.lock").read_text())["package"]
    run = partial(TIMINGS.run, cwd=folder, env=env, check=True, timeout=60)

    def emit(module, source, names, *, target=None, edition=2024):
        stem = f"{module}-wasm" if target else module
        llbc = folder / f"{stem}.llbc"
        roots = [f"{module}::{n}" for n in names]
        flags = [f"--target={target}"] if target else []
        run([bundle / "charon", "rustc", "--preset=aeneas", "--sysroot=default",
             "--no-dedup-serialized-ast", *(f"--start-from={r}" for r in roots),
             f"--dest-file={llbc}", "--", f"--crate-name={module}", "--crate-type=lib",
             f"--edition={edition}", "-C", "overflow-checks=on", *flags, source])
        if extraction_arities(llbc, module, roots) != dict.fromkeys(names, 1):
            raise ValueError(f"Unexpected character signatures for {stem}")
        layout, = json.loads(llbc.read_bytes())["translated"]["target_information"]
        if (layout["value"]["target_pointer_size"] != (4 if target else 8)
                or (target and layout["key"] != target)):
            raise ValueError(f"Unexpected target for {llbc.name}")
        bindings = folder / f"{stem}.json"
        bindings.write_text(json.dumps({"export_only": names}))
        run([emitter, llbc, folder / f"{stem}.mjs", bindings])
        return llbc, bindings

    for name, path, names in (
        ("oxc_syntax", "line_terminator.rs", (
            "is_regular_line_terminator", "is_irregular_line_terminator", "is_line_terminator")),
        ("oxc_regular_expression", "parser/reader/characters.rs", ("is_line_terminator",)),
    ):
        package, = (p for p in packages if p["name"] == name)
        module = Path(path).stem
        source = folder / f"{module}.rs"
        source.write_bytes(_module(cache, package, path))
        llbc, bindings = emit(module, source, names)
        if module == "line_terminator":
            _check_mutations(root, env, folder, llbc, bindings, _mutations, emitter=emitter,
                             kind="char", diagnostic="expected a closed character predicate")

    # Keep the native helper private. The isolated extraction changes only
    # visibility so Charon and the emitter can select it as a public root.
    private = _syn_next_chr(cache, packages)
    (folder / "syn_private.rs").write_bytes(private)
    public = folder / "syn_char.rs"
    public.write_bytes(b"pub " + private)
    emit("syn_char", public, ("next_chr",))
    emit("syn_char", public, ("next_chr",), target="wasm32-unknown-unknown")

    isolated, original = _xid_sources(cache, packages, folder, run)
    xid = ("is_xid_start", "is_xid_continue")
    emit("xid_ascii", isolated, xid)
    emit("xid_ascii", isolated, xid, target="wasm32-unknown-unknown")
    host, _ = emit("unicode_ident", original, xid, edition=2021)
    emit("unicode_ident", original, xid, target="wasm32-unknown-unknown", edition=2021)

    # Select each root alone so a refusal cannot be supplied by its sibling.
    for name in xid:
        selected = folder / f"only-{name}.json"
        selected.write_text(json.dumps({"export_only": [name]}))
        run([emitter, host, selected.with_suffix(".mjs"), selected])
        with TIMINGS.stage(f"unicode-ident {name} refusals"):
            _check_mutations(root, env, folder, host, selected, partial(trie_mutations, root_name=name),
                             emitter=emitter, kind=f"unicode-ident {name}",
                             diagnostic="expected a closed character predicate")
    verify_changed_trie(run, emitter, folder, host)

    harness = root / "tools/crate-parity"
    oracle = folder / "char_oracle.rs"
    oracle.write_bytes((harness / "char_oracle.rs").read_bytes())
    native = folder / "native"
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "--extern", "unicode_ident=libunicode_ident.rlib", oracle, "-o", native])
    results = run([native], stdout=subprocess.PIPE)
    run(["node", harness / "check_chars.mjs", folder], input=results.stdout)


def verify_char_iteration(llbc, reject):
    """Check the identities and control edges erased by a chars() traversal."""
    document = json.loads(llbc.read_bytes())
    functions = llbc_decls(document["translated"]["fun_decls"])
    steps = _statements(functions, "without_spaces")
    methods = [s["Call"]["call"]["func"]["Regular"]["kind"]["Fun"] for s in steps if "Call" in s]
    chars, = (i for i in methods if functions[i]["item_meta"]["diagnostic_item"] == "str_chars")
    loop, = (s["Loop"] for s in steps if "Loop" in s)
    body = [s["kind"] for s in loop["statements"]]
    advance, = (s["Call"]["call"]["func"]["Regular"]["kind"] for s in body if "Call" in s)
    match = next(s["Switch"]["data"] for s in body if "Switch" in s)
    payload = next(s["Assign"][1]["Use"][0]["Copy"] for s in body
                   if "Assign" in s and "Use" in s["Assign"][1])
    bindings = llbc.with_name("chars.json")
    bindings.write_text(json.dumps({"export_only": ["without_spaces"]}))
    for diagnostic, cases in [
        ("invalid str::chars iterator or method identity", (
            ("diagnostic", functions[chars]["item_meta"], "diagnostic_item", None),
            ("next", advance, "Fun", chars),
        )),
        ("expected a closed traversal of str::chars", (
            ("discriminant", match, "fallback", 1),
            ("copy", payload, 1, {}),
        )),
    ]:
        for label in _changes(cases):
            path = llbc.with_name(f"char-iteration-{label}.llbc")
            path.write_text(json.dumps(document, separators=(",", ":")))
            reject(path, diagnostic, bindings)


def verify_char_loops(root, native, host, wasm, reject, focused):
    """Exercise actual host and wasm32 profiles with the same Rust inputs."""
    run = partial(subprocess.run, cwd=root, check=True, timeout=60)
    for source in [host, wasm]:
        run([root / "target/emitter/debug/llbc-emit-js",
             source, source.with_suffix(".mjs"), root / "bindings.json"])
    run(["node", "tools/char_loops.mjs", native, host.with_suffix(".mjs"), wasm.with_suffix(".mjs")])
    controls = focused(
        "count_native", "balance", "first", "last", "first_or_question", "has_first",
        "starts_with_digit", "ends_with_marker", source="char_loops",
    )
    document = json.loads(controls.read_bytes())
    functions = llbc_decls(document["translated"]["fun_decls"])
    chars, count = (k["Call"] for k in _statements(functions, "count_native") if "Call" in k)
    count_method = count["call"]["func"]["Regular"]["kind"]
    steps = _statements(functions, "balance")
    start = next(k["Call"] for k in steps if "Call" in k)
    body = next(k["Loop"]["statements"] for k in steps if "Loop" in k)
    switch, = (s["kind"]["Switch"] for s in body
               if "Switch" in s["kind"] and "Value" in s["kind"]["Switch"]["data"]["scrutinee"])
    labels = switch["data"]["branches"]
    operation = switch["branches"][0]["statements"][0]["kind"]["Assign"][1]["BinaryOp"]
    for diagnostic, change in [
        ("invalid str::chars iterator or method identity", (
            "count", count_method, "Fun", chars["call"]["func"]["Regular"]["kind"]["Fun"])),
        ("unexpected char loop cleanup", (
            "unwind", start["on_unwind"]["statements"][0], "kind", {"StorageDead": 1})),
        ("expected a closed traversal of str::chars", ("duplicate", labels[1], 0, labels[0][0])),
        ("unsupported char loop action", ("overflow", operation, 0, {"Add": "Wrapping"})),
    ]:
        for label in _changes([change]):
            path = controls.with_name(f"char-loop-{label}.llbc")
            path.write_text(json.dumps(document, separators=(",", ":")))
            reject(path, diagnostic, controls.with_suffix(".json"))
    _verify_char_observations(controls, document, reject)


def _verify_char_observations(controls, document, reject):
    """Isolate the observed root when changing shared iterator declarations."""
    table = document["translated"]
    functions = llbc_decls(table["fun_decls"])

    def calls(name):
        return [s["Call"] for s in _statements(functions, name) if "Call" in s]

    def callee(call):
        return functions[call["call"]["func"]["Regular"]["kind"]["Fun"]]

    def switch(name):
        return next(s["Switch"] for s in _statements(functions, name) if "Switch" in s)

    _, front = calls("first")
    _, back = calls("last")
    _, _, extract = calls("first_or_question")
    _, _, predicate = calls("has_first")
    implementation = callee(back)["src"]["TraitImpl"]
    forward = callee(front)["src"]["TraitImpl"]
    back_impl = table["trait_impls"][implementation["impl_ref"]["id"]]["Ok"]
    back_trait = table["trait_decls"][implementation["trait_ref"]["id"]]["Ok"]
    forward_trait = table["trait_decls"][forward["trait_ref"]["id"]]["Ok"]
    parent = back_impl["implied_trait_refs"][0]["skip_binder"]["Untagged"]["kind"]["TraitImpl"]
    labels = switch("ends_with_marker")["branches"][0]["statements"][0]["kind"]["Switch"]["data"]
    bounds = switch("starts_with_digit")["branches"][0]["statements"]
    cleanup = calls("starts_with_digit")[0]["on_unwind"]["statements"]
    dispatch = "invalid str::chars iterator or method identity"
    observation = "unsupported scalar char observation"
    for target, diagnostic, changes in [
        ("last", dispatch, (
            ("stale-impl", implementation["impl_ref"], "id", forward["impl_ref"]["id"]),
            ("receiver-regions", back["call"]["func"]["Regular"]["generics"], "regions", []),
            ("signature", callee(back)["signature"], "is_unsafe", True),
            ("impl-binder", back_impl["generics"], "regions", []),
            ("method-binder", back_impl["methods"][0]["params"], "regions", []),
            ("trait-slot-binder", back_trait["methods"][0]["params"], "regions", []),
            ("stale-supertrait", parent, "id", implementation["impl_ref"]["id"]),
            ("unsafe-supertrait", forward_trait, "is_unsafe", True),
        )),
        ("first", "expected a closed traversal of str::chars", (
            ("unsafe-call", front["call"], "safety", "Unsafe"),
        )),
        ("has_first", "invalid standard Option predicate", (
            ("local-predicate", callee(predicate)["item_meta"], "is_local", True),
        )),
        ("first_or_question", dispatch, (
            ("destruct", extract["call"]["func"]["Regular"]["generics"], "trait_refs", []),
        )),
        ("first_or_question", observation, (
            ("char-default", extract["call"]["args"][1]["Const"]["Untagged"]["kind"], "Char", "ab"),
        )),
        ("ends_with_marker", observation, (
            ("payload-copy", labels["scrutinee"]["Value"]["Copy"], 1, {}),
            ("duplicate-tag", labels["branches"][1], 0, labels["branches"][0][0]),
        )),
        ("starts_with_digit", observation, (
            ("range-order", bounds[0]["kind"]["Assign"][1]["BinaryOp"], 0, "Ge"),
        )),
        ("starts_with_digit", "unexpected char loop cleanup", (
            ("range-unwind", cleanup[0], "kind", cleanup[1]["kind"]),
        )),
    ]:
        bindings = controls.with_name(f"observe-{target}.json")
        bindings.write_text(json.dumps({"export_only": [target]}))
        for label in _changes(changes):
            path = controls.with_name(f"observe-{label}.llbc")
            path.write_text(json.dumps(document, separators=(",", ":")))
            reject(path, diagnostic, bindings)
