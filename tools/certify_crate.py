"""Certify the exported functions of a compiled crate with the Lean translation-validation checker.

usage: certify_crate.py [--require] ROOT AENEAS_BUNDLE CRATE.llbc BINDINGS.json OUTPUT.mjs INVENTORY.json
       certify_crate.py --retire OUTPUT.mjs STAGE

Run by `tools/compile_crate.sh --certify` after it has written OUTPUT.mjs with
the shared emitter, inside `lake env` of the bundle's Lean backend so the
Aeneas library is on LEAN_PATH.

Extract an Aeneas model from the same LLBC and export each eligible function's
tree with proof/ExportAeneasScalar.lean. Validate the actual shared module
with proof/ValidateAeneasJsMain.lean. Lean's kernel checks the generated
certificates, reading OUTPUT.mjs again via include_str. Leave the module
untouched and record the results in OUTPUT.certified/report.json.

Without --require, unverified functions are warnings and the exit status is 0.
With --require, any unverified function fails the compile (exit status 1).
"""
from llbc import llbc_path
from contextlib import contextmanager, nullcontext
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

# Lake follows transitive imports of the generator and its generated artifacts.
ROOTS = ["ExportAeneasScalar", "ValidateAeneasJsMain", "AeneasJsCoreCheck", "JsCoreDecide", "JsCore.Reflect",
         # imported by the source certificates ExportAeneasScalar writes
         "AeneasEncoding", "AeneasFunctionalLoops", "AeneasPrivateDecoders", "AeneasVectorAppend"]
MODEL = "CrateModel"
BATCH_SIZE = 256  # Maximum requests in one Aeneas export batch.
MARKER = ".vetch-manifest.json"


def tree_manifest(directory, output):
    """Inventory the actual tree without following symlinks or trusting paths in an old marker."""
    files = {}
    directories = []

    def scan(folder):
        for path in sorted(folder.iterdir()):
            name = path.relative_to(directory).as_posix()
            if path.is_symlink():
                raise ValueError(f"unexpected symlink {name}")
            if path.is_dir():
                directories.append(name)
                scan(path)
            elif not path.is_file():
                raise ValueError(f"unexpected file type {name}")
            elif name != MARKER:
                digest = hashlib.sha256()
                with path.open("rb") as source:
                    for chunk in iter(lambda: source.read(1024 * 1024), b""):
                        digest.update(chunk)
                files[name] = digest.hexdigest()

    scan(directory)
    if "work" not in directories or "report.json" not in files:
        raise ValueError("missing certificate work or report")
    data = {"format": "vetch-certified-v1", "module": output.name,
            "directories": directories, "sha256": files}
    return (json.dumps(data, sort_keys=True, indent=2) + "\n").encode()


def retire(output, stage):
    """Move only intact, Vetch-managed output into the caller's disposable stage."""
    directory = output.with_suffix(".certified")
    if not os.path.lexists(directory):
        return
    marker = directory / MARKER
    dest = stage / "retired.certified"
    try:
        if (directory.is_symlink() or not directory.is_dir()
                or marker.is_symlink() or not marker.is_file()
                or marker.read_bytes() != tree_manifest(directory, output)):
            raise ValueError("unrecognized or modified certificate output")
        if (stage.is_symlink() or not stage.is_dir() or stage == directory
                or stage.parent != directory.parent or os.path.lexists(dest)):
            raise ValueError("expected a fresh sibling build stage")
        directory.rename(dest)
    except (OSError, ValueError) as exc:
        raise SystemExit(f"certify: refusing to replace {directory}: {exc}. Move it aside first.") from exc


def run(cmd, env=None, check=True):
    result = subprocess.run([str(c) for c in cmd], env=env, capture_output=True, text=True)
    if check and result.returncode != 0:
        raise SystemExit(f"{Path(str(cmd[0])).name} failed\n{result.stdout[-2000:]}\n{result.stderr[-2000:]}")
    return result


def identifier(name):
    """A Lean identifier for a Rust path such as `Score::apply`."""
    return re.sub(r"\W", "_", name)


def emitted_exports(llbc, bindings, inventory):
    """The emitter owns selection. 'exports' in bindings is only a rename table."""
    aliases = bindings.get("exports", {})
    selected = bindings.get("export_only")
    table = llbc["translated"]
    exports, skipped = {}, {}
    seen_js = set()
    if not isinstance(inventory, list) or not inventory or llbc.get("has_errors") is not False:
        raise SystemExit("certify: expected nonempty export inventory and error-free LLBC")
    for row in inventory:
        if not isinstance(row, list) or len(row) != 3:
            raise SystemExit("certify: invalid export inventory row")
        index, rust, js = row
        if (type(index) is not int or not 0 <= index < len(table["fun_decls"])
                or not all(isinstance(name, str) and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", name)
                           for name in [rust, js])
                or rust in exports or js in seen_js or aliases.get(rust, rust) != js):
            raise SystemExit("certify: invalid or duplicate emitted export")
        decl = table["fun_decls"][index].get("Ok")
        if decl is None:
            raise SystemExit(f"certify: missing LLBC declaration for {rust}")
        meta = decl["item_meta"]
        attrs = meta["attr_info"]
        if (decl["def_id"] != index or decl["src"] != "Normal" or not meta["is_local"]
                or meta["is_extern"] or not attrs["public"] or llbc_path(meta["name"])[-1]["Ident"][0] != rust):
            raise SystemExit(f"certify: wrong LLBC declaration for {rust}")
        exports[rust] = js
        seen_js.add(js)
        # A flattened module::f must never pick a different CrateModel.f.
        if (llbc_path(meta["name"]) != [{"Ident": [table["crate_name"], 0]}, {"Ident": [rust, 0]}]
                or not attrs["exported"] or attrs["rename"] is not None or meta["has_errors"]):
            skipped[rust] = (False, f"LLBC function {index} is not a plain crate-level public function")
    if selected is not None and sorted(selected) != sorted(exports):
        raise SystemExit("certify: export_only does not match the emitted functions")
    if selected is None and aliases.keys() - exports.keys():
        raise SystemExit("certify: requested rename for a missing export")
    return list(exports.items()), skipped


def first_line(text):
    lines = [line.strip() for line in text.splitlines() if line.strip()]
    errors = [line for line in lines if "error" in line.lower()]
    return (errors or lines or ["no output"])[0][:300]


def export_batches(root, work, requests, env):
    """Keep each report separate from Rust exports named requests or exported."""
    # The public --retire command only manages output markers.
    from aeneas_export_batch import run_export_batch

    outcomes = []
    for start in range(0, len(requests), BATCH_SIZE):
        batch = requests[start:start + BATCH_SIZE]
        manifest = work / f"batch-{start}.requests.json"
        report = work / f"batch-{start}.report.json"
        if any(not request or request[0] != MODEL for request in batch):
            raise SystemExit("certify: expected CrateModel export requests")
        try:
            entries = run_export_batch(run, env, batch, keep=(manifest, report))
        except AssertionError as exc:
            raise SystemExit(f"certify: {exc} ({report.name})") from exc
        outcomes.extend(entries)
    return outcomes


def checked_claims(result, claims):
    """Require affirmative kernel output even when a command exits successfully."""
    return (result.returncode == 0 and not result.stderr and "sorryAx" not in result.stdout
            and all(re.search(rf"^'{re.escape(name)}' depends on axioms:", result.stdout, re.M)
                    for name in claims))


# Lean's Char.quoteCore uses hexadecimal escapes for control characters
# other than tab and LF. JSON and Lean disagree on e.g. CR in filenames.
_LEAN_ESCAPES = {i: f"\\x{i:02x}" for i in (*range(32), 127)}
_LEAN_ESCAPES.update(str.maketrans({'\n': r'\n', '\t': r'\t', '\\': r'\\', '"': r'\"'}))


def lean_string(value):
    """Match the pinned Lean reprStr for a String literal."""
    return '"' + value.translate(_LEAN_ESCAPES) + '"'


def reflected_binding(proof, namespace, module, include, *, artifact=None):
    return generated_binding(proof, namespace, module, include, reflected=True, artifact=artifact)


def generated_binding(proof, namespace, module, include, *, reflected, artifact=None):
    """The literal program has to be related to the sole module by a kernel theorem."""
    specifier = lean_string(module)
    path = lean_string(include)
    program = (f"[({specifier}, jsCoreModule! javascript0)]" if reflected
               else "(parseProgramChars modules).getD []")
    parse = "by check_js_parse" if reflected else "eq_some_getD (by decide +kernel)"
    # Require the generated declaration sequence from the start of the file.
    # A line in a block comment or multiline literal can otherwise disguise a
    # proof about a different file, even when Lean checks the latter correctly.
    anchor = (
        "theorem characters_match0 : String.ofList characters0 = javascript0 := by rfl\n\n"
        "-- Independently read the browser artifact during elaboration.\n"
        f"theorem bytes_match0 : javascript0 = include_str {path} := by rfl\n\n"
        f"def modules : List (String × List Char) := [({specifier}, characters0)]\n\n"
        "/-- The program the shared JsCore parser reads from those bytes. -/\n"
        f"def program : Program := {program}\n\n"
        f"theorem parses : parseProgramChars modules = some program :=\n  {parse}\n"
    )
    prefix, found, rest = proof.partition(anchor)
    imports, _, declarations = prefix.partition("\n\n")
    if not found or not re.fullmatch(r"import [\w.]+(?:\nimport [\w.]+)*", imports):
        return False
    lines = imports.splitlines()
    # Fixture and Cargo drivers supply the source module tied to this export.
    # Standalone browser checkers have their own imports and no such module.
    if ("import JsCore.Reflect" in lines) != reflected or (artifact is not None and lines[-3:] != [
            "import JsCoreParse", "import AeneasJsCoreCheck", f"import {artifact}"]):
        return False
    return bool(re.fullmatch(
        r"(?:set_option [\w.]+ \w+\n)+\n"
        rf"namespace {re.escape(namespace)}\nopen [\w. ]+\n\n-- [^\n]*\n"
        r'def javascript0 : String := "(?:[^"\\\n]|\\.)*"\n\n'
        r"def characters0 : List Char := \[(?:'(?:[^'\\\n]|\\(?:x[\da-fA-F]{2}|u[\da-fA-F]{4}|.))'(?:,\s+)?)*\]\n\n",
        declarations)
        and rest.splitlines().count(f"#print axioms {namespace}.parses") == int(reflected))


def parser_checked(result, namespace):
    """Also required for negative cases where the later translation theorem fails."""
    prefix = f"'{namespace}.parses' "
    matches = [line for line in result.stdout.splitlines() if line.startswith(prefix)]
    return matches == [prefix + "depends on axioms: [propext, Classical.choice, Quot.sound]"]


def boundary_claims(namespace, js, fn, proof):
    """Ordinary scalar guards are mandatory. Check every extra claim the driver generates."""
    prefix = f"e0_{js}_"
    claims = {prefix + "agrees"}
    if (fn["result"] != "text_map"
            and all(p in ("u32", "u8", "u64", "bool", "byte_slice") for p in fn["parameters"])):
        claims.add(prefix + "rejects")
    claims.update(re.findall(rf"^theorem ({prefix}(?:rejects|short|shared|loaded))\b", proof, re.M))
    return [f"{namespace}.{claim}" for claim in claims]


def certify(root, bundle, llbc, exports, work, module, env):
    """Returns {rust name: (certified?, detail)}."""
    results = {}
    run([bundle / "aeneas", "-backend", "lean", llbc, "-dest", work, "-namespace", MODEL], env)
    run(["lean", "-DwarningAsError=true", f"--root={work}", "-o", work / f"{MODEL}.olean", work / f"{MODEL}.lean"], env)
    requests = []
    for rust, _ in exports:
        fn = identifier(rust)
        # Distinct prefixes prevent an artifact for Gfoo and a certificate for
        # fooArtifact from overwriting each other in the same Lean import path.
        requests.append([MODEL, f"{MODEL}.{rust.replace('::', '.')}", str(work / f"{fn}.json"),
                         str(work / f"Artifact{fn}.lean"), f"{fn}.json", "--closed-calls"])
    exported = export_batches(root, work, requests, env)
    for (rust, js), request, outcome in zip(exports, requests, exported, strict=True):
        fn = identifier(rust)
        if outcome["exit_code"] != 0:
            results[rust] = (False, f"the Aeneas model is outside the checked subset: {first_line(outcome['error'])}")
            continue
        unit, source = Path(request[2]), Path(request[3])
        function = json.loads(unit.read_bytes())["functions"][0]
        if function["name"] != request[1]:
            raise SystemExit(f"certify: exported tree does not name {request[1]}")
        artifact = run(["lean", "-j1", "-M8192", "-DElab.async=false", "-DwarningAsError=true", f"--root={work}",
                        "-o", source.with_suffix(".olean"), source], env, check=False)
        if (not source.with_suffix(".olean").is_file()
                or not checked_claims(artifact, ["AeneasCallsArtifact.source_eq0", "AeneasCallsArtifact.json_matches"])):
            results[rust] = (False, f"the source certificate failed: {first_line(artifact.stdout + artifact.stderr)}")
            continue
        manifest = work / f"{fn}.manifest.json"
        manifest.write_text(json.dumps({"roots": [request[1]],
                                        "exports": [{"name": js, "function": 0}],
                                        "boundary": "checked_rust_scalars"}))
        namespace = f"G{fn}"
        certificate = work / f"{namespace}.lean"
        include = os.path.relpath(module, work)
        if certificate.exists():
            raise SystemExit(f"certify: certificate already exists: {certificate}")
        driver = run(["lean", "-DwarningAsError=true", "--run", root / "proof/RunValidateAeneasJs.lean",
                      "--reflected-kernel", namespace, certificate, source.stem, source, unit, manifest,
                      module.name, module.name, module, include], env, check=False)
        expected = f"Aeneas exports certified: 1 ({js}); not certified: 0.\n"
        if driver.returncode != 0 or driver.stderr or driver.stdout != expected:
            reason = re.search(r"^  not certified: (.*)$", driver.stdout, re.M)
            detail = reason.group(1) if reason else first_line(driver.stderr or driver.stdout)
            results[rust] = (False, f"the checker could not read it: {detail}")
            continue
        proof = certificate.read_text() if certificate.is_file() and not certificate.is_symlink() else ""
        if not reflected_binding(proof, namespace, module.name, include, artifact=source.stem):
            results[rust] = (False, "missing certificate binding to the parsed shared module")
            continue
        kernel = run(["lean", "-j1", "-M8192", "-DElab.async=false", "-DwarningAsError=true", f"--root={work}",
                      certificate], env, check=False)
        if not (parser_checked(kernel, namespace)
                and checked_claims(kernel, boundary_claims(namespace, js, function, proof))):
            detail = first_line(kernel.stderr or kernel.stdout)
            results[rust] = (False, f"Lean's kernel did not confirm the certificate: {detail}")
            continue
        results[rust] = (True, f"{certificate.name} checked by Lean's kernel")
    return results


@contextmanager
def checker_environment(root, bundle, env):
    """Hold the project lock until the last consumer of these libraries exits."""
    from lean_checker import build_checker

    with build_checker(root, bundle, env, ROOTS) as project:
        if "LEAN_PATH" in env:
            # The ordinary crate CLI runs inside the bundle's lake env.
            libraries = project / ".lake/build/lib/lean"
            paths = os.pathsep.join([str(libraries), env["LEAN_PATH"]])
        else:
            paths = run(["lake", "--dir", project, "--keep-toolchain", "env", "printenv", "LEAN_PATH"], env)
            paths = paths.stdout.strip()
        yield dict(env, LEAN_PATH=paths)


def main():
    args = sys.argv[1:]
    if args[:1] == ["--retire"] and len(args) == 3:
        retire(Path(args[1]).absolute(), Path(args[2]).absolute())
        return 0
    require = args[:1] == ["--require"]
    if require:
        args = args[1:]
    if len(args) != 6:
        raise SystemExit(__doc__)
    root, bundle, llbc, bindings, output, inventory = map(lambda p: Path(p).absolute(), args)
    return certify_output(root, bundle, llbc, bindings, output, inventory, require)


def certify_output(root, bundle, llbc, bindings, output, inventory, require, *, checker=None):
    if output.is_symlink() or not output.is_file() or output.suffix != ".mjs":
        raise SystemExit("certify: expected a regular .mjs output file")
    with tempfile.TemporaryDirectory(dir=output.parent, prefix=".vetch-retire-") as stage:
        retire(output, Path(stage))
    # A sibling keeps the relative include_str path valid after publication.
    with tempfile.TemporaryDirectory(dir=output.parent, prefix=".vetch-certify-") as stage:
        return generate(root, bundle, llbc, bindings, output, inventory, Path(stage), require, checker=checker)


def generate(root, bundle, llbc, bindings, output, inventory, certified_dir, require, *, checker=None):
    module_digest = hashlib.sha256(output.read_bytes()).hexdigest()
    work = certified_dir / "work"
    work.mkdir()
    model = work / f"{MODEL}.llbc"
    shutil.copyfile(llbc, model)
    exports, results = emitted_exports(json.loads(model.read_bytes()), json.loads(bindings.read_bytes()),
                                       json.loads(inventory.read_bytes()))
    targets = [(rust, js) for rust, js in exports if rust not in results]
    if targets:
        context = checker_environment(root, bundle, os.environ) if checker is None else nullcontext(checker)
        with context as prepared:
            env = dict(prepared, LEAN_PATH=os.pathsep.join([str(work), prepared["LEAN_PATH"]]))
            results.update(certify(root, bundle, model, targets, work, output, env))

    if hashlib.sha256(output.read_bytes()).hexdigest() != module_digest or llbc.read_bytes() != model.read_bytes():
        raise SystemExit("certify: shared module or LLBC changed during certification")
    js_names = dict(exports)
    certified = [rust for rust, _ in exports if results[rust][0]]
    report = {"module_sha256": module_digest, "llbc_sha256": hashlib.sha256(model.read_bytes()).hexdigest(),
              "certified": [{"rust": r, "export": js_names[r], "certificate": f"work/G{identifier(r)}.lean",
                             "detail": results[r][1]} for r in certified],
              "unverified": [{"rust": r, "export": js, "reason": results[r][1]}
                             for r, js in exports if not results[r][0]]}
    (certified_dir / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    with (certified_dir / MARKER).open("xb") as marker:
        marker.write(tree_manifest(certified_dir, output))
    final = output.with_suffix(".certified")
    if os.path.lexists(final):
        raise SystemExit(f"certify: output appeared during certification: {final}")
    certified_dir.rename(final)

    for rust, js in exports:
        ok, detail = results[rust]
        print(f"certify: {js} ({rust}): {'certified' if ok else 'UNVERIFIED'}, {detail}")
    print(f"certify: {len(certified)} of {len(exports)} exports certified; report in {final / 'report.json'}")
    if len(certified) < len(exports):
        if require:
            print("certify: error: --certify=require and some exports are unverified", file=sys.stderr)
            return 1
        print("certify: warning: some exports of the shared module have no certificate",
              file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
