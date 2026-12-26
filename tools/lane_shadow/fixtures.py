"""Standalone two-worker fixture batch. This does not modify tools/build.sh."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from time import monotonic
from unittest.mock import patch

from lanes import BUNDLE, LEAN, RUST, ROOT, canonical, digest, identity, read, require

sys.path.insert(0, str(ROOT / "tools"))
import certify_aeneas_units as units

# Full run 49869801290, artifact 17046047137, _temp/aeneas-fixture-manifest.json.
MANIFEST = "4b7367fc372b3c4780444e8a708afbec1b19c6b7952ee36d210d3b491dca0595"
SCALAR = "07df53f42ac5278b4e66dce07da1d23de65230cff752d1f3abc7432379b2a18f"
COMPACT = "compact/debug/scalar-unit-emit"
DEFAULT = "default/debug/llbc-emit-js"
MODULES = """ScalarEmitter LlbcCheckedAdd ScalarBranching JsCore JsCoreParse JsCoreMono
JsCoreScalar JsCoreSym JsCoreSymSound AeneasNominal AeneasSourceTarget AeneasBorrowedText
AeneasScalar AeneasJsCoreScalar AeneasJsCoreSound AeneasJsCoreRead AeneasEncoding
AeneasLoopState AeneasLoopResult AeneasCalls AeneasLoop JsCoreScalarFuel AeneasJsCoreCheck
AeneasFunctionalLoops AeneasScalarTactics AeneasScalarMatcher ExportAeneasScalar""".split()


def expected_inputs():
    base = identity()
    del base["outputs"], base["oracle"], base["node"]
    return dict(base, lane="fixtures", workers=2, harness=digest(Path(units.__file__)),
                sources={source: digest(ROOT / source) for _, source, *_ in units.FIXTURES})


def inputs(bundle):
    require(all(digest(bundle / name) == sha for name, sha in BUNDLE.items()), "wrong bundle")
    require(LEAN in read("lean", "--version") and RUST in read("rustc", "-vV"), "toolchain drift")
    return expected_inputs()


def prepare(stage, bundle):
    def run(*cmd, **kwargs):
        subprocess.run(cmd, check=True, **kwargs)

    for name, binary, flags in (("default", "llbc-emit-js", []),
                                ("compact", "scalar-unit-emit", ["--features", "backend-js/compact-control"])):
        run("cargo", "build", "--locked", "--manifest-path", "emitter/Cargo.toml",
            "--target-dir", stage / name, "--bin", binary, *flags)
    lake = bundle / "backends/lean/.lake"
    os.environ["LEAN_PATH"] = os.pathsep.join(map(str, [
        stage, lake / "build/lib/lean", *sorted(lake.glob("packages/*/.lake/build/lib/lean"))]))
    for name in MODULES:
        flags = ["-j1", "-M4096", "-DElab.async=false"] if name == "AeneasFunctionalLoops" else []
        run("lean", *flags, "-DwarningAsError=true", "--root=proof", "-o", stage / (name + ".olean"),
            f"proof/{name}.lean")
    with (stage / "scalar.mjs").open("xb") as out:
        run("lean", "-DwarningAsError=true", "--run", "proof/ScalarEmitMain.lean", stdout=out)
    require(digest(stage / "scalar.mjs") == SCALAR, "wrong runtime")


def batch(stage, bundle):
    # The production mutation loop reuses G<export>.lean. Snapshot the positive
    # kernel result before the first edit. Never run a second certification.
    certify, driver, refuted = units.certify, units.driver, units.refuted

    def keep(root, env, out, label, fn, js, extra=()):
        certify(root, env, out, label, fn, js, extra)
        shutil.copyfile(out / f"G{fn}.lean", out / f"accepted-{fn}.lean")

    def check_driver(*args):
        result, path = driver(*args)
        # An unrelated driver crash is never a successful negative check.
        if result.returncode != 0:
            require(result.returncode == 1 and result.stderr.strip() ==
                    "Aeneas translation validation rejected the JavaScript modules: they do not parse as JsCore.",
                    "unexpected driver failure " + result.stderr[-1000:])
        return result, path

    def record(root, env, out, label, fn, js, text, mutated, extra=()):
        refuted(root, env, out, label, fn, js, text, mutated, extra)
        with (out / f"{fn}.negatives").open("ab") as log:
            log.write(canonical([label, mutated]) + b"\n")

    argv = [units.__file__, ROOT, bundle, stage / "aeneas-units",
            stage / COMPACT, stage / DEFAULT, stage / "scalar.mjs"]
    with patch.object(sys, "argv", list(map(str, argv))), patch.object(units, "certify", keep), \
            patch.object(units, "driver", check_driver), patch.object(units, "refuted", record), \
            patch.dict(os.environ, VETCH_AENEAS_FIXTURE_WORKERS="2",
                       VETCH_AENEAS_FIXTURE_MANIFEST=str(stage / "aeneas-fixture-manifest.json")):
        units.main()


def receipt(stage, expected):
    hashes = {}

    def evidence(path):
        require(path.is_file() and not path.is_symlink() and path.resolve() == path, str(path))
        hashes[path.relative_to(stage).as_posix()] = digest(path)
        return path

    manifest = evidence(stage / "aeneas-fixture-manifest.json")
    require(digest(manifest) == MANIFEST, "changed certification or refusal inventory")
    require(digest(evidence(stage / "scalar.mjs")) == SCALAR, "wrong scalar")
    for binary in (COMPACT, DEFAULT):
        evidence(stage / binary)
    fixtures = stage / "aeneas-units"
    names = set()
    for row in json.loads(manifest.read_bytes()):
        name = row["fixture"]
        names.add(name)
        default = name in units.DEFAULT_EMITTER
        for fn in row["exports"]:
            out = fixtures / name
            if name in units.PER_EXPORT_AENEAS:
                out = out / fn
            for key in (name + ".llbc", name + ".lean", fn + ".json", fn + "Artifact.lean",
                        fn + ".manifest.json"):
                evidence(out / key)
            if default:
                require(digest(evidence(out / "scalar.mjs")) == SCALAR, "wrong default runtime")
                evidence(out / (fn + ".bindings.json"))
                if name not in units.PER_EXPORT_AENEAS:
                    evidence(out / (fn + ".llbc"))
            proof = evidence(out / f"accepted-{fn}.lean").read_text()
            require(f"theorem e0_{fn}_agrees " in proof, "missing agreement theorem")
            text = evidence(out / (fn + ".mjs")).read_text()
            edits = units.DEFAULT_MUTATIONS if default else units.MUTATIONS
            cases = []
            for export, label in row["mutations"]:
                if export == fn:
                    changed, count = re.subn(*edits[label], text, count=1)
                    require(count == 1 and changed != text, "missing mutation")
                    cases.append(canonical([label, changed]) + b"\n")
            negative = out / (fn + ".negatives")
            if cases:
                require(evidence(negative).read_bytes() == b"".join(cases), "wrong negative evidence")
            else:
                require(not negative.exists(), "unexpected mutation")
    require({p.name for p in fixtures.iterdir()} == names, "wrong fixtures")
    actual = {p.relative_to(stage).as_posix() for p in fixtures.rglob("*")
              if p.name.startswith("accepted-") or p.suffix == ".negatives"}
    require(actual == {k for k in hashes if k.endswith(".negatives") or "/accepted-" in k},
            "wrong certificate or refusal files")
    return canonical(dict(expected, evidence=hashes))


def join(stage, expected):
    path = stage / "receipt.json"
    require(path.is_file() and not path.is_symlink() and path.read_bytes() == receipt(stage, expected),
            "missing or mismatched receipt")
    print("Verified fixture batch", expected["sha"], expected["tree"], expected["run"],
          expected["attempt"], digest(path), flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("action", choices=["run", "join"])
    parser.add_argument("stage", type=Path)
    args = parser.parse_args()
    stage = args.stage.resolve()
    os.chdir(ROOT)
    bundle = Path(os.environ["AENEAS_DIR"]).resolve()
    expected = inputs(bundle)
    if args.action == "run":
        stage.mkdir(parents=True)
        start = monotonic()
        prepare(stage, bundle)
        print(f"Cold setup {monotonic() - start:.1f}s", flush=True)
        batch(stage, bundle)
        require(inputs(bundle) == expected, "input drift")
        data = receipt(stage, expected)
        with (stage / "receipt.json").open("xb") as output:
            output.write(data)
        print(f"Total {monotonic() - start:.1f}s", flush=True)
    join(stage, expected)


if __name__ == "__main__":
    main()
