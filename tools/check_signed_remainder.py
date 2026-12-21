"""Reproduce the pinned i32::MIN % -1 discrepancy without issuing a certificate."""
import argparse
from pathlib import Path
import tempfile

from certify_aeneas_units import kernel, run
from certify_crate import checker_environment
import certify_direct
from toolchain_preflight import extraction_env


ROOT = Path(__file__).resolve().parents[1]


def disagreement(proofs, exports, preflight):
    if preflight or exports != ["rem_i32"]:
        raise ValueError("expected the single remainder counterexample")
    parsed = certify_direct.template(proofs, "Parsed", "Emitted")
    script = """import SignedSource
import JsCore.Reflect
import JsCoreDecide
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Aeneas.customDoElab false
open Aeneas Aeneas.Std JsCore
"""
    script += certify_direct.template(proofs, "Quote", "Emitted")
    script += parsed.replace("@module@", "Emitted").replace("@filename@", "actual.mjs")
    script += """
theorem remainder_disagrees :
    SignedModel.rem_i32 (I32.ofIntCore (-2147483648) (by decide)) (I32.ofIntCore (-1) (by decide))
      = .ok (I32.ofIntCore 0 (by decide)) ∧
    callExport 100 Emitted.program "fixture" "rem_i32" [.num (-2147483648), .num (-1)] =
      .error .thrown := by
  exact ⟨rfl, rfl⟩
#print axioms remainder_disagrees
"""
    return script, [f"'{name}' {certify_direct.AXIOMS}" for name in ("Emitted.parsed", "remainder_disagrees")]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--aeneas-dir", required=True, type=Path)
    bundle = parser.parse_args().aeneas_dir.resolve()
    env = extraction_env(bundle, aeneas=True)
    env.pop("LEAN_PATH", None)
    target = ROOT / "target/compact-scanner"
    run(["cargo", "build", "--locked", "--manifest-path", ROOT / "emitter/Cargo.toml",
         "--target-dir", target, "--features", "backend-js/compact-control", "--bin", "llbc-emit-js"], env)

    # Use the same extraction, native vectors, exact JS parser and kernel as
    # positive checks. Never register this counterexample in the proof ledger.
    fixture = ("RemainderGap", "tools/signed_float.rs", "signed_float", "SignedModel", ["rem_i32"])
    with checker_environment(ROOT, bundle, env) as checker, tempfile.TemporaryDirectory() as folder:
        certify_direct.check(ROOT, bundle, Path(folder) / "check", target / "debug/llbc-emit-js",
                             checker, fixture, run, kernel, preflight=False,
                             prefix="Signed", folder="signed_words",
                             edits=lambda fn, text: (), certificate=disagreement)
    print("Confirmed i32::MIN % -1 disagreement. Rust and shared JS panic. The Aeneas model returns 0.")


if __name__ == "__main__":
    main()
