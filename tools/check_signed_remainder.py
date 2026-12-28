"""Reproduce the pinned i32::MIN % -1 discrepancies without issuing certificates."""
import argparse
from pathlib import Path
import tempfile

from certify_aeneas_units import kernel, run
from certify_crate import checker_environment
import certify_direct
from toolchain_preflight import extraction_env


ROOT = Path(__file__).resolve().parents[1]


def disagreement(proofs, exports, preflight):
    if preflight or exports not in (["rem_i32"], ["checked_rem_i32"]):
        raise ValueError("expected one of the two signed remainder counterexamples")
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
    if exports == ["rem_i32"]:
        theorem = "remainder_disagrees"
        script += """
theorem remainder_disagrees :
    SignedModel.rem_i32 (I32.ofIntCore (-2147483648) (by decide)) (I32.ofIntCore (-1) (by decide))
      = .ok (I32.ofIntCore 0 (by decide)) ∧
    callExport 100 Emitted.program "fixture" "rem_i32" [.num (-2147483648), .num (-1)] =
      .error .thrown := by
  exact ⟨rfl, rfl⟩
"""
    else:
        theorem = "checked_remainder_disagrees"
        script += """
theorem checked_remainder_disagrees :
    I32.checked_rem (I32.ofIntCore (-2147483648) (by decide)) (I32.ofIntCore (-1) (by decide))
      = some (I32.ofIntCore 0 (by decide)) ∧
    SignedModel.checked_rem_i32 (I32.ofIntCore (-2147483648) (by decide)) (I32.ofIntCore (-1) (by decide))
      = .ok (I32.ofIntCore 0 (by decide)) ∧
    callExport 100 Emitted.program "fixture" "checked_rem_i32" [.num (-2147483648), .num (-1)] =
      .ok (.num 7, []) := by
  refine ⟨rfl, ?_, rfl⟩
  simp only [SignedModel.checked_rem_i32, Aeneas.Std.lift, bind_ok]
  rfl
"""
    script += f"#print axioms {theorem}\n"
    return script, [f"'{name}' {certify_direct.AXIOMS}" for name in ("Emitted.parsed", theorem)]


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
    # positive checks. Keep both counterexamples out of the proof ledger.
    fixtures = (
        ("RemainderGap", "tools/signed_float.rs", "signed_float", "SignedModel", ["rem_i32"]),
        ("CheckedRemainderGap", "tools/wrapping_checked.rs", "wrapping_checked", "SignedModel", ["checked_rem_i32"]),
    )
    with checker_environment(ROOT, bundle, env) as checker, tempfile.TemporaryDirectory() as folder:
        for fixture in fixtures:
            certify_direct.check(ROOT, bundle, Path(folder) / fixture[0], target / "debug/llbc-emit-js",
                                 checker, fixture, run, kernel, preflight=False,
                                 prefix="Signed", folder="signed_words",
                                 edits=lambda fn, text: (), certificate=disagreement)
    print("Confirmed i32::MIN % -1 disagreement. Rust and shared JS panic. The Aeneas model returns 0.")
    print("Confirmed i32::MIN.checked_rem(-1) disagreement. Rust and shared JS use the None fallback 7. "
          "The Aeneas model uses Some(0).")


if __name__ == "__main__":
    main()
