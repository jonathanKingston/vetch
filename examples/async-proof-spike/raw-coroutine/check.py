#!/usr/bin/env python3
"""Opt-in comparison with genuine, unmodified .343 coroutine bodies."""
import argparse
from contextlib import nullcontext
import os
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "tools"))

from certify_crate import lean_string, run
from compile_async import build, build_host, compile_task
from controls import controls
from project import project
from receivers import export_proof, receiver_proof
from toolchain_preflight import extraction_env
from validate_async_llbc import INDEXED, read, require
from verify_async_proof import LEAN, checked_claims, proof_batch

CASES = {
    "ready": ("awaiting", "eager"),
    "pending": ("with_pending", "once"),
    "wake_once": ("with_wake", "wakeOnce"),
}


def proof(case, module, original, companion, plan):
    name, kind = CASES[case]  # fixed Lean identifiers, never taken from an input file
    require(original["charon_version"] == INDEXED and plan["tasks"][0]["name"] == name,
            "unexpected fixture or Charon revision")
    args = original, companion, plan
    negative = "".join(controls(*args)) if case == "wake_once" else ""
    registration = """
-- A registration alias switches createTask to receiver mode even if all three
-- exports that the protocol table calls are unchanged.
def renamed : JsCore.Program := js.map fun (k, m) =>
  (k, { m with exports := m.exports.map fun (localName, n) =>
      (localName, if n = "sync_add" then "awaiting_register" else n) })
def thenAlias : JsCore.Program := js.map fun (k, m) =>
  (k, { m with exports := m.exports.map fun (localName, n) =>
      (localName, if n = "sync_add" then "then" else n) })
def initialized : JsCore.Program := js.map fun (k, m) =>
  (k, { m with consts := [("answer", .undef)] })
example : Raw.unaryKernel renamed path "awaiting" = false ∧
    Raw.unaryKernel thenAlias path "awaiting" = false ∧
    Raw.unaryKernel initialized path "awaiting" = false := by decide_closed_kernel
""" if case == "ready" else ""
    return f"""import Correspondence
import CrateModel

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
open Raw

namespace Input
{project(*args)}
end Input
{negative}
namespace AsyncProtocol.Evidence
open Aeneas Aeneas.Std
set_option Aeneas.customDoElab false

def path := "kernel.mjs"
def characters : List Char := chars! {lean_string(module.read_bytes().decode())}
theorem exact_file : String.ofList characters = include_str "kernel.mjs" := by rfl
def js := (JsCore.Parse.parseProgramChars [(path, characters)]).getD []

{registration}
theorem bindings : Raw.unaryKernel js path "{name}" = true := by decide_closed_kernel
theorem events : table .{kind} js path "{name}" = true := by decide_closed_kernel
theorem arithmetic : Raw.checked js path "{name}" := by decide_closed_kernel

theorem verified : Raw.Corresponds Input.program .{kind} Raw.plusOne
    CrateModel.{name} CrateModel.{name}_step CrateModel.{name}_wake js path "{name}" := by
  refine ⟨?_, bindings, ?_, ?_⟩
  · intro n
    fin_cases n <;> decide +kernel
  · apply traces
    · apply source_correct
      intro p e
      cases p <;> cases e <;> exact ⟨rfl, rfl, rfl⟩
    · exact target_correct events
  · intro x
    refine ⟨_, rfl, rfl, ?_⟩
    exact Raw.value_sound arithmetic x

example : trace Input.program 3 = none := by decide +kernel
example : ((start Input.program *> release Input.program *> release Input.program).run {{}}).isNone := by
  decide +kernel
example : ((start Input.program *> release Input.program *> poll Input.program).run {{}}).isNone := by
  decide +kernel

#print axioms exact_file
#print axioms verified
end AsyncProtocol.Evidence
"""


def verify(bundle, upstream, work, env, checker, *, receiver_paths=False, receiver_exports=False):
    """Share protocol and interpreter libraries only. No reuse of generated input or verdicts."""
    receivers = receiver_paths or receiver_exports
    if receivers:
        probe = work / "receiver-callbacks"
        run(["rustc", "--edition=2024", "-Dwarnings", "-Funsafe-code", "-C", "overflow-checks=on",
             *build_host(work, env), HERE / "receiver_callbacks.rs", "-o", probe], env)
        run([probe], env)
        print("Native receiver registration, callback ordering and cancellation checks passed.")
    libraries = ("Raw", "ReceiverPaths" if receiver_paths else "Correspondence")
    if receiver_exports:
        libraries = ("Raw", "ReceiverPaths", "Correspondence", "ReceiverExports")
    search = str(work) if receiver_paths else os.pathsep.join([str(work), checker["LEAN_PATH"]])
    base = dict(checker, LEAN_PATH=search)
    for lib in libraries:
        run([*LEAN, f"--root={HERE}", "-o", work / f"{lib}.olean", HERE / f"{lib}.lean"], base)
    cases = ("controlled", "sequence") if receivers else CASES
    for case in cases:
        stage = work / case
        module = stage / "kernel.mjs"
        companion = compile_task(bundle, HERE.parent / f"{case}.rs", module, env, upstream=upstream)
        original = read(module.with_suffix(".upstream.llbc"))
        plan = read(module.with_suffix(".async.json"))
        lean = dict(base, LEAN_PATH=os.pathsep.join([str(stage), base["LEAN_PATH"]]))
        cmd = [*LEAN, f"--root={stage}"]
        if receivers:
            require(original["charon_version"] == INDEXED, "expected Charon 0.1.343")
            body = receiver_proof(case, original, companion, plan)
            claims = ["ReceiverPaths.verified"]
        else:
            body = proof(case, module, original, companion, plan)
            claims = ["Evidence.exact_file", "Evidence.verified"]
        if not receiver_paths:
            model = stage / "CrateModel"
            model.with_suffix(".llbc").write_bytes(module.with_suffix(".llbc").read_bytes())
            run([bundle / "aeneas", "-backend", "lean", model.with_suffix(".llbc"),
                 "-dest", stage, "-namespace", "CrateModel"], lean)
            run([*cmd, "-o", model.with_suffix(".olean"), model.with_suffix(".lean")], lean)
        script = stage / "Evidence.lean"
        script.write_text(body)
        output = ["-o", stage / "Evidence.olean"] if receiver_exports else []
        result = run([*cmd, *output, script], lean)
        require(checked_claims(result, claims),
                "missing theorem or unexpected axiom")
        print(case, result.stdout, end="", flush=True)
        if receiver_exports:
            body, claims = export_proof(case, module, plan)
            # The standard protocol proof binds the exact module bytes one level up.
            target = stage / "shared" / "Bridge.lean"
            target.parent.mkdir()
            target.write_text(body)
            result = run([*cmd, target], lean)
            require(checked_claims(result, claims), "missing receiver export proof or unexpected axiom")
            print(result.stdout, end="", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path, help="pinned Aeneas bundle")
    parser.add_argument("--upstream", required=True, type=Path, help="separate Charon 0.1.343 bundle")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--receiver-paths", action="store_true",
                       help="check native callback order and conditional parent ownership")
    modes.add_argument("--receiver-exports", action="store_true",
                       help="also verify both receiver protocols and terminal payload exports")
    args = parser.parse_args()
    bundle = args.bundle.resolve()
    env = extraction_env(bundle, aeneas=not args.receiver_paths)
    env.update(LEAN_NUM_THREADS="1", RUSTUP_AUTO_INSTALL="0", PYTHONDONTWRITEBYTECODE="1")
    build(env)
    context = nullcontext(env) if args.receiver_paths else proof_batch(bundle, env, sequence=args.receiver_exports)
    with context as checker, tempfile.TemporaryDirectory() as directory:
        verify(bundle, args.upstream.resolve(), Path(directory), env, checker,
               receiver_paths=args.receiver_paths, receiver_exports=args.receiver_exports)
    if args.receiver_paths:
        print("Lean checked parent ownership under external receiver responses. Host code and JS are outside this proof.")
    elif args.receiver_exports:
        print("Checked receiver paths and shared exports. Host implementation and callback timing remain external.")


if __name__ == "__main__":
    main()
