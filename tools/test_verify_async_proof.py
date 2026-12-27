"""Cheap refusal checks for the async protocol gate. No Lean or Cargo build."""
from contextlib import nullcontext, redirect_stderr, redirect_stdout
import io
import json
import os
from pathlib import Path
import subprocess
import tempfile
from threading import Barrier, Lock
import unittest
from unittest.mock import patch

import certify_crate
import verify_async
import verify_async_proof as proof


def ready():
    return {
        "schema": 1, "source_sha256": "a" * 64, "synchronous": [], "synchronous_ops": {},
        "tasks": [{"name": "task", "kind": "ready", "await_after": 0, "input": "x",
                   "ops": [{"op": "wrapping_add", "operand": 1}]}],
    }


class AsyncProofTests(unittest.TestCase):
    def test_inventory_and_invalid_descriptions(self):
        plan = ready()
        self.assertEqual(proof.exports(plan), {"task", "task_step", "task_wake"})
        unit = {"name": "park", "kind": "never", "input": None, "ops": []}
        plan["tasks"].append(unit)
        self.assertEqual(proof.exports(plan), {"task", "task_step", "task_wake", "park_step", "park_wake"})
        for changes in (
            {"name": "task\nend AsyncProtocol"}, {"input": None}, {"await_after": -1},
            {"await_after": 2}, {"await_after": False}, {"kind": "unknown"},
            {"await_binding": None}, {"await_binding": "reply; return 1"},
            {"ops": [{"op": "wrapping_add", "operand": 2**32}]},
            {"ops": [{"op": "wrapping_sub", "operand": True}]},
            {"ops": [{"op": "arbitrary", "operand": 42}]},
        ):
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                bad = ready()
                bad["tasks"][0].update(changes)
                proof.exports(bad)
        plan["synchronous"] = ["task_wake"]
        with self.assertRaisesRegex(ValueError, "invalid async plan"):
            proof.exports(plan)
        plan["synchronous_ops"] = {"task_wake": []}
        with self.assertRaisesRegex(ValueError, "ambiguous async export"):
            proof.exports(plan)

    def test_only_ready_and_controlled_allow_a_named_await_result(self):
        for kind in ("ready", "controlled", "noawait", "pending_once", "wake_once"):
            plan = ready()
            task = plan["tasks"][0]
            task["kind"] = kind
            if kind != "ready":
                del task["await_after"]
            exports = proof.exports(plan)
            task["await_binding"] = "reply"
            with self.subTest(kind=kind):
                if kind in ("ready", "controlled"):
                    self.assertEqual(proof.exports(plan), exports)
                else:
                    with self.assertRaisesRegex(ValueError, "invalid async task"):
                        proof.exports(plan)

    def test_sequence_inventory_and_claims(self):
        plan = ready()
        task = {"name": "delta", "input": ["left", "right"], "kind": "sequence",
                "ops": [], "combine": "wrapping_sub"}
        plan["tasks"].append(task)
        self.assertEqual(proof.exports(plan), {"task", "task_step", "task_wake",
                                               "delta", "delta_step", "delta_wake", "delta_register"})
        with tempfile.TemporaryDirectory() as temp:
            module = Path(temp) / "tasks.mjs"
            module.write_text("export function kernel() {return 0;}\n")
            body, claims = proof.proofs(module, plan)
            self.assertIn("import AsyncSequence", body)
            self.assertEqual(body.count('Sequence.row program path "delta"'), 7)
            self.assertIn("Sequence.table program path", body)
            self.assertIn("| signalled2 => exact task1_signalled2", body)
            self.assertIn("Sequence.first_retained", claims)
            self.assertIn("Sequence.completion_preserves_pair", claims)
            self.assertIn("Sequence.cancel_releases", claims)
            self.assertIn("CrateModel.«delta_register»", body)
            self.assertIn("x.val + (4294967296 - y.val)", body)
            for stage in ("fresh_receivers", "first_handoff", "second_completion"):
                self.assertIn("Sequence." + stage, claims)
            self.assertEqual(claims[-7:], ["task0_traces", "task0_value", "task0_ready",
                                           "task1_traces", "task1_value",
                                           "task1_cancel", "task1_ready"])
            self.assertIn("Sequence.terminal_cancel task1_traces", body)
            self.assertIn("Sequence.ready_returns task1_traces task1_value", body)
            self.assertIn("CrateModel.«delta» (fun x y => (x.val + (4294967296 - y.val))", body)
        for change in ({"input": "xy"}, {"input": ["x", "x"]}, {"input": ["x", 1]},
                       {"input": ["x"]}, {"input": ["x", "y", "z"]}, {"combine": "wrapping_mul"},
                       {"ops": [{"op": "wrapping_sub", "operand": 2}]}, {"await_after": 0}):
            with self.subTest(change=change), self.assertRaises(ValueError):
                plan["tasks"][1] = {**task, **change}
                proof.exports(plan)

    def test_sequence_modules_preserve_every_row_and_final_claim(self):
        plan = ready()
        plan["tasks"].append({"name": "pair", "kind": "sequence", "ops": [],
                              "input": ["x", "y"], "combine": "wrapping_add"})
        with tempfile.TemporaryDirectory() as temp:
            module = Path(temp) / "tasks.mjs"
            module.write_text("export function kernel() {return 0;}\n")
            whole, expected = proof.proofs(module, plan)
            parts = {}
            final, claims = proof.proofs(module, plan, modules=parts)
            phases = ("fresh", "waiting1", "completed", "cancelled", "signalled1", "waiting2", "signalled2")
            self.assertEqual(list(parts), ["AsyncInputs"] + [f"AsyncRow1_{phase}" for phase in phases])
            inputs = parts["AsyncInputs"]
            self.assertIn('include_str "../tasks.mjs"', inputs)
            self.assertIn('def program := (JsCore.Parse.parseProgramChars [(path, characters)]).getD []', inputs)
            self.assertIn('theorem exact_parse : JsCore.Parse.parseProgramChars [(path, characters)]'
                          ' = some checkedProgram := by\n  check_js_parse', inputs)
            self.assertIn('theorem program_eq : program = checkedProgram :=', inputs)
            self.assertNotIn("import CrateModel", inputs)
            self.assertEqual(claims, expected)
            self.assertIn("-M4096", proof.LEAN)
            for phase in phases:
                name = f"AsyncRow1_{phase}"
                row = parts[name]
                self.assertIn("import AsyncInputs\n", row)
                self.assertIn(f"import {name}\n", final)
                self.assertIn(f"| {phase} => exact task1_{phase}", final)
                self.assertEqual(row.count("decide_closed_kernel"), 1)
                self.assertIn("  rewrite [program_eq]\n  decide_closed_kernel\n", row)
                lemma = row[row.index("theorem "):row.index("\nend AsyncProtocol")]
                self.assertIn("private " + lemma.replace("  rewrite [program_eq]\n", ""), whole)
            self.assertEqual(final[final.index("theorem task1_table"):], whole[whole.index("theorem task1_table"):])
            self.assertIn("theorem task0_traces", final)
            parts = {}
            self.assertEqual(proof.proofs(module, ready(), modules=parts), proof.proofs(module, ready()))
            self.assertEqual(parts, {})

    def test_single_and_pair_claims_stay_separate(self):
        plan = ready()
        plan["tasks"] = [
            {"name": "one", "input": "reply", "kind": "controlled", "ops": []},
            {"name": "both", "input": ["x", "y"], "kind": "sequence", "ops": [],
             "combine": "wrapping_add"},
        ]
        with tempfile.TemporaryDirectory() as temp:
            module = Path(temp) / "tasks.mjs"
            module.write_text("export function kernel() {return 0;}\n")
            body, claims = proof.proofs(module, plan)
            self.assertIn("Receiver.ready_returns task0_receiver task0_value", body)
            self.assertIn("Sequence.ready_returns task1_traces task1_value", body)
            self.assertIn("CrateModel.«both» (fun x y => (x.val + y.val)", body)
            self.assertNotIn("task0_cancel", claims)
            self.assertIn("task1_cancel", claims)
            log = "".join(f"'AsyncProtocol.{claim}' does not depend on any axioms\n" for claim in claims)
            for missing in ("Sequence.first_handoff", "task1_cancel", "task1_ready"):
                short = "".join(line for line in log.splitlines(True) if missing not in line)
                self.assertFalse(proof.checked_claims(subprocess.CompletedProcess([], 0, short, ""), claims))

    def test_exact_kernel_claims(self):
        def check(stdout, stderr="", rc=0):
            return proof.checked_claims(subprocess.CompletedProcess([], rc, stdout, stderr),
                                        ["task0_traces", "task0_value"])
        traces = "'AsyncProtocol.task0_traces' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
        value = "'AsyncProtocol.task0_value' does not depend on any axioms\n"
        self.assertTrue(check(traces + value))
        self.assertFalse(check(traces))
        self.assertFalse(check(traces + traces))
        self.assertFalse(check(traces + value, "diagnostic"))
        self.assertFalse(check(traces + value, rc=1))
        self.assertFalse(check(traces.replace("propext", "sorryAx") + value))
        self.assertFalse(check(traces.replace("propext", "Unexpected") + value))

    def test_generated_claims_cover_mutable_wake_and_suspended_unit(self):
        with tempfile.TemporaryDirectory() as temp:
            module = Path(temp) / "tasks.mjs"
            module.write_text("export function kernel() {return 0;}\n")
            plan = ready()
            plan["tasks"] += [
                {"name": "child", "input": "x", "kind": "wake_once", "ops": []},
                {"name": "park", "input": None, "kind": "never", "ops": []},
                {"name": "receive", "input": "receiver", "kind": "controlled", "ops": []},
            ]
            plan.update(synchronous=["sync"], synchronous_ops={"sync": [{"op": "wrapping_sub", "operand": 2}]})
            body, claims = proof.proofs(module, plan)
            self.assertIn('include_str "../tasks.mjs"', body)
            self.assertIn('table .wakeOnce program path "child"', body)
            self.assertIn("x.val + 4294967294", body)
            self.assertIn("receive_register", proof.exports(plan))
            self.assertIn("CrateModel.«receive_register»", body)
            self.assertEqual(claims, ["closed_stays_closed", "signal_preserves_completions",
                                      "repoll_replaces", "signal_delivers_latest", "Receiver.ignored_signal",
                                      "Receiver.closed_stays_closed", "Receiver.cancel_releases",
                                      "Receiver.accepted_value", "task0_traces", "task0_value", "task0_ready",
                                      "task1_traces", "task1_value", "task1_ready", "task2_traces", "task3_receiver",
                                      "task3_traces", "task3_value", "task3_ready", "sync0_value"])

    def test_unary_trace_binds_each_value_and_requires_completion_evidence(self):
        with tempfile.TemporaryDirectory() as temp:
            module = Path(temp) / "tasks.mjs"
            module.write_text("export function kernel() {return 0;}\n")
            plan = ready()
            plan["tasks"] += [
                {"name": kind, "input": "x", "kind": kind, "ops": []}
                for kind in ("noawait", "pending_once", "wake_once")
            ]
            self.assertEqual(len(proof.exports(plan)), 12)
            body, claims = proof.proofs(module, plan)
            log = "".join(f"'AsyncProtocol.{claim}' does not depend on any axioms\n" for claim in claims)
            self.assertTrue(proof.checked_claims(subprocess.CompletedProcess([], 0, log, ""), claims))
            for i, task in enumerate(plan["tasks"]):
                name, kind = task["name"], proof.KINDS[task["kind"]]
                self.assertIn(f"theorem task{i}_ready : Unary.Returns .{kind}", body)
                self.assertIn(f'target .{kind} program path "{name}") CrateModel.«{name}»', body)
                self.assertIn(f"task{i}_source (target_correct task{i}_table) task{i}_value", body)
                missing = f"'AsyncProtocol.task{i}_ready' does not depend on any axioms\n"
                self.assertIn(missing, log)
                short = log.replace(missing, "")
                self.assertFalse(proof.checked_claims(subprocess.CompletedProcess([], 0, short, ""), claims))

    def test_controlled_payload_binds_renamed_continuations(self):
        with tempfile.TemporaryDirectory() as temp:
            module = Path(temp) / "two.mjs"
            module.write_text("export function kernel() {return 0;}\n")
            plan = ready()
            _, no_receivers = proof.proofs(module, plan)
            self.assertFalse(any(name.startswith("Receiver.") for name in no_receivers))
            plan["tasks"] = [
                {"name": "plain", "input": "a", "kind": "controlled", "ops": []},
                {"name": "alter", "input": "b", "kind": "controlled", "ops": [
                    {"op": "wrapping_mul", "operand": 3}, {"op": "wrapping_sub", "operand": 1}]},
            ]
            body, claims = proof.proofs(module, plan)
            self.assertEqual(claims.count("Receiver.accepted_value"), 1)
            for i, name in enumerate(("plain", "alter")):
                self.assertIn(f"task{i}_ready", claims)
                self.assertIn(f"Receiver.ready_returns task{i}_receiver task{i}_value", body)
                self.assertIn(f'target .controlled program path "{name}") CrateModel.«{name}»', body)
            self.assertIn("CrateModel.«plain» (fun x => x.val)", body)
            self.assertIn("CrateModel.«alter» (fun x => ((((x.val * 3) % 4294967296) + 4294967295)", body)
            log = "".join(f"'AsyncProtocol.{claim}' does not depend on any axioms\n" for claim in claims)
            self.assertTrue(proof.checked_claims(subprocess.CompletedProcess([], 0, log, ""), claims))
            for missing in ("Receiver.accepted_value", "task0_ready", "task1_receiver"):
                short = "".join(line for line in log.splitlines(True) if missing not in line)
                self.assertFalse(proof.checked_claims(subprocess.CompletedProcess([], 0, short, ""), claims))


class AsyncDemoTests(unittest.TestCase):
    def test_stage_only_the_two_generated_kernels_and_public_assets(self):
        with tempfile.TemporaryDirectory() as tmp:
            modules = Path(tmp)
            site = modules / "site"
            (modules / "input.llbc").write_text("private")
            (modules / "controlled.mjs").write_bytes(b"single")
            with self.assertRaises(FileNotFoundError):
                verify_async.stage_demo(modules, site)
            self.assertFalse(site.exists())
            (modules / "sequence.mjs").write_bytes(b"pair")
            verify_async.stage_demo(modules, site)
            self.assertEqual({p.name for p in site.iterdir()},
                             {"controlled.mjs", "sequence.mjs", "driver.mjs", "browser.mjs",
                              "demo.mjs", "index.html", "message.txt"})
            self.assertEqual((site / "controlled.mjs").read_bytes(), b"single")
            self.assertEqual((site / "sequence.mjs").read_bytes(), b"pair")
            with self.assertRaises(FileExistsError):
                verify_async.stage_demo(modules, site)


class AsyncBatchTests(unittest.TestCase):
    def test_sequence_uses_fresh_protocol_and_does_not_reuse_failed_build(self):
        def build(cmd, env):
            target, src = cmd[-2:]
            self.assertEqual(target.name, src.with_suffix(".olean").name)
            if src.stem == "AsyncSequence":
                self.assertEqual(Path(env["LEAN_PATH"].split(os.pathsep)[0]), target.parent)
                self.assertTrue((target.parent / "AsyncProtocol.olean").is_file())
            else:
                target.write_bytes(b"compiled")

        with patch.object(certify_crate, "checker_environment", return_value=nullcontext({"LEAN_PATH": "deps"})), \
                patch.object(certify_crate, "run", side_effect=build), \
                self.assertRaisesRegex(ValueError, "missing sequence library"), \
                proof.proof_batch(Path("bundle"), {}, sequence=True):
            self.fail("must require the sequence library")

    def test_protocol_library_is_fresh_and_limited_to_one_batch(self):
        def create_olean(command, env):
            self.assertEqual(command[-1], proof.SPIKE / "AsyncProtocol.lean")
            self.assertFalse(command[-2].exists())
            command[-2].write_bytes(b"compiled")

        dirs = set()
        with patch.object(certify_crate, "checker_environment",
                          side_effect=lambda *args: nullcontext({"LEAN_PATH": "deps"})) as build, \
                patch.object(certify_crate, "run", side_effect=create_olean) as run:
            for _ in range(2):
                with proof.proof_batch(Path("bundle"), {"LEAN_PATH": "stale"}) as checker:
                    folder, deps = checker["LEAN_PATH"].split(os.pathsep)
                    self.assertEqual(deps, "deps")
                    self.assertTrue((Path(folder) / "AsyncProtocol.olean").is_file())
                    dirs.add(folder)
                self.assertFalse(Path(folder).exists())
                self.assertEqual(build.call_args.args[-1], {"LEAN_NUM_THREADS": "1"})
            self.assertEqual(len(dirs), 2)
            self.assertEqual(run.call_count, 2)
            run.side_effect = None
            with self.assertRaisesRegex(ValueError, "missing protocol library"):
                with proof.proof_batch(Path("bundle"), {}):
                    self.fail("must require a newly generated protocol library")

    def test_parallel_checks_are_bounded_and_failures_follow_selector_order(self):
        barrier = Barrier(2, timeout=15)
        lock = Lock()
        calls = []

        def certify(name):
            with lock:
                calls.append(name)
            # Require both long fixtures to start before checking the shorter one.
            if name in ("sequence", "controlled"):
                barrier.wait()
            return name == "controlled"

        failures = verify_async.check_proofs(["ready", "sequence", "ready", "controlled"], 2, certify)
        self.assertEqual(failures, ["ready", "sequence"])
        self.assertCountEqual(calls[:2], ["controlled", "sequence"])
        self.assertEqual(calls[2:], ["ready"])

    def test_invalid_worker_count_and_unexpected_errors_propagate(self):
        for jobs in (0, 3):
            with self.assertRaisesRegex(ValueError, "workers"):
                verify_async.check_proofs(["ready"], jobs, lambda _: True)

        def unexpected(name):
            raise RuntimeError(name)

        with self.assertRaisesRegex(RuntimeError, "ready"):
            verify_async.check_proofs(["ready", "sequence"], 2, unexpected)

    def test_one_build_distinct_verdicts_continue_after_failure(self):
        def emit(module):
            for suffix in (".llbc", ".mjs", ".d.mts"):
                module.with_suffix(suffix).write_bytes(module.stem.encode())

        checker = {"LEAN_PATH": "trusted"}
        with tempfile.TemporaryDirectory() as folder, \
                patch.object(verify_async, "FIXTURES", ("ready", "wake_once")), \
                patch.object(verify_async, "extraction_env", return_value={}), \
                patch.object(verify_async.compile_async, "build"), \
                patch.object(verify_async.compile_async, "compile_task",
                             side_effect=lambda *args, **kw: emit(args[2])), \
                patch.object(verify_async, "replay"), patch.object(verify_async.TIMINGS, "run"), \
                patch.object(verify_async.subprocess, "run", side_effect=lambda cmd, **kw: emit(cmd[2])), \
                patch.object(certify_crate, "certify_output", side_effect=(1, 0)) as certify, \
                patch.object(proof, "proof_batch", return_value=nullcontext(checker)) as batch, \
                patch.object(proof, "verify_proof") as verify, \
                redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
            with self.assertRaisesRegex(SystemExit, "--proof-case ready --mutations$"):
                verify_async.check(Path("bundle"), Path(folder), proofs=("ready", "ready", "wake_once"),
                                   mutations=True)
            batch.assert_called_once()
            self.assertEqual([call.args[4].stem for call in certify.call_args_list], ["ready", "wake_once"])
            for call in certify.call_args_list:
                self.assertIs(call.kwargs["checker"], checker)
                self.assertTrue(call.kwargs["require"])
            verify.assert_called_once_with(Path("bundle"), Path(folder) / "wake_once.mjs",
                                           verify_async.SPIKE / "wake_once.rs", checker, mutations=True)


class AsyncEvidenceTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        base = Path(tmp.name)
        self.module = base / "task.mjs"
        self.source = base / "task.rs"
        self.lowered = base / "task.lowered.rs"
        self.llbc = base / "task.llbc"
        self.module.write_text("function example() {}")
        self.source.write_text("pub async fn task(x:u32)->u32 {std::future::ready(x).await.wrapping_add(1)}")
        self.lowered.write_text("pub fn task(x:u32)->u32 {x.wrapping_add(1)}")
        plan = ready()
        plan["source_sha256"] = proof.digest(self.source)
        (base / "task.async.json").write_text(json.dumps(plan))
        table = {"crate_name": "vetch_async", "runtime_checks": {"overflow_checks": True},
                 "files": [{"crate_name": "vetch_async", "contents": self.lowered.read_text()}]}
        self.llbc.write_text(json.dumps({"has_errors": False, "translated": table,
                                         "charon_version": proof.local_pins()["charon_version"]}))
        self.directory = base / "task.certified"
        self.work = self.directory / "work"
        self.work.mkdir(parents=True)
        (self.work / "CrateModel.llbc").write_bytes(self.llbc.read_bytes())
        rows = []
        for name in sorted(proof.exports(plan)):
            path = f"work/G{name}.lean"
            rows.append({"rust": name, "export": name, "certificate": path})
            (self.directory / path).write_text(
                f'import JsCoreParse\nimport AeneasJsCoreCheck\nimport Artifact{name}\n\n'
                'set_option maxRecDepth 100000\n\n'
                f'namespace G{name}\nopen JsCore\n\n-- Source.\n'
                'def javascript0 : String := ""\n\ndef characters0 : List Char := []\n\n'
                'theorem characters_match0 : String.ofList characters0 = javascript0 := by rfl\n\n'
                '-- Independently read the browser artifact during elaboration.\n'
                'theorem bytes_match0 : javascript0 = include_str "../../task.mjs" := by rfl\n\n'
                'def modules : List (String × List Char) := [("task.mjs", characters0)]\n\n'
                '/-- The program the shared JsCore parser reads from those bytes. -/\n'
                'def program : Program := (parseProgramChars modules).getD []\n\n'
                'theorem parses : parseProgramChars modules = some program :=\n'
                '  eq_some_getD (by decide +kernel)\n'
                f"#print axioms G{name}.e0_{name}_agrees\n#print axioms G{name}.e0_{name}_rejects\n")
        self.report = {"module_sha256": proof.digest(self.module), "llbc_sha256": proof.digest(self.llbc),
                       "certified": rows, "unverified": []}
        self.seal()
        self.assertEqual(proof.check_inputs(self.module, self.source), (plan, self.report))

    def seal(self):
        (self.directory / "report.json").write_text(json.dumps(self.report))
        (self.directory / certify_crate.MARKER).write_bytes(certify_crate.tree_manifest(self.directory, self.module))

    def test_stale_artifacts(self):
        for path, reason in ((self.source, "source digest"), (self.lowered, "embedded LLBC"),
                             (self.module, "digest mismatch"), (self.llbc, "digest mismatch"),
                             (self.work / "Gtask.lean", "modified certificate tree")):
            with self.subTest(path=path):
                data = path.read_bytes()
                path.write_bytes(data + b" ")
                with self.assertRaisesRegex(ValueError, reason):
                    proof.check_inputs(self.module, self.source)
                path.write_bytes(data)

    def test_missing_and_renamed_exports(self):
        self.report["certified"][0]["export"] = "other"
        self.seal()
        with self.assertRaisesRegex(ValueError, "export mapping"):
            proof.check_inputs(self.module, self.source)
        self.report["certified"].pop(0)
        self.seal()
        with self.assertRaisesRegex(ValueError, "incomplete"):
            proof.check_inputs(self.module, self.source)

    def test_missing_guard_is_refused_even_with_updated_marker(self):
        guard = self.work / "Gtask_wake.lean"
        guard.write_text(guard.read_text().replace("_rejects", "_skipped"))
        self.seal()
        with self.assertRaisesRegex(ValueError, "task_wake rejects"):
            proof.check_inputs(self.module, self.source)

    def test_parser_bindings_cannot_be_spliced_even_with_updated_marker(self):
        path = self.work / "Gtask.lean"
        direct = path.read_text()
        parsed = "(parseProgramChars modules).getD []"
        literal = '[("task.mjs", jsCoreModule! javascript0)]'
        decision = "eq_some_getD (by decide +kernel)"
        receipt = "#print axioms Gtask.parses\n"
        helper = "import JsCore.Reflect\n"
        reflected = helper + direct.replace(parsed, literal).replace(decision, "by check_js_parse") + receipt
        path.write_text(reflected)
        self.seal()
        proof.check_inputs(self.module, self.source)
        for malformed in (
            direct.replace("Artifacttask", "Artifactother"), reflected.replace("Artifacttask", "Artifactother"),
            direct + receipt, helper + direct, direct.replace(parsed, literal),
            direct.replace(decision, "by check_js_parse"), direct.replace("characters0)]", "other)]"),
            reflected.replace(receipt, ""), reflected.replace(helper, ""),
            reflected.replace(literal, parsed), reflected.replace("by check_js_parse", decision),
            reflected.replace("jsCoreModule! javascript0", "jsCoreModule! other"),
            reflected + f"def program : Program := {parsed}\n",
        ):
            with self.subTest(malformed=malformed):
                path.write_text(malformed)
                self.seal()
                with self.assertRaisesRegex(ValueError, "invalid task parser binding"):
                    proof.check_inputs(self.module, self.source)


if __name__ == "__main__":
    unittest.main()
