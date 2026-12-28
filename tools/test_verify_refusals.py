"""Light integration tests; no compiler/Lean/browser jobs or native claims."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from subprocess import CompletedProcess
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest import TestCase, main
from unittest.mock import patch
import json

import verify


class VerifyRefusals(TestCase):
    def emitter_control(self, result, suffix=None):
        with TemporaryDirectory() as directory:
            temp = Path(directory)

            def run(command, **kwargs):
                if suffix:
                    (temp / f"sample{suffix}").write_text("unexpected output")
                return result

            with patch.object(verify, "subprocess", SimpleNamespace(run=run)), \
                    patch.object(verify, "extract_fixture", return_value=temp / "sample.llbc"), \
                    redirect_stdout(StringIO()):
                verify.verify_rejection("sample", "expected emitter refusal", Path("bundle"), {}, temp)

    def test_normal_compiler_refusal_passes(self):
        self.emitter_control(CompletedProcess([], 1, "", "expected emitter refusal"))

    def test_abnormal_exits_and_fatal_stdout_never_count_as_refusal(self):
        for code in [0, 2, -9, 124, 125, 137]:
            with self.subTest(code=code), self.assertRaises((SystemExit, AssertionError)):
                self.emitter_control(CompletedProcess([], code, "", "expected emitter refusal"))
        with self.assertRaises((SystemExit, AssertionError)):
            self.emitter_control(CompletedProcess([], 1, "out of memory", "expected emitter refusal"))
        with self.assertRaises((SystemExit, AssertionError)):
            self.emitter_control(CompletedProcess([], 1, "expected emitter refusal", "unrelated error"))

    def test_module_and_declaration_outputs_each_fail(self):
        for suffix in [".mjs", ".d.mts"]:
            with self.subTest(suffix=suffix), self.assertRaises(SystemExit):
                self.emitter_control(CompletedProcess([], 1, "", "expected emitter refusal"), suffix)

    def test_stale_output_fails_before_compiler_invocation(self):
        with TemporaryDirectory() as directory:
            temp = Path(directory)
            (temp / "sample.d.mts").write_text("stale")
            with patch.object(verify, "subprocess") as process, \
                    patch.object(verify, "extract_fixture", return_value=temp / "sample.llbc"), \
                    self.assertRaises(SystemExit):
                verify.verify_rejection("sample", "expected", Path("bundle"), {}, temp)
            process.run.assert_not_called()

    def test_rust_type_control_uses_same_guard_and_preserves_metadata_absence(self):
        for code, output in [(1, False), (2, False), (-9, False), (1, True)]:
            with self.subTest(code=code, output=output), TemporaryDirectory() as directory:
                temp = Path(directory)

                def run(command, **kwargs):
                    if output:
                        (temp / "dom-wrong-handle.rmeta").write_text("bad")
                    return CompletedProcess(command, code, "", "no method named `set_text_content`")

                with patch.object(verify, "subprocess", SimpleNamespace(run=run)), \
                        redirect_stdout(StringIO()):
                    if code == 1 and not output:
                        verify.verify_dom_rust_types({}, temp)
                    else:
                        with self.assertRaises((SystemExit, AssertionError)):
                            verify.verify_dom_rust_types({}, temp)

    def test_all_four_todo_refusals_use_shared_guard(self):
        with TemporaryDirectory() as directory:
            temp = Path(directory)
            rejected = []
            controls = []

            def run(command, **kwargs):
                if command[:2] == ["node", "tools/llbc_public_collections.mjs"]:
                    controls.append(command[4])
                if Path(command[0]).name == "llbc-emit-js":
                    options = json.loads(Path(command[3]).read_text())
                    if options["checked_add_only"]:
                        rejected.append((options["readable_locals"], options["compact_locals"]))
                        return CompletedProcess(command, 1, "", "add-only requires a complete unhosted module")
                return CompletedProcess(command, 0, "", "")

            with patch.object(verify, "subprocess", SimpleNamespace(run=run)), \
                    patch.object(verify, "shutil", SimpleNamespace(copyfile=lambda *_: None)), \
                    patch.object(verify, "extract_fixture", return_value=temp / "todo.llbc"), \
                    redirect_stdout(StringIO()):
                verify.verify_todo(Path("bundle"), {}, temp)
            self.assertEqual(set(rejected), {(False, False), (False, True), (True, False), (True, True)})
            self.assertEqual(len(rejected), 4)
            self.assertEqual(controls, [verify.ROOT / "target/legacy-reference/dist/todo.mjs"] * 2)


if __name__ == "__main__":
    main()
