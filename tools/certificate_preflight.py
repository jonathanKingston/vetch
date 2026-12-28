"""Fast development diagnostics. Nothing here creates or validates a certificate."""
from dataclasses import dataclass, field
import json
import os
from pathlib import Path
import tempfile

from validation_timing import TIMINGS


@dataclass
class Model:
    label: str
    export: str
    module: Path
    offset: bool
    cases: list = field(default_factory=list)


class Group:
    """One worker's ordered inputs, collected by the normal fixture and edit dispatch."""

    def __init__(self, byte_mutations):
        self.models = []
        self.byte_mutations = byte_mutations

    def positive(self, root, env, out, label, fn, js, *, byte_index=False, **_):
        if js.parent != out:
            raise AssertionError(f"{label}: expected a standalone JavaScript module")
        self.models.append(Model(label, fn, js, byte_index, [("original", None, {"ok"})]))

    def _add(self, fn, js, label, value, expected):
        model = self.models[-1]
        if model.export != fn or model.module != js or value == js.read_text():
            raise AssertionError(f"{fn}: invalid preflight edit for {label}")
        model.cases.append((label, value, expected))

    def mutation(self, root, env, out, label, fn, js, text, mutated, *, literal=False, move=False, field=False,
                 sort=False, require_translation=False):
        if text != js.read_text() or text == mutated:
            raise AssertionError(f"{fn}: stale or unchanged mutation for {label}")
        if sort:
            expected = {"sort"}
        elif require_translation:
            expected = {"mismatch"}
        elif move:
            expected = {"move"}
        elif field:
            expected = {"record"}
        elif label in self.byte_mutations:
            expected = {"guard"}
        else:
            expected = {"symbolic", "mismatch"}
            if literal:
                expected.add("guard")
        self._add(fn, js, label, mutated, expected)

    def malformed(self, root, env, out, fn, js, bad, label):
        self._add(fn, js, label, bad, {"parse"})

    def equivalent(self, fn, js, text):
        self._add(fn, js, "equivalent control", text, {"ok"})


def check_results(cases, output):
    results = output.splitlines()
    if len(results) != len(cases):
        raise AssertionError(f"incomplete preflight report: {len(results)} results for {len(cases)} checks")
    failures = [f"{name}: expected {' or '.join(sorted(expected))}, got {actual!r}"
                for (name, expected), actual in zip(cases, results, strict=True) if actual not in expected]
    if failures:
        raise AssertionError("Preflight mismatches:\n" + "\n".join(failures))


def evaluate(root, driver_dir, groups, run, *, imports):
    """Interpret each checker on the original and every edit in one fresh Lean batch."""
    models = [model for group in groups for model in group.models]
    if not models:
        raise AssertionError("empty preflight")
    env = dict(os.environ, LEAN_PATH=f"{driver_dir}:{os.environ.get('LEAN_PATH', '')}")
    lean = ["lean", "-j1", "-M8192", "-DwarningAsError=true", "--run"]
    with tempfile.TemporaryDirectory(dir=driver_dir) as directory:
        tmp = Path(directory)
        plans, fragments, requests, cases = [], [], [], []
        for i, model in enumerate(models):
            js, fn = model.module, model.export
            fragment = tmp / f"Model{i}.txt"
            plans.append([f"Model{i}", str(fragment), f"{fn}Artifact", str(js.with_name(f"{fn}Artifact.lean")),
                          str(js.with_name(f"{fn}.json")), str(js.with_name(f"{fn}.manifest.json")),
                          js.name, js.name, str(js), js.name])
            fragments.append(fragment)
            for label, text, expected in model.cases:
                path = js
                if text is not None:
                    path = tmp / f"edit{len(requests)}.mjs"
                    path.write_text(text)
                requests.append(dict(model=i, entry=js.name, path=str(path), offset=model.offset))
                cases.append((f"{model.label}, {label}", expected))

        manifest = tmp / "models.json"
        manifest.write_text(json.dumps(plans))
        with TIMINGS.stage("prepare diagnostic checker expressions"):
            made = run([*lean, root / "proof/RunValidateAeneasJs.lean", "--preflight", manifest], env)
        if made.stdout or made.stderr:
            raise AssertionError(f"unexpected preflight generation output: {made.stdout}{made.stderr}")
        script = tmp / "Preflight.lean"
        checks = ", ".join(f"Model{i}.probe" for i in range(len(models)))
        with script.open("x") as stream:
            for module in imports:
                stream.write(f"import {module}\n")
            stream.write((root / "tools/PreflightAeneasJs.lean").read_text())
            for fragment in fragments:
                stream.write("\n" + fragment.read_text())
            stream.write(f"\ndef main := Preflight.run #[{checks}]\n")
        inputs = tmp / "checks.json"
        inputs.write_text(json.dumps(requests))
        with TIMINGS.stage(f"interpret {len(cases)} preflight checks"):
            result = run([*lean, script, inputs], env)
        if result.stderr:
            raise AssertionError(f"unexpected preflight diagnostics: {result.stderr}")
        check_results(cases, result.stdout)
        print(f"Preflight passed for {len(models)} exports and {len(cases) - len(models)} edits or controls. "
              "No certificates generated or kernel proofs checked.", flush=True)
