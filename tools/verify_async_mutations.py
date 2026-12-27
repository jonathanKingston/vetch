"""Independent behavioral negatives for the certified async kernel.

Called by verify_async_proof after its source, model and report checks. Reuse
only the positive source artifacts. Every edit gets a separate fresh JS module
and certificate, and must fail at its own translation theorem in Lean's kernel.
"""
from dataclasses import dataclass
import json
from operator import add, mul, sub
import os
from pathlib import Path
import re
import tempfile

from certify_aeneas_units import kernel, require_kernel_refusal, run
from certify_crate import parser_checked, reflected_binding
from validation_timing import TIMINGS

ROOT = Path(__file__).resolve().parents[1]
U32_MAX = 0xffff_ffff
WRAP = {"wrapping_add": add, "wrapping_sub": sub, "wrapping_mul": mul}


@dataclass(frozen=True)
class Change:
    export: str
    label: str
    args: tuple[int, ...]
    before: int | bool
    after: int | bool


def changes(task):
    """Check wrapping results and individual poll, cancellation and wake decisions."""
    name, kind = task["name"], task["kind"]
    if kind == "sequence":
        value = WRAP[task["combine"]](U32_MAX, 2) & U32_MAX
        yield Change(name, "wrong combined result", (U32_MAX, 2), value, value ^ 1)
        step, wake, register = (name + suffix for suffix in ("_step", "_wake", "_register"))
        yield Change(step, "skipped first suspension", (0, 0), 1, 5)
        yield Change(step, "accepted second reply too soon", (1, 3), 1, 4)
        yield Change(step, "skipped second suspension", (4, 0), 5, 2)
        yield Change(step, "accepted duplicate first reply", (5, 1), 5, 6)
        yield Change(step, "lost second reply", (5, 3), 6, 5)
        yield Change(step, "ignored cancellation with saved value", (5, 2), 3, 5)
        yield Change(step, "completed after cancellation", (3, 0), 3, 2)
        yield Change(wake, "lost first wake", (1, 1), True, False)
        yield Change(wake, "lost second wake", (5, 3), True, False)
        yield Change(register, "lost first registration", (0, 0), True, False)
        yield Change(register, "lost second registration", (4, 0), True, False)
        yield Change(register, "lost second replacement", (5, 0), True, False)
        return
    if kind not in ("ready", "noawait", "pending_once", "wake_once", "never", "controlled"):
        raise AssertionError(f"{name}: no async mutation coverage for {kind}")
    if kind != "never":
        value = U32_MAX
        for op in task["ops"]:
            value = WRAP[op["op"]](value, op["operand"]) & U32_MAX
        yield Change(name, "wrong result", (U32_MAX,), value, value ^ 1)
    step = name + "_step"
    if kind == "controlled":
        # A signal wakes the latest registered waker. Completion consumes
        # the payload only on a later poll, unless cancellation came first.
        yield Change(step, "skipped suspension", (0, 0), 1, 2)
        yield Change(step, "lost signal", (1, 1), 4, 1)
        yield Change(step, "lost completion after signal", (4, 0), 2, 1)
        yield Change(step, "ignored cancellation after signal", (4, 2), 3, 4)
        yield Change(name + "_wake", "lost signal wake", (1, 1), True, False)
        yield Change(name + "_register", "lost waker replacement", (1, 0), True, False)
        return
    if kind in ("ready", "noawait"):
        yield Change(step, "unexpected suspension", (0, 0), 2, 1)
        yield Change(step, "ignored cancellation", (0, 2), 3, 0)
    else:
        yield Change(step, "skipped suspension", (0, 0), 1, 2)
        yield Change(step, "ignored cancellation while waiting", (1, 2), 3, 1)
        if kind == "never":
            yield Change(step, "completed an unready future", (1, 0), 1, 2)
        else:
            yield Change(step, "lost completion on resume", (1, 0), 2, 1)
    wake = kind == "wake_once"
    yield Change(name + "_wake", "lost wake" if wake else "spurious wake", (0, 0), wake, not wake)


def edit(text, change):
    """Override just one input after the generated entry's normal u32 guards."""
    entries = re.findall(r"^export \{ (\$\w+_entry) as " + re.escape(change.export) + r" \};$", text, re.M)
    if len(entries) != 1:
        raise AssertionError(f"{change.export}: expected one shared entry")
    pattern = (rf"^function {re.escape(entries[0])}\(([^)\n]+)\) \{{\n"
               r"(?:\t\$\w+_checkU32\(\$\w+\);\n)+(?=\treturn \$\w+\()")
    matches = list(re.finditer(pattern, text, re.M))
    if len(matches) != 1:
        raise AssertionError(f"{change.export}: expected one guarded entry body")
    match, = matches
    branch = f"return {json.dumps(change.after)};"
    args = match[1].split(", ")
    for param, value in reversed(list(zip(args, change.args, strict=True))):
        branch = f"if ({param} === {value}) {{ {branch} }}"
    return text[:match.end()] + f"\t{branch}\n" + text[match.end():]


# Run the whole group before invoking Lean. The mutation must be executable,
# have the requested effect, and preserve a nearby valid input.
WITNESSES = """
import assert from 'node:assert/strict';
import {pathToFileURL} from 'node:url';
const original = await import(pathToFileURL(process.argv[1]));
for (const [path, name, args, before, after] of JSON.parse(process.argv[2])) {
  const edited = await import(pathToFileURL(path));
  assert.notEqual(before, after);
  assert.equal(original[name](...args), before, "wrong original result for " + name);
  assert.equal(edited[name](...args), after, "missing counterexample for " + name);
  args[0] = (args[0] ^ 1) >>> 0;
  assert.equal(edited[name](...args), original[name](...args), name);
}
"""


def generate(work, env, directory, cases, *, sequence=False):
    """One untrusted generator process, then a fresh Lean kernel per edit."""
    requests = []
    expected = []
    for js, change in cases:
        fn = change.export
        certificate = js.with_name(f"G{fn}.lean")
        if certificate.exists() or certificate.is_symlink():
            raise AssertionError(f"unexpected existing certificate: {certificate}")
        source = work / f"Artifact{fn}.lean"
        requests.append(["--reflected-kernel", f"G{fn}", str(certificate), source.stem, str(source),
                         str(work / f"{fn}.json"), str(work / f"{fn}.manifest.json"),
                         js.name, js.name, str(js), js.name])
        expected.append(f"Aeneas exports certified: 1 ({fn}); not certified: 0.\n")
    manifest = directory / "requests.json"
    manifest.write_text(json.dumps(requests))
    limit = ["-M4096"] if sequence else []
    result = run(["lean", "-j1", *limit, "-DwarningAsError=true", "--run", ROOT / "proof/RunValidateAeneasJs.lean",
                  "--batch", manifest], env)
    if (result.returncode or result.stderr or result.stdout != "".join(expected)
            or not all(Path(r[2]).is_file() for r in requests)):
        raise AssertionError(f"async mutation generation failed\n{result.stdout}{result.stderr}")


def sequence_translation(env, js, proof, namespace):
    """Compile the validated byte and parse declarations before loading Aeneas."""
    header, start, body = proof.partition("\ndef javascript0 : String := ")
    definitions, end, translation = body.partition("\n  by check_js_parse\n")
    if not start or not end:
        raise AssertionError("missing sequence parse declarations")
    inputs = js.with_name("MutationInput.lean")
    artifact = inputs.with_suffix(".olean")
    check = js.parent / "translation" / f"{namespace}.lean"
    with inputs.open("x") as source:
        source.write(f"""import JsCore.Reflect
set_option maxRecDepth 100000
set_option maxHeartbeats 200000
namespace {namespace}
open JsCore JsCore.Parse
{start}{definitions}{end}
end {namespace}
#print axioms {namespace}.parses
""")
    parsed = kernel(env, js.parent, inputs, module=artifact, memory_mb=4096)
    if (parsed.returncode or parsed.stderr or len(parsed.stdout.splitlines()) != 1
            or not parser_checked(parsed, namespace)):
        raise AssertionError(f"{namespace}: sequence parse failed\n{parsed.stdout}{parsed.stderr}")
    # The original suffix prints the imported parse theorem's axioms again.
    check.parent.mkdir()
    with check.open("x") as source:
        source.write("import MutationInput\n" + header + "\n" + translation)
    return check, dict(env, LEAN_PATH=os.pathsep.join([str(js.parent), env["LEAN_PATH"]]))


def refute(env, js, change, *, sequence=False):
    fn = change.export
    certificate = js.with_name(f"G{fn}.lean")
    label = f"{fn}: {change.label}"
    proof = certificate.read_text()
    if certificate.is_symlink() or not reflected_binding(
            proof, f"G{fn}", js.name, js.name, artifact=f"Artifact{fn}"):
        raise AssertionError(f"{label}: edited JS bytes not bound to the parsed program")
    if sequence:
        certificate, env = sequence_translation(env, js, proof, f"G{fn}")
        proof = certificate.read_text()
    lines = proof.splitlines()
    options = {"memory_mb": 4096} if sequence else {}
    checked = kernel(env, certificate.parent, certificate, **options)
    if not parser_checked(checked, f"G{fn}"):
        raise AssertionError(f"{label}: missing kernel-checked parse equality\n{checked.stdout}{checked.stderr}")
    require_kernel_refusal(checked, certificate, label)
    # The general helper also accepts a symbolic execution failure. Here a
    # changed result must reach exactly the named correspondence check.
    errors = re.findall(r"^.+?\.lean:(\d+):\d+: error:", checked.stdout + checked.stderr, re.M)
    if len(errors) != 1 or not lines[int(errors[0]) - 3].startswith(f"theorem e0_{fn}_checks : "):
        raise AssertionError(f"{label}: expected only the export translation check to fail")
    print(f"  Refuted {label}", flush=True)


def verify(module: Path, plan: dict, env: dict):
    text = module.read_bytes().decode()
    work = module.with_suffix(".certified") / "work"
    with tempfile.TemporaryDirectory(prefix="vetch-async-edits-") as directory:
        cases, witnesses = [], []
        for task in plan["tasks"]:
            for change in changes(task):
                js = Path(directory) / str(len(cases)) / module.name
                js.parent.mkdir()
                js.write_bytes(edit(text, change).encode())
                cases.append((js, change))
                witnesses.append([str(js), change.export, change.args, change.before, change.after])
        if not cases:
            raise AssertionError("empty async mutation inventory")
        run(["node", "--input-type=module", "-e", WITNESSES, module, json.dumps(witnesses)], env)
        # Keep the normal generator and certificate budgets outside the sequence fixture.
        sequence = all(task["kind"] == "sequence" for task in plan["tasks"])
        with TIMINGS.stage(f"async {module.stem} mutation generation"):
            generate(work, env, Path(directory), cases, sequence=sequence)
        for js, change in cases:
            with TIMINGS.stage(f"async mutation kernel {change.export} {change.label}"):
                refute(env, js, change, sequence=sequence)
