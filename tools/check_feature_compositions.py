#!/usr/bin/env python3
"""Local-only experiment; does not install tools or run in CI. See feature-compositions.md."""
import argparse
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from threading import Thread
import time

ROOT = Path(__file__).resolve().parents[1]
# Functions share an ABI so the same oracle can exercise every output.
# Each row is independently compiled; one refused composition cannot mask another.
HELPER = "fn bump(v:u32)->u32 { v + 2 }"
SIGNED = "fn signed_step(v:u32)->i32 { if v > 2 { 1 } else { -1 } }"
CASES = {
    "while": ("", "u32", "let mut n=n; let mut s=0; while n>0 { s+=1; n-=1; } s", [0, 1, 2, 3, 6]),
    "if": ("", "u32", "if n>2 { 2 } else { 1 }", [1, 1, 1, 2, 2]),
    "match": ("", "u32", "match n {1=>1, 2=>4, _=>2}", [2, 1, 4, 2, 2]),
    "call": (HELPER, "u32", "bump(n)", [2, 3, 4, 5, 8]),
    "signed_branch": (SIGNED, "u32", "if signed_step(n)<0 {1} else {3}", [1, 1, 1, 3, 3]),
    "while_if": ("", "u32", "let mut n=n; let mut s=0; while n>0 { s+=if n>2 {2} else {1}; n-=1; } s", [0, 1, 2, 4, 10]),
    "while_match": ("", "u32", "let mut n=n; let mut s=0; while n>0 { s+=match n {1=>1,2=>4,_=>2}; n-=1; } s", [0, 1, 5, 7, 13]),
    "while_call": (HELPER, "u32", "let mut n=n; let mut s=0; while n>0 { s=bump(s); n-=1; } s", [0, 2, 4, 6, 12]),
    "while_signed_branch": (SIGNED, "u32", """let mut n=n; let mut s=0;
        while n>0 { let step=signed_step(n); s+=if step<0 {1} else {3}; n-=1; } s""", [0, 1, 2, 5, 14]),
    "match_call": (HELPER, "u32", "match n {0=>bump(n+10),2=>bump(n+20),_=>bump(n)}", [12, 3, 24, 5, 8]),
    "unsupported_usize": ("", "usize", "n as u32", [0, 1, 2, 3, 6]),
}
INPUTS = [0, 1, 2, 3, 6]
CHECK = """import cases from './native.mjs';
for (const [name, expected] of Object.entries(cases)) {
  const { probe } = await import('./' + name + '/probe.mjs');
  for (const [index, input] of [0, 1, 2, 3, 6].entries()) {
    let value;
    try { value = probe(input); }
    catch (error) { throw Error('runtime refusal: ' + name + '/' + input, { cause: error }); }
    if (typeof document === 'undefined' && process.argv.includes('--wrong-output')
        && name === 'while_if' && input === 3) value += 1;
    if (!Object.is(expected[index], value))
      throw Error('wrong output: ' + name + '/' + input + ': native ' + expected[index] + ', emitted ' + value);
  }
}
if (typeof document !== 'undefined') document.querySelector('#result').textContent = 'COMPOSITIONS PASS';
else console.log('COMPOSITIONS PASS');
"""


class QuietHandler(SimpleHTTPRequestHandler):
    def log_message(self, *args):
        pass


def run(args, output):
    t = time.monotonic()
    result = subprocess.run(args, capture_output=True, text=True, timeout=45)
    output.write_text(result.stdout + result.stderr)
    return result, round(time.monotonic() - t, 3)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("charon", "emitter", "scalar", "out"):
        parser.add_argument("--" + name, required=True, type=lambda p: Path(p).resolve())
    parser.add_argument("--chrome", type=lambda p: Path(p).resolve())
    args = parser.parse_args()
    os.environ["RUSTUP_TOOLCHAIN"] = re.search(
        r'^channel = "([^"]+)"$', (ROOT / "rust-toolchain.toml").read_text(), re.M)[1]
    args.out.mkdir(parents=True)   # fresh directory, refusing existing evidence
    results = {}
    observations = {}
    started = time.monotonic()
    for name, (helper, ty, body, fixed) in CASES.items():
        d = args.out / name
        d.mkdir()
        lib = d / "probe.rs"
        lib.write_text(f"{helper}\npub fn probe(n:{ty})->u32 {{ {body} }}\n")
        native = d / "native.rs"
        native.write_text(f'mod probe; fn main() {{ for n in [{",".join(map(str, INPUTS))}] '
                          r'{ println!("{}", probe::probe(n)); } }' + "\n")
        native_bin = d / "native"
        result, native_time = run(["rustc", "--edition=2024", "-C", "overflow-checks=on", native,
                                   "-o", native_bin], d / "native-build.log")
        result.check_returncode()
        native_values = list(map(int, subprocess.check_output([native_bin], text=True).splitlines()))
        if native_values != fixed:
            raise ValueError(f"native fixture drift: {name}: {native_values} != {fixed}")
        llbc = d / "probe.llbc"
        result, llbc_time = run([args.charon, "rustc", "--preset=aeneas", "--sysroot=default",
                                 "--no-dedup-serialized-ast", f"--dest-file={llbc}", "--",
                                 "--crate-type=lib", "--edition=2024", "-C", "overflow-checks=on",
                                 lib], d / "charon.log")
        if result.returncode:
            results[name] = {"outcome": "extractor error", "log": str(d / "charon.log")}
            continue
        bindings = d / "bindings.json"
        bindings.write_text('{"exports":{"probe":"probe"},"imports":{}}\n')
        shutil.copyfile(args.scalar, d / "scalar.mjs")
        result, emitter_time = run([args.emitter, llbc, d / "probe.mjs", bindings], d / "emitter.log")
        diagnostic = (result.stderr or result.stdout).strip().splitlines()
        expected = name == "unsupported_usize"
        if result.returncode:
            outcome = ("expected unsupported refusal" if expected and result.returncode == 1
                       and not (d / "probe.mjs").exists()
                       and "public inputs must be u32, i32, f64 or bool" in " ".join(diagnostic)
                       else "unexpected emitter refusal")
        elif expected:
            outcome = "unexpected unsupported acceptance"
        else:
            outcome = "emitted (not proof-checked)"
            observations[name] = native_values
        results[name] = {"outcome": outcome, "native_s": native_time, "extract_s": llbc_time,
                         "emit_s": emitter_time, "diagnostic": diagnostic[-4:]}
    (args.out / "native.mjs").write_text("export default " + json.dumps(observations) + ";\n")
    (args.out / "check.mjs").write_text(CHECK)
    check = args.out / "check.mjs"
    node, node_time = run(["node", check], args.out / "node.log")
    node_outcome = "matched native" if node.returncode == 0 else next(
        (kind for kind in ("wrong output", "runtime refusal") if f"Error: {kind}:" in node.stderr),
        "harness error")
    control, _ = run(["node", check, "--wrong-output"], args.out / "wrong-output.log")
    classified = bool(node.returncode == 0 and "while_if" in observations and control.returncode != 0
                      and "wrong output: while_if/3: native 4, emitted 5" in control.stderr)
    browser = None
    if args.chrome:
        (args.out / "index.html").write_text(
            '<!doctype html><p id="result">Pending</p><script type="module" src="./check.mjs"></script>')
        with ThreadingHTTPServer(("127.0.0.1", 0), partial(QuietHandler, directory=args.out)) as server:
            t = Thread(target=server.serve_forever, daemon=True)
            t.start()
            try:
                result, seconds = run(["node", ROOT / "tools/browser_completion.mjs", args.chrome,
                    f"http://127.0.0.1:{server.server_port}/index.html", "COMPOSITIONS PASS", "Pending",
                    args.out / "browser"], args.out / "chrome.log")
                browser = {"passed": result.returncode == 0, "seconds": seconds}
            finally:
                server.shutdown()
                t.join()
    report = {"cases": results, "native_observations_per_runtime": len(observations) * len(INPUTS),
              "node": {"outcome": node_outcome, "seconds": node_time},
              "wrong_output_control_detected": classified, "chromium": browser,
              "seconds": round(time.monotonic() - started, 3), "proofs_checked": False}
    (args.out / "result.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))
    if (not classified or (browser is not None and not browser["passed"])
            or any(row["outcome"] not in {"emitted (not proof-checked)", "expected unsupported refusal"}
                   for row in results.values())):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
