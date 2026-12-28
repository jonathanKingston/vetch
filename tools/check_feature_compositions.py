#!/usr/bin/env python3
"""Compare composed Rust features in the syntax suite and full verification gate.

The standalone command keeps its logs and optionally replays in Chromium.
See feature-compositions.md.
"""
import argparse
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
import json
import os
from pathlib import Path
import re
import subprocess
from threading import Thread
import time

from test_validation import require_rejection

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
    # Capture the left operand before a callee mutates its source local.
    "read_then_bump": ("fn bump(v:&mut u32) { *v+=6; }", "u32",
                       "let mut x=n; x + { bump(&mut x); x }", [6, 8, 10, 12, 18]),
    "read_then_invert": ("fn invert(v:&mut u32) { *v=u32::MAX - *v; }", "u32",
                         "let mut x=n; x + { invert(&mut x); x }", [0xffff_ffff] * 5),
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


def emit(args, name, d, llbc, profile, expect_refusal):
    bindings = d / "bindings.json"
    bindings.write_text(json.dumps({"exports": {"probe": "probe"}, "imports": {}, **profile}))
    outputs = (d / "probe.mjs", d / "probe.d.mts")
    result, emitter_time = run([args.emitter, llbc, outputs[0], bindings], d / "emitter.log")
    diagnostic = (result.stderr or result.stdout).strip().splitlines()
    if expect_refusal and result.returncode:
        reason = "LLBC emission failed: unsupported shared public signature"
        try:
            require_rejection(result, name, diagnostic=reason)
            if result.stdout or result.stderr != reason + "\n" or any(os.path.lexists(f) for f in outputs):
                raise AssertionError("expected the exact diagnostic with neither output present")
            outcome = "expected unsupported refusal"
        except AssertionError as error:
            diagnostic.append(str(error))
            outcome = "unexpected emitter refusal"
    elif result.returncode:
        outcome = "unexpected emitter refusal"
    elif expect_refusal:
        outcome = "unexpected unsupported acceptance"
    elif any(not f.is_file() or not f.read_bytes().strip() for f in outputs):
        outcome = "incomplete emitter outputs"
    else:
        outcome = "emitted (not proof-checked)"
    return {"outcome": outcome, "emit_s": emitter_time, "diagnostic": diagnostic[-4:]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("charon", "emitter", "out"):
        parser.add_argument("--" + name, required=True, type=lambda p: Path(p).resolve())
    parser.add_argument("--chrome", type=lambda p: Path(p).resolve())
    parser.add_argument("--chrome-no-sandbox", action="store_true")
    parser.add_argument("--summary", action="store_true", help="print only the totals on success")
    args = parser.parse_args()
    if args.chrome_no_sandbox and not args.chrome:
        parser.error("--chrome-no-sandbox requires --chrome")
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
        native_values = list(map(int, subprocess.check_output([native_bin], text=True, timeout=45).splitlines()))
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
        # Reuse identical LLBC and native evidence for each naming mode.
        for suffix, profile in [("", {}), ("-compact", {"readable_locals": True, "compact_locals": True})]:
            key = name + suffix
            folder = args.out / key
            if suffix:
                folder.mkdir()
            row = emit(args, key, folder, llbc, profile, name == "unsupported_usize")
            if row["outcome"] == "emitted (not proof-checked)":
                observations[key] = native_values
            if not suffix:
                row.update(native_s=native_time, extract_s=llbc_time)
            results[key] = row
    (args.out / "native.mjs").write_text("export default " + json.dumps(observations) + ";\n")
    (args.out / "check.mjs").write_text(CHECK)
    check = args.out / "check.mjs"
    node, node_time = run(["node", check], args.out / "node.log")
    node_outcome = "matched native" if node.returncode == 0 else next(
        (kind for kind in ("wrong output", "runtime refusal") if f"Error: {kind}:" in node.stderr),
        "harness error")
    control, _ = run(["node", check, "--wrong-output"], args.out / "wrong-output.log")
    classified = bool(node.returncode == 0 and "while_if" in observations and control.returncode == 1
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
                    args.out / "browser", *(["--no-sandbox"] if args.chrome_no_sandbox else [])],
                    args.out / "chrome.log")
                browser = {"passed": result.returncode == 0, "seconds": seconds}
            finally:
                server.shutdown()
                t.join()
    report = {"cases": results, "native_observations_per_runtime": len(observations) * len(INPUTS),
              "node": {"outcome": node_outcome, "seconds": node_time},
              "wrong_output_control_detected": classified, "chromium": browser,
              "seconds": round(time.monotonic() - started, 3), "proofs_checked": False}
    (args.out / "result.json").write_text(json.dumps(report, indent=2) + "\n")
    failed = (not classified or (browser is not None and not browser["passed"])
              or any(row["outcome"] not in {"emitted (not proof-checked)", "expected unsupported refusal"}
                     for row in results.values()))
    if args.summary and not failed:
        print(f"Feature compositions passed {len(results)} cases and "
              f"{report['native_observations_per_runtime']} native comparisons per runtime. "
              "Wrong-output control detected.")
    else:
        print(json.dumps(report, indent=2))
    if failed:
        if args.summary:
            for log in [args.out / "node.log", args.out / "chrome.log", *args.out.glob("*/charon.log")]:
                if log.exists() and log.stat().st_size:
                    print(log, log.read_text()[-2048:])
        raise SystemExit(1)


if __name__ == "__main__":
    main()
