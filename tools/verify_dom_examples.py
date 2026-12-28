"""Compile the js-dom example apps with the checked DOM host and run them in Chromium.

- examples/fetch-dom fetches text through `Window::fetch_text_with_str`, whose
  callback receives `Result<String, DomError>`. Its page checks a body, an HTTP
  error body, a rejected request, an aborted request after stop and inline style.
- examples/canvas-dom draws with `CanvasRenderingContext2d`. Its page reads the
  pixels back and checks that a negative arc radius reaches Rust as Err.
"""
from llbc import llbc_decls, llbc_path
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import threading

from test_validation import require_rejection

ROOT = Path(__file__).resolve().parents[1]
# (example crate, crate name in LLBC, page files, pass text, success message)
EXAMPLES = [
    ("fetch-dom", "fetch_dom", ["test.html", "message.txt"], "FETCH DOM PASS",
     "Chromium passed js-dom fetch: a body, an HTTP error body, a rejected request "
     "and an aborted request after stop, with inline style set from Rust."),
    ("canvas-dom", "canvas_dom", ["test.html"], "CANVAS DOM PASS",
     "Chromium passed js-dom canvas: rectangles, paths, arcs, text and line styles "
     "drawn from Rust, read back as pixels, and a refused negative arc radius."),
    ("console-dom", "console_dom", ["test.html"], "CONSOLE DOM PASS",
     "Chromium passed js-dom console and performance: five console levels logged "
     "from Rust and a click timed with performance.now()."),
    ("dataset-dom", "dataset_dom", ["test.html"], "DATASET DOM PASS",
     "Chromium passed js-dom dataset: data-* read, set and deleted from Rust, "
     "no prototype names, and an invalid name refused with SyntaxError."),
    ("events-dom", "events_dom", ["test.html"], "EVENTS DOM PASS",
     "Chromium passed js-dom input, focus and submit events: narrowed from Event "
     "in Rust, with data, inputType, relatedTarget and submitter read."),
]


class QuietHandler(SimpleHTTPRequestHandler):
    def log_message(self, *_args):
        pass


def build_host(rust_env, temp):
    """Generate one fresh checked host and binding table for this batch."""
    run = partial(subprocess.run, check=True)
    oleans = temp / "dom-examples-lean"
    oleans.mkdir(parents=True, exist_ok=True)
    lean_env = dict(rust_env, LEAN_PATH=str(oleans))
    for module in ["BrowserPlatform", "BrowserWire", "BrowserGuards", "TodoSnapshot", "BrowserJson",
                   "BrowserBoundary"]:
        run(["lean", "-DwarningAsError=true", "--root=proof", "-o", oleans / f"{module}.olean",
             f"proof/{module}.lean"], cwd=ROOT, env=lean_env)
    with (oleans / "dom-bindings.json").open("w") as out:
        run(["lean", "--run", "proof/BrowserBoundary.lean", "bindings"], cwd=ROOT, env=lean_env, stdout=out)
    with (oleans / "dom-checked.mjs").open("w") as out:
        run(["lean", "--run", "proof/BrowserBoundary.lean", "js"], cwd=ROOT, env=lean_env, stdout=out)
    return oleans


def build(bundle, rust_env, temp, host, example, crate, files):
    """Return a site folder with the page, the app and its own copy of the host."""
    run = partial(subprocess.run, check=True)
    site = temp / f"{example}-site"
    dist = site / "dist"
    dist.mkdir(parents=True, exist_ok=True)
    llbc = temp / f"{example}.llbc"
    run([Path(bundle) / "charon", "cargo", "--merge-crates", "--merged-crate-name", crate,
         "--preset=aeneas", "--sysroot=default", "--no-dedup-serialized-ast", f"--dest-file={llbc}",
         "--", "--locked", "-p", example, "-p", "js-dom"],
        cwd=ROOT / "examples" / example,
        env=dict(rust_env, CARGO_TARGET_DIR=str(ROOT / "target" / example),
                 CARGO_PROFILE_DEV_OVERFLOW_CHECKS="true"))
    run([ROOT / "target/emitter/debug/llbc-emit-js", llbc, dist / f"{example}.mjs", host / "dom-bindings.json"],
        cwd=ROOT)
    shutil.copyfile(host / "dom-checked.mjs", dist / "dom-checked.mjs")
    shutil.copyfile(ROOT / "dist/dom-idl.mjs", dist / "dom-idl.mjs")
    for name in files:
        shutil.copyfile(ROOT / "browser" / example / name, site / name)
    return site


def verify(bundle, rust_env, temp, chrome, no_sandbox):
    host = build_host(rust_env, temp)
    for example, crate, files, expected, message in EXAMPLES:
        site = build(bundle, rust_env, temp, host, example, crate, files)
        verify_example(site, temp, chrome, no_sandbox, example, expected)
        print(message)
    check_dom_guards(ROOT / "target/emitter/debug/llbc-emit-js", temp, host / "dom-bindings.json")


def check_dom_guards(emitter, temp, policy):
    """Exercise the live state boundary and mutate the actual merged callback crate."""
    subprocess.run(["node", ROOT / "tools/verify_dom_state.mjs",
                    temp / "events-dom-site/dist/events-dom.mjs",
                    temp / "fetch-dom-site/dist/fetch-dom.mjs"], check=True, timeout=30)
    source = json.loads((temp / "events-dom.llbc").read_bytes())

    def named(name):
        [decl] = [d for d in llbc_decls(source["translated"]["fun_decls"])
                  if d and d["item_meta"]["is_local"]
                  and llbc_path(d["item_meta"]["name"])[-1].get("Ident") == [name, 0]]
        return decl

    def reject(label, record, key, replacement, diagnostic):
        with tempfile.TemporaryDirectory(dir=temp) as folder:
            llbc, output = (Path(folder) / name for name in ["input.llbc", "output.mjs"])
            original = record[key]
            try:
                record[key] = replacement
                llbc.write_text(json.dumps(source, separators=(",", ":")))
            finally:
                record[key] = original
            result = subprocess.run([emitter, llbc, output, policy], text=True,
                                    capture_output=True, timeout=30)
            require_rejection(result, label, diagnostic)
            if output.exists() or output.with_suffix(".d.mts").exists():
                raise AssertionError(f"{label} wrote a rejected module")

    steps = named("mount")["body"]["Structured"]["body"]["statements"]
    cast = next(i for i, step in enumerate(steps) if isinstance(step["kind"], dict)
                and "Assign" in step["kind"] and "UnaryOp" in step["kind"]["Assign"][1])
    operand = steps[cast]["kind"]["Assign"][1]["UnaryOp"][1]["Const"]["Untagged"]
    unwind = steps[cast + 1]["kind"]["Call"]["on_unwind"]
    unmount = named("unmount")
    reject("altered callback identity", operand["kind"]["FnDef"]["kind"], "Fun", unmount["def_id"],
           "invalid callback FnDef constant, bound identity or reification")
    reject("unsafe callback", named("on_input")["signature"], "is_unsafe", True,
           "callback path requires safe local named Rust functions")
    reject("shared state mutation", unmount["signature"]["inputs"][0]["Untagged"]["Ref"], 2, "Shared",
           "invalid DOM constructor or unmount signature")
    write = unmount["body"]["Structured"]["body"]["statements"][1]
    reject("effect in callback unwind", unwind, "statements", [write, *unwind["statements"]],
           "expected a drop-only DOM cleanup")
    listen = next(step["kind"]["Call"]["call"] for step in steps[cast + 2:]
                  if isinstance(step["kind"], dict) and "Call" in step["kind"])
    # The first two arguments are both &str. Only ownership distinguishes
    # moving the same temporary a second time from moving the event name.
    reject("second move of a listener argument", listen["args"], 1, listen["args"][0],
           "invalid or uninitialized DOM place")


def verify_example(site, temp, chrome, no_sandbox, example, expected):
    handler = partial(QuietHandler, directory=site)
    with ThreadingHTTPServer(("127.0.0.1", 0), handler) as server:
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            url = f"http://127.0.0.1:{server.server_port}/test.html"
            evidence = temp / f"{example}-chromium"
            flags = ["--no-sandbox"] if no_sandbox else []
            # Fetch needs real time, not Chromium's virtual clock.
            result = subprocess.run(["node", ROOT / "tools/browser_completion.mjs", chrome, url,
                                     expected, "WAITING", evidence, *flags],
                                    text=True, capture_output=True, timeout=60)
            if result.returncode or f'<p id="result">{expected}</p>' not in result.stdout:
                raise SystemExit(f"{example} did not pass:\n{result.stdout}\n{result.stderr}")
        finally:
            server.shutdown()
            thread.join()


if __name__ == "__main__":
    import argparse
    import os
    parser = argparse.ArgumentParser()
    parser.add_argument("--aeneas-dir", type=Path, required=True)
    parser.add_argument("--chrome", required=True)
    parser.add_argument("--chrome-no-sandbox", action="store_true")
    args = parser.parse_args()
    toolchain = next(line.split('"')[1] for line in (ROOT / "rust-toolchain.toml").read_text().splitlines()
                     if line.startswith("channel"))
    with tempfile.TemporaryDirectory() as temp:
        verify(args.aeneas_dir.resolve(), dict(os.environ, RUSTUP_TOOLCHAIN=toolchain), Path(temp),
               args.chrome, args.chrome_no_sandbox)
