"""Compile the js-dom example apps with the checked DOM host and run them in Chromium.

- examples/fetch-dom fetches text through `Window::fetch_text_with_str`, whose
  callback receives `Result<String, DomError>`. Its page checks a body, an HTTP
  error body, a rejected request, an aborted request after stop and inline style.
- examples/canvas-dom draws with `CanvasRenderingContext2d`. Its page reads the
  pixels back and checks that a negative arc radius reaches Rust as Err.
"""
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
import shutil
import subprocess
import threading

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
    ("location-dom", "location_dom", ["test.html"], "LOCATION DOM PASS",
     "Chromium passed js-dom location: href, pathname and search read from Rust, "
     "the hash set, and a hashchange listener reading it back."),
]


class QuietHandler(SimpleHTTPRequestHandler):
    def log_message(self, *_args):
        pass


def build(bundle, rust_env, temp, example, crate, files):
    """Return a site folder with the page, the app and the checked host."""
    run = partial(subprocess.run, check=True)
    oleans = temp / "dom-examples-lean"
    oleans.mkdir(parents=True, exist_ok=True)
    lean_env = dict(rust_env, LEAN_PATH=str(oleans))
    for module in ["BrowserPlatform", "BrowserWire", "BrowserGuards", "TodoSnapshot", "BrowserJson",
                   "BrowserBoundary"]:
        run(["lean", "-DwarningAsError=true", "--root=proof", "-o", oleans / f"{module}.olean",
             f"proof/{module}.lean"], cwd=ROOT, env=lean_env)
    site = temp / f"{example}-site"
    dist = site / "dist"
    dist.mkdir(parents=True, exist_ok=True)
    bindings = temp / f"{example}-bindings.json"
    with bindings.open("w") as out:
        run(["lean", "--run", "proof/BrowserBoundary.lean", "bindings"], cwd=ROOT, env=lean_env, stdout=out)
    with (dist / "dom-checked.mjs").open("w") as out:
        run(["lean", "--run", "proof/BrowserBoundary.lean", "js"], cwd=ROOT, env=lean_env, stdout=out)
    llbc = temp / f"{example}.llbc"
    run([Path(bundle) / "charon", "cargo", "--merge-crates", "--merged-crate-name", crate,
         "--preset=aeneas", "--sysroot=default", "--no-dedup-serialized-ast", f"--dest-file={llbc}",
         "--", "--locked", "-p", example, "-p", "js-dom"],
        cwd=ROOT / "examples" / example,
        env=dict(rust_env, CARGO_TARGET_DIR=str(ROOT / "target" / example),
                 CARGO_PROFILE_DEV_OVERFLOW_CHECKS="true"))
    run([ROOT / "target/emitter/debug/llbc-emit-js", llbc, dist / f"{example}.mjs", bindings], cwd=ROOT)
    for name in ["scalar.mjs", "dom-idl.mjs"]:
        shutil.copyfile(ROOT / "dist" / name, dist / name)
    for name in files:
        shutil.copyfile(ROOT / "browser" / example / name, site / name)
    return site


def verify(bundle, rust_env, temp, chrome, no_sandbox):
    for example, crate, files, expected, message in EXAMPLES:
        verify_example(bundle, rust_env, temp, chrome, no_sandbox, example, crate, files, expected)
        print(message)


def verify_example(bundle, rust_env, temp, chrome, no_sandbox, example, crate, files, expected):
    site = build(bundle, rust_env, temp, example, crate, files)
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
    import tempfile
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
