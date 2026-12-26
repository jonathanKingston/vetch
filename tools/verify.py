import hashlib
import verify_live_payloads
import verify_cli_package
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from itertools import product
from pathlib import Path
import argparse
import json
import os
import re
import shutil
import subprocess
import tempfile
import threading
import uuid

from test_validation import require_rejection
from verify_shared_counter import verify_shared_counter_browser
from verify_compact_scanner import verify_compact_scanner
from verify_dom_examples import verify as verify_dom_examples
from validation_timing import TIMINGS, timed
from test_typed_host import verify_typed_host
from test_host_callbacks import verify_host_callbacks
from verify_generated_scalars import verify as verify_generated_scalars
from verify_scalar_core import verify as verify_scalar_core, verify_calls

ROOT = Path(__file__).resolve().parents[1]


class QuietHandler(SimpleHTTPRequestHandler):
    def log_message(self, *_args):
        pass


@timed("browser")
def verify_browser(chrome, no_sandbox, profile, retirement):
    handler = partial(QuietHandler, directory=ROOT)
    with ThreadingHTTPServer(("127.0.0.1", 0), handler) as server:
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            flags = ["--no-sandbox"] if no_sandbox else []
            root = f"http://127.0.0.1:{server.server_port}"
            verify_live_payloads.browser(chrome, flags, root, retirement)
            verify_cli_package.browser(chrome, flags, retirement / "cli",
                                       retirement / "cli/equivalence")
            checks = [
                ("browser/aeneas-live-index-test.html", "LIVE VECTOR READS PASS AND LIVE VECTOR UPDATES PASS AND FIXED ARRAYS PASS AND SIGNED VECTORS PASS AND OPTIONAL VECTORS PASS AND F64 READS PASS AND FRONT REMOVALS PASS AND MUTABLE WORD REMOVAL PASS AND OWNED WORD REMOVAL PASS AND ROW PROJECTIONS PASS AND ROW APPENDS PASS AND NESTED READS PASS AND STORE RELOADS PASS AND WRAPPING FIELD WRITES PASS AND MIXED VECTOR READS AND UPDATES PASS AND OPTIONAL RECORDS PASS",
                 "Chromium matched fixed arrays and live optional, signed, unsigned and Boolean vector operations, f64 reads, front removals, field reloads, wrapping writes, mixed vector operations and optional records across the frozen emitter, LLBC and Aeneas."),
                ("browser/core-storage-test.html", "CORE STORAGE PASS", "Chromium passed handbuilt Core private storage, snapshots, read-only aliases and unsigned representation lanes."),
                ("browser/core-arrays-test.html", "CORE ARRAYS PASS", "Chromium passed handbuilt Core private immutable arrays across four scalar lanes, full-width bounds and snapshot isolation."),
                (f"browser/aeneas-bounded-bytes-test.html?run={retirement.name}", "BOUNDED VIEWS PASS",
                 "Chromium checked byte indexing, scanner histories and getter order on both Rust widths."),
                ("browser/scanner-unit-llbc-test.html", "SCANNER UNIT LLBC PASS", "Chromium passed the unchanged scanner through LLBC/Core/Oxc against native Rust history results and public boundary controls."),
                ("browser/scanner-unit-llbc-test.html?frontend=aeneas", "SCANNER UNIT AENEAS PASS", "Chromium passed the unchanged scanner through Aeneas/Core/Oxc against native Rust history results and public boundary controls."),
                ("browser/llbc-u8-switch-test.html", "LLBC U8 SWITCH PASS", "Chromium passed fresh LLBC typed byte matches, bounded loops and guarded boundaries for genuine host64/Wasm32 source profiles."),
                ("browser/llbc-unsigned-test.html", "LLBC UNSIGNED PASS", "Chromium passed freshly extracted LLBC unsigned scalars for genuine host64/wasm32 profiles, casts, comparisons, records and guarded boundaries."),
                ("browser/aeneas-unsigned-test.html", "AENEAS UNSIGNED PASS", "Chromium passed 707 freshly extracted Aeneas byte/cast observations, fixed-width comparisons, private calls, records and guarded boundaries."),
                ("browser/aeneas-byte-matches-test.html", "AENEAS BYTE MATCHES PASS", "Chromium passed 2054 actual Rust byte-match observations across boundary, grouped/default, local, early-return and loop contexts with guarded boundaries."),
                ("browser/core-unsigned-test.html", "CORE UNSIGNED PASS", "Chromium passed synthetic Core unsigned ABI for explicit 32/64 profiles, canonical scalars, casts, noncoercion and bounds-before-conversion."),
                ("browser/aeneas-loops-test.html", "AENEAS LOOPS PASS", "Chromium passed actual Aeneas source loops, simultaneous swaps, captured overflow and public boundaries."),
                ("browser/llbc-loops-test.html", "LLBC LOOPS PASS", "Chromium passed freshly extracted LLBC loops, nested jumps, initialization, calls and records."),
                ("browser/core-events-test.html", "CORE EVENTS PASS", "Chromium passed stable private handler identity, live state, queued dispatch and stop with the checked DOM host."),
                ("browser/core-cycles-test.html", "CORE CYCLES PASS", "Chromium passed stack-safe cyclic Core control, simultaneous transfers, private calls and boundary checks."),
                ("browser/empty-records-test.html", "EMPTY RECORDS PASS", "Chromium passed nominal empty records, true Unit, nested values and preserved checks."),
                ("browser/shared-u8-test.html", "SHARED BYTE ARITHMETIC PASS",
                 "Chromium matched 5,916 byte values and guards across the default, LLBC, Aeneas and packaged routes."),
                ("browser/aeneas-word-bits-test.html", "WORD BITS PASS AND LIVE COMPANIONS PASS AND MIXED READS PASS AND OPTION INPUTS PASS AND ENUM RESULTS PASS AND SCALAR RESULTS PASS AND PRODUCT SECTIONS PASS AND ENUM CONSTRUCTORS PASS AND TAGGED READS PASS AND OPTION SUMS PASS AND WORD METHODS PASS AND PAYLOAD MAPS PASS AND PAYLOAD PAIRS PASS AND COPY PROJECTIONS PASS AND ENUM HELPERS PASS AND MIXED RESULT READS PASS AND MIXED TEXT READS PASS AND BORROWED WRITES PASS AND PAYLOAD RECORDS PASS AND PAYLOAD OBSERVERS PASS AND SIGNED COPY RECORDS PASS AND SIGNED CLASSIFICATION PASS AND SIGNED OPERATIONS PASS AND WORD CASTS AND GUARDED REMAINDER PASS",
                 "Chromium checked signed literal matches, scalar Copy choices, word operations, signed and linked negation, independent checked offsets with vector reads, live Option matches, enum conversions, record reads and edits, scalar Result returns and propagation, wrapping, checked methods, chained Option handling, mixed Result, text and vector reads, borrowed pushes and field copies, construction and observation of records containing payload enums, and public Option results against native Rust, the frozen emitter, LLBC and Aeneas."),
                ("browser/aeneas-records-test.html", "AENEAS RECORDS PASS AND FIELD PATHS AND OWNED DROPS PASS", "Chromium passed freshly extracted Aeneas records, original promoted UTF-8 choices and fresh owned strings, nested updates, private calls, signed casts, scalar Option results and live record updates."),
                ("browser/export-names-test.html", "EXPORT NAMES PASS", "Chromium passed reserved module exports for both shared frontends."),
                ("browser/llbc-records-test.html", "LLBC RECORDS PASS", "Chromium passed 48 freshly extracted LLBC record/nested-update cases."),
                ("browser/record-values-test.html", "RECORD VALUES PASS", "Chromium passed immutable record snapshots, private calls, copy isolation and panic boundaries."),
                ("browser/aeneas-calls-test.html", "CORE CALLS PASS", "Chromium passed 95 freshly extracted Aeneas call cases and boundary checks."),
                ("browser/llbc-calls-test.html", "CORE CALLS PASS", "Chromium passed 95 freshly extracted LLBC call cases and boundary checks."),
                ("browser/core-calls-test.html", "CORE CALLS PASS", "Chromium passed 95 typed-call, recursive-frame and private Unit-argument cases."),
                ("browser/unit-counter-test.html", "UNIT COUNTER PASS", "Chromium passed both frontend-independent scalar units."),
                ("browser/core-counter-test.html", "CORE COUNTER PASS", "Chromium passed the Core/Oxc counter and admission checks."),
                ("browser/test.html", "BROWSER PASS",
                 "Chromium passed counter bounds, npm interop, and recovery from both Rust panics."),
                ("browser/todo/test.html", "TODO BROWSER PASS",
                 "Chromium passed TodoMVC editing, bulk actions, routing, persistence, and DOM listener cleanup."),
            ]
            subprocess.run(["node", "--test", ROOT / "tools/browser_completion.test.mjs"],
                           env={**os.environ, "TEST_CHROME": str(chrome),
                                "TEST_CHROME_NO_SANDBOX": "1" if no_sandbox else "0"},
                           check=True, timeout=90)
            for path, expected, message in checks:
                scanner_document = path.partition("?")[0] in {
                    "browser/scanner-unit-llbc-test.html", "browser/aeneas-bounded-bytes-test.html",
                }
                if scanner_document:
                    # Hash/fetch/import work needs real time, not a virtual clock.
                    profile.mkdir(parents=True, exist_ok=True)
                    evidence = tempfile.mkdtemp(prefix="scanner-browser-", dir=profile)
                    command = ["node", ROOT / "tools/browser_completion.mjs", chrome,
                               f"{root}/{path}", expected,
                               "Running scanner correctness checks…", evidence, *flags]
                else:
                    command = [chrome, "--headless", "--disable-gpu", f"--user-data-dir={profile}",
                               "--dump-dom", "--virtual-time-budget=5000", *flags, f"{root}/{path}"]
                try:
                    result = subprocess.run(command, text=True, capture_output=True,
                                            check=True, timeout=30)
                except (subprocess.TimeoutExpired, subprocess.CalledProcessError) as error:
                    if not scanner_document:
                        raise
                    failure = ("timed out after 30 seconds" if isinstance(error, subprocess.TimeoutExpired)
                               else f"exited with status {error.returncode}")
                    raise SystemExit(
                        f"{path} {failure}; CDP evidence: {evidence}\n"
                        f"stdout: {error.stdout or ''}\nstderr: {error.stderr or ''}"
                    ) from error
                if f'<p id="result">{expected}</p>' not in result.stdout:
                    raise SystemExit(f"{path} did not pass:\n{result.stdout}\n{result.stderr}")
                print(message)
        finally:
            server.shutdown()
            thread.join()


@timed("shared TodoMVC browser")
def verify_shared_todo_browser(chrome, no_sandbox, fixture, frontend="llbc"):
    fixture = fixture.resolve()
    report = json.loads((fixture / "build.json").read_text())
    files = report.get("files", {})
    required = {"dist/todo-dom.mjs", "dist/todo-dom.d.mts", "dist/todo-app.mjs",
                "dist/todo-dom-legacy.mjs", "dist/dom-checked.mjs", "browser/todo/test.html",
                "browser/todo/index.html", "app-abi/fixture.html", "app-abi/subject.html",
                "app-abi/fixture.mjs", "app-abi/assertions.mjs"}
    revision = (ROOT / "tools/fixtures/original-todo-revision").read_text().strip()
    if frontend == "aeneas":
        required.update(("app-abi/host-throw.html", "app-abi/host-throw.mjs"))
    if (report.get("complete") is not True or report.get("revision") != revision
            or report.get("frontend", "llbc") != frontend or not required <= files.keys()):
        raise SystemExit(f"Incomplete shared TodoMVC browser fixture at {fixture}")
    for name, expected in files.items():
        path = (fixture / name).resolve()
        if not path.is_relative_to(fixture) or hashlib.sha256(path.read_bytes()).hexdigest() != expected:
            raise SystemExit(f"Shared TodoMVC browser fixture changed after staging at {path}")

    print(f"Shared TodoMVC JavaScript at {fixture / 'dist/todo-dom.mjs'} "
          f"(SHA-256 {files['dist/todo-dom.mjs']})", flush=True)
    print(f"Shared TodoMVC declarations at {fixture / 'dist/todo-dom.d.mts'} "
          f"(SHA-256 {files['dist/todo-dom.d.mts']})", flush=True)
    evidence = fixture / "chromium"
    handler = partial(QuietHandler, directory=fixture)
    with ThreadingHTTPServer(("127.0.0.1", 0), handler) as server:
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            flags = ["--no-sandbox"] if no_sandbox else []
            documents = [
                ("/browser/todo/test.html", "TODO BROWSER PASS", "ordinary"),
                ("/app-abi/fixture.html", "APP ABI PASS", "abi"),
            ]
            if frontend == "aeneas":
                documents.append(("/app-abi/host-throw.html", "UNMOUNT HOST THROW PASS", "host-throw"))
            for path, expected, directory in documents:
                url = f"http://127.0.0.1:{server.server_port}{path}"
                subprocess.run(["node", ROOT / "tools/browser_completion.mjs", chrome, url,
                                expected, "WAITING", evidence / directory, "--activate-page", *flags],
                               check=True, timeout=30, stdout=subprocess.DEVNULL)
        except (subprocess.TimeoutExpired, subprocess.CalledProcessError) as error:
            raise SystemExit(f"Shared TodoMVC browser checks failed; CDP evidence at {evidence}") from error
        finally:
            server.shutdown()
            thread.join()
    print(f"Chromium passed the original {frontend} TodoMVC browser replay and all 13 ABI comparisons "
          f"against the existing emitter. CDP evidence at {evidence}", flush=True)


def check_revised_full_input(revised_todo, revised_aeneas, full_input):
    # Both extractions must independently reproduce the same program.
    # Only the full extraction shares its Charon document with LLBC.
    full = json.loads((full_input / "receipt.json").read_text())
    scoped = json.loads((revised_aeneas / "receipt.json").read_text())
    llbc = json.loads((revised_todo / "build.json").read_text())
    if (not full["declarationSelection"]["omitted"] or full["original"] != llbc["source"]
            or full["bindings"] != llbc["bindings"] or full["hashes"] != scoped["hashes"]
            or any(full["hashes"][name] != llbc["files"][f"dist/{name}"]
                   for name in ("todo-dom.mjs", "todo-dom.d.mts"))):
        raise SystemExit("Revised full-input Aeneas and LLBC programs disagree")


@timed("revised TodoMVC browser")
def verify_revised_todo_browser(chrome, no_sandbox, fixture, frontend="llbc"):
    if frontend not in {"aeneas", "llbc"}:
        raise SystemExit("Unknown revised TodoMVC frontend")
    fixture = fixture.resolve()
    report = json.loads((fixture / "build.json").read_text())
    files = report["files"]
    required = {"dist/todo-dom.mjs", "dist/todo-dom.d.mts", "dist/todo-entry.mjs",
                "dist/todo-app.mjs", "dist/dom-checked.mjs", "dist/dom-idl.mjs",
                "browser/todo/test.html", "browser/todo/index.html", "abi/test.html",
                "abi/checks.mjs", "abi/dom-checked.mjs", "abi/production.mjs", "abi/consumer.mts",
                "abi/shared.mjs", "abi/shared.d.mts", "abi/production.d.mts"}
    if frontend == "llbc":
        required.update({"isolated/render.mjs", "isolated/todo-dom.mjs"})
    else:
        required.update({"checked/roles.json", "checked/schedule.json"})
    if (report.get("complete") is not True or report.get("frontend") != frontend
            or not required <= files.keys()):
        raise SystemExit(f"Incomplete revised {frontend} TodoMVC build at {fixture}")
    for name, expected in files.items():
        path = (fixture / name).resolve()
        if not path.is_relative_to(fixture) or hashlib.sha256(path.read_bytes()).hexdigest() != expected:
            raise SystemExit(f"Revised browser fixture changed at {path}")
    if frontend == "aeneas":
        receipt = json.loads((fixture / "receipt.json").read_text())
        if (receipt["source"] != report["source"] or receipt["bindings"] != report["bindings"]
                or receipt["roles"] != files["checked/roles.json"]
                or receipt["teardown"] != files["checked/schedule.json"]
                or any(receipt["hashes"][name] != files[f"dist/{name}"]
                       for name in ("todo-dom.mjs", "todo-dom.d.mts"))):
            raise SystemExit("Revised browser inputs differ from the checked Aeneas assembly")
    for ext in ("mjs", "d.mts"):
        if not (files[f"dist/todo-dom.{ext}"] == files[f"repeat/todo-dom.{ext}"]
                == files[f"abi/shared.{ext}"]):
            raise SystemExit(f"Revised browser modules disagree for {ext}")
    for name in ("browser/todo/test.html", "browser/todo/index.html", "tools/dom_listener_lifetime_checks.mjs"):
        if (fixture / name).read_bytes() != (ROOT / name).read_bytes():
            raise SystemExit(f"Revised application fixture changed at {name}")
    print(f"Revised {frontend} TodoMVC input {report['source']} bindings {report['bindings']} "
          f"JS {files['dist/todo-dom.mjs']} declarations {files['dist/todo-dom.d.mts']}", flush=True)
    evidence = fixture / "chromium"
    flags = ["--no-sandbox"] if no_sandbox else []
    with ThreadingHTTPServer(("127.0.0.1", 0), partial(QuietHandler, directory=fixture)) as server:
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            for path, expected, directory in [
                    ("browser/todo/test.html", "TODO BROWSER PASS", "ordinary"),
                    ("abi/test.html", "REVISED APP ABI PASS", "differential")]:
                url = f"http://127.0.0.1:{server.server_port}/{path}"
                subprocess.run(["node", ROOT / "tools/browser_completion.mjs", chrome, url,
                                expected, "WAITING", evidence / directory, "--activate-page", *flags],
                               check=True, timeout=45, stdout=subprocess.DEVNULL)
        finally:
            server.shutdown()
            thread.join()
    if frontend == "llbc":
        subprocess.run(["node", ROOT / "emitter/src/llbc_unit/external/revised_renderer/browser.mjs",
                        fixture / "isolated", fixture / "isolated/render.mjs", chrome,
                        evidence / "renderer", *flags], check=True, timeout=45)
    print(f"Revised {frontend} browser and callback comparison passed at {evidence}", flush=True)


@timed("backend size and speed comparison")
def benchmark_backends(chrome, no_sandbox, revised, retirement):
    """Keep the historical JS_BACKEND=default row independent of the installed backend."""
    dist = ROOT / "dist"
    baseline = retirement / "benchmark-default"
    selected = (baseline / "selected-backend").read_text().strip()
    fallback = dist / "default"
    if selected not in ("default", "counter", "shared") or fallback.exists() != (selected != "default"):
        raise SystemExit("Unexpected benchmark backend layout")
    legacy = {}
    for name in ("todo-app.mjs", "scanner.mjs", "scalar-add.mjs", "counter.mjs", "scalar.mjs"):
        source = baseline / name
        saved = ((selected != "default" and name in ("counter.mjs", "scalar.mjs"))
                 or (selected == "shared" and name == "todo-app.mjs"))
        if source.read_bytes() != ((fallback if saved else dist) / name).read_bytes():
            raise SystemExit(f"Changed JS_BACKEND=default benchmark input: {name}")
        legacy[name] = source
    if selected != "default":
        for ext in ("mjs", "d.mts"):
            if (dist / f"counter.{ext}").read_bytes() != (dist / f"counter-shared-llbc.{ext}").read_bytes():
                raise SystemExit(f"Installed counter.{ext} differs from the shared counter")
    print(f"Installed JS_BACKEND={selected}. Benchmark rows: default (legacy), shared (synthetic).")
    output = ROOT / "target/bench"
    shutil.rmtree(output, ignore_errors=True)
    variants = {
        "default": legacy,
        "shared": {"todo-app.mjs": revised / "dist/todo-app.mjs",
                   "scanner.mjs": retirement / "scanner-unit-llbc.mjs",
                   "counter.mjs": dist / "counter-shared-llbc.mjs"},
    }
    command = ["node", ROOT / "tools/bench/run.mjs", "--chrome", chrome, "--rounds", "7",
               "--json", output / "report.json", "--markdown", output / "report.md"]
    for name, files in variants.items():
        for target, source in files.items():
            (output / name).mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, output / name / target)
        command += ["--variant", f"{name}={output / name}"]
    if no_sandbox:
        command.append("--no-sandbox")
    subprocess.run(command, check=True, timeout=600)
    summary = os.environ.get("GITHUB_STEP_SUMMARY")
    if summary:
        with open(summary, "a") as out:
            out.write("## Legacy (JS_BACKEND=default) vs synthetic shared backend\n\n" + (output / "report.md").read_text())


def run_llbc_source_stage(bundle, native_env, script, directory, extra=(), inputs=()):
    output = ROOT / directory
    report = output / "report.json"
    previous = report.read_bytes() if report.exists() else None
    TIMINGS.run(["node", script, bundle,
                 "--target-dir", ROOT / "target/lint", "--output-dir", output,
                 *extra], env=native_env, cwd=ROOT, check=True)
    current = report.read_bytes()
    if current == previous:
        raise SystemExit("LLBC unsigned source command did not publish a fresh completed report")
    checked = json.loads(current)
    source_hash = hashlib.sha256((ROOT / script).read_bytes()).hexdigest()
    if checked.get("complete") is not True or checked.get("harnessSourceSha256") != source_hash:
        raise SystemExit("LLBC unsigned source report is incomplete or belongs to different harness bytes")
    files = checked.get("publishedFiles", {})
    if set(files) != {"host.mjs", "host.d.mts", "wasm32.mjs", "wasm32.d.mts"}:
        raise SystemExit("LLBC unsigned source report omitted profile fixtures")
    for name, expected in files.items():
        if hashlib.sha256((output / name).read_bytes()).hexdigest() != expected:
            raise SystemExit("LLBC unsigned published fixture differs from completed report")
    if inputs:
        hashes = checked.get("sourceInputHashes", {})
        if set(hashes) != set(inputs) or any(
            hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != value
            for name, value in hashes.items()
        ):
            raise SystemExit("LLBC source input hashes are stale or incomplete")


def verify_llbc_unsigned(bundle, native_env):
    run_llbc_source_stage(bundle, native_env, "tools/verify_llbc_unsigned.mjs",
                          "target/llbc-unsigned-source", ("--require-wasm32",))
    TIMINGS.run(["node", "node_modules/typescript/bin/tsc", "--noEmit", "--strict", "--module", "NodeNext",
                 "tools/llbc_unsigned_types.mts"], cwd=ROOT, check=True)


def verify_llbc_u8_switches(bundle, native_env):
    inputs = ("tools/verify_llbc_u8_switches.mjs", "tools/llbc_u8_switch_fixture.rs",
              "tools/llbc_u8_switch_bridge.rs", "tools/llbc_u8_switch_native.rs",
              "tools/llbc_u8_switch_wasm.rs", "tools/llbc_u8_switch_assertions.mjs",
              "tools/llbc_u8_switch_checks.mjs", "tools/llbc_u8_switch_mutations.mjs",
              "tools/lean_rejection.mjs", "tools/llbc_unsigned_outputs.mjs", "dist/scalar.mjs")
    run_llbc_source_stage(bundle, native_env, inputs[0], "target/llbc-u8-switch-source",
                          inputs=inputs)



def extract_fixture(name, bundle, rust_env, temp, source=None):
    llbc = temp / f"{name}.llbc"
    subprocess.run(
        [bundle / "charon", "rustc", "--preset=aeneas", "--sysroot=default",
         "--no-dedup-serialized-ast", f"--dest-file={llbc}", "--",
         "--crate-type=lib", "--edition=2024", "-C", "overflow-checks=on",
         source if source is not None else ROOT / "tools" / f"{name}.rs"],
        cwd=ROOT, check=True, env=rust_env,
    )
    return llbc


def require_no_emitter_outputs(output, label):
    if output.exists() or output.with_suffix(".d.mts").exists():
        raise SystemExit(f"{label}: refused compilation left a module or declaration output")


def verify_rejection(name, diagnostic, bundle, rust_env, temp, bindings="bindings.json", source=None):
    llbc = extract_fixture(name, bundle, rust_env, temp, source)
    output = temp / f"{name}.mjs"
    require_no_emitter_outputs(output, name)
    result = subprocess.run(
        [ROOT / "target/emitter/debug/llbc-emit-js", llbc, output, ROOT / bindings],
        text=True, capture_output=True,
    )
    require_rejection(result, f"Emitter refusal {name}", diagnostic=diagnostic)
    require_no_emitter_outputs(output, name)
    print(f"Emitter rejected {diagnostic}.")


def emit_fixture(name, bundle, rust_env, temp):
    llbc = extract_fixture(name, bundle, rust_env, temp)
    output = temp / f"{name}.mjs"
    run = partial(subprocess.run, cwd=ROOT, check=True)
    run([ROOT / "target/emitter/debug/llbc-emit-js", llbc, output, ROOT / "bindings.json"])
    return output


def verify_quickstart(bundle, rust_env, temp):
    """The README's "Compile your own crate" walkthrough, run as an outside user would."""
    run = partial(subprocess.run, cwd=ROOT, check=True)
    quickstart = temp / "quickstart" / "quickstart.mjs"
    compile_crate = ["bash", "tools/compile_crate.sh", bundle, ROOT / "examples/quickstart",
                     ROOT / "examples/quickstart/bindings.json"]
    runtime = quickstart.with_name("scalar.mjs")
    collision = subprocess.run([*compile_crate, runtime], cwd=ROOT, env=rust_env,
                               text=True, capture_output=True)
    if collision.returncode != 2 or "scalar.mjs is reserved" not in collision.stderr:
        raise SystemExit(f"Expected reserved runtime name refusal: {collision.stderr}")
    require_no_emitter_outputs(runtime, "Reserved runtime name")
    run([*compile_crate, quickstart], env=rust_env)
    run(["node", "examples/quickstart/check.mjs", quickstart])

    # Exercise opt-in features through the documented entry point.
    vectors = ROOT / "examples/byte-vectors"
    module = temp / "bytes" / "bytes.mjs"
    run(["bash", "tools/compile_crate.sh", bundle, vectors, vectors / "bindings.json", module],
        env=rust_env)
    run(["node", vectors / "check.mjs", module])

    copies = ROOT / "examples/fixed-array-copies"
    copy_module = temp / "copies" / "copy.mjs"
    run(["bash", "tools/compile_crate.sh", bundle, copies, copies / "bindings.json", copy_module],
        env=rust_env)
    run(["node", copies / "check.mjs", copy_module])

    for fixture in ["mono-bytes", "llbc-byte-builder"]:
        crate = ROOT / "examples" / fixture
        output = temp / fixture / "entry.mjs"
        run(["bash", "tools/compile_crate.sh", bundle, crate, crate / "bindings.json", output],
            env=rust_env)
        run(["node", crate / "check.mjs", output])

    example = ROOT / "examples/rustcrypto-sha256"
    digest = temp / "crypto" / "sha256.mjs"
    run(["bash", "tools/compile_crate.sh", bundle, example, example / "digest.json", digest],
        env=rust_env)
    for suffix in [".ll", ".blocks.mjs", ".blocks.llbc"]:
        if digest.with_suffix(suffix).exists():
            raise SystemExit(f"Unexpected hybrid artifact for LLBC digest: {suffix}")
    run(["node", example / "check-llbc.mjs", digest])
    run(["node", example / "check-digest.mjs", digest])

    hybrid = digest.with_name("hybrid.mjs")
    run(["bash", "tools/compile_crate.sh", bundle, example, example / "hybrid.json", hybrid],
        env=rust_env)
    run(["node", example / "check.mjs", hybrid.with_suffix(".blocks.mjs")], env=rust_env)
    run(["node", example / "check-digest.mjs", hybrid, "--hybrid"])


def verify_certify_crate(bundle, rust_env, temp):
    """`compile_crate.sh --certify`: certified exports come from checked modules, the rest are reported."""
    fixture = ROOT / "tools/fixtures/certify-crate"
    output = temp / "certify-crate" / "fixture.mjs"
    compile_crate = ["bash", "tools/compile_crate.sh", "--certify", bundle, fixture, fixture / "bindings.json", output]
    subprocess.run(compile_crate, cwd=ROOT, env=rust_env, check=True)
    report = json.loads(output.with_suffix(".certified").joinpath("report.json").read_text())
    certified = sorted(entry["export"] for entry in report["certified"])
    unverified = [entry["export"] for entry in report["unverified"]]
    if certified != ["flip", "rotate"] or unverified != ["area"]:
        raise SystemExit(f"Unexpected certify report: {report}")
    facade = output.read_text()
    for line in ['export { rotate } from "./fixture.certified/rotate.mjs";',
                 'export { area } from "./fixture.unverified.mjs";']:
        if line not in facade:
            raise SystemExit(f"Certified facade lacks {line!r}:\n{facade}")
    check = ("const m = await import(process.argv[1]);"
             "if (m.rotate(3, 1, 2) !== 2 || m.flip(3, false) !== true || m.area(6, 7) !== 42) process.exit(1);"
             "try { m.rotate(-1, 1, 2); process.exit(1); } catch (e) { if (!(e instanceof RangeError)) process.exit(1); }")
    subprocess.run(["node", "--input-type=module", "-e", check, output.as_uri()], check=True)
    required = subprocess.run(["bash", "tools/compile_crate.sh", "--certify=require", bundle, fixture,
                               fixture / "bindings.json", output], cwd=ROOT, env=rust_env, text=True,
                              capture_output=True)
    if required.returncode == 0 or "some exports are unverified" not in required.stderr:
        raise SystemExit(f"--certify=require accepted an unverified export:\n{required.stdout}\n{required.stderr}")


def verify_shared_numeric(output, native, temp):
    run = partial(subprocess.run, cwd=ROOT, check=True)
    run(["node", "tools/verify_shared_signed_float.mjs", ROOT / "target/emitter/debug",
         output.with_suffix(".llbc"), native, output, temp / f"shared-numeric-{output.stem}",
         ROOT / "node_modules/typescript/bin/tsc"])


@timed("signed and float scalars")
def verify_signed_float(bundle, rust_env, temp):
    output = emit_fixture("signed_float", bundle, rust_env, temp)
    native = temp / "signed-float-native"
    run = partial(subprocess.run, cwd=ROOT, check=True)
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/signed_float_native.rs", "-o", native], env=rust_env)
    run(["node", "tools/signed_float.mjs", native, output])
    verify_shared_numeric(output, native, temp)


@timed("remainder, bitwise and shift scalars")
def verify_bit_ops(bundle, rust_env, temp):
    output = emit_fixture("bit_ops", bundle, rust_env, temp)
    native = temp / "bit-ops-native"
    run = partial(subprocess.run, cwd=ROOT, check=True)
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/bit_ops_native.rs", "-o", native], env=rust_env)
    run(["node", "tools/bit_ops.mjs", native, output])
    verify_shared_numeric(output, native, temp)
    run(["node", "tools/verify_shared_words.mjs", ROOT / "target/emitter/debug",
         temp / "bit_ops.llbc", native, output, temp / "shared-words"])


@timed("wrapping and checked scalar methods")
def verify_wrapping_checked(bundle, rust_env, temp):
    output = emit_fixture("wrapping_checked", bundle, rust_env, temp)
    native = temp / "wrapping-checked-native"
    run = partial(subprocess.run, cwd=ROOT, check=True)
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/wrapping_checked_native.rs", "-o", native], env=rust_env)
    run(["node", "tools/wrapping_checked.mjs", native, output])
    run(["node", "tools/verify_shared_methods.mjs", ROOT / "target/emitter/debug",
         temp / "wrapping_checked.llbc", native, output, temp / "shared-methods"])


@timed("u64 boundary, comparisons and arithmetic")
def verify_u64_ops(bundle, rust_env, temp):
    output = emit_fixture("u64_ops", bundle, rust_env, temp)
    native = temp / "u64-ops-native"
    run = partial(subprocess.run, cwd=ROOT, check=True)
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/u64_ops_native.rs", "-o", native], env=rust_env)
    run(["node", "tools/u64_ops.mjs", native, output])


@timed("u8 boundary, comparisons and casts")
def verify_u8_ops(bundle, rust_env, temp):
    output = emit_fixture("u8_ops", bundle, rust_env, temp)
    native = temp / "u8-ops-native"
    run = partial(subprocess.run, cwd=ROOT, check=True)
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/u8_ops_native.rs", "-o", native], env=rust_env)
    run(["node", "tools/u8_ops.mjs", native, output])


@timed("unsigned ordering and boolean negation")
def verify_compare_not(bundle, rust_env, temp):
    output = emit_fixture("compare_not", bundle, rust_env, temp)
    native = temp / "compare-not-native"
    run = partial(subprocess.run, cwd=ROOT, check=True)
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/compare_not_native.rs", "-o", native], env=rust_env)
    run(["node", "tools/compare_not.mjs", native, output])


@timed("decimal step")
def verify_decimal_step(bundle, rust_env, temp):
    output = emit_fixture("decimal_step", bundle, rust_env, temp)
    native = temp / "decimal-step-native"
    run = partial(subprocess.run, cwd=ROOT, check=True)
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/decimal_step_native.rs", "-o", native], env=rust_env)
    run(["node", "tools/decimal_step.mjs", native, output])


@timed("scalar const items")
def verify_const_items(bundle, rust_env, temp):
    output = emit_fixture("const_items", bundle, rust_env, temp)
    native = temp / "const-items-native"
    run = partial(subprocess.run, cwd=ROOT, check=True)
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/const_items_native.rs", "-o", native], env=rust_env)
    run(["node", "tools/const_items.mjs", native, output])
    verify_rejection("const_array", "first: const items must be u8, u32, usize, i32, f64 or bool",
                     bundle, rust_env, temp)


@timed("range loops")
def verify_ranges(bundle, rust_env, temp):
    output = emit_fixture("ranges", bundle, rust_env, temp)
    native = temp / "ranges-native"
    run = partial(subprocess.run, cwd=ROOT, check=True)
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/ranges_native.rs", "-o", native], env=rust_env)
    run(["node", "tools/ranges.mjs", native, output])


@timed("iterator loops and Option arms")
def verify_iterators(bundle, rust_env, temp):
    output = emit_fixture("iterators", bundle, rust_env, temp)
    native = temp / "iterators-native"
    run = partial(subprocess.run, cwd=ROOT, check=True)
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/iterators_native.rs", "-o", native], env=rust_env)
    run(["node", "tools/iterators.mjs", native, output])


@timed("String and Vec at the boundary")
def verify_collections(bundle, rust_env, temp):
    output = emit_fixture("collections", bundle, rust_env, temp)
    native = temp / "collections-native"
    run = partial(subprocess.run, cwd=ROOT, check=True)
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/collections_native.rs", "-o", native], env=rust_env)
    run(["node", "tools/collections.mjs", native, output])

    output = emit_fixture("vec_macro", bundle, rust_env, temp)
    native = temp / "vec-macro-native"
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/vec_macro_native.rs", "-o", native], env=rust_env)
    cases = subprocess.check_output([native], text=True)
    run(["node", "--input-type=module", "-e", """
        import assert from 'node:assert/strict';
        import { readFileSync } from 'node:fs';
        import { pathToFileURL } from 'node:url';
        const {list, repeated, empty} = await import(pathToFileURL(process.argv[1]));
        for (const row of readFileSync(0, 'utf8').trim().split('\\n')) {
            const [a, n, ...expected] = JSON.parse(row);
            const make = () => [list(a, n), repeated(a, n), empty()];
            const first = make();
            assert.deepEqual(first, expected);
            for (const values of first) values.push(42);
            assert.deepEqual(make(), expected);
        }
    """, output], input=cases, text=True)
    output = emit_fixture("mut_string", bundle, rust_env, temp)
    native = temp / "mut-string-native"
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/mut_string_native.rs", "-o", native], env=rust_env)
    run(["node", "tools/mut_string.mjs", native, output])


@timed("opaque string-keyed definition maps")
def verify_text_maps(bundle, rust_env, temp):
    bindings = temp / "text-map-bindings.json"
    bindings.write_text('{"owned_collections":true}')
    output = temp / "text_maps.mjs"
    native = temp / "text-maps-native"
    llbc = extract_fixture("text_maps", bundle, rust_env, temp)
    run = partial(subprocess.run, cwd=ROOT, check=True)
    run([ROOT / "target/emitter/debug/llbc-emit-js", llbc, output, bindings])
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/text_maps_native.rs", "-o", native], env=rust_env)
    run(["node", "tools/text_maps.mjs", native, output])
    for name, diagnostic in [
        ("text_map_order", 'foreign Rust call "first_key_value"'),
        ("text_map_value", "unsupported: unsupported owned record"),
        ("text_map_owned_input", "public map parameters must be borrowed"),
        ("text_map_alias", "only one borrowed opaque map is allowed"),
    ]:
        verify_rejection(name, diagnostic, bundle, rust_env, temp, bindings=bindings)


@timed("integer to_string")
def verify_integer_to_string(bundle, rust_env, temp):
    output = emit_fixture("integer_to_string", bundle, rust_env, temp)
    native = temp / "integer-to-string-native"
    subprocess.run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
                    "tools/integer_to_string_native.rs", "-o", native], cwd=ROOT, check=True, env=rust_env)
    cases = subprocess.check_output([native], text=True)
    subprocess.run(["node", "--input-type=module", "-e", """
        import assert from "node:assert/strict";
        import { readFileSync } from "node:fs";
        import { pathToFileURL } from "node:url";
        const api = await import(pathToFileURL(process.argv[1]));
        for (const line of readFileSync(0, "utf8").trim().split("\\n")) {
            const [fn, input, expected] = line.split(" ");
            assert.equal(api[fn](Number(input)), expected, line);
        }
        assert.throws(() => api.signed_decimal(2147483648), RangeError);
        assert.throws(() => api.unsigned_decimal(-1), RangeError);
    """, output], input=cases, text=True, check=True)


@timed("stable numeric Vec sort")
def verify_vec_sort(bundle, rust_env, temp):
    output = emit_fixture("vec_sort", bundle, rust_env, temp)
    native = temp / "vec-sort-native"
    run = partial(subprocess.run, cwd=ROOT, check=True, text=True)
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/vec_sort_native.rs", "-o", native], env=rust_env)
    cases = []
    for name, lo, hi in [("sorted", 0, 2**32 - 1), ("sorted_signed", -(2**31), 2**31 - 1)]:
        sample = [lo, 2, 10, hi]
        cases.extend((name, values) for length in range(5) for values in product(sample, repeat=length))
        cases.append((name, list(reversed(sample)) * 32))
    lines = "".join(" ".join(map(str, [name, *values])) + "\n" for name, values in cases)
    expected = run([native], input=lines, capture_output=True).stdout.splitlines()
    if len(expected) != len(cases):
        raise SystemExit("incomplete native Vec sort output")
    run(["node", "--input-type=module", "-e", """
        import assert from "node:assert/strict";
        import { readFileSync } from "node:fs";
        import { pathToFileURL } from "node:url";
        const js = await import(pathToFileURL(process.argv[1]));
        for (const [name, values, expected] of JSON.parse(readFileSync(0, "utf8"))) {
            assert.deepEqual(js[name](values), expected);
            assert.deepEqual(values, expected);
        }
    """, output], input=json.dumps([[*case, json.loads(row)] for case, row in zip(cases, expected)]))
    print(f"Rust and JavaScript agree on {len(cases)} Vec sort cases.")
    for name, ty, method, refusal in [
        ("sort_bool", "bool", "sort()", "mutable Vec dereference requires Vec<u32> or Vec<i32>"),
        ("sort_custom", "u32", "sort_by(u32::cmp)", "custom slice sort comparators and keys are unsupported"),
    ]:
        source = temp / f"{name}.rs"
        source.write_text(f"pub fn probe(mut xs: Vec<{ty}>) {{ xs.{method}; }}")
        verify_rejection(name, refusal, bundle, rust_env, temp, source=source)


@timed("closures and Option combinators")
def verify_closures(bundle, rust_env, temp):
    output = emit_fixture("closures", bundle, rust_env, temp)
    native = temp / "closures-native"
    run = partial(subprocess.run, cwd=ROOT, check=True)
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/closures_native.rs", "-o", native], env=rust_env)
    run(["node", "tools/closures.mjs", native, output])


@timed("unwrap, expect and unwrap_or")
def verify_unwrap(bundle, rust_env, temp):
    output = emit_fixture("unwrap", bundle, rust_env, temp)
    native = temp / "unwrap-native"
    run = partial(subprocess.run, cwd=ROOT, check=True)
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/unwrap_native.rs", "-o", native], env=rust_env)
    run(["node", "tools/unwrap.mjs", native, output])


@timed("payload enums")
def verify_payload_enum(bundle, rust_env, temp):
    output = emit_fixture("payload_enum", bundle, rust_env, temp)
    native = temp / "payload-enum-native"
    run = partial(subprocess.run, cwd=ROOT, check=True)
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/payload_enum_native.rs", "-o", native], env=rust_env)
    run(["node", "tools/payload_enum.mjs", native, output])


@timed("str::parse")
def verify_str_parse(bundle, rust_env, temp):
    output = emit_fixture("str_parse", bundle, rust_env, temp)
    native = temp / "str-parse-native"
    run = partial(subprocess.run, cwd=ROOT, check=True, text=True)
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/str_parse_native.rs", "-o", native], env=rust_env)
    texts = ["", "+", "-", "+-1", "-+2", "++3", "--4", " 1", "1 ", "1\n", "1\r\n",
             "1_0", "0x10", "2.0", "3e5", "１２", "١", "1🍃", "9" * 400, "0" * 400 + "1"]
    for number in (0, 1, 17, 2**31 - 1, 2**31, 2**31 + 1, 2**32 - 1, 2**32, 2**53 + 1):
        texts.extend(prefix + str(number) for prefix in ("", "+", "-", "00", "+00", "-00"))
    expected = run([native, *texts], stdout=subprocess.PIPE).stdout
    actual = run(["node", "--input-type=module", "-e", """
        import { pathToFileURL } from "node:url";
        import { readFileSync } from "node:fs";
        import assert from "node:assert/strict";
        const {parse_u32, parse_i32} = await import(pathToFileURL(process.argv[1]));
        for (const text of JSON.parse(readFileSync(0, "utf8"))) {
          for (const fallback of [0, 17]) {
            const unsigned = parse_u32(text, fallback);
            const signed = parse_i32(text, fallback === 0 ? 0 : -fallback);
            assert(!Object.is(signed, -0));
            console.log(unsigned, signed);
          }
        }
    """, output], input=json.dumps(texts), stdout=subprocess.PIPE).stdout
    if actual != expected:
        raise AssertionError("str::parse disagrees with native Rust")
    unsupported = temp / "parse_bool.rs"
    unsupported.write_text('pub fn parse_bool(s: &str) -> bool { s.parse::<bool>().unwrap_or(false) }')
    verify_rejection("parse_bool", 'parse_bool: foreign Rust call "parse"',
                     bundle, rust_env, temp, source=unsupported)
    exposed = temp / "expose_parse_error.rs"
    exposed.write_text('pub fn expose(s: &str) -> Result<u32, std::num::ParseIntError> { s.parse() }')
    verify_rejection("expose_parse_error", "expose: owned records must be local",
                     bundle, rust_env, temp, source=exposed)


@timed("Result and ?")
def verify_result_try(bundle, rust_env, temp):
    output = emit_fixture("result_try", bundle, rust_env, temp)
    native = temp / "result-try-native"
    run = partial(subprocess.run, cwd=ROOT, check=True)
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/result_try_native.rs", "-o", native], env=rust_env)
    run(["node", "tools/result_try.mjs", native, output])


@timed("random crates against native Rust")
def verify_differential(bundle, rust_env, temp):
    """Random crates in the supported subset, run natively and as emitted JS (tools/rust_js_differential.mjs).

    The proofs relate emitted JS to the Lean/Aeneas models; this checks the models against rustc.
    """
    run = partial(subprocess.run, cwd=ROOT, check=True, env=rust_env)
    common = ["node", "tools/rust_js_differential.mjs", "--aeneas", bundle,
              "--emitter", ROOT / "target/emitter/debug/llbc-emit-js", "--scalar", temp / "scalar.mjs"]
    for fixture in sorted((ROOT / "tools/fixtures/differential").glob("*.rs")):
        run([*common, "--crate", fixture])
    run([*common, "--seed", "1", "--programs", "40"])
    # The shared backend accepts only small u32/bool programs, so it gets its own profile.
    run([*common, "--seed", "5000", "--programs", "12", "--shared", "--depth", "1", "--types", "u32,bool",
         "--without", "generic,generic-closure,closure,closure-mut,option-closure,array,usize,enum,result,record,checked,for"])


@timed("generics")
def verify_generics(bundle, rust_env, temp):
    output = emit_fixture("generics", bundle, rust_env, temp)
    native = temp / "generics-native"
    run = partial(subprocess.run, cwd=ROOT, check=True)
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/generics_native.rs", "-o", native], env=rust_env)
    run(["node", "tools/generics.mjs", native, output])
    verify_shared_numeric(output, native, temp)
    run(["node", "tools/verify_shared_generics.mjs", ROOT / "target/emitter/debug/scalar-unit-emit",
         ROOT / "target/emitter/debug/scalar-unit-check", temp / "generics.llbc", native, output])
    for name, diagnostic in [
        ("generic_export", "generic_export::identity: public generic functions cannot be exported"),
        ("const_generic", "const_generic::head: const generics are outside the subset"),
        ("dyn_trait", "dyn_trait::measure: dyn Trait is outside the subset"),
    ]:
        verify_rejection(name, diagnostic, bundle, rust_env, temp)


@timed("format macro")
def verify_format_macro(bundle, rust_env, temp):
    output = emit_fixture("format_macro", bundle, rust_env, temp)
    native = temp / "format-macro-native"
    run = partial(subprocess.run, cwd=ROOT, check=True)
    run(["rustc", "--edition=2024", "tools/format_macro_native.rs", "-o", native], env=rust_env)
    cases = run([native], text=True, capture_output=True).stdout
    run(["node", "--input-type=module", "-e", r"""
        import { strictEqual } from "node:assert";
        import { readFileSync } from "node:fs";
        import { pathToFileURL } from "node:url";
        const {format_label} = await import(pathToFileURL(process.argv[1]));
        const cases = readFileSync(0, "utf8").trimEnd().split("\n");
        strictEqual(cases.length, 144);
        for (const line of cases) {
            const [n, count, active, name, expected] = line.split("\t");
            strictEqual(format_label(+n, +count, active === "true", name), expected);
        }
    """, output], input=cases, text=True)


@timed("branching")
def verify_branching(bundle, rust_env, temp):
    output = emit_fixture("branching", bundle, rust_env, temp)
    native = temp / "branching-native"
    run = partial(subprocess.run, cwd=ROOT, check=True)
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/branching_native.rs", "-o", native], env=rust_env)
    run(["node", "tools/branching.mjs", native, output])
    run(["node", "tools/verify_shared_branching.mjs", ROOT / "target/emitter/debug",
         temp / "branching.llbc", native, output, temp / "shared-branching"])
    verify_scalar_joins(bundle, rust_env, temp)


def verify_scalar_joins(bundle, rust_env, temp):
    """Require the canonical path to share continuations without raising the block limit."""
    run = partial(subprocess.run, cwd=ROOT, env=rust_env, check=True, capture_output=True, text=True)
    emitter = ROOT / "target/emitter/debug/llbc-emit-js"

    def budget(llbc, output, bindings, *flags):
        result = run([emitter, "--shared", llbc, output, bindings, *flags], check=False)
        message = "LLBC emission failed: scalar Core block budget exceeded"
        require_rejection(result, "scalar joins", diagnostic=message)
        if result.stdout or result.stderr != message + "\n":
            raise AssertionError(f"unexpected refusal: {result!r}")
        require_no_emitter_outputs(output, "scalar joins")

    for seed, count in [(5001, 752), (5003, 672), (5010, 672)]:
        work = temp / f"joins-{seed}"
        run(["node", "tools/rust_js_differential.mjs", "--only-generate", work,
             "--seed", str(seed), "--depth", "1", "--types", "u32,bool", "--without",
             "generic,generic-closure,closure,closure-mut,option-closure,array,usize,enum,result,record,checked,for"])
        llbc = extract_fixture("joins", bundle, rust_env, work, work / "src/lib.rs")
        output = work / "joined.mjs"
        bindings = work / "bindings.json"
        budget(llbc, output, bindings)
        run([emitter, "--shared", llbc, output, bindings, "--canonical-output"])
        if (not output.with_suffix(".d.mts").is_file()
                or output.read_text().startswith("// Generated from Charon LLBC.")):
            raise AssertionError(f"seed {seed} did not produce a shared module and declarations")
        run(["rustc", "--edition=2024", "-C", "overflow-checks=on", work / "native.rs", "-o", work / "native"])
        expected = run([work / "native"]).stdout
        actual = run(["node", work / "runner.mjs", output, work / "cases.json"]).stdout
        if len(expected.splitlines()) != count or expected != actual:
            raise AssertionError(f"seed {seed} must agree with Rust on {count} calls")
        print(f"Canonical scalar joins: seed {seed}, {count} calls agree.")

    # Each join must pass the last write to the next branch. At 43
    # switches even the shared graph exceeds the original 128-block cap.
    bindings = temp / "flip.json"
    bindings.write_text(json.dumps({"exports": {"flip": "flip"}}))
    for n in (7, 43):
        name = f"flip_{n}"
        source, output = temp / f"{name}.rs", temp / f"{name}.mjs"
        source.write_text("pub fn flip(mut x: bool) -> bool {\n" +
                          "if x { x = false; } else { x = true; }\n" * n + "x }\n")
        llbc = extract_fixture(name, bundle, rust_env, temp, source)
        if n == 43:
            budget(llbc, output, bindings, "--canonical-output")
        else:
            run([emitter, "--shared", llbc, output, bindings, "--canonical-output"])
            run(["node", "--input-type=module", "-e", """
                import assert from 'node:assert/strict';
                import { pathToFileURL } from 'node:url';
                const { flip } = await import(pathToFileURL(process.argv[1]));
                for (const x of [true, false]) assert.equal(flip(x), !x);
                assert.throws(() => flip(1), TypeError);
            """, output])


SCANNER_PUBLISHED = ("scanner.mjs", "scanner.d.mts", "expected.json", "scanner-cases.mjs", "scanner-types.mts", "legacy-scalar.mjs", "legacy.mjs", "scalar.mjs", "scalar-add.mjs")


def scanner_unit_inputs(native, unit, baseline, checker, llbc, manifest):
    matches = re.findall(r"\bfrom\s*(['\"])(\./scalar(?:-add)?\.mjs)\1", baseline.read_text())
    if len(matches) != 1:
        raise SystemExit("Scanner baseline must import one known scalar runtime")
    runtime = baseline.parent / matches[0][1]
    tsc = ROOT / "node_modules/typescript/bin/tsc"
    ts_inputs = json.loads(subprocess.check_output([
        "node", "--input-type=module", "-e",
        "import {typescriptInputs} from './tools/typescript_inputs.mjs';"
        "process.stdout.write(JSON.stringify(typescriptInputs(process.argv[1])))",
        tsc,
    ], cwd=ROOT))
    return [native, unit, unit.with_suffix(".d.mts"), baseline, runtime,
            checker, llbc, manifest, Path(shutil.which("node")).resolve(),
            *map(Path, ts_inputs), ROOT / "target/emitter/debug/scalar-unit-emit",
            *[ROOT / name for name in ("src/scanner.rs", "tools/scanner_native.rs",
              "tools/scanner_unit.mjs", "tools/scanner_unit_cases.mjs", "tools/scanner_unit_freshness.mjs",
              "tools/lean_rejection.mjs", "tools/typescript_inputs.mjs", "package-lock.json")],
            ROOT / "dist/scalar.mjs", ROOT / "dist/scalar-add.mjs"]


def run_scanner_unit_stage(native, unit, baseline, checker, llbc, manifest, output, run):
    request_id = uuid.uuid4().hex
    inputs = scanner_unit_inputs(native, unit, baseline, checker, llbc, manifest)
    bindings = {os.path.abspath(file): hashlib.sha256(file.read_bytes()).hexdigest() for file in inputs}
    run(["node", "tools/scanner_unit.mjs", native, unit, baseline, checker, llbc, manifest,
         output, ROOT / "node_modules/typescript/bin/tsc", request_id])
    report_path = output / "report.json"
    raw = report_path.read_bytes()
    report = json.loads(raw)
    if (report.get("complete") is not True or report.get("requestId") != request_id
            or report.get("frontend") != "llbc"):
        raise SystemExit("Scanner controller did not publish this request's complete receipt")
    if report.get("bindings") != bindings or any(
        hashlib.sha256(Path(file).read_bytes()).hexdigest() != digest for file, digest in bindings.items()
    ):
        raise SystemExit("Scanner receipt input bindings are stale or incomplete")
    attempt = Path(report.get("attempt", ""))
    if attempt.parent != Path(os.path.abspath(output)) or not attempt.name.startswith("run-"):
        raise SystemExit("Scanner receipt has no owned fresh attempt")
    if (attempt / "report.json").read_bytes() != raw:
        raise SystemExit("Scanner accepted receipt differs from retained attempt")
    published = report.get("publishedFiles", {})
    if set(published) != set(SCANNER_PUBLISHED):
        raise SystemExit("Scanner published file inventory is incomplete")
    for name, digest in published.items():
        if any(hashlib.sha256((folder / name).read_bytes()).hexdigest() != digest
               for folder in (output, attempt)):
            raise SystemExit("Scanner published file differs from accepted attempt")


@timed("scanner")
def verify_scanner(bundle, rust_env, temp):
    llbc = extract_fixture("scanner", bundle, rust_env, temp, ROOT / "src/scanner.rs")
    baseline = temp / "scanner-baseline.mjs"
    native = temp / "scanner-native"
    run = partial(subprocess.run, cwd=ROOT, check=True)
    run([ROOT / "target/emitter/debug/llbc-emit-js", llbc, baseline, ROOT / "bindings.json"])
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/scanner_native.rs", "-o", native], env=rust_env)
    shared = temp / "scanner-shared.mjs"
    shared_bindings = temp / "shared-bindings.json"
    shared_bindings.write_text('{"readable_locals": true}')
    run([ROOT / "target/emitter/debug/llbc-emit-js", llbc, shared, shared_bindings])
    run(["node", "tools/scanner.mjs", native, ROOT / "dist/scanner.mjs", baseline,
         ROOT / "dist/scalar.mjs", shared, ROOT / "dist/scalar-add.mjs"])
    # Additional opt-in workload path; retain every legacy scanner assertion.
    unit = temp / "scanner-unit-llbc.mjs"
    manifest = ROOT / "scanner-scalar-unit.json"
    run([ROOT / "target/emitter/debug/scalar-unit-emit", "llbc", llbc, manifest, unit])
    # Getter observations must match the shipped scanner built with
    # scanner-bindings.json. The diagnostic baseline above still checks stable inputs.
    run_scanner_unit_stage(native, unit, ROOT / "dist/scanner.mjs",
                           ROOT / "target/emitter/debug/scalar-unit-check",
                           llbc, manifest, ROOT / "target/scanner-unit-llbc", run)
    run(["node", "tools/scanner_slice_refusals.mjs", ROOT / "target/emitter/debug/scalar-unit-emit",
         llbc, manifest, temp / "scanner-slice-refusals", ROOT / "src/scanner.rs"])
    run(["python3", "tools/test_readable_order.py", ROOT / "target/emitter/debug/llbc-emit-js",
         llbc, shared_bindings, temp])
    order_llbc = extract_fixture("guard_order", bundle, rust_env, temp)
    order_native = temp / "guard-order-native"
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/guard_order_native.rs", "-o", order_native], env=rust_env)
    order_outputs = []
    compact_bindings = temp / "compact-bindings.json"
    compact_bindings.write_text('{"readable_locals": true, "compact_locals": true}')
    for mode, bindings in [("default", ROOT / "bindings.json"), ("readable", shared_bindings),
                           ("compact", compact_bindings)]:
        output = temp / f"guard-order-{mode}.mjs"
        run([ROOT / "target/emitter/debug/llbc-emit-js", order_llbc, output, bindings])
        order_outputs.append(output)
    run(["node", "tools/guard_order.mjs", order_native, *order_outputs])
    index_fixture = emit_fixture("byte_index", bundle, rust_env, temp)
    run(["node", "--input-type=module", "-e", """
        import assert from 'node:assert/strict';
        import { pathToFileURL } from 'node:url';
        const { read_byte } = await import(pathToFileURL(process.argv[1]));
        assert.equal(read_byte(Uint8Array.of(4, 255), 1), 255);
        assert.throws(() => read_byte(Uint8Array.of(4), 1), /^Error: Rust panic$/);
        assert.throws(() => read_byte(Uint8Array.of(), 0xffffffff), /^Error: Rust panic$/);
    """, index_fixture])


@timed("numeric_enum")
def verify_numeric_enum(bundle, rust_env, temp):
    llbc = extract_fixture("numeric_enum", bundle, rust_env, temp)
    run = partial(subprocess.run, cwd=ROOT, check=True)
    emitter = ROOT / "target/emitter/debug/llbc-emit-js"
    output = temp / "numeric_enum.mjs"
    compact = temp / "numeric_enum_compact.mjs"
    bindings = temp / "numeric_enum_bindings.json"
    bindings.write_text('{"readable_locals": true, "compact_locals": true}')
    run([emitter, llbc, output, ROOT / "bindings.json"])
    run([emitter, llbc, compact, bindings])
    native = temp / "numeric-enum-native"
    source = ROOT / "tools/numeric_enum.rs"
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "--test", source, "-o", native], env=rust_env)
    run([native])
    run(["node", "--input-type=module", "-e", """
        import assert from 'node:assert/strict';
        import { pathToFileURL } from 'node:url';
        for (const path of process.argv.slice(1)) {
            const { register, respond, respond_remapped, respond_checked } =
                await import(pathToFileURL(path));
            assert.equal(register(false), 8);
            assert.equal(register(true), 0xffffffff);
            assert.equal(respond(8), 100);
            assert.equal(respond(2), 200);
            assert.equal(respond(0xffffffff), 200);
            assert.equal(respond(0), 17);
            assert.equal(respond_remapped(8), 200);
            assert.equal(respond_remapped(2), 100);
            assert.equal(respond_checked(8, 9), 10);
            assert.equal(respond_checked(0, 0xffffffff), 17);
            assert.throws(() => respond_checked(2, 0xffffffff), /Rust panic/);
        }
    """, output, compact])
    for module, name, expected in [
        (compact, "respond", 1),
        (compact, "respond_remapped", 2),
        (compact, "respond_checked", 2),
        (ROOT / "dist/todo-app.mjs", "select_filters", 1),
    ]:
        body = re.search(rf"^function \$rust_{name}\([^\n]*\) \{{\n(.*?)^\}}",
                         module.read_text(), re.M | re.S)
        if body is None or body[1].count("switch (") != expected:
            raise SystemExit(f"Expected {expected} switch(es) in {module.name}:{name}")
    unsupported = temp / "narrow_enum.rs"
    unsupported.write_text(source.read_text()
                           .replace("#[repr(u32)]", "#[repr(u8)]")
                           .replace("4_294_967_295", "255"))
    verify_rejection("narrow_enum", "only local fieldless #[repr(u32)] enums are supported",
                     bundle, rust_env, temp, source=unsupported)
    print("Enum dispatch uses one switch for matching tags and preserves remapping and panic order.")


@timed("try_from_enum")
def verify_try_from_enum(bundle, rust_env, temp):
    llbc = extract_fixture("try_from_enum", bundle, rust_env, temp)
    run = partial(subprocess.run, cwd=ROOT, check=True)
    emitter = ROOT / "target/emitter/debug/llbc-emit-js"
    output = temp / "try_from_enum.mjs"
    compact = temp / "try_from_enum_compact.mjs"
    bindings = temp / "try_from_enum_bindings.json"
    bindings.write_text('{"readable_locals": true, "compact_locals": true, "owned_collections": true}')
    run([emitter, llbc, output, ROOT / "bindings.json"])
    run([emitter, llbc, compact, bindings])
    native = temp / "try-from-enum-native"
    source = ROOT / "tools/try_from_enum.rs"
    run(["rustc", "--edition=2024", "--test", source, "-o", native], env=rust_env)
    run([native])
    run(["node", "--input-type=module", "-e", """
        import assert from 'node:assert/strict';
        import { pathToFileURL } from 'node:url';
        for (const path of process.argv.slice(1)) {
            const { classify, remapped } = await import(pathToFileURL(path));
            assert.equal(classify(8), 100);
            assert.equal(classify(0), 200);
            assert.equal(classify(0xffffffff), 200);
            assert.equal(classify(1), 17);
            assert.equal(remapped(8), 200);
            assert.equal(remapped(0), 100);
            assert.equal(remapped(1), 17);
            assert.throws(() => remapped(99), /Rust panic/);
        }
    """, output, compact])
    emitted = compact.read_text()
    dispatcher = re.search(r"^function \$rust_classify\([^\n]*\) \{\n(.*?)^\}",
                           emitted, re.M | re.S)
    if dispatcher is None or dispatcher[1].count("switch (") != 1 or "try_from" in dispatcher[1]:
        raise SystemExit("Expected one switch and no converter call in the TryFrom dispatcher")
    unsupported = temp / "try_from_error.rs"
    unsupported.write_text(source.read_text().replace("type Error = ();", "type Error = u32;")
                           .replace("Err(())", "Err(1)")
                           .replace("Err(check_rejection(code))", "{ check_rejection(code); Err(1) }"))
    verify_rejection("try_from_error", "only Result<fieldless #[repr(u32)] enum, ()> is supported",
                     bundle, rust_env, temp, bindings=bindings, source=unsupported)
    print("TryFrom enum dispatch preserves zero, sparse tags, rejection, and effectful remaps.")


@timed("dom_rust_types")
def verify_dom_rust_types(rust_env, temp):
    output = temp / "dom-wrong-handle.rmeta"
    if output.exists():
        raise SystemExit("Rust wrong-DOM-type control output already exists")
    result = subprocess.run(
        ["rustc", "--edition=2024", "--crate-type=lib", "--emit=metadata",
         "tools/dom_wrong_handle.rs", "-o", output],
        cwd=ROOT, text=True, capture_output=True, env=rust_env,
    )
    require_rejection(result, "Rust wrong-DOM-type control",
                      diagnostic="no method named `set_text_content`")
    if output.exists():
        raise SystemExit("Rust wrong-DOM-type control unexpectedly produced metadata")
    print("Rust rejected using an Event where an Element operation is required.")


def stage_scalar_runtimes(temp):
    for runtime in ("scalar.mjs", "scalar-add.mjs"):
        shutil.copyfile(ROOT / "dist" / runtime, temp / runtime)


@timed("todo")
def verify_todo(bundle, rust_env, temp):
    run = partial(subprocess.run, cwd=ROOT, check=True)
    stage_scalar_runtimes(temp)
    native = temp / "todo-native"
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/todo_native.rs", "-o", native], env=rust_env)
    llbc = extract_fixture("todo", bundle, rust_env, temp, ROOT / "src/todo.rs")
    json_llbc = extract_fixture("todo_json_fixture", bundle, rust_env, temp)
    for source in (llbc, json_llbc):
        run(["node", "tools/llbc_public_collections.mjs", ROOT / "target/emitter/debug/scalar-unit-emit",
             source, ROOT / "dist/todo.mjs", native, ROOT / "node_modules/typescript/bin/tsc"])
    # All currently supported local-output modes, plus the actual shipped module.
    # New output modes should extend this matrix when they land.
    modules = [("shipped", ROOT / "dist/todo.mjs")]
    flags = ["readable_locals", "compact_locals", "checked_add_only"]
    for values in product([False, True], repeat=len(flags)):
        options = dict(zip(flags, values))
        name = "-".join(flag for flag, enabled in options.items() if enabled) or "default"
        bindings = temp / f"todo-{name}.json"
        bindings.write_text(json.dumps({"owned_collections": True, **options}))
        module = temp / f"todo-{name}.mjs"
        command = [ROOT / "target/emitter/debug/llbc-emit-js", llbc, module, bindings]
        if options["checked_add_only"]:
            # Todo also uses non-add scalar operations. This restricted runtime
            # must refuse them rather than silently emit incorrect helpers.
            require_no_emitter_outputs(module, name)
            result = subprocess.run(command, text=True, capture_output=True)
            require_rejection(result, f"Todo add-only refusal {name}",
                              diagnostic="add-only runtime requested for a non-add scalar operation")
            require_no_emitter_outputs(module, name)
            print(f"Emitter rejected unsupported todo output profile: {name}", flush=True)
            continue
        run(command)
        modules.append((name, module))
        json_module = temp / f"todo-json-{name}.mjs"
        run([ROOT / "target/emitter/debug/llbc-emit-js", json_llbc, json_module, bindings])
        print(f"Checking todo snapshot JSON profile: {name}", flush=True)
        run(["node", "tools/todo_json.mjs", json_module])
    for name, module in modules:
        print(f"Checking todo output profile: {name}", flush=True)
        run(["node", "tools/todo.mjs", native, module])
        run(["node", "tools/todo_sequences.mjs", native, module])


@timed("explicit unit profiles")
def verify_explicit_units(temp, retirement, native_env, bundle):
    """Join the focused comparisons to the exact artifacts in the admission audit."""
    run = partial(subprocess.run, cwd=ROOT, check=True, env=native_env)
    comparison = retirement / "comparison"
    target = ROOT / "target/emitter"
    compiler = target / "debug/scalar-unit-emit"
    tsc = ROOT / "node_modules/typescript/bin/tsc"
    for suffix in ("mjs", "d.mts"):
        checked = retirement / f"scanner-unit-llbc.{suffix}"
        run(["cmp", checked, comparison / f"scanner.whole.{suffix}"])
        run(["cmp", checked, temp / f"scanner-unit-llbc.{suffix}"])

    for name in ("todo", "todo_json_fixture"):
        run(["node", "tools/llbc_standalone.mjs", compiler, temp / f"{name}.llbc",
             comparison / f"{name}.old.mjs", temp / "todo-native", tsc,
             "--compare", comparison / f"{name}.explicit.mjs"])
    cargo = ["--locked", "--manifest-path", "emitter/Cargo.toml", "--target-dir", target]
    subprocess.run(["cargo", "test", *cargo, "--test", "llbc_standalone",
                    "--", "--ignored", "--test-threads=1"], cwd=ROOT, check=True,
                   env={**native_env, "LLBC_STANDALONE": str(temp / "todo.llbc"),
                        "LLBC_STANDALONE_JSON": str(temp / "todo_json_fixture.llbc")})

    refs = retirement / "native"
    refs.mkdir()
    for name in ("payload_enum", "result_try"):
        shutil.copy2(temp / (name.replace("_", "-") + "-native"), refs / f"{name}-native")
    # The production TryFrom executable is a Rust unit-test binary. Keep
    # that gate and build the line-oriented oracle separately.
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/try_from_enum_native.rs", "-o", refs / "try_from_enum-native"])
    out = retirement / "payloads"
    verify_live_payloads.replay(temp, retirement, bundle, target, native_env)
    for name in ("payload_enum", "result_try", "try_from_enum"):
        for suffix in ("mjs", "d.mts"):
            run(["cmp", out / f"{name}.{suffix}", comparison / f"{name}.explicit.{suffix}"])


@timed("records")
def verify_records(bundle, native_env, temp):
    run = partial(subprocess.run, cwd=ROOT, check=True)
    call_fixtures = ROOT / "target/browser-fixtures"
    call_fixtures.mkdir(parents=True, exist_ok=True)
    records = call_fixtures / "records.mjs"
    run(["cargo", "run", "--quiet", "--locked", "--manifest-path", "emitter/Cargo.toml", "--target-dir", ROOT / "target/lint", "--example", "record-fixture", "--", records])
    llbc = extract_fixture("record_value_fixture", bundle, native_env, temp)
    bindings = temp / "record-bindings.json"
    bindings.write_text('{"owned_collections":true,"export_only":["snapshot","empty"]}')
    legacy = temp / "record-legacy.mjs"
    run([ROOT / "target/emitter/debug/llbc-emit-js", llbc, legacy, bindings])
    driver = temp / "record-native.rs"
    driver.write_text('#[path=' + json.dumps(str(ROOT / "tools/record_value_fixture.rs")) + '] mod fixture;\n' + r'''use std::io::{self,BufRead};fn main(){std::panic::set_hook(Box::new(|_|{}));let _=fixture::empty();let _=fixture::rewrite as fn(u32,bool,bool)->fixture::Snapshot;for line in io::stdin().lock().lines(){let line=line.unwrap();let args:Vec<_>=line.split_whitespace().collect();let result=std::panic::catch_unwind(||fixture::snapshot(args[0].parse().unwrap(),args[1].parse().unwrap()));match result{Ok(v)=>println!("{} {} {} {} {} {} {}",v.before.count,v.after.count,v.alias.count,v.observed,v.before.enabled,v.after.enabled,v.alias.enabled),Err(_)=>println!("panic")}}}''')
    native = temp / "record-native"
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on", driver, "-o", native], env=native_env)
    run(["node", "tools/record_values.mjs", native, records, legacy])
    source_records = call_fixtures / "llbc-records.mjs"
    source_rewrite = call_fixtures / "llbc-rewrite.mjs"
    manifest = temp / "llbc-records.json"
    manifest.write_text(json.dumps({"roots":["snapshot","empty"],"exports":[{"name":"snapshot","function":0},{"name":"empty","function":1}],"boundary":"checked_rust_scalars"}))
    run([ROOT / "target/emitter/debug/scalar-unit-emit", "llbc", llbc, manifest, source_records])
    run(["node", "tools/record_values.mjs", native, source_records])
    rewrite_manifest = temp / "llbc-rewrite.json"
    rewrite_manifest.write_text(json.dumps({"roots":["rewrite"],"exports":[{"name":"rewrite","function":0}],"boundary":"checked_rust_scalars"}))
    run([ROOT / "target/emitter/debug/scalar-unit-emit", "llbc", llbc, rewrite_manifest, source_rewrite])
    rewrite_bindings = temp / "rewrite-bindings.json"
    rewrite_bindings.write_text('{"owned_collections":true,"export_only":["rewrite"]}')
    legacy_rewrite = temp / "legacy-rewrite.mjs"
    run([ROOT / "target/emitter/debug/llbc-emit-js", llbc, legacy_rewrite, rewrite_bindings])
    rewrite_driver = temp / "rewrite-native.rs"
    rewrite_driver.write_text(driver.read_text().replace('fixture::snapshot(args[0].parse().unwrap(),args[1].parse().unwrap())','fixture::rewrite(args[0].parse().unwrap(),args[1].parse().unwrap(),args[2].parse().unwrap())'))
    native_rewrite = temp / "rewrite-native"
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on", rewrite_driver, "-o", native_rewrite], env=native_env)
    keyword_source = temp / "record-keyword.rs"
    keyword_source.write_text('pub struct Keyword {pub r#type:u32,pub r#default:bool} pub fn keywords(value:u32,flag:bool)->Keyword{let mut state=Keyword{r#type:value,r#default:flag};state.r#type+=1;state}')
    keyword_llbc = extract_fixture("record_keyword", bundle, native_env, temp, keyword_source)
    keyword_manifest = temp / "record-keyword.json"
    keyword_manifest.write_text('{"roots":["keywords"],"exports":[{"name":"keywords","function":0}],"boundary":"checked_rust_scalars"}')
    keyword_module = call_fixtures / "llbc-keywords.mjs"
    run([ROOT / "target/emitter/debug/scalar-unit-emit", "llbc", keyword_llbc, keyword_manifest, keyword_module])
    keyword_bindings = temp / "keyword-bindings.json"
    keyword_bindings.write_text('{"owned_collections":true,"export_only":["keywords"]}')
    keyword_legacy = temp / "keyword-legacy.mjs"
    run([ROOT / "target/emitter/debug/llbc-emit-js", keyword_llbc, keyword_legacy, keyword_bindings])
    keyword_driver = temp / "keyword-native.rs"
    keyword_driver.write_text('#[path=' + json.dumps(str(keyword_source)) + '] mod fixture;\n' + r'''use std::io::{self,BufRead};fn main(){std::panic::set_hook(Box::new(|_|{}));for line in io::stdin().lock().lines(){let line=line.unwrap();let args:Vec<_>=line.split_whitespace().collect();let result=std::panic::catch_unwind(||fixture::keywords(args[0].parse().unwrap(),args[1].parse().unwrap()));match result{Ok(v)=>println!("{} {}",v.r#type,v.r#default),Err(_)=>println!("panic")}}}''')
    keyword_native = temp / "keyword-native"
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on", keyword_driver, "-o", keyword_native], env=native_env)
    config = temp / "record-source-config.json"
    config.write_text(json.dumps({k:str(v) for k,v in {"snapshot":source_records,"rewrite":source_rewrite,"legacy":legacy_rewrite,"native_snapshot":native,"native_rewrite":native_rewrite,"checker":ROOT / "target/emitter/debug/scalar-unit-check","llbc":llbc,"snapshot_manifest":manifest,"rewrite_manifest":rewrite_manifest,"keyword":keyword_module,"keyword_legacy":keyword_legacy,"keyword_native":keyword_native,"keyword_llbc":keyword_llbc,"keyword_manifest":keyword_manifest}.items()}))
    run(["node", "tools/llbc_records.mjs", config])
    # Exact fresh diagnostic controls captured with the narrow record admission fix.
    for name,diagnostic,source_text in [
        ("record_drop", "trait/destructor implementations on admitted records require separate lowering", 'pub struct Guard { pub count: u32 } impl Drop for Guard {fn drop(&mut self) {}} pub fn make(count:u32)->Guard{Guard{count}}'),
        ("record_borrow", "storage plan refuses whole-record moves or copies", 'pub struct Guard { pub count: u32 } pub fn make(count:u32)->Guard{let mut value=Guard{count};let reference=&mut value;reference.count+=1;value}'),
    ]:
        verify_record_refusal(name, diagnostic, source_text, bundle, native_env, temp)
    print("Fresh record destructor and mutable-borrow source cases refused before output.", flush=True)

    run(["node", "node_modules/typescript/bin/tsc", "--noEmit", "--strict", "--module", "NodeNext", "tools/llbc_record_types.mts"])

    run(["node", "node_modules/typescript/bin/tsc", "--noEmit", "--strict", "--module", "NodeNext", "tools/record_types.mts"])


def verify_record_refusal(name, diagnostic, source_text, bundle, native_env, temp):
    source = temp / f"{name}.rs"
    source.write_text(source_text)
    refused_llbc = extract_fixture(name, bundle, native_env, temp, source)
    refused_manifest = temp / f"{name}.json"
    refused_manifest.write_text('{"roots":["make"],"exports":[{"name":"make","function":0}],"boundary":"checked_rust_scalars"}')
    refused_output = temp / f"{name}.mjs"
    outputs = [refused_output, refused_output.with_suffix(".d.mts")]
    if any(output.exists() for output in outputs):
        raise SystemExit(f"{name}: stale compiler output")
    result = subprocess.run([ROOT / "target/emitter/debug/scalar-unit-emit", "llbc", refused_llbc, refused_manifest, refused_output], cwd=ROOT, text=True, capture_output=True)
    require_rejection(result, f"record source refusal {name}", diagnostic=diagnostic)
    if any(output.exists() for output in outputs):
        raise SystemExit(f"{name}: refused source left compiler output")


def main():
    parser = argparse.ArgumentParser(description="Check Rust, generated JavaScript, Lean and the DOM.")
    parser.add_argument("--aeneas-dir", type=Path, required=True, help="unpacked pinned Aeneas release")
    parser.add_argument("--chrome", required=True)
    parser.add_argument("--chrome-no-sandbox", action="store_true")
    parser.add_argument("--timings-json", type=Path, help="write wall-clock diagnostics, including on failure")
    parser.add_argument("--aeneas-todo", action="store_true",
                        help="regenerate and check the original opt-in Aeneas browser app")
    args = parser.parse_args()
    try:
        with TIMINGS.stage("full verification"):
            verify_all(args)
    finally:
        TIMINGS.write(args.timings_json)


def verify_all(args):
    run = partial(TIMINGS.run, cwd=ROOT, check=True)
    run(["cargo", "test", "--locked", "--manifest-path", "crates/js-tooling/Cargo.toml",
         "--target-dir", ROOT / "target/lint"])
    run(["cargo", "test", "--locked", "--manifest-path", "crates/core-ir/Cargo.toml",
         "--target-dir", ROOT / "target/lint"])
    run(["cargo", "test", "--locked", "--manifest-path", "crates/backend-js/Cargo.toml",
         "--target-dir", ROOT / "target/lint"])
    run(["cargo", "test", "--locked", "--manifest-path", "emitter/Cargo.toml", "--target-dir", ROOT / "target/lint"])
    for profile in ("compact-dispatch", "compact-control"):
        run(["cargo", "test", "--locked", "--manifest-path", "crates/backend-js/Cargo.toml",
             "--target-dir", ROOT / "target/lint", "--features", profile])
    shared_todo_runs = ROOT / "target/browser-fixtures/todo-shared-llbc"
    shared_todo_runs.mkdir(parents=True, exist_ok=True)
    shared_todo = Path(tempfile.mkdtemp(prefix="run-", dir=shared_todo_runs))
    revised_todo = Path(tempfile.mkdtemp(prefix="revised-", dir=shared_todo_runs))
    retirement = Path(tempfile.mkdtemp(prefix="retirement-", dir=ROOT / "target"))
    build_env = {**os.environ, "LLBC_TODO_SHARED_BROWSER_OUTPUT": str(shared_todo),
                 "LLBC_RETIREMENT_INPUTS": str(retirement),
                 "LLBC_REVISED_BROWSER_OUTPUT": str(revised_todo)}
    if args.aeneas_todo:
        aeneas_runs = ROOT / "target/browser-fixtures/todo-shared-aeneas"
        aeneas_runs.mkdir(parents=True, exist_ok=True)
        aeneas_todo = Path(tempfile.mkdtemp(prefix="run-", dir=aeneas_runs))
        revised_aeneas = Path(tempfile.mkdtemp(prefix="revised-", dir=aeneas_runs))
        full_input = Path(tempfile.mkdtemp(prefix="full-input-", dir=aeneas_runs))
        build_env.update(AENEAS_TODO_SHARED_BROWSER_OUTPUT=str(aeneas_todo / "browser"),
                         AENEAS_REVISED_BROWSER_OUTPUT=str(revised_aeneas),
                         AENEAS_REVISED_FULL_OUTPUT=str(full_input),
                         AENEAS_TODO_PROOF_OUTPUT=str(aeneas_todo / "proof"))
    run(["bash", "tools/build.sh", args.aeneas_dir.resolve()], env=build_env)
    print("Lean checked scalar emission, LLBC checked addition, scalar branching, Rust model proofs, "
          "the counter JavaScript translation certificate, and the DOM boundary model.", flush=True)
    run(["node", "tools/verify_llbc_loop_panic.mjs", ROOT / "target/emitter/debug",
         ROOT / "target", ROOT / "node_modules/typescript/bin/tsc", retirement])
    run(["node", "tools/verify_core_arrays.mjs"])
    run(["node", "tools/scalars.mjs"])
    run(["node", "tools/verify_core_storage.mjs"])
    run(["node", "tools/dom_boundary.mjs"])
    run(["python3", "tools/todo_size.py"])
    toolchain = re.search(r'^channel = "([^"]+)"$', (ROOT / "rust-toolchain.toml").read_text(), re.M)[1]
    native_env = dict(os.environ, RUSTUP_TOOLCHAIN=toolchain)
    run(["node", "tools/verify_llbc_local_arrays.mjs", ROOT / "target/emitter/debug",
         args.aeneas_dir.resolve() / "charon", ROOT / "dist", ROOT / "node_modules/typescript/bin/tsc",
         retirement], env=native_env)
    run(["node", "tools/verify_llbc_local_arrays.mjs", ROOT / "target/emitter/debug",
         args.aeneas_dir.resolve() / "charon", ROOT / "dist", ROOT / "node_modules/typescript/bin/tsc",
         retirement, "--temporary"], env=native_env)
    verify_llbc_unsigned(args.aeneas_dir.resolve(), native_env)
    verify_llbc_u8_switches(args.aeneas_dir.resolve(), native_env)
    run(["node", "node_modules/typescript/bin/tsc", "--noEmit", "--strict",
         "--module", "NodeNext", "tools/types.mts", "tools/unit_types.mts"])
    print("TypeScript accepted the generated declarations.", flush=True)
    with tempfile.TemporaryDirectory() as temp:
        temp = Path(temp)
        native = temp / "counter-native"
        run(["rustc", "--edition=2021", "tools/native.rs", "-o", native], env=native_env)
        run(["node", "tools/compare.mjs", native])
        bundle = args.aeneas_dir.resolve()
        stage_scalar_runtimes(temp)
        verify_generated_scalars(ROOT, bundle, native_env, temp)
        run(["node", "tools/checked_add.mjs", emit_fixture("checked_add", bundle, native_env, temp)])
        with TIMINGS.stage("scalar Core integration"):
            verify_scalar_core(ROOT, bundle, native_env, temp)
        with TIMINGS.stage("call integration"):
            verify_calls(ROOT, bundle, native_env, temp)
        verify_branching(bundle, native_env, temp)
        verify_signed_float(bundle, native_env, temp)
        verify_bit_ops(bundle, native_env, temp)
        verify_wrapping_checked(bundle, native_env, temp)
        verify_compare_not(bundle, native_env, temp)
        verify_decimal_step(bundle, native_env, temp)
        verify_u8_ops(bundle, native_env, temp)
        verify_u64_ops(bundle, native_env, temp)
        verify_const_items(bundle, native_env, temp)
        verify_ranges(bundle, native_env, temp)
        verify_iterators(bundle, native_env, temp)
        verify_closures(bundle, native_env, temp)
        verify_format_macro(bundle, native_env, temp)
        verify_collections(bundle, native_env, temp)
        verify_text_maps(bundle, native_env, temp)
        verify_integer_to_string(bundle, native_env, temp)
        verify_vec_sort(bundle, native_env, temp)
        verify_unwrap(bundle, native_env, temp)
        verify_payload_enum(bundle, native_env, temp)
        verify_result_try(bundle, native_env, temp)
        verify_str_parse(bundle, native_env, temp)
        verify_generics(bundle, native_env, temp)
        verify_differential(bundle, native_env, temp)
        verify_scanner(bundle, native_env, temp)
        with TIMINGS.stage("compact scanners, exact bytes and browser replays"):
            verify_compact_scanner(bundle, temp / "scanner.llbc", retirement / "compact",
                                   args.chrome, args.chrome_no_sandbox, SCANNER_PUBLISHED, run)
        typed_host = extract_fixture("typed_host", bundle, native_env, temp)
        with TIMINGS.stage("typed host integration"):
            verify_typed_host(ROOT / "target/emitter/debug/llbc-emit-js", typed_host, temp)
        host_callbacks = extract_fixture("host_callbacks", bundle, native_env, temp)
        with TIMINGS.stage("host callback integration"):
            verify_host_callbacks(ROOT / "target/emitter/debug/llbc-emit-js", host_callbacks, temp)
        verify_numeric_enum(bundle, native_env, temp)
        verify_try_from_enum(bundle, native_env, temp)
        verify_dom_rust_types(native_env, temp)
        verify_todo(bundle, native_env, temp)
        verify_rejection("unsupported", 'rotate: unsupported integer method "rotate_left"',
                         bundle, native_env, temp)
        verify_rejection("closure_callback",
                         "mount: closures are outside the subset; pass a named fn as a host callback",
                         bundle, native_env, temp)
        verify_rejection("unsupported_match", "signed_match: public inputs must be u32, i32, f64 or bool",
                         bundle, native_env, temp)
        verify_rejection("owned_drop", "trait implementations are outside the owned collection subset",
                         bundle, native_env, temp, "todo-bindings.json")
        verify_rejection("result_unwrap", 'force: foreign Rust call "unwrap_err"',
                         bundle, native_env, temp)
        # Generate diagnostic call modules outside dist and production packaging.
        call_fixtures = ROOT / "target/browser-fixtures"
        call_fixtures.mkdir(parents=True, exist_ok=True)
        for case in ["chain", "triangular", "parity"]:
            with (call_fixtures / f"calls-{case}.mjs").open("w") as output:
                run(["cargo", "run", "--quiet", "--locked", "--manifest-path", "crates/backend-js/Cargo.toml", "--target-dir", ROOT / "target/lint", "--example", "call-fixtures", "--", case], stdout=output)
        verify_records(bundle, native_env, temp)
        verify_quickstart(bundle, native_env, temp)
        verify_certify_crate(bundle, native_env, temp)
        # Reuse the same LLBC files, native references and runtime already checked above.
        run(["node", "tools/verify_retirement.mjs", temp, retirement,
             ROOT / "target/emitter/debug", ROOT / "node_modules/typescript/bin/tsc"])
        verify_explicit_units(temp, retirement, native_env, bundle)
        run(["node", "tools/verify_observable_views.mjs", retirement / "comparison",
             retirement / "observations.json"])
        with TIMINGS.stage("opt-in CLI and package comparisons"):
            run(["bash", "tools/cli_parity/run.sh", bundle, ROOT / "target/emitter",
                 retirement / "cli"])
        with TIMINGS.stage("packaged CLI, production reference and scanner certificates"):
            run(["bash", "tools/cli_equivalence/verify.sh", bundle, ROOT / "target/cli-package",
                 retirement / "cli", retirement / "compact/replay"])
        with TIMINGS.stage("functional CLI refusal and byte control checks"):
            run(["bash", "tools/cli_equivalence/aeneas_features/verify_admission.sh",
                 bundle, retirement / "functional-stage", retirement / "cli/build", retirement / "cli",
                 args.chrome, retirement / "functional-cli",
                 *(["--chrome-no-sandbox"] if args.chrome_no_sandbox else [])])
        run(["node", "tools/aeneas_u8_compare.mjs", call_fixtures / "aeneas-u8",
             retirement / "cli/build/package", temp / "u8-ops-native"])
        run(["node", "tools/aeneas_word_bits_compare.mjs",
             call_fixtures / "aeneas-word-bits", retirement / "cli/build/package",
             retirement / "cli/target-reference/debug/llbc-emit-js"])
        run(["node", "tools/aeneas_word_bits_compare.mjs",
             call_fixtures / "aeneas-wrapping-words", retirement / "cli/build/package",
             retirement / "cli/target-reference/debug/llbc-emit-js", "--wrapping"])
        run(["node", "tools/aeneas_word_bits_compare.mjs",
             call_fixtures / "aeneas-checked-words", retirement / "cli/build/package",
             retirement / "cli/target-reference/debug/llbc-emit-js", "--checked"])
        run(["node", "tools/aeneas_word_bits_compare.mjs",
             call_fixtures / "aeneas-checked-chain", retirement / "cli/build/package",
             retirement / "cli/target-reference/debug/llbc-emit-js", "--chain"])
        run(["node", "tools/aeneas_word_bits_compare.mjs",
             call_fixtures / "aeneas-checked-returns", retirement / "cli/build/package",
             retirement / "cli/target-reference/debug/llbc-emit-js", "--returns"])
        run(["node", "tools/aeneas_word_bits_compare.mjs",
             call_fixtures / "aeneas-negation", retirement / "cli/build/package",
             retirement / "cli/target-reference/debug/llbc-emit-js", "--negate"])
        run(["node", "tools/aeneas_word_bits_compare.mjs",
             call_fixtures / "aeneas-copy-choices", retirement / "cli/build/package",
             retirement / "cli/target-reference/debug/llbc-emit-js", "--copy-choices"])
        run(["node", "tools/aeneas_word_bits_compare.mjs",
             call_fixtures / "aeneas-signed-matches", retirement / "cli/build/package",
             retirement / "cli/target-reference/debug/llbc-emit-js", "--signed-matches"])
        run(["node", "tools/aeneas_word_bits_compare.mjs",
             call_fixtures / "aeneas-signed-classification", retirement / "cli/build/package",
             retirement / "cli/target-reference/debug/llbc-emit-js", "--signed-classification"])
        run(["node", "tools/aeneas_word_bits_compare.mjs",
             call_fixtures / "aeneas-signed-operations", retirement / "cli/build/package",
             retirement / "cli/target-reference/debug/llbc-emit-js", "--signed-operations"])
        run(["node", "tools/aeneas_word_bits_compare.mjs",
             call_fixtures / "aeneas-signed-casts", retirement / "cli/build/package",
             retirement / "cli/target-reference/debug/llbc-emit-js", "--signed-casts"])
        run(["node", "tools/aeneas_word_bits_compare.mjs",
             call_fixtures / "aeneas-wrapping-neg", retirement / "cli/build/package",
             retirement / "cli/target-reference/debug/llbc-emit-js", "--wrapping-neg"])
        run(["node", "tools/aeneas_word_bits_compare.mjs",
             call_fixtures / "aeneas-checked-neg", retirement / "cli/build/package",
             retirement / "cli/target-reference/debug/llbc-emit-js", "--checked-neg"])
        run(["node", "tools/aeneas_named_factory_compare.mjs",
             call_fixtures / "aeneas-named-factories", retirement / "cli/build/package",
             retirement / "cli/target-reference/debug/llbc-emit-js"])
        run(["node", "tools/aeneas_fixed_operations_compare.mjs",
             call_fixtures, retirement / "cli/build/package",
             retirement / "cli/target-reference/debug/llbc-emit-js"])
        run(["node", "tools/aeneas_record_updates_compare.mjs",
             call_fixtures / "aeneas-records/updates", retirement / "cli/build/package",
             retirement / "cli/target-reference/debug/llbc-emit-js"])
        run(["node", "tools/aeneas_record_updates_compare.mjs",
             call_fixtures / "aeneas-records/signed-updates", retirement / "cli/build/package",
             retirement / "cli/target-reference/debug/llbc-emit-js", "--signed-stores"])
        run(["node", "tools/aeneas_record_updates_compare.mjs",
             call_fixtures / "aeneas-records/text-updates", retirement / "cli/build/package",
             retirement / "cli/target-reference/debug/llbc-emit-js", "--text-stores"])
        run(["node", "tools/aeneas_pair_compare.mjs",
             call_fixtures / "aeneas-records/pairs", retirement / "cli/build/package",
             retirement / "cli/target-reference/debug/llbc-emit-js", retirement / "cli/inputs/scalar.mjs"])
        run(["node", "tools/aeneas_option_fields_compare.mjs",
             call_fixtures / "aeneas-records/fields", retirement / "cli/build/package",
             retirement / "cli/target-reference/debug/llbc-emit-js"])
        run(["node", "tools/aeneas_option_results_compare.mjs",
             call_fixtures / "aeneas-records/results", retirement / "cli/build/package",
             retirement / "cli/target-reference/debug/llbc-emit-js"])
        for suite in ("result_inputs", "returned_results", "signed_results", "result_records", "text_result_flow", "unit_results"):
            run(["node", "tools/aeneas_option_results_compare.mjs",
                 call_fixtures / "aeneas-records" / suite, retirement / "cli/build/package",
                 retirement / "cli/target-reference/debug/llbc-emit-js", suite])
        for profile in ("moves", "projections", "replacement"):
            run(["node", "tools/aeneas_text_moves_compare.mjs",
                 call_fixtures / f"aeneas-text-{profile}", retirement / "cli/build/package",
                 retirement / "cli/target-reference/debug/llbc-emit-js", profile])
        run(["node", "tools/aeneas_live_index_compare.mjs",
             call_fixtures / "aeneas-records/live-index", retirement / "cli/build/package",
             retirement / "cli/target-reference/debug/llbc-emit-js", retirement / "cli/inputs/scalar.mjs"])
        # The certified artifact must be the one exercised by the differential inventory.
        for suffix in ("mjs", "d.mts"):
            checked = ROOT / "dist" / f"counter-shared-llbc.{suffix}"
            replayed = retirement / "comparison" / f"counter.whole.{suffix}"
            run(["cmp", checked, replayed])
        verify_browser(args.chrome, args.chrome_no_sandbox, temp / "profile", retirement)
        with TIMINGS.stage("shared LLBC counter demo"):
            verify_shared_counter_browser(args.chrome, args.chrome_no_sandbox, retirement)
        with TIMINGS.stage("js-dom example apps"):
            verify_dom_examples(bundle, native_env, temp, args.chrome, args.chrome_no_sandbox)
        verify_shared_todo_browser(args.chrome, args.chrome_no_sandbox, shared_todo)
        verify_revised_todo_browser(args.chrome, args.chrome_no_sandbox, revised_todo)
        benchmark_backends(args.chrome, args.chrome_no_sandbox, revised_todo, retirement)
        if args.aeneas_todo:
            verify_shared_todo_browser(args.chrome, args.chrome_no_sandbox, aeneas_todo / "browser", "aeneas")
            verify_revised_todo_browser(args.chrome, args.chrome_no_sandbox, revised_aeneas, "aeneas")
            check_revised_full_input(revised_todo, revised_aeneas, full_input)
            verify_revised_todo_browser(args.chrome, args.chrome_no_sandbox, full_input, "aeneas")


if __name__ == "__main__":
    main()
