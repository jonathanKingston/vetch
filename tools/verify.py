from llbc import llbc_decls, llbc_path
import hashlib
import verify_live_payloads
import verify_cli_package
import verify_procedures
from collections import Counter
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
import sys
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
from verify_char_ascii import verify as verify_char_ascii
from verify_shared_vectors import verify_shared_vectors
from verify_byte_predicates import verify as verify_byte_predicates
from shared_range_rejections import verify_range_adapters, verify_shared_ranges
from shared_slice_rejections import verify_shared_slices
from shared_observation_rejections import verify_word_observations
from verify_closures_shared import verify_shared_closures
from verify_example_crates import verify as verify_examples
from verify_string_builders import verify as verify_string_builders
from verify_text_expressions import verify as verify_text_expressions
from verify_char_predicates import verify_char_iteration, verify_char_loops
from crate_parity import verify as verify_crates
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
    """Compare the historical 'default' snapshot with the installed shared artifacts."""
    dist = ROOT / "dist"
    baseline = retirement / "benchmark-default"
    oracle = ROOT / "target/legacy-reference/dist"
    selected = (baseline / "selected-backend").read_text().strip()
    if selected != "shared" or os.path.lexists(dist / "default"):
        raise SystemExit("Unexpected benchmark backend layout")
    legacy = {}
    for name in ("todo-app.mjs", "scanner.mjs", "scalar-add.mjs", "counter.mjs", "scalar.mjs"):
        source = baseline / name
        if source.read_bytes() != (oracle / name).read_bytes():
            raise SystemExit(f"Changed historical benchmark input: {name}")
        legacy[name] = source
    checked = {"todo-app.mjs": revised / "dist/todo-app.mjs",
               "scalar.mjs": oracle / "scalar.mjs", "scalar-add.mjs": oracle / "scalar-add.mjs"}
    for ext in ("mjs", "d.mts"):
        checked[f"counter.{ext}"] = dist / f"counter-shared-llbc.{ext}"
        checked[f"scanner.{ext}"] = retirement / f"compact/replay/scanner-llbc.{ext}"
    for name, source in checked.items():
        if (dist / name).read_bytes() != source.read_bytes():
            raise SystemExit(f"Installed {name} differs from the checked shared artifact")
    print("Benchmark rows: default (historical reference), shared (installed).")
    output = ROOT / "target/bench"
    shutil.rmtree(output, ignore_errors=True)
    variants = {
        "default": legacy,
        "shared": {name: dist / name for name in ("todo-app.mjs", "scanner.mjs", "counter.mjs")},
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
            out.write("## Historical reference vs installed shared backend\n\n" + (output / "report.md").read_text())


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



def extract_fixture(name, bundle, rust_env, temp, source=None, *, edition="2024", rust_flags=(),
                    start_from=()):
    llbc = temp / f"{name}.llbc"
    subprocess.run(
        [bundle / "charon", "rustc", "--preset=aeneas", "--sysroot=default",
         "--no-dedup-serialized-ast", *(f"--start-from=crate::{root}" for root in start_from),
         f"--dest-file={llbc}", "--",
         "--crate-type=lib", f"--edition={edition}", "-C", "overflow-checks=on", *rust_flags,
         source if source is not None else ROOT / "tools" / f"{name}.rs"],
        cwd=ROOT, check=True, env=rust_env,
    )
    return llbc


def require_no_emitter_outputs(output, label):
    if output.exists() or output.with_suffix(".d.mts").exists():
        raise SystemExit(f"{label}: refused compilation left a module or declaration output")


def verify_rejection(name, diagnostic, bundle, rust_env, temp, bindings="bindings.json", source=None):
    llbc = extract_fixture(name, bundle, rust_env, temp, source)
    verify_llbc_rejection(llbc, diagnostic, bindings)
    print(f"Emitter rejected {diagnostic}.")


def verify_malformed_llbc(temp, name, document, diagnostic):
    """Only the intended diagnostic, without either output, is a successful refusal."""
    llbc = temp / f"{name}.llbc"
    llbc.write_text(json.dumps(document))
    verify_llbc_rejection(llbc, diagnostic)


def verify_llbc_rejection(llbc, diagnostic, bindings="bindings.json"):
    name, output = llbc.stem, llbc.with_suffix(".mjs")
    require_no_emitter_outputs(output, name)
    result = subprocess.run(
        [ROOT / "target/emitter/debug/llbc-emit-js", llbc, output, ROOT / bindings],
        text=True, capture_output=True,
    )
    require_rejection(result, f"Emitter refusal {name}", diagnostic=diagnostic)
    require_no_emitter_outputs(output, name)


def emit_fixture(name, bundle, rust_env, temp):
    llbc = extract_fixture(name, bundle, rust_env, temp)
    output = temp / f"{name}.mjs"
    run = partial(subprocess.run, cwd=ROOT, check=True)
    run([ROOT / "target/emitter/debug/llbc-emit-js", llbc, output, ROOT / "bindings.json"])
    return output


@timed("feature compositions")
def verify_compositions(root, bundle, rust_env, temp, chrome=None, no_sandbox=False):
    flags = ["--chrome", chrome] if chrome else []
    if no_sandbox:
        flags.append("--chrome-no-sandbox")
    subprocess.run(["python3", "tools/check_feature_compositions.py",
                    "--charon", bundle / "charon", "--emitter", root / "target/emitter/debug/llbc-emit-js",
                    "--out", temp / "compositions", "--summary", *flags],
                   cwd=root, env=rust_env, check=True)


def verify_unsupported(bundle, rust_env, temp):
    """Check the documented refusals with the same diagnostics in local and full runs."""
    verify_rejection("unsupported", "scalar Core requires local normal callees",
                     bundle, rust_env, temp)
    verify_rejection("closure_callback",
                     "unapproved static-text import table or source crate",
                     bundle, rust_env, temp)
    verify_rejection("unsupported_match", "record/scalar frontend refuses reference or unsupported type",
                     bundle, rust_env, temp)
    verify_rejection("owned_drop", "scalar Core refuses statement/effect",
                     bundle, rust_env, temp, "todo-bindings.json")
    verify_rejection("result_unwrap", "unsupported opaque call in payload unit",
                     bundle, rust_env, temp)


def verify_quickstart(bundle, rust_env, temp):
    """The README's "Compile your own crate" walkthrough, run as an outside user would."""
    run = partial(subprocess.run, cwd=ROOT, check=True)
    quickstart = temp / "quickstart" / "quickstart.mjs"
    compile_crate = ["bash", "tools/compile_crate.sh", bundle, ROOT / "examples/quickstart",
                     ROOT / "examples/quickstart/bindings.json"]
    run([*compile_crate, quickstart], env=rust_env)
    if quickstart.with_name("scalar.mjs").exists():
        raise SystemExit("shared crate compiler emitted a legacy runtime")
    run(["node", "examples/quickstart/check.mjs", quickstart])
    # The documented selected compile reuses the unfiltered rename table.
    clamp = quickstart.with_name("clamp.mjs")
    run(["bash", "tools/compile_crate.sh", "--start-from", "crate::clamp_add",
         *compile_crate[2:], clamp], env=rust_env)
    run(["node", "--input-type=module", "-e", """
        import assert from "node:assert/strict";
        const api = await import(process.argv[1]);
        assert.deepEqual(Object.keys(api), ["clampAdd"]);
        assert.equal(api.clampAdd(3, 5, 7), 7);
    """, clamp.as_uri()])
    if re.findall(r"^export function (\w+)\(", clamp.with_suffix(".d.mts").read_text(), re.M) != ["clampAdd"]:
        raise AssertionError("Unselected declarations leaked into the quickstart module")
    verify_selected_roots(bundle, rust_env, temp)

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


def verify_selected_roots(bundle, rust_env, temp):
    """Extract two roots. Keep a public callee internal and omit an unrelated generic."""
    crate = temp / "selected"
    crate.mkdir()
    (crate / "Cargo.toml").write_text(
        '[package]\nname="selected"\nversion="0.1.0"\nedition="2024"\n[lib]\npath="api.rs"\n'
        '[workspace]\nmembers=["other"]\ndefault-members=["other"]\n')
    # Cargo would choose the sibling by default. The command names this package.
    other = crate / "other"
    other.mkdir()
    (other / "Cargo.toml").write_text('[package]\nname="other"\nversion="0.1.0"\nedition="2024"\n[lib]\npath="lib.rs"\n')
    (other / "lib.rs").write_text("pub fn score(_: u32) -> u32 { 99 }\n")
    source = crate / "api.rs"
    source.write_text((ROOT / "tools/cli_equivalence/public_roots.rs").read_text() + """
mod hidden { pub fn identity(x: u32) -> u32 { x } }
pub use hidden::identity as passthrough;
pub fn score(x: u32) -> u32 { passthrough(twice(arithmetic::bump(x))) }
pub fn unrelated<T>(x: T) -> T { x }
""")
    bindings = crate / "bindings.json"
    bindings.write_text('{"exports":{"score":"points"}}')
    # The full crate has a renamed re-export, so the implicit flat export
    # set lacks same-name evidence. Explicitly selecting the polymorphic
    # item must fail independently, even without the re-export.
    verify_rejection("whole_public_roots", "missing public module or same-name re-export evidence",
                     bundle, rust_env, temp, bindings=bindings, source=source)
    generic = crate / "generic.json"
    generic.write_text('{"export_only":["unrelated"]}')
    verify_llbc_rejection(temp / "whole_public_roots.llbc",
                          "generic units require public monomorphic roots", generic)
    module = crate / "selected.mjs"
    run = partial(subprocess.run, cwd=ROOT, env=rust_env, check=True)
    run(["bash", "tools/compile_crate.sh", "--start-from", "crate::score",
         "--start-from", "crate::arithmetic::bump", bundle, crate, bindings, module])
    declarations = module.with_suffix(".d.mts").read_text()
    if sorted(re.findall(r"^export function (\w+)\(", declarations, re.M)) != ["bump", "points"]:
        raise AssertionError(f"Wrong declaration selection:\n{declarations}")
    native = crate / "native.rs"
    native.write_text("""
pub mod api;
fn main() {
    for x in [0, 1, 3, 2147483646] {
        println!("{} {} {}", x, api::arithmetic::bump(x), api::score(x));
    }
}
""")
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on", native, "-o", crate / "native"])
    expected = run([crate / "native"], stdout=subprocess.PIPE).stdout
    run(["node", "--input-type=module", "-e", """
        import assert from "node:assert/strict";
        import {readFileSync} from "node:fs";
        const api = await import(process.argv[1]);
        assert.deepEqual(Object.keys(api), ["bump", "points"]);
        for (const row of readFileSync(0, "utf8").trim().split("\\n")) {
            const [x, bump, points] = row.split(" ").map(Number);
            assert.equal(api.bump(x), bump);
            assert.equal(api.points(x), points);
        }
        assert.throws(() => api.points(2147483647), /^Error: Rust panic$/);
    """, module.as_uri()], input=expected)

    # Reuse this exact LLBC for negative controls. No extra Lean runs.
    rejected = crate / "rejected.mjs"
    llbc = module.with_suffix(".llbc")

    def reject(roots, config, reason, fixture=llbc):
        bindings.write_text(json.dumps(config))
        result = subprocess.run([ROOT / "target/emitter/debug/llbc-emit-js", fixture, rejected, bindings,
                                 "--selected-roots", *roots], text=True, capture_output=True)
        require_rejection(result, f"Selected roots {roots}", diagnostic=reason)
        require_no_emitter_outputs(rejected, reason)

    for roots, config, reason in [
        (["crate::missing"], {}, "missing or ambiguous public root"),
        (["crate::score"] * 2, {}, "duplicate starting name"),
        (["crate::bump"], {}, "expected an exported function at the requested path"),
        (["crate::hidden::identity"], {}, "missing public module or same-name re-export evidence"),
        (["crate::score"], {"export_only": ["twice"]}, "export_only conflicts"),
        (["crate::score"], {"exports": {"score": "then"}}, "unsafe then export"),
    ]:
        reject(roots, config, reason)
    inconsistent = crate / "missing-names.llbc"
    raw = json.loads(llbc.read_bytes())
    raw["translated"]["short_names"] = []
    inconsistent.write_text(json.dumps(raw))
    reject(["crate::score"], {}, "expected an exported function at the requested path", inconsistent)

    # Charon retains the definition path. Only a live Cargo selection may
    # discover and resolve the public spelling of an actual re-export.
    reject(["crate::twice"], {}, "expected an exported function at the requested path")
    alias = crate / "reexport.mjs"
    run(["bash", "tools/compile_crate.sh", "--start-from", "crate::twice", bundle, crate, bindings, alias])
    run(["node", "--input-type=module", "-e", """
        import assert from "node:assert/strict";
        const api = await import(process.argv[1]);
        assert.deepEqual(Object.keys(api), ["twice"]);
        assert.equal(api.twice.length, 1);
        assert.equal(api.twice(21), 42);
        assert.throws(() => api.twice(2147483648), /^Error: Rust panic$/);
    """, alias.as_uri()])

    # A macro can emit a private module with an alias at exactly the
    # same LLBC path and span as the feature-gated public definition.
    # Only the live compiler job may establish that this guard held.
    manifest = crate / "Cargo.toml"
    features = manifest.read_text() + '\n[features]\ncalc=[]\n'
    manifest.write_text(features + 'default=["calc"]\n')
    source.write_text("""
#[cfg(feature="calc")] pub mod calc;
#[cfg(not(feature="calc"))]
macro_rules! hidden { () => { mod calc; pub use calc::score as alias; } }
#[cfg(not(feature="calc"))] hidden!();
""")
    (crate / "calc.rs").write_text("pub fn score(x: u32) -> u32 { x + 1 }\n")
    guarded = crate / "guarded.mjs"
    path = "crate::calc::score"
    command = ["bash", "tools/compile_crate.sh", "--start-from", path, bundle, crate, bindings, guarded]
    run(command)
    run(["node", "--input-type=module", "-e", """
        import assert from "node:assert/strict";
        const api = await import(process.argv[1]);
        assert.deepEqual(Object.keys(api), ["score"]);
        assert.equal(api.score.length, 1);
        assert.equal(api.score(41), 42);
    """, guarded.as_uri()])
    reason = "missing public module or same-name re-export evidence"
    reject([path], {}, reason, guarded.with_suffix(".llbc"))

    # A name accepted by Cargo must not substitute for the exact package ID.
    report = crate / "wrong.json"
    result = subprocess.run(
        [ROOT / "target/emitter/debug/llbc-emit-js", rejected.with_suffix(".llbc"), rejected, bindings,
         "--cargo-roots", bundle / "charon", "selected", "--locked", "--offline", "--export-arities",
         report, path], cwd=crate, env=rust_env, text=True, capture_output=True)
    require_rejection(result, "wrong Cargo package", diagnostic="expected one selected Cargo library")
    if report.exists() or rejected.with_suffix(".llbc").exists():
        raise AssertionError("Rejected package left evidence")
    require_no_emitter_outputs(rejected, "wrong Cargo package")

    manifest.write_text(features)
    old = {p: p.read_bytes() for p in (guarded, guarded.with_suffix(".llbc"), guarded.with_suffix(".d.mts"))}
    result = run(command, check=False, capture_output=True, text=True)
    require_rejection(result, "disabled public module", diagnostic=reason)
    if any(path.read_bytes() != data for path, data in old.items()) or list(crate.glob(".vetch-build.*")):
        raise AssertionError("Disabled feature changed a previous publication or left staging files")


def verify_certify_crate(bundle, rust_env, temp):
    """Check source identity, the exact shared module and the selected export claims."""
    def check_report(module, certified, unverified):
        evidence = module.with_suffix(".certified")
        report = json.loads((evidence / "report.json").read_text())
        javascript = module.read_bytes()
        if (report["module_sha256"] != hashlib.sha256(javascript).hexdigest()
                or report["llbc_sha256"] != hashlib.sha256(module.with_suffix(".llbc").read_bytes()).hexdigest()
                or len(report["certified"]) != len(certified)
                or {row["rust"]: row["export"] for row in report["certified"]} != certified
                or [row["export"] for row in report["unverified"]] != unverified
                or list(evidence.rglob("*.mjs"))):
            raise SystemExit(f"Unexpected shared module certificate inventory: {report}")
        for row in report["certified"]:
            rust, js = row["rust"], row["export"]
            proof = (evidence / row["certificate"]).read_text().splitlines()
            for line in [f'def javascript0 : String := {json.dumps(javascript.decode())}',
                         f'theorem bytes_match0 : javascript0 = include_str "../../{module.name}" := by rfl',
                         f'#print axioms G{rust}.e0_{js}_agrees',
                         f'#print axioms G{rust}.e0_{js}_rejects']:
                if line not in proof:
                    raise SystemExit(f"Missing exact module or boundary evidence for {rust} as {js}")
        return report

    fixture = ROOT / "tools/fixtures/certify-crate"
    output = temp / "certify-crate" / "fixture.mjs"
    compile_crate = ["bash", "tools/compile_crate.sh", "--certify", bundle, fixture, fixture / "bindings.json", output]
    subprocess.run(compile_crate, cwd=ROOT, env=rust_env, check=True)
    check_report(output, {"flip": "flip", "rotate": "rotate", "area": "area"}, [])
    check = ("const m = await import(process.argv[1]);"
             "if (m.rotate(3, 1, 2) !== 2 || m.flip(3, false) !== true || m.area(6, 7) !== 42) process.exit(1);"
             "try { m.area(0xffffffff, 2); process.exit(1); } catch (e) { if (e.message !== 'Rust panic') process.exit(1); }"
             "try { m.rotate(-1, 1, 2); process.exit(1); } catch (e) { if (!(e instanceof RangeError)) process.exit(1); }")
    subprocess.run(["node", "--input-type=module", "-e", check, output.as_uri()], check=True)
    # Exercise a real path refusal alongside a renamed export. A rename for a
    # filtered-out function must not hide the implicit, nested export.
    mixed = output.parent / "mixed"
    (mixed / "src").mkdir(parents=True)
    for file in ["Cargo.toml", "Cargo.lock"]:
        shutil.copyfile(fixture / file, mixed / file)
    (mixed / "src/lib.rs").write_text((fixture / "src/lib.rs").read_text()
                                      + "\npub mod extra { pub fn keep(x: u32) -> u32 { x } }\n")
    subset = output.with_name("subset.mjs")
    bindings = output.with_name("subset.json")
    bindings.write_text('{"exports":{"rotate":"spin","flip":"flip"},"export_only":["rotate","keep"]}')
    required = subprocess.run(["bash", "tools/compile_crate.sh", "--certify=require", bundle, mixed,
                               bindings, subset], cwd=ROOT, env=rust_env, text=True,
                              capture_output=True)
    if required.returncode != 1 or "some exports are unverified" not in required.stderr:
        raise SystemExit(f"--certify=require accepted an unverified export:\n{required.stdout}\n{required.stderr}")
    report = check_report(subset, {"rotate": "spin"}, ["keep"])
    refusal = report["unverified"][0]
    if refusal["rust"] != "keep" or "not a plain crate-level public function" not in refusal["reason"]:
        raise SystemExit(f"Expected a nested-path refusal: {refusal}")
    subprocess.run(["node", "--input-type=module", "-e", """
        import assert from "node:assert/strict";
        const api = await import(process.argv[1]);
        assert.deepEqual(Object.keys(api), ["keep", "spin"]);
        assert.equal(api.spin(3, 1, 2), 2);
        assert.equal(api.keep(37), 37);
    """, subset.as_uri()], check=True)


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


def verify_u64_witnesses(temp, original):
    """A native result is useful only when LLBC proves the selected operation."""
    source = json.loads(original)
    t = source["translated"]

    def statements(name):
        f = next(d for d in llbc_decls(t["fun_decls"]) if d and llbc_path(d["item_meta"]["name"])[-1].get("Ident") == [name, 0])
        return [s["kind"] for s in f["body"]["Structured"]["body"]["statements"]]

    def binary(name):
        return next(s["Assign"][1]["BinaryOp"] for s in statements(name)
                    if "Assign" in s and "BinaryOp" in s["Assign"][1])

    def method(name):
        call = next(s["Call"] for s in statements(name) if "Call" in s)
        return call, t["fun_decls"][call["call"]["func"]["Regular"]["kind"]["Fun"]]["Ok"]

    byte_call, byte_from = method("byte_from")
    _, word_from = method("word_from")
    _, wrap = method("wrapping_mul_u64")
    site = byte_from["src"]["TraitImpl"]
    owner = t["trait_decls"][site["trait_ref"]["id"]]["Ok"]
    impl = t["trait_impls"][site["impl_ref"]["id"]]["Ok"]
    u32 = {"Untagged": {"Scalar": {"Integer": {"Unsigned": "U32"}}}}
    bad_from = "invalid standard unsigned widening conversion"
    unsupported = "scalar Core refuses statement/effect"
    for label, obj, key, bad, reason in [
        ("mul-wrap", binary("mul_u64")[0], "Mul", "Wrap", unsupported),
        ("mul-width", binary("mul_u64")[2]["Copy"][0], "ty", u32, unsupported),
        ("xor-width", binary("xor_u64")[2]["Move"], "ty", u32, unsupported),
        ("wrap-source", wrap["src"]["InherentImpl"], "self_ty", u32,
         "invalid inherent integer method identity"),
        ("wrap-output", wrap["signature"], "output", u32, "invalid inherent integer method signature or call"),
        ("from-source", byte_from["signature"], "inputs", [u32], bad_from),
        ("from-trait", owner["item_meta"], "lang_item", "Other", bad_from),
        ("from-slot", impl["methods"][0]["skip_binder"], "id", word_from["def_id"], bad_from),
        ("from-duplicate", t, "trait_impls", t["trait_impls"] + [{"Ok": impl}], bad_from),
        ("from-unwind", byte_call["on_unwind"]["statements"][-1], "kind", "Return",
         "scalar Core refuses call unwind effects"),
    ]:
        previous = obj[key]
        obj[key] = bad
        verify_malformed_llbc(temp, f"wrong-u64-{label}", source, reason)
        obj[key] = previous


@timed("u64 boundary, comparisons and arithmetic")
def verify_u64_ops(bundle, rust_env, temp):
    output = emit_fixture("u64_ops", bundle, rust_env, temp)
    native = temp / "u64-ops-native"
    run = partial(subprocess.run, cwd=ROOT, check=True)
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/u64_ops_native.rs", "-o", native], env=rust_env)
    run(["node", "tools/u64_ops.mjs", native, output, ROOT / "target/emitter/debug/scalar-unit-check",
         output.with_suffix(".llbc"), temp / "u64-roots.json"])

    # Mutate real LLBC so each width check is exercised separately.
    original = output.with_suffix(".llbc").read_bytes()
    verify_u64_witnesses(temp, original)
    u32 = {"Untagged": {"Scalar": {"Integer": {"Unsigned": "U32"}}}}
    for name, edit, diagnostic in [
        ("shl_u64", "local", "LLBC place type mismatch"),
        ("shr_u64", "result", "LLBC scalar signature/locals mismatch"),
        ("shl_u64", "kind", "mistyped or malformed unsigned literal"),
        ("shr_u64", "wrap", "scalar Core refuses statement/effect"),
        ("shl_literal_u64", "64", "i32 shift count literal out of range"),
        ("shr_literal_u64", "-1", "u64 shift requires a u64 count or an in-range i32 literal"),
        ("shl_literal_u64", "01", "mistyped or noncanonical i32 literal"),
        ("shr_literal_u64", "mismatch", "mistyped or noncanonical i32 literal"),
    ]:
        source = json.loads(original)
        body = next(d["body"]["Structured"] for d in llbc_decls(source["translated"]["fun_decls"])
                    if d and llbc_path(d["item_meta"]["name"])[-1].get("Ident") == [name, 0])
        dest, rhs = next(s["kind"]["Assign"] for s in body["body"]["statements"]
                         if "Assign" in s["kind"] and "BinaryOp" in s["kind"]["Assign"][1])
        op, _, count = rhs["BinaryOp"]
        if edit in ("local", "result"):
            place = count["Move"] if edit == "local" else dest
            body["locals"]["locals"][place["kind"]["Local"]]["ty"] = u32
        elif edit == "kind":
            rhs["BinaryOp"][2] = {"Const": {"Untagged": {
                "kind": {"Integer": {"Unsigned": ["U32", "1"]}}, "ty": count["Move"]["ty"]}}}
        elif edit == "wrap":
            op["Shr"] = "Wrap"
        else:
            literal = count["Const"]["Untagged"]["kind"]["Integer"]
            literal["Signed"] = ["I64", "32"] if edit == "mismatch" else ["I32", edit]
        verify_malformed_llbc(temp, f"wrong-{name}-{edit}", source, diagnostic)


@timed("u8 boundary, comparisons and casts")
def verify_u8_ops(bundle, rust_env, temp):
    output = emit_fixture("u8_ops", bundle, rust_env, temp)
    native = temp / "u8-ops-native"
    run = partial(subprocess.run, cwd=ROOT, check=True)
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/u8_ops_native.rs", "-o", native], env=rust_env)
    run(["node", "tools/u8_ops.mjs", native, output])


@timed("explicit assertions")
def verify_assertions(bundle, rust_env, temp):
    run = partial(subprocess.run, cwd=ROOT, check=True, timeout=120)
    emitter = ROOT / "target/emitter/debug/llbc-emit-js"
    # A debug assertion is controlled by rustc, independently of overflow checks.
    # The 2018 literal-message path uses begin_panic in both Assert and Panic.
    for edition, mode in (("2024", "on"), ("2024", "off"), ("2018", "on")):
        stem = f"assertions-{edition}-{mode}"
        flags = ("-C", f"debug-assertions={mode}")
        llbc = extract_fixture(stem, bundle, rust_env, temp, ROOT / "tools/assertions.rs",
                               edition=edition, rust_flags=flags)
        module = llbc.with_suffix(".mjs")
        native = temp / f"{stem}-native"
        run([emitter, llbc, module, ROOT / "bindings.json"])
        run(["rustc", f"--edition={edition}", "-C", "overflow-checks=on", *flags,
             "tools/assertions_native.rs", "-o", native], env=rust_env)
        run(["node", "tools/assertions.mjs", native, module, mode, edition])

    # Change one property of a real Assert at a time. No output may be published.
    for edit, message in (
        ("condition", "assertion condition must be bool"),
        ("local", "assertion condition must be bool"),
        ("message", "assertion message must be a string local"),
        ("failure", "only explicit panicking assertions are supported"),
        ("check", "only explicit panicking assertions are supported"),
        ("target", "unsupported assertion panic target"),
        ("result", "unsupported assertion panic target"),
        ("safety", "unsupported assertion panic target"),
        ("dead", "assertion unwind with cleanup is outside the subset"),
        ("cleanup", "assertion unwind with cleanup is outside the subset"),
    ):
        source = json.loads((temp / "assertions-2024-on.llbc").read_text())
        functions = llbc_decls(source["translated"]["fun_decls"])
        fn, = (f for f in functions if f and llbc_path(f["item_meta"]["name"])[-1] == {"Ident": ["assert_below", 0]})
        site, = (s["kind"]["Assert"] for s in fn["body"]["Structured"]["body"]["statements"]
                 if "Assert" in s["kind"])
        call = site["assert"]["call"]
        target = functions[call["func"]["Regular"]["kind"]["Fun"]]
        if edit == "condition":
            site["assert"]["cond"]["Move"]["ty"] = fn["signature"]["inputs"][0]
        elif edit == "local":
            site["assert"]["cond"]["Move"]["kind"]["Local"] = 1
        elif edit == "message":
            call["args"][0]["Move"]["kind"]["Local"] = 1
        elif edit == "failure":
            site["on_failure"] = "UndefinedBehavior"
        elif edit == "check":
            site["assert"]["check_kind"] = "Overflow"
        elif edit == "target":
            llbc_path(target["item_meta"]["name"])[0]["Ident"][0] = "other"
        elif edit == "result":
            target["signature"]["output"] = fn["signature"]["output"]
        elif edit == "safety":
            call["safety"] = "Unsafe"
        elif edit == "dead":
            site["on_unwind"]["statements"].insert(0, {"kind": {"StorageDead": 1000000}})
        else:
            site["on_unwind"]["statements"].insert(0, {"kind": "Return"})
        verify_malformed_llbc(temp, f"assertion-{edit}", source, message)

    # The short-circuit literal message takes the standalone PanicFmt path.
    def panic_sites(block):
        for statement in block["statements"]:
            kind = statement["kind"]
            if "Panic" in kind:
                yield kind["Panic"]
            elif "Switch" in kind:
                for branch in kind["Switch"]["branches"]:
                    yield from panic_sites(branch)

    for edit, message in (
        ("owner", "literal panic requires the exact standard PanicFmt declaration"),
        ("output", "literal panic requires the exact standard PanicFmt declaration"),
        ("type", "literal panic requires the exact standard formatting arguments type"),
        ("local", "literal panic temporaries must each have exactly one checked use"),
        ("safety", "literal panic requires exactly typed local and call regions"),
        ("region", "literal panic requires exactly typed local and call regions"),
        ("cleanup", "literal panic refuses observable or unclassified unwind effects"),
    ):
        source = json.loads((temp / "assertions-2024-on.llbc").read_text())
        functions = llbc_decls(source["translated"]["fun_decls"])
        fn, = (f for f in functions if f and llbc_path(f["item_meta"]["name"])[-1] == {"Ident": ["debug_enabled", 0]})
        site = next(panic_sites(fn["body"]["Structured"]["body"]))
        call = site["call"]
        reference = call["func"]["Regular"]
        target = functions[reference["kind"]["Fun"]]
        operand = call["args"][0]["Move"]
        if edit == "owner":
            llbc_path(target["item_meta"]["name"])[0]["Ident"][0] = "other"
        elif edit == "output":
            target["signature"]["output"] = fn["signature"]["output"]
        elif edit == "type":
            args = source["translated"]["type_decls"][operand["ty"]["Untagged"]["Adt"]["id"]]["Ok"]
            args["item_meta"]["lang_item"] = None
        elif edit == "local":
            operand["kind"]["Local"] = 1
        elif edit == "safety":
            call["safety"] = "Unsafe"
        elif edit == "region":
            reference["generics"]["regions"] = []
        else:
            site["on_unwind"]["statements"].insert(0, {"kind": "Return"})
        verify_malformed_llbc(temp, f"panic-fmt-{edit}", source, message)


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
    run = partial(subprocess.run, cwd=ROOT, check=True, timeout=120)
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/const_items_native.rs", "-o", native], env=rust_env)
    run(["node", "tools/const_items.mjs", native, output])
    # Check the foreign owner, read and initializer independently on Charon output.
    original = output.with_suffix(".llbc").read_text()
    for edit in ("crate", "owner", "index", "read", "type", "initializer", "signature"):
        reads = []

        def collect_reads(node):
            if "Read" in node:
                reads.append(node["Read"])
            return node

        source = json.loads(original, object_hook=collect_reads)
        crate = source["translated"]
        limit, = (g for g in llbc_decls(crate["global_decls"]) if g and llbc_path(g["item_meta"]["name"])[-1] == {"Ident": ["MAX", 0]}
                  and g["ty"]["Untagged"]["Scalar"]["Integer"]["Unsigned"] == "U32")
        init = crate["fun_decls"][limit["value"]["Untagged"]["kind"]["Call"][0]["kind"]["Fun"]]["Ok"]
        read, = (ref for ref in reads if ref["kind"]["Global"]["id"] == limit["def_id"])
        if edit == "initializer":
            init["src"]["GlobalInitializer"]["id"] += 1
        elif edit == "signature":
            init["signature"]["is_unsafe"] = True
        elif edit == "read":
            read["kind"]["Global"]["generics"]["types"].append(limit["ty"])
        elif edit == "type":
            read["ty"]["Untagged"]["Scalar"]["Integer"]["Unsigned"] = "U8"
        else:
            # Mutate one indexed row to break the pairing, or both when
            # testing the receiver so a mismatch cannot mask the test.
            for item in ((init,) if edit == "index" else (limit, init)):
                path = llbc_path(item["item_meta"]["name"])
                if edit in ("crate", "index"):
                    path[0]["Ident"][0] = "other"
                else:
                    path[2]["Impl"]["Ty"]["skip_binder"]["Untagged"]["Scalar"]["Integer"]["Unsigned"] = "U16"
        verify_malformed_llbc(temp, f"wrong-constant-{edit}", source,
                              "invalid scalar const item")
    verify_rejection("const_array", "const item requires a scalar type", bundle, rust_env, temp)


@timed("byte slice emptiness")
def verify_byte_empty(bundle, rust_env, temp):
    output = emit_fixture("byte_empty", bundle, rust_env, temp)
    native = temp / "byte-empty-native"
    run = partial(subprocess.run, cwd=ROOT, check=True)
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/byte_empty_native.rs", "-o", native], env=rust_env)
    run(["node", "tools/byte_empty.mjs", native, output])
    verify_byte_predicates(ROOT, bundle, rust_env, temp, extract_fixture, verify_llbc_rejection)

    # Keep the method name and independently invalidate its owner, signature,
    # instantiation, borrow or result on actual Charon output.
    original = output.with_suffix(".llbc").read_text()
    declaration = "byte slice is_empty declaration mismatch"
    receiver = "byte slice is_empty requires a shared local receiver and bool result"
    for edit, diagnostic in {
        "owner": "scalar Core refuses generic calls",
        "binder": declaration,
        "generic": declaration,
        "lifetime": "byte slice intrinsic generic signature mismatch",
        "signature": declaration,
        "type": "byte slice intrinsic call metadata mismatch",
        "borrow": receiver,
        "result": receiver,
        "region": "invalid readonly byte method region",
    }.items():
        calls = []

        def collect_calls(node):
            if "call" in node:
                calls.append(node)
            return node

        source = json.loads(original, object_hook=collect_calls)
        call, = calls
        method = call["call"]["func"]["Regular"]
        decl = source["translated"]["fun_decls"][method["kind"]["Fun"]]["Ok"]
        path = llbc_path(decl["item_meta"]["name"])
        if edit == "owner":
            path[1]["Ident"][0] = "other"
        elif edit == "binder":
            path[2]["Impl"]["Ty"]["skip_binder"] = None
        elif edit == "generic":
            path[2]["Impl"]["Ty"]["params"]["types"].clear()
        elif edit == "lifetime":
            decl["generics"]["regions"].clear()
        elif edit == "signature":
            decl["signature"]["is_unsafe"] = True
        elif edit == "type":
            method["generics"]["types"][0]["Untagged"]["Scalar"]["Integer"]["Unsigned"] = "U32"
        elif edit == "borrow":
            call["call"]["args"][0]["Move"]["ty"]["Untagged"]["Ref"][2] = "Mut"
        elif edit == "region":
            method["generics"]["regions"][0]["Body"] = 4294967295
        else:
            call["dest"]["ty"]["Untagged"]["Scalar"] = "Char"
        verify_malformed_llbc(temp, f"wrong-byte-empty-{edit}", source, diagnostic)


@timed("range loops")
def verify_ranges(bundle, rust_env, temp):
    output = emit_fixture("ranges", bundle, rust_env, temp)
    native = temp / "ranges-native"
    run = partial(subprocess.run, cwd=ROOT, check=True, timeout=120)
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/ranges_native.rs", "-o", native], env=rust_env)
    run(["node", "tools/ranges.mjs", native, output])
    verify_shared_ranges(ROOT, bundle, rust_env, temp)


@timed("iterator loops and Option arms")
def verify_iterators(bundle, rust_env, temp):
    output = emit_fixture("iterators", bundle, rust_env, temp)
    native = temp / "iterators-native"
    run = partial(subprocess.run, cwd=ROOT, check=True, timeout=120)
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/iterators_native.rs", "-o", native], env=rust_env)
    # Check pointer-width-specific overflow against a separate wasm32 LLBC unit.
    wasm = extract_fixture("iterators_wasm", bundle, rust_env, temp, ROOT / "tools/iterators.rs",
                           rust_flags=("--target=wasm32-unknown-unknown",))
    bindings = temp / "iterators_wasm.json"
    bindings.write_text(json.dumps({"export_only": ["usize_mixed", "usize_sum"]}))
    wasm_output = wasm.with_suffix(".mjs")
    run([ROOT / "target/emitter/debug/llbc-emit-js", wasm, wasm_output, bindings])
    run(["node", "tools/iterators.mjs", native, output, wasm_output])
    verify_range_adapters(ROOT, rust_env, temp)
    verify_shared_slices(ROOT, rust_env, temp)


def _verify_collection_text(output, native, focused):
    """Replay one Core program per text family and isolate each malformed root."""
    texts = ["", "a", "aa", "ba", "abc", "é", "日本", "日本語", "😀", "😀x😀", "𝄞", ".*", "^a$", "$&"]
    # The public JavaScript module composes several independently checked
    # Core units. Batch inputs within each unit, preserving its export order.
    for roots in [["same", "different", "copies", "shout", "opens_with"], ["mentions"]]:
        cases = [(i, args) for i, name in enumerate(roots)
                 for args in product(texts, repeat=1 if name in {"copies", "shout"} else 2)]
        requests = "".join("\t".join([roots[i], *args]) + "\n" for i, args in cases)
        results = subprocess.check_output([native], input=requests, text=True, timeout=60).splitlines()
        _verify_core_cases(output, roots, [
            (i, " ".join("str:" + arg.encode().hex() for arg in args), json.loads(value))
            for (i, args), value in zip(cases, results, strict=True)
        ])

    originals = {}
    for root, edit in [
        ("same", "adapter"), ("same", "provider"), ("same", "loan"),
        ("different", "default"), ("different", "unwind"),
        ("copies", "clone"), ("copies", "drop"), ("copies", "move"),
        ("mentions", "pattern"), ("mentions", "reverse"), ("mentions", "copy"),
        ("shout", "closure"), ("shout", "cleanup"),
        ("opens_with", "constructor"), ("opens_with", "projection"),
    ]:
        if root not in originals:
            originals[root] = focused(root).read_bytes()
        source = json.loads(originals[root])
        unit = source["translated"]
        functions = llbc_decls(unit["fun_decls"])
        f, = (d for d in functions if d and llbc_path(d["item_meta"]["name"])[-1].get("Ident") == [root, 0])
        steps = [s["kind"] for s in f["body"]["Structured"]["body"]["statements"]]
        calls = [s["Call"] for s in steps if "Call" in s]
        assigns = [s["Assign"][1] for s in steps if "Assign" in s]
        targets = [c["call"]["func"]["Regular"] for c in calls]
        target = targets[-1]
        expected = {
            "clone": "invalid standard text method",
            "loan": "invalid text value, loan or move",
            "move": "invalid text value, loan or move",
            "unwind": "invalid text expression cleanup",
            "drop": "invalid text expression cleanup",
            "pattern": "expected the exact literal str pattern instantiation",
            "reverse": "expected the exact literal str pattern instantiation",
            "copy": "invalid str pattern Copy witness",
            "closure": "inconsistent closure call signature",
            "cleanup": "known empty Option requires exact conditional drop glue",
            "constructor": "expected an empty test and an owned text Option",
            "projection": "invalid owned text closure body",
        }.get(edit, "invalid standard string comparison")
        if edit in {"clone", "adapter", "default"}:
            if edit == "clone":
                target = targets[1]
            functions[target["kind"]["Fun"]]["signature"]["is_unsafe"] = True
        elif edit == "provider":
            witness = target["generics"]["trait_refs"][0]["skip_binder"]["Untagged"]["kind"]
            impl = unit["trait_impls"][witness["TraitImpl"]["id"]]["Ok"]
            functions[impl["methods"][0]["skip_binder"]["id"]]["signature"]["is_unsafe"] = True
        elif edit == "loan":
            assigns[0]["Ref"]["kind"] = "Mut"
        elif edit == "unwind":
            calls[-1]["on_unwind"]["statements"].pop(0)
        elif edit == "drop":
            drop = next(s["Drop"] for s in steps if "Drop" in s)
            drop["fn_ptr"]["kind"]["Fun"] = target["kind"]["Fun"]
        elif edit == "move":
            moved = next(a["Use"] for a in assigns if "Use" in a)
            calls[-1]["call"]["args"][0] = moved[0]
        elif edit in {"pattern", "reverse"}:
            target = target if edit == "reverse" else targets[0]
            target["generics"]["trait_refs"].pop()
        elif edit == "constructor":
            producer = functions[targets[0]["kind"]["Fun"]]
            branch, = (s["kind"]["Switch"] for s in producer["body"]["Structured"]["body"]["statements"]
                       if "Switch" in s["kind"])
            branch["data"]["fallback"] = 1
        elif edit == "cleanup":
            drop = calls[-1]["on_unwind"]["statements"][0]["kind"]["Drop"]
            drop["fn_ptr"]["kind"]["Fun"] = target["kind"]["Fun"]
        elif edit in {"closure", "projection"}:
            env = calls[1]["call"]["args"][1]["Move"]["ty"]["Untagged"]["Adt"]["id"]
            info = unit["type_decls"][env]["Ok"]["src"]["Closure"]["info"]
            body = functions[info["closure_body"]["id"]]
            if edit == "closure":
                body["signature"]["is_unsafe"] = True
            else:
                assignments = (s["kind"]["Assign"][1] for s in body["body"]["Structured"]["body"]["statements"]
                               if "Assign" in s["kind"])
                copy = next(a["Use"][0]["Copy"] for a in assignments if "Copy" in a.get("Use", [{}])[0])
                field = copy[0]["kind"]["Projection"][0]["kind"]["Projection"][1]["Field"]
                field[1] = 1
        else:
            copy = next(a["Use"][0]["Copy"] for a in assigns if "Copy" in a.get("Use", [{}])[0])
            copy[1]["Untagged"]["kind"]["TraitImpl"]["id"] = 0
        llbc = output.parent / f"{root}-{edit}.llbc"
        llbc.write_text(json.dumps(source, separators=(",", ":")))
        bindings = llbc.with_suffix(".json")
        bindings.write_text(json.dumps({"export_only": [root]}))
        verify_llbc_rejection(llbc, expected, bindings)


@timed("String and Vec at the boundary")
def verify_collections(bundle, rust_env, temp):
    output = emit_fixture("collections", bundle, rust_env, temp)
    native = temp / "collections-native"
    run = partial(subprocess.run, cwd=ROOT, check=True, timeout=120)
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/collections_native.rs", "-o", native], env=rust_env)
    run(["node", "tools/collections.mjs", native, output])
    emitter = ROOT / "target/emitter/debug/llbc-emit-js"

    def focused(*names, source="collections"):
        # Keep the full-module comparisons. Each malformed control needs
        # only the selected call graph. Check the unmodified graph first.
        llbc = extract_fixture(f"{source}-{names[0]}", bundle, rust_env, temp,
                               source=ROOT / f"tools/{source}.rs", start_from=names)
        selection = llbc.with_suffix(".json")
        selection.write_text(json.dumps({"export_only": names}))
        run([emitter, llbc, llbc.with_suffix(".mjs"), selection])
        return llbc

    verify_string_builders(ROOT, focused("byte_length", "greet", "two_lines"), verify_llbc_rejection)
    verify_word_observations(ROOT, rust_env, focused("indexed", "total", "weighted_slice"))
    verify_char_iteration(focused("without_spaces"), verify_llbc_rejection)
    verify_char_ascii(
        ROOT, rust_env, temp, partial(extract_fixture, bundle=bundle, rust_env=rust_env, temp=temp),
        verify_llbc_rejection,
    )
    verify_char_loops(
        ROOT, native,
        extract_fixture("char_loops", bundle, rust_env, temp),
        extract_fixture("char_loops-wasm", bundle, rust_env, temp,
                        source=ROOT / "tools/char_loops.rs",
                        rust_flags=("--target=wasm32-unknown-unknown",)),
        verify_llbc_rejection, focused,
    )
    _verify_collection_text(output, native, focused)
    verify_text_expressions(
        ROOT, rust_env, temp, partial(extract_fixture, bundle=bundle, rust_env=rust_env, temp=temp),
        _verify_core_cases, verify_malformed_llbc,
    )

    # A mutable borrow selects its slot before later arguments run. IndexMut
    # checks bounds even if the branch never uses the slot.
    source = temp / "mutable_slots.rs"
    fixtures = ROOT / "tools/cli_equivalence"
    source.write_text((fixtures / "mutable_slot.rs").read_text()
                      + (fixtures / "mutable_fields.rs").read_text())
    llbc = extract_fixture("mutable_slots", bundle, rust_env, temp, source=source)
    output = temp / "mutable_slots.mjs"
    compact = temp / "mutable_slots_compact.mjs"
    bindings = temp / "mutable_slots_compact.json"
    bindings.write_text('{"readable_locals": true, "compact_locals": true}')
    run([emitter, llbc, output, ROOT / "bindings.json"])
    run([emitter, llbc, compact, bindings])
    run(["node", "--input-type=module", "-e", """
        import assert from "node:assert/strict";
        import { pathToFileURL } from "node:url";
        for (const file of process.argv.slice(1)) {
            const { bump, rebound, append } = await import(pathToFileURL(file));
            const items = [7, 254];
            assert.equal(bump(items, 1, false), 0);
            assert.equal(bump(items, 1, true), 255);
            assert.throws(() => bump(items, 1, true), /^Error: Rust panic$/);
            assert.throws(() => bump(items, 2, false), /^Error: Rust panic$/);
            assert.throws(() => bump(items, 2, true), /^Error: Rust panic$/);
            assert.deepEqual(items, [7, 255]);
            assert.equal(rebound(1, 2), 703);
            assert.throws(() => rebound(1, 0xffffffff), /^Error: Rust panic$/);
            assert.equal(append("A", "B"), "Ax/B🦀");
        }
    """, output, compact])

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
    emitter = ROOT / "target/emitter/debug/llbc-emit-js"
    run([emitter, llbc, output, bindings])
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/text_maps_native.rs", "-o", native], env=rust_env)
    run(["node", "tools/text_maps.mjs", native, output])

    # The ordinary compiler selects the same closed map boundary from the
    # public signatures, including when mixed with scalar roots.
    automatic = temp / "map-auto.json"
    automatic.write_text('{"exports":{"known":"default"}}')
    mixed = temp / "map_mixed.rs"
    mixed.write_text((ROOT / "tools/text_maps.rs").read_text() + """
pub fn negate(b: bool) -> bool { !b }
pub fn known(key: &str, index: &BTreeMap<String, u32>) -> bool { index.contains_key(key) }
pub fn count(index: &BTreeMap<String, u32>) -> usize { index.len() }
pub fn twice(index: &mut BTreeMap<String, u32>, key: &str, a: u32, b: u32) -> Option<u32> {
    index.insert(key.to_owned(), a);
    index.insert(key.to_owned(), b)
}
""")
    extra = extract_fixture("map_mixed", bundle, rust_env, temp, mixed)
    run([emitter, extra, temp / "map_mixed.mjs", automatic])
    run(["node", "tools/text_maps.mjs", native, temp / "map_mixed.mjs", "--mixed"])
    declarations = temp / "text-map-types.mts"
    declarations.write_text("""import * as a from "./text_maps.mjs";
import * as b from "./map_mixed.mjs";
const map = a.definitions();
const old: null | { value: number } = a.replace(map, "x", 1);
const n: number = b.count(b.definitions());
const found: boolean = b.default("x", b.definitions());
// @ts-expect-error tokens from a separate module carry a different brand
b.default("x", map);
// @ts-expect-error callers cannot forge a token with a native JS Map
a.definition_slot(new Map(), "x", true);
// @ts-expect-error insertion requires a numeric value
a.replace(map, "x", false);
""")
    run(["node", "node_modules/typescript/bin/tsc", "--noEmit", "--strict",
         "--lib", "es2024", "--module", "NodeNext", declarations])
    # Mutate genuine Charon metadata while keeping each method name intact.
    original = llbc.read_bytes()
    for edit in ("signature", "allocator", "order", "cleanup", "method", "region", "loan", "metadata", "alias"):
        document = json.loads(original)
        functions = llbc_decls(document["translated"]["fun_decls"])
        replace, = (d for d in functions if d and llbc_path(d["item_meta"]["name"])[-1].get("Ident") == ["replace", 0])
        steps = [s["kind"] for s in replace["body"]["Structured"]["body"]["statements"]]
        insert, = (s["Call"] for s in steps if "Call" in s and len(s["Call"]["call"]["args"]) == 3)
        target = insert["call"]["func"]["Regular"]
        diagnostic = "invalid BTreeMap method or generic arguments"
        if edit == "signature":
            functions[target["kind"]["Fun"]]["signature"]["is_unsafe"] = True
        elif edit == "method":
            functions[target["kind"]["Fun"]]["item_meta"]["diagnostic_item"] = "btreemap_contains_key"
        elif edit == "region":
            replace["signature"]["inputs"][0]["Untagged"]["Ref"][0]["Var"]["Free"] = 50
            diagnostic = "invalid standard text map root"
        elif edit == "allocator":
            target["generics"]["types"][2] = target["generics"]["types"][0]
        elif edit == "order":
            references = target["generics"]["trait_refs"]
            references[1] = references[0]
        elif edit == "cleanup":
            insert["on_unwind"]["statements"][0]["kind"]["Drop"]["kind"] = "Unconditional"
        else:
            loan, = (s["Assign"][1]["Ref"] for s in steps
                     if "Assign" in s and s["Assign"][1].get("Ref", {}).get("kind") == "TwoPhaseMut")
            if edit == "loan":
                loan["kind"] = "Shared"
            elif edit == "metadata":
                loan["ptr_metadata"]["Extra"] = "unexpected"
            else:
                # Move the original receiver instead of the live mutable loan.
                insert["call"]["args"][0]["Move"] = loan["place"]["kind"]["Projection"][0]
            diagnostic = "unsupported text map instruction or borrow"
        bad = temp / f"text-map-{edit}.llbc"
        bad.write_text(json.dumps(document))
        verify_llbc_rejection(bad, diagnostic, bindings)
    for name, diagnostic in [
        ("text_map_order", 'foreign Rust call "first_key_value"'),
        ("text_map_value", "unsupported: unsupported owned record"),
        ("text_map_owned_input", "public map parameters must be borrowed"),
        ("text_map_alias", "only one borrowed opaque map is allowed"),
    ]:
        verify_rejection(name, diagnostic, bundle, rust_env, temp, bindings=bindings)


def _verify_core_cases(output, roots, cases):
    """Batch the same native cases through independent reference execution."""
    manifest = output.with_name(f"{output.stem}-{roots[0]}.roots.json")
    manifest.write_text(json.dumps({
        "roots": roots, "boundary": "checked_rust_scalars",
        "exports": [{"function": i, "name": name} for i, name in enumerate(roots)],
    }))
    requests = "".join(f"{i} {args}\n" for i, args, _ in cases)
    result = subprocess.check_output(
        [ROOT / "target/emitter/debug/scalar-unit-check", "llbc", output.with_suffix(".llbc"), manifest],
        input=requests, text=True, timeout=60,
    )
    if result.splitlines() != [json.dumps(expected, ensure_ascii=False) for _, _, expected in cases]:
        raise AssertionError(f"{output.stem} disagrees with Core")


def _verify_decimal_refusals(output, root, diagnostic):
    original = output.with_suffix(".llbc").read_bytes()
    edits = ["method", "provider", "trait", "borrow", "unwind"]
    if root == "parse_u32":
        edits.extend(["fallback", "destructor"])
    for edit in edits:
        source = json.loads(original)
        unit = source["translated"]
        functions = llbc_decls(unit["fun_decls"])
        f, = (d for d in functions if d and llbc_path(d["item_meta"]["name"])[-1].get("Ident") == [root, 0])
        steps = [s["kind"] for s in f["body"]["Structured"]["body"]["statements"]]
        calls = [s["Call"] for s in steps if "Call" in s]
        assigns = [s["Assign"] for s in steps if "Assign" in s]
        target = calls[0]["call"]["func"]["Regular"]
        witness = target["generics"]["trait_refs"][0]["skip_binder"]["Untagged"]
        impl = unit["trait_impls"][witness["kind"]["TraitImpl"]["id"]]["Ok"]
        expected = diagnostic
        if edit == "method":
            functions[target["kind"]["Fun"]]["signature"]["is_unsafe"] = True
        elif edit == "provider":
            functions[impl["methods"][0]["skip_binder"]["id"]]["signature"]["is_unsafe"] = True
        elif edit == "trait":
            impl["is_negative"] = True
            expected = "expected a closed i32 or u32 decimal conversion"
        elif edit == "borrow":
            assigns[0][1]["Ref"]["kind"] = "Mut"
        elif edit == "unwind":
            calls[0]["on_unwind"]["statements"][-1]["kind"] = "Return"
            expected = "expected a closed i32 or u32 decimal conversion"
        elif edit == "fallback":
            assigns[1][1]["Use"][0]["Copy"][0]["kind"]["Local"] = 0
        else:
            refs = calls[1]["call"]["func"]["Regular"]["generics"]["trait_refs"]
            refs[0]["skip_binder"]["Untagged"]["kind"]["BuiltinOrAuto"]["builtin_data"] = "Drop"
        verify_malformed_llbc(output.parent, f"{root}-{edit}", source, expected)


@timed("integer to_string")
def verify_integer_to_string(bundle, rust_env, temp):
    output = emit_fixture("integer_to_string", bundle, rust_env, temp)
    native = temp / "integer-to-string-native"
    subprocess.run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
                    "tools/integer_to_string_native.rs", "-o", native], cwd=ROOT, check=True, env=rust_env)
    cases = subprocess.check_output([native], text=True)
    roots = ["signed_decimal", "unsigned_decimal"]
    _verify_core_cases(output, roots, [
        (roots.index(name), number, expected)
        for name, number, expected in (line.split() for line in cases.splitlines())
    ])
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
        for (const input of [null, "1", 1n, 1.5, NaN, Infinity, {valueOf(){throw 42;}}]) {
          assert.throws(() => api.signed_decimal(input), RangeError);
          assert.throws(() => api.unsigned_decimal(input), RangeError);
        }
    """, output], input=cases, text=True, check=True)
    _verify_decimal_refusals(output, "signed_decimal", "expected standard i32 or u32 ToString")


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
    aliases = temp / "sort_aliases.mjs"
    bindings = temp / "sort_aliases.json"
    bindings.write_text(json.dumps({"exports": {"sorted": "default", "sorted_signed": "class"}}))
    run([ROOT / "target/emitter/debug/llbc-emit-js", output.with_suffix(".llbc"), aliases, bindings])
    consumer = temp / "sort_consumer.mts"
    consumer.write_text("""
        import sorted, { class as signed } from "./sort_aliases.mjs";
        const unsignedResult: number[] = sorted([2, 1]);
        const signedResult: number[] = signed([2, -1]);
        // @ts-expect-error The default export requires a vector.
        sorted();
        // @ts-expect-error The named alias preserves the element type.
        signed(["1"]);
    """)
    run(["node", "node_modules/typescript/bin/tsc", "--noEmit", "--strict", "--module", "NodeNext", consumer])
    run(["node", "--input-type=module", "-e", """
        import assert from "node:assert/strict";
        import { readFileSync } from "node:fs";
        import { pathToFileURL } from "node:url";
        const js = await import(pathToFileURL(process.argv[1]));
        const renamed = await import(pathToFileURL(process.argv[2]));
        assert.deepEqual(Object.keys(renamed), ["class", "default"]);
        for (const [name, values, expected] of JSON.parse(readFileSync(0, "utf8"))) {
            const copy = [...values];
            assert.deepEqual(js[name](values), expected);
            assert.deepEqual(values, expected);
            assert.deepEqual(renamed[name === "sorted" ? "default" : "class"](copy), expected);
            assert.deepEqual(copy, expected);
        }
    """, output, aliases], input=json.dumps([[*case, json.loads(row)] for case, row in zip(cases, expected)]))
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
    run = partial(subprocess.run, cwd=ROOT, check=True, timeout=120)
    # Both CLI configurations must preserve capture order and the checked ABI.
    compact = temp / "closures-compact.mjs"
    bindings = temp / "closures-compact.json"
    bindings.write_text('{"readable_locals": true, "compact_locals": true}')
    run([ROOT / "target/emitter/debug/llbc-emit-js", output.with_suffix(".llbc"), compact, bindings])
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/closures_native.rs", "-o", native], env=rust_env)
    run(["node", "tools/closures.mjs", native, output, compact])


@timed("unwrap, expect and unwrap_or")
def verify_unwrap(bundle, rust_env, temp):
    output = emit_fixture("unwrap", bundle, rust_env, temp)
    native = temp / "unwrap-native"
    run = partial(subprocess.run, cwd=ROOT, check=True)
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/unwrap_native.rs", "-o", native], env=rust_env)
    run(["node", "tools/unwrap.mjs", native, output])
    # Keep each call's name intact while invalidating a different part of
    # its inherent method, substitution, or trait implementation witness.
    for edit, caller in [
        ("owner", "half_unwrap"), ("signature", "half_expect"),
        ("region", "half_expect"), ("destruct", "half_or"),
        ("type", "checked"), ("debug", "parse_unwrap"),
        ("clause", "parse_or"),
    ]:
        source = json.loads(output.with_suffix(".llbc").read_text())
        crate = source["translated"]
        functions = llbc_decls(crate["fun_decls"])
        public, = (f for f in functions if f and llbc_path(f["item_meta"]["name"])[-1] == {"Ident": [caller, 0]})
        body = public["body"]["Structured"]
        target, = (target for statement in body["body"]["statements"]
                   if "Call" in statement["kind"]
                   for target in [statement["kind"]["Call"]["call"]["func"]["Regular"]]
                   if target["generics"]["types"])
        method = functions[target["kind"]["Fun"]]
        if edit == "owner":
            method["src"]["InherentImpl"]["self_ty"]["Untagged"]["Adt"]["id"] += 1
        elif edit == "signature":
            method["signature"]["inputs"][1]["Untagged"]["Ref"][2] = "Mut"
        elif edit == "region":
            target["generics"]["regions"][0]["Body"] = body["bound_body_regions"]
        elif edit == "type":
            target["generics"]["types"][0] = {"Untagged": {"Scalar": "Bool"}}
        elif edit == "clause":
            method["generics"]["trait_clauses"][1]["clause_id"] = 0
        else:
            kind = target["generics"]["trait_refs"][0]["skip_binder"]["Untagged"]["kind"]
            if edit == "debug":
                crate["trait_impls"][kind["TraitImpl"]["id"]]["Ok"]["is_unsafe"] = True
            else:
                kind["BuiltinOrAuto"]["builtin_data"] = "Unknown"
        verify_malformed_llbc(temp, f"unwrap-{edit}", source,
                              "invalid standard Option or Result extraction")


@timed("u32 Ord methods")
def verify_ord_methods(bundle, rust_env, temp):
    output = emit_fixture("ord_methods", bundle, rust_env, temp)
    emitter = ROOT / "target/emitter/debug/llbc-emit-js"
    run = partial(subprocess.run, cwd=ROOT, check=True, timeout=120)
    compact = temp / "ord-methods-compact.mjs"
    bindings = temp / "ord-methods-compact.json"
    # Public aliases must not shadow built-ins or the private helpers.
    bindings.write_text(json.dumps({
        "readable_locals": True, "compact_locals": True,
        "exports": {"min_u32": "Math", "max_u32": "max", "clamp_u32": "Error"},
    }))
    run([emitter, output.with_suffix(".llbc"), compact, bindings])
    native = temp / "ord-methods-native"
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/ord_methods_native.rs", "-o", native], env=rust_env)
    run(["node", "tools/ord_methods.mjs", native, output, compact])

    # Keep the name and arity but break one identity link at a time.
    for edit in ("trait", "method", "impl", "owner", "signature"):
        source = json.loads(output.with_suffix(".llbc").read_text())
        crate = source["translated"]
        minimum, = (f for f in llbc_decls(crate["fun_decls"]) if f and llbc_path(f["item_meta"]["name"])[-1] == {"Ident": ["min", 0]}
                    and "TraitImpl" in f["src"])
        target = minimum["src"]["TraitImpl"]
        trait = crate["trait_decls"][target["trait_ref"]["id"]]["Ok"]
        impl = crate["trait_impls"][target["impl_ref"]["id"]]["Ok"]
        if edit == "trait":
            llbc_path(trait["item_meta"]["name"])[-1]["Ident"][0] = "Other"
        elif edit == "method":
            trait["methods"][target["item_id"]]["skip_binder"]["name"] = "max"
        elif edit == "impl":
            impl["methods"][target["item_id"]]["skip_binder"]["id"] += 1
        elif edit == "owner":
            llbc_path(impl["item_meta"]["name"])[0]["Ident"][0] = "other"
        else:
            minimum["signature"]["output"]["Untagged"]["Scalar"]["Integer"]["Unsigned"] = "U8"
        diagnostic = ("invalid u32 Ord method signature or call"
                      if edit == "signature" else "invalid u32 Ord method identity")
        verify_malformed_llbc(temp, f"ord-methods-{edit}", source, diagnostic)


@timed("scalar Option predicates and copies")
def verify_option_predicates(bundle, rust_env, temp):
    output = emit_fixture("option_predicates", bundle, rust_env, temp)
    native = temp / "option-predicates-native"
    run = partial(subprocess.run, cwd=ROOT, check=True, timeout=120)
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/option_predicates_native.rs", "-o", native], env=rust_env)
    run(["node", "tools/option_predicates.mjs", native, output])
    # An unrelated method with the same name must not become a null test.
    for edit in ("impl", "signature", "payload"):
        source = json.loads(output.with_suffix(".llbc").read_text())
        functions = llbc_decls(source["translated"]["fun_decls"])
        method, = (f for f in functions if f and llbc_path(f["item_meta"]["name"])[-1] == {"Ident": ["is_some", 0]})
        if edit == "impl":
            llbc_path(method["item_meta"]["name"])[2]["Impl"]["Ty"]["skip_binder"]["Untagged"]["Adt"]["id"] += 1
        elif edit == "signature":
            method["signature"]["inputs"][0]["Untagged"]["Ref"][2] = "Mut"
        else:
            present, = (f for f in functions if f and llbc_path(f["item_meta"]["name"])[-1] == {"Ident": ["present", 0]})
            calls = (s["kind"]["Call"]["call"]["func"]["Regular"]
                     for s in present["body"]["Structured"]["body"]["statements"] if "Call" in s["kind"])
            target, = (call for call in calls if call["kind"]["Fun"] == method["def_id"])
            target["generics"]["types"][0] = {"Untagged": {"Scalar": "Bool"}}
        verify_malformed_llbc(temp, f"option-predicate-{edit}", source,
                              "invalid standard Option predicate")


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
    cases = []
    lines = iter(expected.splitlines())
    for text in texts:
        for fallback in (0, 17):
            unsigned, signed = map(int, next(lines).split())
            arg = f"str:{text.encode().hex()}"
            cases.extend([(0, f"{arg} {fallback}", unsigned), (1, f"{arg} {-fallback}", signed)])
    _verify_core_cases(output, ["parse_u32", "parse_i32"], cases)
    actual = run(["node", "--input-type=module", "-e", """
        import { pathToFileURL } from "node:url";
        import { readFileSync } from "node:fs";
        import assert from "node:assert/strict";
        const {parse_u32, parse_i32} = await import(pathToFileURL(process.argv[1]));
        for (const parse of [parse_u32, parse_i32]) {
          for (const text of [null, 1, new String("7"), String.fromCharCode(0xd800), {toString(){throw 42;}}]) {
            assert.throws(() => parse(text, 17), TypeError);
          }
          for (const fallback of [1n, "1", NaN, Infinity, 1.5, {valueOf(){throw 42;}}]) {
            assert.throws(() => parse("7", fallback), RangeError);
          }
        }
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
    _verify_decimal_refusals(output, "parse_u32", "expected str::parse::<i32/u32>().unwrap_or(integer)")
    unsupported = temp / "parse_bool.rs"
    unsupported.write_text('pub fn parse_bool(s: &str) -> bool { s.parse::<bool>().unwrap_or(false) }')
    verify_rejection("parse_bool", "expected a closed i32 or u32 decimal conversion",
                     bundle, rust_env, temp, source=unsupported)
    exposed = temp / "expose_parse_error.rs"
    exposed.write_text('pub fn expose(s: &str) -> Result<u32, std::num::ParseIntError> { s.parse() }')
    verify_rejection("expose_parse_error", "expected an exact conditional text Result",
                     bundle, rust_env, temp, source=exposed)


@timed("Result and ?")
def verify_result_try(bundle, rust_env, temp):
    output = emit_fixture("result_try", bundle, rust_env, temp)
    native = temp / "result-try-native"
    run = partial(subprocess.run, cwd=ROOT, check=True)
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/result_try_native.rs", "-o", native], env=rust_env)
    run(["node", "tools/result_try.mjs", native, output])


def check_differential_calls(report, fixture, names, inputs):
    """Check the calls made for each expected hand-written Rust export."""
    counts = Counter(case["fn"] for case in report["cases"])
    if set(report["exports"]) != set(names) or counts != dict.fromkeys(names, inputs):
        raise ValueError(f"incomplete differential calls for {fixture}: {counts}")


@timed("random crates against native Rust")
def verify_differential(bundle, rust_env, temp):
    """Random crates in the supported subset, run natively and as emitted JS (tools/rust_js_differential.mjs).

    The proofs relate emitted JS to the Lean/Aeneas models; this checks the models against rustc.
    """
    run = partial(subprocess.run, cwd=ROOT, check=True, env=rust_env)
    common = ["node", "tools/rust_js_differential.mjs", "--aeneas", bundle,
              "--emitter", ROOT / "target/emitter/debug/llbc-emit-js"]
    # A partial inventory can agree on every call it makes. Check the
    # expected public names independently of the driver's Charon reader.
    expected = {
        "assertions": ("assert_below", "debug_enabled", "unreachable_code"),
        "closure_scalars": ("show", "capture"),
        "function_id_64": ("many", "halve"),
        "mixed_records": ("increment", "update", "sum_even", "narrow", "high",
                          "shifted", "to_byte", "to_word", "signed_zero"),
    }
    # Exercise debug_assert! through Charon's Cargo dev profile and the
    # optimized native driver as well as the separate rustc-mode checks.
    fixtures = [ROOT / "tools/assertions.rs", *sorted((ROOT / "tools/fixtures/differential").glob("*.rs"))]
    if len(fixtures) != len(expected) or {fixture.stem for fixture in fixtures} != expected.keys():
        raise ValueError("differential Rust fixture inventory changed")
    inputs = 24
    for fixture in fixtures:
        work = temp / fixture.stem.replace("_", "-")
        run([*common, "--crate", fixture, "--inputs", str(inputs), "--keep", work])
        directory = work / "crate-default"
        report = json.loads((directory / "cases.json").read_text())
        check_differential_calls(report, fixture.name, expected[fixture.stem], inputs)
        if fixture.stem == "assertions" and not any(
                case["fn"] == "debug_enabled" and case["args"][1] is False for case in report["cases"]):
            raise ValueError("differential calls missed a failing debug assertion")
        if fixture.stem == "mixed_records":
            verify_procedures.verify(directory, verify_llbc_rejection)
    run([*common, "--seed", "1", "--programs", "40"])
    # Nested loop in an FnMut argument. Its closure already borrows a local.
    run([*common, "--seed", "104", "--programs", "1"])
    # A loop accumulator used to shadow an outer u8 parameter at u32 or i32.
    for seed in ("334", "495"):
        run([*common, "--seed", seed, "--programs", "1"])
    # Fixed u32/bool profile with required shared admissions and exact refusals by seed.
    run([*common, "--shared-ci"])


@timed("generics")
def verify_generics(bundle, rust_env, temp):
    output = emit_fixture("generics", bundle, rust_env, temp)
    native = temp / "generics-native"
    run = partial(subprocess.run, cwd=ROOT, check=True, timeout=120)
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/generics_native.rs", "-o", native], env=rust_env)
    run(["node", "tools/generics.mjs", native, output])
    verify_shared_numeric(output, native, temp)
    run(["node", "tools/verify_shared_generics.mjs", ROOT / "target/emitter/debug/scalar-unit-emit",
         ROOT / "target/emitter/debug/scalar-unit-check", temp / "generics.llbc", native, output])
    # A single-root extraction retains the trait default alongside its only
    # selected implementation, which overrides it. Verify dispatch and linkage.
    isolated = temp / "rect_total.llbc"
    run([bundle / "charon", "rustc", "--preset=aeneas", "--sysroot=default",
         "--no-dedup-serialized-ast", "--start-from=crate::rect_total", f"--dest-file={isolated}",
         "--", "--crate-type=lib", "--edition=2024", "-C", "overflow-checks=on",
         "tools/generics.rs"], env=rust_env)
    module = isolated.with_suffix(".mjs")
    run([ROOT / "target/emitter/debug/llbc-emit-js", isolated, module, ROOT / "bindings.json"])
    run(["node", "--input-type=module", "-e", """
        import assert from 'node:assert/strict';
        import { pathToFileURL } from 'node:url';
        const api = await import(pathToFileURL(process.argv[1]));
        assert.deepEqual(Object.keys(api), ['rect_total']);
        assert.equal(api.rect_total(2, 5), 8);
        assert.throws(() => api.rect_total(0xffffffff, 0), /^Error: Rust panic$/);
    """, module])
    source = json.loads(isolated.read_text())
    default, = (d for d in llbc_decls(source["translated"]["fun_decls"]) if d and "TraitDefault" in d["src"])
    default["src"]["TraitDefault"]["item_id"] += 1
    verify_malformed_llbc(temp, "wrong-overridden-default", source,
                          "overridden trait default does not match its slot")
    for name, diagnostic in [
        ("generic_export", "generic units require public monomorphic roots"),
        ("const_generic", "unsupported specialization parameters or const generics"),
        ("dyn_trait", "dyn Trait dispatch is outside scalar Core"),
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
        import { strictEqual, throws } from "node:assert";
        import { readFileSync } from "node:fs";
        import { pathToFileURL } from "node:url";
        const {format_label} = await import(pathToFileURL(process.argv[1]));
        const cases = readFileSync(0, "utf8").trimEnd().split("\n");
        strictEqual(cases.length, 144);
        for (const line of cases) {
            const [n, count, active, name, expected] = line.split("\t");
            strictEqual(format_label(+n, +count, active === "true", name), expected);
        }
        throws(() => format_label(-0, 1, true, "x"), RangeError);
        throws(() => format_label(1, -1, true, "x"), RangeError);
        throws(() => format_label(1, 1, 0, "x"), TypeError);
        throws(() => format_label(1, 1, true, String.fromCharCode(0xd800)), TypeError);
    """, output], input=cases, text=True)

    variants = temp / "display_variants.rs"
    variants.write_text("""
        pub fn adjacent(x: u32, y: u32) -> String { format!("{x}{y}") }
        pub fn reordered(x: i32, s: &str) -> String { format!("α {s}-{x}") }
    """)
    source = extract_fixture("display_variants", bundle, rust_env, temp, variants)
    module = source.with_suffix(".mjs")
    run([ROOT / "target/emitter/debug/llbc-emit-js", source, module, ROOT / "bindings.json"])
    run(["node", "--input-type=module", "-e", """
        import { strictEqual } from "node:assert";
        import { pathToFileURL } from "node:url";
        const {adjacent, reordered} = await import(pathToFileURL(process.argv[1]));
        strictEqual(adjacent(12, 34), "1234");
        strictEqual(reordered(-9, "🦀"), "α 🦀--9");
    """, module])

    template = "format! requires a UTF-8 template with plain Display placeholders"
    method = "expected standard format! declarations and Display implementations"
    malformed = "expected a closed format! of primitive parameters"
    for change, diagnostic in (
        ("opcode", template), ("utf8", template), ("arity", template),
        ("display", method), ("witness", malformed), ("move", malformed),
        ("unwind", "unexpected format! cleanup"),
    ):
        doc = json.loads(output.with_suffix(".llbc").read_text())
        functions = llbc_decls(doc["translated"]["fun_decls"])
        root, = (d for d in functions if d and llbc_path(d["item_meta"]["name"])[-1] == {"Ident":["format_label", 0]})
        steps = [s["kind"] for s in root["body"]["Structured"]["body"]["statements"]]
        calls = [s["Call"] for s in steps if "Call" in s]
        first = calls[0]["call"]["func"]["Regular"]
        if change in {"opcode", "utf8", "arity"}:
            literals, = (s["Assign"][1]["Aggregate"][1] for s in steps
                         if "Assign" in s and "Aggregate" in s["Assign"][1]
                         and "Const" in s["Assign"][1]["Aggregate"][1][0])
            index, value = {"opcode": (0, "195"), "utf8": (2, "255"), "arity": (-1, "192")}[change]
            literals[index]["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"][1] = value
        elif change == "display":
            functions[first["kind"]["Fun"]]["item_meta"]["is_local"] = True
        elif change == "witness":
            first["generics"]["trait_refs"] = []
        elif change == "move":
            calls[1]["call"]["args"] = calls[0]["call"]["args"]
        elif change == "unwind":
            calls[-1]["on_unwind"]["statements"][0]["kind"]["Drop"]["kind"] = "Normal"
        verify_malformed_llbc(temp, f"display_{change}", doc, diagnostic)


def verify_default_export_names(bundle, rust_env, temp):
    """Keep raw Rust names, JS export aliases and TypeScript signatures in sync."""
    source = temp / "default_names.rs"
    source.write_text("""
        #![allow(non_snake_case)]
        pub fn r#default(r#this: u32, r#class: u32) -> bool { r#this == r#class }
        pub fn renamed(arguments: bool, eval: bool) -> bool { arguments != eval }
        pub fn mixed(v2: u32, text: &str) -> u32 { if text.is_empty() { 0 } else { v2 } }
        fn helper_u8(x: u32) -> u32 { x }
        pub fn byte(rust_helper: u8, rust_helper_u8: u32) -> u32 {
            helper_u8(rust_helper as u32 + rust_helper_u8)
        }
        pub fn repeated(Array: u32, Math: u32) -> Vec<u32> { vec![Math.wrapping_mul(Array); 2] }
        pub fn numbers(Number: &[i32], Object: u32) -> u32 { Number.len() as u32 + Object }
        pub fn chars(String: &str, TypeError: bool) -> String {
            let mut s = String::new();
            if TypeError { for c in String.chars() { s.push(c); } }
            s
        }
    """)
    llbc = extract_fixture("default_names", bundle, rust_env, temp, source)
    emitter = ROOT / "target/emitter/debug/llbc-emit-js"
    run = partial(subprocess.run, cwd=ROOT, check=True, timeout=120)
    bindings = temp / "default_names.json"
    types = temp / "default_names.mts"
    checks = []
    modules = []
    for name in ["plain", "readable", "compact"]:
        output = temp / f"names_{name}.mjs"
        bindings.write_text(json.dumps({"exports": {"renamed": "class"}, "readable_locals": name != "plain",
                                        "compact_locals": name == "compact"}))
        run([emitter, llbc, output, bindings])
        modules.append(output)
        checks.append(f"""
            import {name}Default, * as {name} from "./{output.name}";
            const {name}Equal: boolean = {name}Default(1, 1);
            const {name}Different: boolean = {name}.class(false, true);
            const {name}Mixed: number = {name}.mixed(7, "x");
            // @ts-expect-error The first argument is a number, never a TypeScript this parameter.
            {name}.default(1);
            // @ts-expect-error Renaming must preserve the argument types.
            {name}.class(false, 0);
        """)

    # A callable `then` breaks dynamic import. It may remain an internal Rust
    # callee or be exported under a safe name. Keep a private ID between roots.
    fixture = temp / "report_names.rs"
    fixture.write_text("""
        pub fn then() -> u32 { 7 }
        fn hidden(n: u32) -> u32 { n }
        pub fn pick(first: bool, a: u32, b: u32) -> u32 {
            if first { hidden(a) } else if b == 0 { then() } else { hidden(b) }
        }
    """)
    report_llbc = extract_fixture("report_names", bundle, rust_env, temp, fixture)
    decls = llbc_decls(json.loads(report_llbc.read_bytes())["translated"]["fun_decls"])
    ids = {llbc_path(d["item_meta"]["name"])[-1]["Ident"][0]: i for i, d in enumerate(decls)
           if d and d["item_meta"]["is_local"]}
    alias = {"exports": {"then": "ready"}}
    filtered = {"export_only": ["pick"]}
    for profile, config, arities in [("aliased", alias, {"ready": 0, "pick": 3}),
                                      ("filtered", filtered, {"pick": 3})]:
        bindings.write_text(json.dumps(config))
        inventory = [[ids["pick"], "pick", "pick"]]
        if profile == "aliased":
            inventory.append([ids["then"], "then", "ready"])
        for kind, expected in [("inventory", sorted(inventory)), ("arities", arities)]:
            output = temp / f"names_{profile}_{kind}.mjs"
            report = output.with_suffix(".json")
            run([emitter, report_llbc, output, bindings, f"--export-{kind}", report])
            actual = json.loads(report.read_bytes())
            if actual != expected or (kind == "arities" and any(type(n) is not int for n in actual.values())):
                raise SystemExit(f"Wrong {profile} export {kind}: {actual!r}")
        for suffix in ["mjs", "d.mts"]:
            if ((temp / f"names_{profile}_arities.{suffix}").read_bytes() !=
                    (temp / f"names_{profile}_inventory.{suffix}").read_bytes()):
                raise SystemExit(f"Requesting a different report changed {profile} {suffix}")
    checks.append("""
        import * as aliased from "./names_aliased_arities.mjs";
        import * as filtered from "./names_filtered_arities.mjs";
        const value: number = filtered.pick(false, aliased.ready(), 0);
        // @ts-expect-error The original unsafe name is absent.
        aliased.then();
        // @ts-expect-error An internal callee does not become public.
        filtered.then();
        // @ts-expect-error The alias takes no arguments.
        aliased.ready(1);
    """)
    types.write_text("\n".join(checks))
    run(["node", "node_modules/typescript/bin/tsc", "--noEmit", "--strict", "--module", "NodeNext", types])
    run(["node", "--input-type=module", "-e", """
        import assert from "node:assert/strict";
        import { pathToFileURL } from "node:url";
        import { readFileSync } from "node:fs";
        const reference = await import(pathToFileURL(process.argv[1]));
        for (const name of ["aliased", "filtered"]) {
            const base = new URL("./names_" + name + "_arities", pathToFileURL(process.argv[1]));
            const api = await import(base + ".mjs");
            const lengths = Object.fromEntries(Object.entries(api).map(([key, fn]) => [key, fn.length]));
            assert.deepEqual(lengths, JSON.parse(readFileSync(new URL(base + ".json"), "utf8")));
            if (name === "aliased") assert.equal(api.ready(), 7);
            assert.equal(api.pick(false, 9, 0), 7);
            assert.equal(api.pick(true, 9, 0), 9);
        }
        for (const path of process.argv.slice(2)) {
            const api = await import(pathToFileURL(path));
            assert.deepEqual(Object.keys(api), ["byte", "chars", "class", "default", "mixed", "numbers", "repeated"]);
            for (const x of [0, 1, 0xffffffff]) {
                assert.equal(api.default(x, 1), reference.equal_u32(x, 1));
                assert.equal(api.class(!x, false), reference.different_bool(!x, false));
            }
            assert.equal(api.mixed(7, "x"), 7);
            assert.throws(() => api.class(false, 0), TypeError);
            assert.equal(api.byte(255, 3), 258);
            assert.throws(() => api.byte(256, 3), RangeError);
            assert.deepEqual(api.repeated(0xffffffff, 2), [0xfffffffe, 0xfffffffe]);
            assert.equal(api.numbers([1, -2], 3), 5);
            assert.throws(() => api.numbers([-0], 3), TypeError);
            assert.equal(api.chars("a🦀", true), "a🦀");
            assert.throws(() => api.chars(false, true), {name: "TypeError", message: "Invalid Rust value"});
        }
    """, temp / "branching.mjs", *modules])

    # Neither semantic rejection nor an output collision may publish part of
    # the module/declaration/report triple, or truncate an existing file.
    dest = temp / "names_refused"
    dest.mkdir()
    output, declaration, report = (dest / f"module.{ext}" for ext in ["mjs", "d.mts", "json"])
    command = [emitter, report_llbc, output, bindings]
    # Isolate accidental literal filenames such as "--selected-roots".
    attempt = partial(subprocess.run, cwd=dest, text=True, capture_output=True, timeout=10)
    for config, diagnostic in [
        ({}, "unsafe then export for dynamic import"),
        ({"export_only": ["pick"], "exports": {"pick": "then"}}, "unsafe then export for dynamic import"),
        ({"exports": {"then": "pick"}}, "invalid or duplicate JS export"),
        ({"export_only": ["hidden"]}, "missing public selection"),
        ({"export_only": ["pick", "pick"]}, "empty or duplicate export_only selection"),
    ]:
        bindings.write_text(json.dumps(config))
        result = attempt([*command, "--export-inventory", report])
        require_rejection(result, "default export names", diagnostic=diagnostic)
        if any(dest.iterdir()):
            raise SystemExit(f"Refused export selection left outputs for {config}")
    bindings.write_text(json.dumps(filtered))
    for flags in [
        ["--export-inventory"],
        ["--export-arities", ""],
        ["--export-inventory", "--export-arities"],
        ["--export-arities", "--selected-roots"],
        ["--export-arities", report, "--export-inventory", report],
    ]:
        result = attempt([*command, *flags])
        require_rejection(result, "default report arguments", diagnostic="usage: llbc-emit-js")
        if any(dest.iterdir()):
            raise SystemExit("Invalid report arguments left outputs")
    for existing, requested in [
        (output, report), (declaration, report), (report, report),
        (None, output), (None, declaration), (None, dest / "missing" / "report.json"),
    ]:
        if existing:
            existing.write_bytes(b"preserve")
        result = attempt([*command, "--export-arities", requested])
        path = existing or requested
        if (result.returncode != 1 or result.stdout or
                not result.stderr.startswith(f"LLBC emission failed: {path}: ")):
            raise SystemExit(f"Expected a publication error for {path}, got {result!r}")
        if set(dest.iterdir()) != ({existing} if existing else set()) or (existing and existing.read_bytes() != b"preserve"):
            raise SystemExit(f"Export report publication clobbered or leaked files at {path}")
        if existing:
            existing.unlink()

    # Cleaning the JS and declarations can leave a previous build's report.
    # The direct compiler cannot retire it on behalf of the crate wrapper.
    evidence = output.with_suffix(".certified")
    evidence.mkdir()
    old_report = evidence / "report.json"
    previous = json.dumps({"module_sha256": hashlib.sha256(modules[0].read_bytes()).hexdigest()})
    old_report.write_text(previous)
    # Paired jobs require distinct roots and cannot use export_only.
    shared_bindings = temp / "shared_names.json"
    shared_bindings.write_text(json.dumps(alias))
    shared = [emitter, "--shared", report_llbc, output, shared_bindings]
    other = dest / "other.mjs"
    branch = temp / "branching.llbc"
    for request in [
        command,
        [*command, "--export-inventory", report],
        shared,
        [*shared, "--with", branch, other],
        [emitter, "--shared", branch, other, shared_bindings, "--with", report_llbc, output],
    ]:
        result = attempt(request)
        require_rejection(result, "stale certification output",
                          diagnostic=f"existing certification output {evidence}")
        if set(dest.rglob("*")) != {evidence, old_report} or old_report.read_text() != previous:
            raise SystemExit(f"Compilation published files or changed previous evidence for {request}")
    fresh = dest / "fresh.mjs"
    run([emitter, report_llbc, fresh, bindings])
    if (fresh.read_bytes() != (temp / "names_filtered_inventory.mjs").read_bytes()
            or old_report.read_text() != previous):
        raise SystemExit("Fresh output or neighbouring evidence changed unexpectedly")
    paired = dest / "paired.mjs"
    run([emitter, "--shared", branch, other, shared_bindings, "--with", report_llbc, paired])
    if (not all(path.is_file() for module in (other, paired)
                for path in (module, module.with_suffix(".d.mts")))
            or old_report.read_text() != previous):
        raise SystemExit("Fresh paired output incomplete or neighbouring evidence changed")


@timed("branching")
def verify_branching(bundle, rust_env, temp):
    output = emit_fixture("branching", bundle, rust_env, temp)
    native = temp / "branching-native"
    run = partial(subprocess.run, cwd=ROOT, check=True)
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/branching_native.rs", "-o", native], env=rust_env)
    run(["node", "tools/branching.mjs", native, output])
    verify_default_export_names(bundle, rust_env, temp)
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
    native = temp / "scanner-native"
    run = partial(subprocess.run, cwd=ROOT, check=True)
    primary = ROOT / "target/emitter/debug/llbc-emit-js"
    compact = ROOT / "target/compact-scanner/debug/llbc-emit-js"
    legacy = ROOT / "target/emitter/debug/llbc-emit-js-legacy-reference"
    oracle = ROOT / "target/legacy-reference/dist/scanner.mjs"
    installed = ROOT / "dist/scanner.mjs"
    stage_scalar_runtimes(temp)
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/scanner_native.rs", "-o", native], env=rust_env)
    readable = temp / "readable-bindings.json"
    readable.write_text('{"readable_locals": true}')
    profiles = [("default", ROOT / "bindings.json"), ("readable", readable)]
    scanners = []
    for label, emitter in (("shared", primary), ("legacy", legacy)):
        for mode, bindings in profiles:
            output = temp / f"scanner-{label}-{mode}.mjs"
            run([emitter, llbc, output, bindings])
            scanners.append(output)
    # The packaged compact CLI must reproduce the installed scalar-unit pair.
    cli = temp / "scanner-compact.mjs"
    run([compact, llbc, cli, ROOT / "scanner-bindings.json"])
    for suffix in (".mjs", ".d.mts"):
        if cli.with_suffix(suffix).read_bytes() != installed.with_suffix(suffix).read_bytes():
            raise SystemExit(f"Installed scanner{suffix} differs from the compact CLI")
    run(["node", "tools/scanner.mjs", native, installed, oracle, *scanners,
         ROOT / "dist/scalar.mjs", ROOT / "dist/scalar-add.mjs"])
    # Keep the ordinary shared profile's certificate and getter comparisons
    # against the saved add-only scanner, which imports its own scalar runtime.
    unit = temp / "scanner-unit-llbc.mjs"
    manifest = ROOT / "scanner-scalar-unit.json"
    run([ROOT / "target/emitter/debug/scalar-unit-emit", "llbc", llbc, manifest, unit])
    run_scanner_unit_stage(native, unit, oracle, ROOT / "target/emitter/debug/scalar-unit-check",
                           llbc, manifest, ROOT / "target/scanner-unit-llbc", run)
    run(["node", "tools/scanner_slice_refusals.mjs", ROOT / "target/emitter/debug/scalar-unit-emit",
         llbc, manifest, temp / "scanner-slice-refusals", ROOT / "src/scanner.rs"])
    run(["python3", "tools/test_readable_order.py", primary, llbc, readable, temp])
    order_llbc = extract_fixture("guard_order", bundle, rust_env, temp)
    order_native = temp / "guard-order-native"
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/guard_order_native.rs", "-o", order_native], env=rust_env)
    order_outputs = []
    compact_bindings = temp / "compact-bindings.json"
    compact_bindings.write_text('{"readable_locals": true, "compact_locals": true}')
    for label, emitter in (("shared", primary), ("control", compact), ("legacy", legacy)):
        for mode, bindings in [*profiles, ("compact", compact_bindings)]:
            output = temp / f"guard-order-{label}-{mode}.mjs"
            run([emitter, order_llbc, output, bindings])
            order_outputs.append(output)
    run(["node", "tools/guard_order.mjs", order_native, *order_outputs])
    verify_byte_index(bundle, rust_env, temp)


@timed("byte_index")
def verify_byte_index(bundle, rust_env, temp):
    run = partial(subprocess.run, cwd=ROOT, check=True, timeout=120)
    index_fixture = emit_fixture("byte_index", bundle, rust_env, temp)
    compact = temp / "byte-index-compact.mjs"
    bindings = temp / "byte-index-bindings.json"
    bindings.write_text('{"readable_locals": true, "compact_locals": true}')
    run([ROOT / "target/emitter/debug/llbc-emit-js", temp / "byte_index.llbc", compact, bindings])
    run(["node", "--input-type=module", "-e", """
        import assert from 'node:assert/strict';
        import { pathToFileURL } from 'node:url';
        import { checkByteIndex } from './tools/byte_index_cases.mjs';
        const { read_byte } = await import(pathToFileURL(process.argv[1]));
        const compact = await import(pathToFileURL(process.argv[2]));
        assert.equal(read_byte(Uint8Array.of(4, 255), 1), 255);
        assert.throws(() => read_byte(Uint8Array.of(4), 1), /^Error: Rust panic$/);
        assert.throws(() => read_byte(Uint8Array.of(), 0xffffffff), /^Error: Rust panic$/);
        checkByteIndex(compact.read_byte, read_byte, assert);
    """, index_fixture, compact])


@timed("numeric_enum")
def verify_numeric_enum(bundle, rust_env, temp):
    llbc = extract_fixture("numeric_enum", bundle, rust_env, temp)
    run = partial(subprocess.run, cwd=ROOT, check=True, timeout=120)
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
    # The shared emitter is compared to native Rust. Check the switch shape
    # and private names on the historical renderer that produces them.
    historical = temp / "numeric_enum-legacy.mjs"
    run([ROOT / "target/emitter/debug/llbc-emit-js-legacy-reference", llbc, historical, bindings])
    oracle = temp / "numeric_enum-oracle"
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/aeneas_enum_helpers_native.rs", "-o", oracle], env=rust_env)
    run(["node", "--input-type=module", "-e", """
        import { pathToFileURL } from 'node:url';
        import { check } from './tools/aeneas_enum_helpers_cases.mjs';
        import { execFileSync } from 'node:child_process';
        const native = execFileSync(process.argv[1], {encoding: 'utf8'});
        for (const path of process.argv.slice(2)) {
            console.log(check(await import(pathToFileURL(path)), native));
        }
    """, oracle, output, compact, historical])
    for module, name, expected in [
        (historical, "respond", 1),
        (historical, "respond_remapped", 2),
        (historical, "respond_checked", 2),
        (ROOT / "target/legacy-reference/dist/todo-app.mjs", "select_filters", 1),
    ]:
        body = re.search(rf"^function \$f_{name}\([^\n]*\) \{{\n(.*?)^\}}",
                         module.read_text(), re.M | re.S)
        if body is None or body[1].count("switch (") != expected:
            raise SystemExit(f"Expected {expected} switch(es) in {module.name}:{name}")
    unsupported = temp / "narrow_enum.rs"
    unsupported.write_text(source.read_text()
                           .replace("#[repr(u32)]", "#[repr(u8)]")
                           .replace("4_294_967_295", "255"))
    verify_rejection("narrow_enum", "only local fieldless #[repr(u32)] enums are supported",
                     bundle, rust_env, temp, source=unsupported)
    print("Enum dispatch agrees with native Rust on sparse tags, remapping and panic order.")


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
    # The shared emitter is compared to native Rust. Check the switch shape
    # and private names on the historical renderer that produces them.
    historical = temp / "try_from_enum-legacy.mjs"
    run([ROOT / "target/emitter/debug/llbc-emit-js-legacy-reference", llbc, historical, bindings])
    oracle = temp / "try_from_enum-oracle"
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on",
         "tools/aeneas_enum_results_native.rs", "-o", oracle], env=rust_env)
    run(["node", "--input-type=module", "-e", """
        import { pathToFileURL } from 'node:url';
        import { check } from './tools/aeneas_enum_results_cases.mjs';
        import { execFileSync } from 'node:child_process';
        const native = execFileSync(process.argv[1], {encoding: 'utf8'});
        for (const path of process.argv.slice(2)) {
            console.log(check(await import(pathToFileURL(path)), native));
        }
    """, oracle, output, compact, historical])
    emitted = historical.read_text()
    dispatcher = re.search(r"^function \$f_classify\([^\n]*\) \{\n(.*?)^\}",
                           emitted, re.M | re.S)
    if dispatcher is None or dispatcher[1].count("switch (") != 1 or "try_from" in dispatcher[1]:
        raise SystemExit("Expected one switch and no converter call in the TryFrom dispatcher")
    unsupported = temp / "try_from_error.rs"
    unsupported.write_text(source.read_text().replace("type Error = ();", "type Error = u32;")
                           .replace("Err(())", "Err(1)")
                           .replace("Err(check_rejection(code))", "{ check_rejection(code); Err(1) }"))
    verify_rejection("try_from_error", "TryFrom requires u32, an explicit numeric enum and unit error",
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
             source, ROOT / "target/legacy-reference/dist/todo.mjs", native, ROOT / "node_modules/typescript/bin/tsc"])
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
                              diagnostic="add-only requires a complete unhosted module")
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


def verify_record_proto(bundle, rust_env, temp):
    """A plain record must own its __proto__ field, even inside an enum."""
    run = partial(subprocess.run, cwd=ROOT, check=True, timeout=120, text=True)
    source = temp / "record_proto.rs"
    schema = """
        pub struct Row { pub stamp: u32, pub __proto__: u32 }
        pub enum Input { Row(Row), Empty }
    """
    source.write_text(schema + """
        pub fn make(n: u32) -> Row {
            let mut row = Row { stamp: n, __proto__: n };
            row.__proto__ += 1;
            row
        }
        pub fn read(input: Input) -> u32 {
            match input { Input::Row(row) => row.__proto__, Input::Empty => 0 }
        }
    """)
    llbc = extract_fixture("record_proto", bundle, rust_env, temp, source=source)
    output = temp / "record_proto.mjs"
    emitter = ROOT / "target/emitter/debug/llbc-emit-js"
    run([emitter, llbc, output, ROOT / "bindings.json"])
    plain = temp / "record_proto_plain.mjs"
    selection = temp / "record_proto_plain.json"
    selection.write_text('{"export_only":["make"]}')
    run([emitter, llbc, plain, selection])
    native = temp / "record-proto-native"
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on", "-", "-o", native],
        env=rust_env, input=source.read_text() + """
            fn main() {
                for n in [0, 1, 17, u32::MAX - 1] {
                    println!("{} {}", n, read(Input::Row(make(n))));
                }
            }
        """)
    run(["node", "--input-type=module", "-e", r"""
        import assert from "node:assert/strict";
        import { readFileSync } from "node:fs";
        import { pathToFileURL } from "node:url";
        const { make, read } = await import(pathToFileURL(process.argv[1]));
        const plain = await import(pathToFileURL(process.argv[2]));
        assert.equal(read({ $tag: "Empty" }), 0);
        for (const line of readFileSync(0, "utf8").trim().split("\n")) {
            const [n, expected] = line.split(" ").map(Number);
            for (const create of [make, plain.make]) {
                const row = create(n);
                assert.deepStrictEqual(row, { stamp: n, ["__proto__"]: expected });
                assert.deepStrictEqual(Object.getOwnPropertyDescriptor(row, "__proto__"),
                    { value: expected, writable: true, enumerable: true, configurable: true });
                assert.equal(read({ $tag: "Row", _0: row }), expected);
                const inherited = Object.assign(Object.create(row), { stamp: n });
                assert.throws(() => read({ $tag: "Row", _0: inherited }), TypeError);
                let first = true;
                assert.throws(() => read({ $tag: "Row", get _0() {
                    if (!first) return inherited;
                    first = false;
                    return row;
                }}), TypeError);
                row.__proto__ = n;
                assert.equal(Object.getPrototypeOf(row), Object.prototype);
                assert.equal(read({ $tag: "Row", _0: row }), n);
                assert.equal(create(n).__proto__, expected);
            }
        }
        for (const create of [make, plain.make]) {
            assert.throws(() => create(0xffffffff), /^Error: Rust panic$/);
        }
    """, output, plain], input=run([native], capture_output=True).stdout)

    for label, roots in [("plain", ["make"]), ("enum", ["make", "read"])]:
        owned = temp / f"record_proto_owned_{label}.json"
        owned.write_text(json.dumps({"owned_collections": True, "export_only": roots}))
        refused = owned.with_suffix(".mjs")
        require_no_emitter_outputs(refused, "owned record __proto__")
        result = subprocess.run([emitter, llbc, refused, owned], text=True, capture_output=True)
        require_rejection(result, "owned record __proto__", diagnostic="unsupported record field __proto__")
        require_no_emitter_outputs(refused, "owned record __proto__")

    for mutation in ("index", "type"):
        document = json.loads(llbc.read_text())
        make = next(d for d in llbc_decls(document["translated"]["fun_decls"])
                    if d and llbc_path(d["item_meta"]["name"])[-1].get("Ident") == ["make", 0])
        statements = make["body"]["Structured"]["body"]["statements"]
        [field] = [s["kind"]["Assign"][0] for s in statements
                   if "Assign" in s["kind"] and "Projection" in s["kind"]["Assign"][0]["kind"]]
        if mutation == "index":
            field["kind"]["Projection"][1]["Field"][1] = 99
        else:
            field["ty"] = {"Untagged": {"Scalar": "Bool"}}
        verify_malformed_llbc(temp, f"record_proto_bad_{mutation}", document,
                              "payload field update index or type mismatch")

    incoming = temp / "record_proto_incoming.rs"
    incoming.write_text(schema + """
        pub fn update(input: Input) -> u32 {
            match input {
                Input::Row(mut row) => { row.__proto__ += 1; row.__proto__ }
                Input::Empty => 0,
            }
        }
    """)
    verify_rejection("record_proto_incoming",
                     "payload field update requires an unborrowed private scalar record",
                     bundle, rust_env, temp, source=incoming)


@timed("records")
def verify_records(bundle, native_env, temp):
    run = partial(subprocess.run, cwd=ROOT, check=True, timeout=120)
    call_fixtures = ROOT / "target/browser-fixtures"
    call_fixtures.mkdir(parents=True, exist_ok=True)
    records = call_fixtures / "records.mjs"
    run(["cargo", "run", "--quiet", "--locked", "--manifest-path", "emitter/Cargo.toml",
         "--target-dir", ROOT / "target/lint", "--example", "record-fixture", "--", records])

    # Keep the reference runtime out of the production module directory.
    binaries = ROOT / "target/emitter/debug"
    compiler = binaries / "llbc-emit-js"
    reference = binaries / "llbc-emit-js-legacy-reference"
    if compiler.samefile(reference):
        raise SystemExit("Record comparisons require separate compiler and legacy reference binaries")
    shared, legacy = temp / "record-shared", temp / "record-legacy"
    shared.mkdir()
    legacy.mkdir()
    stage_scalar_runtimes(legacy)

    def emit(source, stem, names):
        manifest = temp / f"{stem}.json"
        exports = [{"name": name, "function": i} for i, name in enumerate(names)]
        manifest.write_text(json.dumps({"roots": names, "exports": exports, "boundary": "checked_rust_scalars"}))
        bindings = temp / f"{stem}-bindings.json"
        bindings.write_text(json.dumps({"owned_collections": True, "export_only": names}))
        filename = f"{stem}.mjs"
        direct = call_fixtures / filename
        run([binaries / "scalar-unit-emit", "llbc", source, manifest, direct])
        run([compiler, source, shared / filename, bindings])
        run([reference, source, legacy / filename, bindings])
        # The frozen legacy reference imports Lean's scalar runtime. Catch
        # accidentally invoking the default CLI for both differential legs.
        if 'from "./scalar.mjs"' not in (legacy / filename).read_text():
            raise SystemExit(f"{stem} did not come from the legacy reference")
        return {"llbc": source, "manifest": manifest, "direct": direct,
                "shared": shared / filename, "legacy": legacy / filename}

    llbc = extract_fixture("record_value_fixture", bundle, native_env, temp)
    keyword_source = temp / "record-keyword.rs"
    keyword_source.write_text("""
        pub struct Keyword { pub r#type: u32, pub r#default: bool }
        pub fn keywords(value: u32, flag: bool) -> Keyword {
            let mut state = Keyword { r#type: value, r#default: flag };
            state.r#type += 1;
            state
        }
    """)
    keyword_llbc = extract_fixture("record_keyword", bundle, native_env, temp, keyword_source)
    snapshot = emit(llbc, "llbc-records", ["snapshot", "empty"])
    rewrite = emit(llbc, "llbc-rewrite", ["rewrite"])
    keyword = emit(keyword_llbc, "llbc-keywords", ["keywords"])

    # One native executable serves all three requests and both emitters.
    native = temp / "record-native"
    driver = temp / "record-native.rs"
    driver.write_text(
        '#[path=' + json.dumps(str(ROOT / "tools/record_value_fixture.rs")) + '] mod fixture;\n'
        '#[path=' + json.dumps(str(keyword_source)) + '] mod keyword;\n' + r"""
        use std::io::{self, BufRead};
        fn main() {
            std::panic::set_hook(Box::new(|_| {}));
            let _ = fixture::empty();
            let operation = std::env::args().nth(1).unwrap();
            assert!(matches!(operation.as_str(), "snapshot" | "rewrite" | "keywords"));
            for line in io::stdin().lock().lines() {
                let line = line.unwrap();
                let mut args = line.split_whitespace();
                let n = args.next().unwrap().parse::<u32>().unwrap();
                let flag = args.next().unwrap().parse::<bool>().unwrap();
                let choose = args.next().map(|s| s.parse::<bool>().unwrap());
                assert!(args.next().is_none());
                assert_eq!(operation == "rewrite", choose.is_some());
                let result = std::panic::catch_unwind(|| {
                    if operation == "keywords" {
                        let v = keyword::keywords(n, flag);
                        return format!("{} {}", v.r#type, v.r#default);
                    }
                    let v = match choose {
                        Some(b) => fixture::rewrite(n, flag, b),
                        None => fixture::snapshot(n, flag),
                    };
                    format!("{} {} {} {} {} {} {}", v.before.count, v.after.count,
                            v.alias.count, v.observed, v.before.enabled, v.after.enabled, v.alias.enabled)
                });
                println!("{}", result.unwrap_or_else(|_| "panic".to_string()));
            }
        }
    """)
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on", driver, "-o", native], env=native_env)
    snapshot["handbuilt"] = records
    config = temp / "record-source-config.json"
    config.write_text(json.dumps({"snapshot": snapshot, "rewrite": rewrite, "keywords": keyword,
                                  "native": native, "checker": binaries / "scalar-unit-check"}, default=str))
    run(["node", "tools/llbc_records.mjs", config])
    verify_record_proto(bundle, native_env, temp)
    # Exact fresh diagnostic controls captured with the narrow record admission fix.
    for name,diagnostic,source_text in [
        ("record_drop", "trait/destructor implementations on admitted records require separate lowering", 'pub struct Guard { pub count: u32 } impl Drop for Guard {fn drop(&mut self) {}} pub fn make(count:u32)->Guard{Guard{count}}'),
        ("record_borrow", "storage plan refuses whole-record moves or copies", 'pub struct Guard { pub count: u32 } pub fn make(count:u32)->Guard{let mut value=Guard{count};let reference=&mut value;reference.count+=1;value}'),
    ]:
        verify_record_refusal(name, diagnostic, source_text, bundle, native_env, temp)
    print("Fresh record destructor and mutable-borrow source cases refused before output.", flush=True)

    # Reuse the same positive and negative TypeScript assertions on all paths.
    source_types = ROOT / "tools/llbc_record_types.mts"
    checks = [ROOT / "tools/record_types.mts", source_types]
    for folder in [shared, legacy]:
        check = folder / source_types.name
        check.write_text(source_types.read_text().replace("../target/browser-fixtures/", "./"))
        checks.append(check)
    run(["node", "node_modules/typescript/bin/tsc", "--noEmit", "--strict", "--module", "NodeNext", *checks])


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
    run(["cargo", "test", "--locked", "--manifest-path", "emitter/Cargo.toml", "--target-dir", ROOT / "target/lint",
         "--features", "legacy-reference"])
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
        verify_assertions(bundle, native_env, temp)
        verify_decimal_step(bundle, native_env, temp)
        verify_u8_ops(bundle, native_env, temp)
        verify_u64_ops(bundle, native_env, temp)
        verify_byte_empty(bundle, native_env, temp)
        verify_const_items(bundle, native_env, temp)
        verify_ranges(bundle, native_env, temp)
        verify_iterators(bundle, native_env, temp)
        verify_closures(bundle, native_env, temp)
        verify_shared_closures(ROOT, bundle, native_env, temp)
        verify_format_macro(bundle, native_env, temp)
        verify_collections(bundle, native_env, temp)
        verify_shared_vectors(ROOT, bundle, native_env, temp)
        verify_text_maps(bundle, native_env, temp)
        verify_integer_to_string(bundle, native_env, temp)
        verify_vec_sort(bundle, native_env, temp)
        verify_unwrap(bundle, native_env, temp)
        verify_option_predicates(bundle, native_env, temp)
        verify_ord_methods(bundle, native_env, temp)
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
        verify_unsupported(bundle, native_env, temp)
        verify_compositions(ROOT, bundle, native_env, temp, args.chrome, args.chrome_no_sandbox)
        # Generate diagnostic call modules outside dist and production packaging.
        call_fixtures = ROOT / "target/browser-fixtures"
        call_fixtures.mkdir(parents=True, exist_ok=True)
        for case in ["chain", "triangular", "parity"]:
            with (call_fixtures / f"calls-{case}.mjs").open("w") as output:
                run(["cargo", "run", "--quiet", "--locked", "--manifest-path", "crates/backend-js/Cargo.toml", "--target-dir", ROOT / "target/lint", "--example", "call-fixtures", "--", case], stdout=output)
        verify_records(bundle, native_env, temp)
        verify_quickstart(bundle, native_env, temp)
        with TIMINGS.stage("native example crate comparisons"):
            verify_examples(ROOT, bundle, native_env, temp)
        with TIMINGS.stage("native dependency comparisons"):
            verify_crates(ROOT, bundle, native_env, temp)
        verify_certify_crate(bundle, native_env, temp)
        with TIMINGS.stage("async Rust, shared JavaScript, browser and Lean"):
            flags = ["--chrome-no-sandbox"] if args.chrome_no_sandbox else []
            run([sys.executable, "-B", "tools/verify_async.py", bundle,
                 "--check-upstream", bundle, "--both-profiles", "--proofs", "--mutations", "--chrome", args.chrome, *flags])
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
                 retirement / "cli", retirement / "compact/replay", ROOT / "target/emitter"])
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
