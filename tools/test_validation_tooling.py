"""Fast orchestration/failure/cache tests; no compiler job or network required."""
import argparse
from contextlib import ExitStack, redirect_stdout, redirect_stderr
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import test_counter_validation as counter
import validate
import verify
import verify_shared_counter
import verify_compact_scanner
from validation_timing import Timings


class CounterSchedulingTests(unittest.TestCase):
    def test_core_mutations_run_once_in_order_with_original_files(self):
        labels = [*counter.BUILDS["core"]["changes"], "trailing", "duplicate"]
        self.assertEqual(len(labels), 13)
        mutations = {name: object() for name in labels}
        seen = []

        def check(name, files):
            self.assertIs(files, mutations[name])
            seen.append(name)
            return "parser" if name == "duplicate" else "kernel"

        with patch.object(counter, "ThreadPoolExecutor", wraps=counter.ThreadPoolExecutor) as pool:
            with redirect_stdout(io.StringIO()):
                outcomes = counter.run_mutations("core", mutations, check)
        pool.assert_called_once_with(max_workers=1)
        self.assertEqual(seen, labels)
        self.assertEqual(list(outcomes), labels)
        self.assertEqual(outcomes["duplicate"], "parser")
        self.assertEqual(outcomes["bound"], "kernel")

    def test_interrupted_counter_is_never_logged_as_rejected(self):
        for error in (subprocess.TimeoutExpired("lean", 600),
                      subprocess.CalledProcessError(-15, "lean"),
                      AssertionError("unexpected diagnostic")):
            def interrupted(name, files):
                raise error

            log = io.StringIO()
            with self.subTest(error=error), redirect_stdout(log), self.assertRaises(type(error)):
                counter.run_mutations("core", {"bound": {}}, interrupted)
            self.assertIn("bound: start", log.getvalue())
            self.assertNotIn("rejected", log.getvalue())

    def test_other_builds_keep_their_worker_limits(self):
        for build, workers in (("llbc", 3), ("aeneas", 3), ("scanner", 1), ("shared-llbc", 1)):
            with self.subTest(build=build), patch.object(
                    counter, "ThreadPoolExecutor", wraps=counter.ThreadPoolExecutor) as pool:
                self.assertEqual(counter.run_mutations(build, {"a": 1, "b": 2},
                                                      lambda name, files: files), {"a": 1, "b": 2})
                pool.assert_called_once_with(max_workers=workers)


class CompactScannerTests(unittest.TestCase):
    def test_only_current_certified_browser_pairs_are_staged(self):
        with tempfile.TemporaryDirectory() as d:
            folder = Path(d)
            out = folder / "proof"
            out.mkdir()
            sha = lambda raw: hashlib.sha256(raw).hexdigest()
            report = {"complete": True, "compilerRevision": "head", "proofRevision": "head",
                      "runtime": {"sha256": sha(bytes(182))}, "routes": {}, "artifacts": {}}
            pins = {}
            for route in ("llbc", "aeneas"):
                directory, count, _ = verify_compact_scanner.ROUTES[route]
                pins[route] = (directory, count, sha(route.encode()))
                parity = out / ("parity-" + route)
                parity.mkdir()
                receipt = {"complete": True, "frontend": route, "publishedFiles": {}}
                for name in verify.SCANNER_PUBLISHED:
                    data = bytes(182) if name == "scalar-add.mjs" else route.encode()
                    (parity / name).write_bytes(data)
                    receipt["publishedFiles"][name] = sha(data)
                    if name in ("scanner.mjs", "scanner.d.mts"):
                        key = name.replace("scanner.", f"scanner-{route}.")
                        (out / key).write_bytes(data)
                        report["artifacts"][key] = {"sha256": sha(data)}
                raw = json.dumps(receipt).encode()
                (parity / "report.json").write_bytes(raw)
                report["artifacts"][f"parity-{route}/report.json"] = {"sha256": sha(raw)}
                report["routes"][route] = {"mutations": list(range(count)), "parity": receipt}

            def stage(revision="head"):
                (out / "report.json").write_text(json.dumps(report))
                target = Path(tempfile.mkdtemp(dir=folder))
                with patch.object(verify_compact_scanner, "ROUTES", pins):
                    return verify_compact_scanner.stage_browser(out, target, revision, verify.SCANNER_PUBLISHED)

            self.assertEqual(stage(), "browser/scanner-unit-llbc-test.html")
            with self.assertRaisesRegex(ValueError, "wrong revision"):
                stage("old")
            edits = report["routes"]["aeneas"]["mutations"]
            lost = edits.pop()
            with self.assertRaisesRegex(ValueError, "mutations"):
                stage()
            edits.append(lost)
            (out / "scanner-llbc.mjs").write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "uncertified"):
                stage()
            (out / "scanner-llbc.mjs").write_bytes(b"llbc")
            (out / "parity-aeneas/scanner.mjs").write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "changed aeneas"):
                stage()


class TimingTests(unittest.TestCase):
    def test_success_and_failure_keep_status(self):
        timing = Timings()
        with redirect_stdout(io.StringIO()):
            with timing.stage("ok"):
                pass
            with self.assertRaisesRegex(ValueError, "original"):
                with timing.stage("bad"):
                    raise ValueError("original")
        self.assertEqual([r["status"] for r in timing.records], ["passed", "failed"])
        self.assertTrue(all(r["seconds"] >= 0 for r in timing.records))
        with tempfile.TemporaryDirectory() as folder:
            report = Path(folder) / "nested/report.json"
            timing.write(report)
            self.assertEqual(json.loads(report.read_text())["records"], timing.records)

    def test_subprocess_failure_is_not_swallowed(self):
        with redirect_stdout(io.StringIO()), self.assertRaises(subprocess.CalledProcessError) as error:
            Timings().run([sys.executable, "-c", "raise SystemExit(7)"], check=True)
        self.assertEqual(error.exception.returncode, 7)

    def test_jsonl_profile_includes_pass_and_failure(self):
        with tempfile.TemporaryDirectory() as folder:
            profile = Path(folder) / "profile.jsonl"
            with patch.dict(os.environ, VALIDATION_PROFILE_JSONL=str(profile)), redirect_stdout(io.StringIO()):
                timing = Timings()
                with timing.stage("pass"):
                    pass
                with self.assertRaises(ValueError):
                    with timing.stage("failure"):
                        raise ValueError("expected")
            rows = [json.loads(line) for line in profile.read_text().splitlines()]
            self.assertEqual([r["status"] for r in rows], ["passed", "failed"])
            self.assertTrue(all(r["schema"] == 1 and r["pid"] == os.getpid() for r in rows))

    def test_command_wrapper_exit_status_and_literal_arguments(self):
        with tempfile.TemporaryDirectory() as folder:
            profile = Path(folder) / "profile.jsonl"
            env = dict(os.environ, VALIDATION_PROFILE_JSONL=str(profile))
            # The marker is a literal argument; the wrapper never invokes a shell.
            marker = str(Path(folder) / "must-not-exist")
            result = subprocess.run([sys.executable, str(validate.ROOT / "tools/validation_timing.py"), "--",
                                     sys.executable, "-c", "import sys; raise SystemExit(7)", f"$(touch {marker})"],
                                    env=env, capture_output=True, text=True)
            self.assertEqual(result.returncode, 7)
            self.assertFalse(Path(marker).exists())
            self.assertEqual(json.loads(profile.read_text())["status"], "failed")

    @unittest.skipUnless(os.name == "posix", "Unix signal identity")
    def test_command_wrapper_preserves_signal_identity(self):
        import signal
        for signum in (signal.SIGTERM, signal.SIGKILL):
            with self.subTest(signal=signum):
                result = subprocess.run([sys.executable, str(validate.ROOT / "tools/validation_timing.py"), "--",
                                         sys.executable, "-c", f"import os; os.kill(os.getpid(), {int(signum)})"],
                                        capture_output=True, text=True)
                self.assertEqual(result.returncode, -signum)

    def test_interrupt_is_failed(self):
        timing = Timings()
        with redirect_stdout(io.StringIO()), self.assertRaises(KeyboardInterrupt):
            with timing.stage("interrupted"):
                raise KeyboardInterrupt()
        self.assertEqual(timing.records[0]["status"], "failed")


class FocusedTests(unittest.TestCase):
    def run_suite(self, argv):
        with patch.object(validate.TIMINGS, "run") as run, redirect_stdout(io.StringIO()):
            validate.main(argv)
        return run

    def test_each_rust_crate_can_run_without_aeneas(self):
        for crate, manifest in validate.CRATES.items():
            with self.subTest(crate=crate):
                run = self.run_suite(["rust", "--crate", crate])
                self.assertEqual(run.call_count, 1)
                self.assertIn(manifest, run.call_args.args[0])
                self.assertIn("--locked", run.call_args.args[0])

    def test_default_rust_runs_all_four_crates(self):
        self.assertEqual(self.run_suite(["rust"]).call_count, 4)

    def test_models_compile_in_dependency_order_and_fresh_directory(self):
        run = self.run_suite(["lean-models"])
        calls = run.call_args_list
        self.assertEqual([Path(c.args[0][-1]).stem for c in calls], list(validate.MODELS))
        self.assertTrue(all("-DwarningAsError=true" in c.args[0] for c in calls))
        self.assertEqual(len({c.kwargs["env"]["LEAN_PATH"] for c in calls}), 1)
        self.assertIn("CoreScalarJs", validate.MODELS)
        self.assertEqual(validate.MODELS[:3], ("CoreScalar", "CoreUnsignedValues", "LlbcUnsigned"))
        self.assertEqual(validate.MODELS[:2], ("CoreScalar", "CoreUnsignedValues"))
        self.assertIn("CoreArrays", validate.MODELS)
        self.assertIn("CoreRecordStorage", validate.MODELS)
        self.assertLess(validate.MODELS.index("CoreRecordStorage"), validate.MODELS.index("CoreStorageEffects"))
        self.assertLess(validate.MODELS.index("CoreAddJs"), validate.MODELS.index("CoreScalarJs"))
        self.assertFalse(Path(calls[0].kwargs["env"]["LEAN_PATH"]).exists())

    def test_invalid_combinations_fail_before_work(self):
        for argv in (["records"], ["lean-models", "--crate", "core"], ["unknown"]):
            with self.subTest(argv=argv), patch.object(validate, "execute") as execute:
                with redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as error:
                    validate.main(argv)
                self.assertEqual(error.exception.code, 2)
                execute.assert_not_called()

    def test_integration_always_builds_first(self):
        for suite in ("scanner", "branching", "records", "calls"):
            events = []
            with self.subTest(suite=suite), patch.object(validate.TIMINGS, "run", side_effect=lambda *a, **k: events.append("build")):
                with patch.object(verify, "stage_scalar_runtimes", side_effect=lambda *a: events.append("stage")), \
                        patch.object(verify, f"verify_{suite}", side_effect=lambda *a: events.append("suite")):
                    with redirect_stdout(io.StringIO()):
                        validate.main([suite, "--aeneas-dir", "/test/bundle"])
            self.assertEqual(events, ["build", "stage", "suite"])

    def test_focused_syntax_suites_can_import_fresh_scalar_runtime(self):
        for suite in ("const_items", "ranges", "iterators", "closures", "collections", "unwrap"):
            with self.subTest(suite=suite), tempfile.TemporaryDirectory() as folder:
                root = Path(folder)
                (root / "rust-toolchain.toml").write_text('channel = "test-nightly"\n')
                events = []

                def build(*args, **kwargs):
                    events.append("build")
                    dist = root / "dist"
                    dist.mkdir()
                    for name in ("scalar.mjs", "scalar-add.mjs"):
                        (dist / name).write_text(name)

                def run_suite(bundle, env, output):
                    events.append("suite")
                    for name in ("scalar.mjs", "scalar-add.mjs"):
                        self.assertEqual((output / name).read_text(), name)

                with patch.object(validate, "ROOT", root), patch.object(verify, "ROOT", root), \
                        patch.object(validate.TIMINGS, "run", side_effect=build), \
                        patch.object(verify, f"verify_{suite}", side_effect=run_suite), \
                        redirect_stdout(io.StringIO()):
                    validate.main([suite, "--aeneas-dir", "/test/bundle"])
                self.assertEqual(events, ["build", "suite"])

    def test_build_failure_prevents_suite_and_writes_failed_report(self):
        with tempfile.TemporaryDirectory() as folder:
            report = Path(folder) / "report.json"
            failure = subprocess.CalledProcessError(9, "build")
            with patch.object(validate.TIMINGS, "run", side_effect=failure), patch.object(verify, "verify_records") as records:
                with redirect_stdout(io.StringIO()), self.assertRaises(subprocess.CalledProcessError):
                    validate.main(["records", "--aeneas-dir", "/test/bundle", "--timings-json", str(report)])
            records.assert_not_called()
            self.assertEqual(json.loads(report.read_text())["records"][-1]["status"], "failed")

    def test_full_gate_keeps_all_integration_checks(self):
        events = []
        helpers = ["verify_llbc_unsigned", "verify_llbc_u8_switches", "verify_generated_scalars", "verify_scalar_core", "verify_calls", "verify_branching", "verify_signed_float", "verify_bit_ops", "verify_wrapping_checked", "verify_compare_not", "verify_const_items", "verify_ranges", "verify_iterators", "verify_closures", "verify_collections", "verify_unwrap", "verify_payload_enum", "verify_result_try", "verify_generics", "verify_scanner", "verify_compact_scanner",
                   "verify_typed_host", "verify_host_callbacks", "verify_numeric_enum", "verify_try_from_enum",
                   "verify_dom_rust_types", "verify_todo", "verify_records", "verify_quickstart", "verify_certify_crate", "verify_explicit_units", "verify_browser", "verify_shared_counter_browser",
                   "verify_dom_examples", "verify_shared_todo_browser",
                   "verify_revised_todo_browser", "benchmark_backends"]
        with ExitStack() as stack:
            root = Path(stack.enter_context(tempfile.TemporaryDirectory()))
            (root / "rust-toolchain.toml").write_bytes((verify.ROOT / "rust-toolchain.toml").read_bytes())
            stack.enter_context(patch.object(verify, "ROOT", root))
            stages = {
                name: stack.enter_context(patch.object(
                    verify, name, side_effect=lambda *a, name=name: events.append(name)))
                for name in helpers
            }
            run = stack.enter_context(patch.object(verify.TIMINGS, "run"))
            stack.enter_context(patch.object(verify.shutil, "copyfile"))
            stack.enter_context(patch.object(verify, "emit_fixture", return_value=Path("fixture.mjs")))
            stack.enter_context(patch.object(verify, "extract_fixture", return_value=Path("fixture.llbc")))
            refusal = stack.enter_context(patch.object(verify, "verify_rejection"))
            with redirect_stdout(io.StringIO()):
                verify.verify_all(argparse.Namespace(aeneas_dir=Path("/bundle"), chrome="chrome", chrome_no_sandbox=False,
                                                      aeneas_todo=True))
            llbc_call, aeneas_call = stages["verify_shared_todo_browser"].call_args_list
            fixture = llbc_call.args[2]
            [build] = [call for call in run.call_args_list if call.args[0][:2] == ["bash", "tools/build.sh"]]
            build_env = build.kwargs["env"]
            aeneas_browser = aeneas_call.args[2]
            self.assertEqual(aeneas_call.args[3], "aeneas")
            self.assertEqual(aeneas_browser.parent.parent, root / "target/browser-fixtures/todo-shared-aeneas")
            self.assertEqual(build_env["AENEAS_TODO_SHARED_BROWSER_OUTPUT"], str(aeneas_browser))
            self.assertEqual(build_env["AENEAS_TODO_PROOF_OUTPUT"], str(aeneas_browser.parent / "proof"))
            revised = stages["verify_revised_todo_browser"]
            revised_fixture = Path(build_env["LLBC_REVISED_BROWSER_OUTPUT"])
            revised_llbc, revised_functional = revised.call_args_list
            self.assertEqual(revised_llbc.args, ("chrome", False, revised_fixture))
            revised_aeneas = Path(build_env["AENEAS_REVISED_BROWSER_OUTPUT"])
            self.assertEqual(revised_functional.args, ("chrome", False, revised_aeneas, "aeneas"))
            self.assertTrue(revised_aeneas.is_dir())
            self.assertEqual(revised_aeneas.parent, aeneas_browser.parent.parent)
            self.assertNotEqual(revised_aeneas, aeneas_browser.parent)
            self.assertTrue(revised_fixture.is_dir())
            self.assertEqual(revised_fixture.parent, fixture.parent)
            self.assertNotEqual(revised_fixture, fixture)
            self.assertTrue(fixture.is_dir())
            self.assertEqual(fixture.parent, root / "target/browser-fixtures/todo-shared-llbc")
            self.assertEqual(build_env["LLBC_TODO_SHARED_BROWSER_OUTPUT"], str(fixture))
        self.assertEqual(events, helpers + ["verify_shared_todo_browser", "verify_revised_todo_browser"])
        commands = [call.args[0] for call in run.call_args_list]
        self.assertEqual([c[4] for c in commands[:4]], list(validate.CRATES.values()))
        self.assertEqual(commands[6][:2], ["bash", "tools/build.sh"])
        self.assertEqual([c[-1] for c in commands if c[:2] == ["cargo", "test"] and "--features" in c
                          and "crates/backend-js/Cargo.toml" in c], ["compact-dispatch", "compact-control"])
        [audit] = [c for c in commands if c[:2] == ["node", "tools/verify_retirement.mjs"]]
        self.assertEqual(str(audit[3]), build_env["LLBC_RETIREMENT_INPUTS"])
        compact = stages["verify_compact_scanner"]
        compact.assert_called_once()
        self.assertEqual(compact.call_args.args[:6], (Path("/bundle"), audit[2] / "scanner.llbc",
                         audit[3] / "compact", "chrome", False, verify.SCANNER_PUBLISHED))
        self.assertEqual(audit[3].parent, root / "target")
        profiles = stages["verify_explicit_units"]
        profiles.assert_called_once()
        self.assertEqual(profiles.call_args.args[:2], (audit[2], audit[3]))
        self.assertEqual(profiles.call_args.args[3], Path("/bundle"))
        self.assertEqual(stages["verify_browser"].call_args.args[3], audit[3])
        [cli] = [c for c in commands if c[:2] == ["bash", "tools/cli_parity/run.sh"]]
        self.assertEqual(cli[2:], [Path("/bundle"), root / "target/emitter", audit[3] / "cli"])
        [views] = [c for c in commands if c[:2] == ["node", "tools/verify_observable_views.mjs"]]
        self.assertEqual(views[2:], [audit[3] / "comparison", audit[3] / "observations.json"])
        self.assertLess(commands.index(audit), commands.index(views))
        self.assertLess(commands.index(views), commands.index(cli))
        [package] = [c for c in commands if c[:2] == ["bash", "tools/cli_equivalence/verify.sh"]]
        self.assertEqual(package[2:], [Path("/bundle"), root / "target/cli-package",
                                       audit[3] / "cli", audit[3] / "compact/replay"])
        self.assertLess(commands.index(cli), commands.index(package))
        stages["verify_shared_counter_browser"].assert_called_once_with("chrome", False, audit[3])
        stages["benchmark_backends"].assert_called_once_with("chrome", False, revised_fixture, audit[3])
        self.assertEqual(audit[4:], [root / "target/emitter/debug", root / "node_modules/typescript/bin/tsc"])
        for suffix in ("mjs", "d.mts"):
            compare = ["cmp", root / "dist" / f"counter-shared-llbc.{suffix}",
                       audit[3] / "comparison" / f"counter.whole.{suffix}"]
            self.assertLess(commands.index(audit), commands.index(compare))
        self.assertEqual([c.args[0] for c in refusal.call_args_list], ["unsupported", "closure_callback", "unsupported_match", "owned_drop", "result_unwrap"])
        for script in ("tools/scalars.mjs", "tools/dom_boundary.mjs", "tools/todo_size.py", "tools/compare.mjs", "tools/checked_add.mjs"):
            self.assertTrue(any(script in c for c in commands), script)
        self.assertEqual(sum("--example" in c for c in commands), 3)

    def test_changed_scanner_cannot_reach_the_explicit_unit_replay(self):
        with tempfile.TemporaryDirectory() as folder:
            base = Path(folder)
            comparison = base / "comparison"
            comparison.mkdir()
            (base / "scanner-unit-llbc.mjs").write_bytes(b"checked")
            (comparison / "scanner.whole.mjs").write_bytes(b"altered")
            with redirect_stdout(io.StringIO()), self.assertRaises(subprocess.CalledProcessError) as error:
                verify.verify_explicit_units(base, base, os.environ, Path("/bundle"))
            self.assertEqual(error.exception.returncode, 1)
            self.assertEqual(error.exception.cmd, ["cmp", base / "scanner-unit-llbc.mjs",
                                                   comparison / "scanner.whole.mjs"])

    def test_full_gate_failure_writes_timing_and_propagates(self):
        with tempfile.TemporaryDirectory() as folder:
            report = Path(folder) / "report.json"
            argv = ["verify.py", "--aeneas-dir", "/bundle", "--chrome", "chrome", "--timings-json", str(report)]
            with patch.object(sys, "argv", argv), patch.object(verify, "verify_all", side_effect=RuntimeError("stop")):
                with redirect_stdout(io.StringIO()), self.assertRaisesRegex(RuntimeError, "stop"):
                    verify.main()
            self.assertEqual(json.loads(report.read_text())["records"][-1]["status"], "failed")


class SharedCounterTests(unittest.TestCase):
    def test_stage_checks_all_digests_and_isolates_browser_files(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "browser").mkdir()
            for page in ("test.html", "index.html", "main.mjs", "host.mjs"):
                (root / "browser" / page).write_text(page)
            (root / "node_modules/d3-format").mkdir(parents=True)
            source = root / "comparison"
            source.mkdir()
            (source / "counter.old.mjs").write_text("old")
            receipts, modules = {}, {}
            for name in ("counter", "host"):
                claims = {}
                for ext, key in (("mjs", "js"), ("d.mts", "declarations")):
                    label = f"{name}.{ext}"
                    data = label.encode()
                    (source / f"{name}.whole.{ext}").write_bytes(data)
                    claims[key] = hashlib.sha256(data).hexdigest()
                    modules[label] = data
                receipts[name] = {"whole": claims}
            (root / "report.json").write_text(json.dumps({"modules": receipts}))
            with patch.object(verify_shared_counter, "ROOT", root):
                site = root / "demo"
                site.mkdir()
                verify_shared_counter.stage(site, root)
                self.assertEqual({p.name: p.read_bytes() for p in (site / "dist").iterdir()}, modules)
                for i, path in enumerate(sorted(source.glob("*.whole.*"))):
                    data = path.read_bytes()
                    path.write_bytes(data + b" ")
                    attempt = root / f"stale-{i}"
                    attempt.mkdir()
                    with self.subTest(path=path.name), self.assertRaisesRegex(ValueError, "changed shared module"):
                        verify_shared_counter.stage(attempt, root)
                    path.write_bytes(data)


class DownloadTests(unittest.TestCase):
    def test_cold_warm_corrupt_and_bad_remote(self):
        # Exercise the actual setup function with a local curl stand-in, no network.
        script = (validate.ROOT / "tools/setup_ci.sh").read_text()
        function = script[script.index("download() {"):script.index("\ndownload \\")]
        with tempfile.TemporaryDirectory() as folder:
            folder = Path(folder)
            source, cached, log = folder / "source", folder / "cached", folder / "calls"
            source.write_bytes(b"pinned archive")
            digest = hashlib.sha256(source.read_bytes()).hexdigest()
            shell = '''set -euo pipefail
curl() { printf 'fetch\\n' >> "$CALLS"; cp "$SOURCE" "${@: -1}"; }
''' + function + '\ndownload unused "$DIGEST" "$CACHED"\n'
            if sys.platform == "darwin":
                # setup_ci is Linux-only; macOS's BSD checksum utility lacks --strict.
                shell = "sha256sum() { shasum -a 256 -c; }\n" + shell
            env = dict(os.environ, SOURCE=str(source), CACHED=str(cached), CALLS=str(log), DIGEST=digest)
            def run():
                return subprocess.run(["bash", "-c", shell], env=env, capture_output=True, text=True)
            self.assertEqual(run().returncode, 0)
            self.assertEqual(run().returncode, 0)
            self.assertEqual(log.read_text().splitlines(), ["fetch"])
            cached.write_bytes(b"corrupted cache")
            self.assertEqual(run().returncode, 0)
            self.assertEqual(cached.read_bytes(), source.read_bytes())
            self.assertEqual(len(log.read_text().splitlines()), 2)
            cached.unlink()
            source.write_bytes(b"wrong remote bytes")
            self.assertNotEqual(run().returncode, 0)
            self.assertFalse(cached.exists())


class UnsignedPublicationTests(unittest.TestCase):
    """Text fixtures exercise the caller protocol, not compiler/source behavior."""
    def check_publication(self, mode):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            (root / "tools").mkdir()
            script = root / "tools/verify_llbc_unsigned.mjs"
            script.write_text("// synthetic controller bytes\n")
            output = root / "target/llbc-unsigned-source"
            output.mkdir(parents=True)
            report = output / "report.json"
            report.write_text('{"old":true}')
            calls = []
            def mocked(command, **kwargs):
                calls.append(command)
                if "verify_llbc_unsigned.mjs" not in str(command[1]):
                    return
                if mode == "stale":
                    return  # A silent exit0 must not consume the old report.
                hashes = {}
                for name in ["host.mjs", "host.d.mts", "wasm32.mjs", "wasm32.d.mts"]:
                    data = ("synthetic " + name).encode()
                    (output / name).write_bytes(data)
                    hashes[name] = hashlib.sha256(data).hexdigest()
                data = {"complete": mode != "incomplete",
                        "harnessSourceSha256": hashlib.sha256(script.read_bytes()).hexdigest(),
                        "publishedFiles": hashes}
                if mode == "wrong-source":
                    data["harnessSourceSha256"] = "wrong"
                if mode == "wrong-output":
                    (output / "host.mjs").write_text("changed")
                report.write_text(json.dumps(data))
            with patch.object(verify, "ROOT", root), patch.object(verify.TIMINGS, "run", side_effect=mocked):
                verify.verify_llbc_unsigned(Path("/unused-bundle"), {})
            return calls

    def test_complete_fresh_report_binds_source_and_both_profile_outputs(self):
        self.assertEqual(len(self.check_publication("good")), 2)

    def test_silent_stale_incomplete_or_mismatched_reports_fail_before_ts(self):
        for mode in ["stale", "incomplete", "wrong-source", "wrong-output"]:
            with self.subTest(mode=mode), self.assertRaises(SystemExit):
                self.check_publication(mode)


class U8SwitchPublicationTests(unittest.TestCase):
    """Synthetic controller receipts only; no compiler/extraction is mocked as proof."""
    def check_stage(self, mode):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            tools = root / "tools"
            tools.mkdir()
            inputs = ("verify_llbc_u8_switches.mjs", "llbc_u8_switch_fixture.rs",
                      "llbc_u8_switch_bridge.rs", "llbc_u8_switch_native.rs",
                      "llbc_u8_switch_wasm.rs", "llbc_u8_switch_assertions.mjs",
                      "llbc_u8_switch_checks.mjs", "llbc_u8_switch_mutations.mjs",
                      "lean_rejection.mjs", "llbc_unsigned_outputs.mjs")
            inputs = tuple("tools/" + name for name in inputs) + ("dist/scalar.mjs",)
            for name in inputs:
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                (root / name).write_text("synthetic input " + name)
            output = root / "target/llbc-u8-switch-source"
            output.mkdir(parents=True)
            report = output / "report.json"
            report.write_text('{"old":true}')
            def mocked(command, **kwargs):
                if mode == "silent":
                    return
                published = {}
                for name in ["host.mjs", "host.d.mts", "wasm32.mjs", "wasm32.d.mts"]:
                    data = ("synthetic fixture " + name).encode()
                    (output / name).write_bytes(data)
                    published[name] = hashlib.sha256(data).hexdigest()
                hashes = {name: hashlib.sha256((root / name).read_bytes()).hexdigest()
                          for name in inputs}
                if mode == "missing-input":
                    hashes.pop("tools/llbc_u8_switch_fixture.rs")
                report.write_text(json.dumps({"complete": mode != "incomplete",
                    "harnessSourceSha256": hashes["tools/verify_llbc_u8_switches.mjs"],
                    "sourceInputHashes": hashes, "publishedFiles": published}))
                if mode == "stale-input":
                    (tools / "llbc_u8_switch_fixture.rs").write_text("changed")
                if mode == "wrong-output":
                    (output / "host.mjs").write_text("changed")
            with patch.object(verify, "ROOT", root), patch.object(verify.TIMINGS, "run", side_effect=mocked) as run:
                verify.verify_llbc_u8_switches(Path("/unused-bundle"), {})
                return run.call_count

    def test_fresh_complete_u8_stage_binds_every_input_and_output(self):
        self.assertEqual(self.check_stage("good"), 1)

    def test_silent_incomplete_or_stale_u8_stage_never_reuses_fixtures(self):
        for mode in ["silent", "incomplete", "missing-input", "stale-input", "wrong-output"]:
            with self.subTest(mode=mode), self.assertRaises(SystemExit):
                self.check_stage(mode)


if __name__ == "__main__":
    unittest.main()
