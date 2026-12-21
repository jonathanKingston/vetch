"""Certify the installed compact LLBC scanner and its Aeneas counterpart."""
from functools import partial
from hashlib import sha256
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import threading

ROOT = Path(__file__).resolve().parents[1]
# Reviewed with the Lean renderers. Changing a pin alone cannot authorize new bytes.
ROUTES = {
    "llbc": ("target/scanner-unit-llbc", 22, "cd3b535a1d4f6d825db07665ed2394c63eaedb83196fbabf0a88bbdeacd6f8e5"),
    "aeneas": ("target/browser-fixtures/aeneas-scanner", 24, "76557141fccc32a938677bb50c83cd75707bfd522942f691908f95f9fdd27032"),
}


def source_pair(published):
    """Use the checked fresh export as the first input. Replay extracts independently."""
    accepted = json.loads((published / "report.json").read_bytes())
    source = accepted["sourceAcceptance"]
    run = Path(source["run"])
    if (accepted["complete"] is not True or accepted["frontend"] != "aeneas"
            or run.parent != published or not run.name.startswith("run-")):
        raise ValueError("missing checked scanner source attempt")
    raw = (run / "report.json").read_bytes()
    report = json.loads(raw)
    if report["complete"] is not True or sha256(raw).hexdigest() != source["reportSha256"]:
        raise ValueError("changed scanner source report")
    pair = run / "unit.json", run / "manifest.json"
    for file in pair:
        digest = sha256(file.read_bytes()).hexdigest()
        if digest != report["files"][file.name] or digest != accepted["bindings"][str(file)]:
            raise ValueError(f"changed scanner source input {file.name}")
    return pair


def stage_browser(replay, site, revision, files):
    report = json.loads((replay / "report.json").read_bytes())
    if (report["complete"] is not True or report["proofRevision"] != revision
            or report["compilerRevision"] != revision or set(report["routes"]) != set(ROUTES)):
        raise ValueError("incomplete compact scanner replay or wrong revision")
    (site / "browser").mkdir()
    page = "browser/scanner-unit-llbc-test.html"
    shutil.copyfile(ROOT / page, site / page)
    for route, (directory, edits, digest) in ROUTES.items():
        result = report["routes"][route]
        if len(result["mutations"]) != edits or len(set(result["mutations"])) != edits:
            raise ValueError(f"missing {route} byte mutations")
        folder = replay / f"parity-{route}"
        raw = (folder / "report.json").read_bytes()
        receipt = json.loads(raw)
        if (receipt != result["parity"] or receipt["complete"] is not True
                or receipt["frontend"] != route or set(receipt["publishedFiles"]) != set(files)
                or sha256(raw).hexdigest() != report["artifacts"][f"parity-{route}/report.json"]["sha256"]):
            raise ValueError(f"invalid {route} parity receipt")
        target = site / directory
        target.mkdir(parents=True)
        for name in files:
            data = (folder / name).read_bytes()
            if sha256(data).hexdigest() != receipt["publishedFiles"][name]:
                raise ValueError(f"changed {route} browser artifact {name}")
            if name in ("scanner.mjs", "scanner.d.mts"):
                key = name.replace("scanner.", f"scanner-{route}.")
                if data != (replay / key).read_bytes() or sha256(data).hexdigest() != report["artifacts"][key]["sha256"]:
                    raise ValueError(f"uncertified {route} {name}")
            (target / name).write_bytes(data)
        module = (target / "scanner.mjs").read_bytes()
        runtime = (target / "scalar-add.mjs").read_bytes()
        if (sha256(module).hexdigest() != digest or sha256(runtime).hexdigest() != report["runtime"]["sha256"]
                or len(runtime) != 182 or len(module) + len(runtime) > 2048):
            raise ValueError(f"wrong compact {route} module or raw size")
        (target / "report.json").write_bytes(raw)
    return page


def browser(replay, chrome, no_sandbox, revision, files):
    with tempfile.TemporaryDirectory() as folder:
        site = Path(folder)
        page = stage_browser(replay, site, revision, files)
        handler = partial(SimpleHTTPRequestHandler, directory=site)
        with ThreadingHTTPServer(("127.0.0.1", 0), handler) as server:
            thread = threading.Thread(target=server.serve_forever, daemon=True)
            thread.start()
            try:
                for route in ROUTES:
                    url = f"http://127.0.0.1:{server.server_port}/{page}?frontend={route}"
                    expected = f"SCANNER UNIT {route.upper()} PASS"
                    result = subprocess.run([
                        "node", ROOT / "tools/browser_completion.mjs", chrome, url,
                        expected, "Running scanner correctness checks…", replay / f"browser-{route}",
                        *(["--no-sandbox"] if no_sandbox else [])],
                        text=True, capture_output=True, timeout=45, check=True)
                    if f'<p id="result">{expected}</p>' not in result.stdout:
                        raise ValueError(f"compact {route} browser did not finish")
                    print(f"Chromium passed compact {route} scanner on the certified bytes.", flush=True)
            finally:
                server.shutdown()
                thread.join()


def verify_compact_scanner(bundle, llbc, work, chrome, no_sandbox, files, run):
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    work.mkdir()
    # Keep the compact-control profile distinct from ordinary Core emission.
    target = ROOT / "target/compact-scanner"
    debug = target / "debug"
    emitter = debug / "scalar-unit-emit"
    run(["cargo", "build", "--locked", "--manifest-path", "emitter/Cargo.toml",
         "--features", "backend-js/compact-control", "--target-dir", target,
         "--bin", "scalar-unit-emit", "--bin", "scalar-unit-check"])
    checked = source_pair(ROOT / ROUTES["aeneas"][0])
    for route, pair in (("llbc", (llbc, ROOT / "scanner-scalar-unit.json")), ("aeneas", checked)):
        run([emitter, route, *pair, work / f"scanner-{route}.mjs"])
    legacy = ROOT / "target/legacy-reference/dist"
    for ext in ("mjs", "d.mts"):
        if (work / f"scanner-llbc.{ext}").read_bytes() != (ROOT / f"dist/scanner.{ext}").read_bytes():
            raise ValueError(f"Installed scanner.{ext} differs from the compact LLBC replay")
    if (legacy / "scalar-add.mjs").read_bytes() != (ROOT / "dist/scalar-add.mjs").read_bytes():
        raise ValueError("Installed scanner runtime differs from the checked oracle runtime")
    replay = work / "replay"
    run(["node", "tools/test_compact_scanner.mjs", "--compiler-revision", revision,
         "--bundle", bundle, "--candidates", work, "--dist", legacy,
         "--emitter", emitter, "--checker", debug / "scalar-unit-check",
         "--tsc", ROOT / "node_modules/typescript/bin/tsc", "--out", replay])
    browser(replay, chrome, no_sandbox, revision, files)
