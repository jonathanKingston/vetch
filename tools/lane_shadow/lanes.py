"""Local, additive TodoMVC and CLI rehearsals. Never substitute for tools/verify.py."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools/scanner_shadow"))
from scanner_shadow import BUNDLE, LEAN, NODE, RUST, digest, identity, read, require

# Deterministic bytes and inventories from main run 49832096689. LLBC and
# object files can vary by host. Check those against the fresh input stamps.
TODO = {
    "javascript": "3ec5cf11f7113c386cd09b510677c81f716a2c33e71e5e371cb6084c60cc5048",
    "declarations": "ffaa841cb43b2eb2274b71dc1e6b58d3fa84a2950d81772321c6054195e76d7f",
}
SCANNERS = {
    "scanner-llbc.mjs": "cd3b535a1d4f6d825db07665ed2394c63eaedb83196fbabf0a88bbdeacd6f8e5",
    "scanner-aeneas.mjs": "76557141fccc32a938677bb50c83cd75707bfd522942f691908f95f9fdd27032",
    "scanner-llbc.d.mts": "bc2d13f66da3fa2db73b08fc9534a995baf74523fb9e3a7603bd119228d2b881",
    "scanner-aeneas.d.mts": "93b5d552e2d9691de6f23b6ddc3f6a517af658e1004e38e6ea8e79ee8871dcce",
}
CLI_REPORTS = """audit bool-vectors consumed-records equivalence indexed inventory live-products
nested-vectors numeric-vectors ordered-pushes owned-outputs package-proof paired-reads plain-values
private-rows push-remove record-options record-vectors returned-vectors result-inputs returned-views
reviewed scalar-dispatch scalar-fields scalar-options text-arguments standalone unit-results
vector-index vector-offsets word-fields word-removal word-vectors""".split()


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()


def fingerprint(obj):
    return hashlib.sha256(canonical(obj)).hexdigest()


def info(lane):
    expected = identity()
    del expected["outputs"]
    bundle = Path(os.environ["AENEAS_DIR"])
    require(all(digest(bundle / f) == v for f, v in BUNDLE.items()), "bundle drift")
    require(LEAN in read("lean", "--version") and RUST in read("rustc", "-vV")
            and read("node", "--version") == NODE, "toolchain drift")
    chrome = Path(os.environ["CHROME"])
    require(read(chrome, "--version").endswith(" 131.0.6778.85"), "Chrome drift")
    return dict(expected, lane=lane, browser=digest(chrome),
                original=(ROOT / "tools/fixtures/original-todo-revision").read_text().strip())


def receipt(stage, expected):
    hashes = {}

    def file(key):
        path = stage / key
        require(path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(stage),
                "missing or indirect output " + key)
        hashes[key] = digest(path)
        return hashes[key]

    def report(key):
        file(key)
        return json.loads((stage / key).read_bytes())

    def browser(prefix, sentinel):
        r = report(prefix + "/result.json")
        require(r["valid"] is True and not r.get("reason") and r["expected"] == sentinel, prefix)
        file(prefix + "/page.html")
        require(f'<p id="result">{sentinel}</p>' in (stage / prefix / "page.html").read_text(), prefix)

    file("run.log")
    if expected["lane"] == "todo":
        r = report("proof/report.json")
        require(r["complete"] is True and r["revision"] == expected["original"], "todo revision")
        require(fingerprint(r["checks"]) == "6700f4d459f712ab6a3fdfc9fd619ceeba73a4ef749328b78003bc9a88729edd",
                "wrong proof checks or verdicts")
        for item in r["checks"]:
            for ext in ("stdout", "stderr"):
                file(f'proof/{item["label"]}.{ext}')
        for key, path in (("llbc", "todo-dom.llbc"), ("rust", "source/src/todo.rs"),
                          ("bindings", "dom-bindings.json")):
            require(file("original-todo/" + path) == r["inputs"][key]["sha256"], key)
        built = report("browser/build.json")
        require(built["complete"] is True and built["revision"] == r["revision"]
                and built["frontend"] == "aeneas", "wrong browser fixture")
        for key, value in built["files"].items():
            require(file("browser/" + key) == value, key)
        for label, ext in (("javascript", "mjs"), ("declarations", "d.mts")):
            require(file("browser/dist/todo-dom." + ext) == r["application"][label]["sha256"]
                    == TODO[label] == file("proof/emitted/application/todo-dom." + ext)
                    == file("proof/emitted/application/repeat." + ext), label)
        for route, sentinel in (("abi", "APP ABI PASS"), ("ordinary", "TODO BROWSER PASS"),
                                ("host-throw", "UNMOUNT HOST THROW PASS")):
            browser("browser/chromium/" + route, sentinel)
        llbc = report("original-llbc/build.json")
        require(llbc["complete"] is True and llbc["revision"] == r["revision"]
                and llbc.get("frontend", "llbc") == "llbc", "wrong original LLBC")
        for name, stamp in llbc["files"].items():
            require(file("original-llbc/" + name) == stamp, name)
        for frontend, build in (("llbc", llbc), ("aeneas", built)):
            for name, stamp in build["inputs"].items():
                require(file("original-todo/" + name) == stamp, name)
            for ext in ("mjs", "d.mts"):
                base = f"original-todo/todo-shared-{frontend}/"
                require(file(base + "first/todo-dom." + ext) == file(base + "repeat/todo-dom." + ext)
                        == build["files"]["dist/todo-dom." + ext], frontend)
        browser("original-llbc/chromium/ordinary", "TODO BROWSER PASS")
        browser("original-llbc/chromium/abi", "APP ABI PASS")

        checked = report("functional-app/receipt.json")
        require(checked == report("revised-aeneas/receipt.json"), "revised receipt")
        for key, path in (("original", "revised-full-source/todo-dom.llbc"), ("bindings", "dom-bindings.json"),
                          ("projection", "functional-app/todo-dom.llbc"), ("source", "functional-app/TodoDom.lean"),
                          ("object", "functional-app/TodoDom.olean"), ("callbacks", "functional-app/sites.json"),
                          ("namedObject", "functional-app/AeneasNamedCallbacks.olean"),
                          ("roles", "revised-aeneas/checked/roles.json"),
                          ("teardown", "revised-aeneas/checked/schedule.json")):
            require(file(path) == checked[key], key)
        for name in ("storage", "mount", "actions", "roles", "wrong-focus", "role-space", "unmount",
                     "schedule", "reject-mutant", "assemble"):
            file("functional-app/" + name + ".log")
        for name, scope in (("named", "named"), ("removal", "teardown")):
            witness = report(f"functional-{name}/receipt.json")
            require(witness["scoped"] == file(f"revised-{scope}-source/todo-dom.llbc")
                    and witness["bindings"] == checked["bindings"], name)
        for frontend in ("llbc", "aeneas"):
            prefix = "revised-" + frontend + "/"
            build = report(prefix + "build.json")
            require(build["complete"] is True and build["frontend"] == frontend
                    and build["bindings"] == checked["bindings"] and build["source"] ==
                    (checked["source"] if frontend == "aeneas" else file("todo-dom.llbc")), frontend)
            for name, stamp in build["files"].items():
                require(file(prefix + name) == stamp, name)
            for ext, pin in (("mjs", "1d84fca031dfd9122a44e3a695775296283cb081c14fec97ba5e53b3cb8d88ba"),
                             ("d.mts", "df1e9c04b70c12b323e0c63d0234004aadf5ca68705f28027f6c0756eb2d6d59")):
                require(file(prefix + "dist/todo-dom." + ext) == file(prefix + "repeat/todo-dom." + ext)
                        == file(prefix + "abi/shared." + ext) == checked["hashes"]["todo-dom." + ext]
                        == pin, "independent revised " + ext)
            browser(prefix + "chromium/ordinary", "TODO BROWSER PASS")
            browser(prefix + "chromium/differential", "REVISED APP ABI PASS")
        require((stage / "run.log").read_text().count(
            "Chromium renderer matched production in 5 successive draws and 2 failure scenarios") == 1,
            "missing LLBC renderer")
    else:
        require(expected["lane"] == "cli", "wrong lane")
        rows = {name: report(f"cli/{name}/report.json") for name in CLI_REPORTS}
        package = report("cli/build/package/package.json")
        for name, key in (("shared", "sha256"), ("standalone", "standalone"), ("reviewed", "reviewed")):
            require(file("cli/build/package/llbc-emit-js-" + name) == package[key], name)
        eq = rows["equivalence"]
        require(eq["reference"] == expected["oracle"] and eq["summary"]["validPairs"] == 101
                and eq["summary"]["positiveGaps"] == 0 and eq["summary"]["refusals"] == 46
                and rows["audit"]["summary"] == {"emitted": 152, "refused": 255}, "CLI audit")
        proof = rows["package-proof"]
        require(fingerprint(proof) == "f4cfc47932b2aaae474d071766a1bcb4ed74dd5eead37c5312907dc5a15904ac",
                "wrong package proof, mutation inventory or ledger")
        for name, value in SCANNERS.items():
            require(file("compact/" + name) == value, name)
        for route in ("llbc", "aeneas"):
            name = f"scanner-{route}.mjs"
            require(file("cli/package-proof/" + name) == proof["programs"][route] == SCANNERS[name], route)
        for ext in ("mjs", "d.mts"):
            require(file("cli/site/dist/scanner." + ext) == file("cli/equivalence/scanner/dist/scanner." + ext)
                    == SCANNERS["scanner-llbc." + ext], ext)
        for pkg, folder in (("production", "site/dist"), ("original", "equivalence/original/shared/dist")):
            for name, stamp in eq["packages"][pkg]["shared"].items():
                require(file("cli/" + folder + "/" + name) == stamp, name)
        for name in ("original", "revised", "counter"):
            browser("cli/chromium/" + name, "BROWSER PASS" if name == "counter" else "TODO BROWSER PASS")
        return canonical(dict(expected, evidence=hashes))
    if expected["lane"] == "todo":
        import scanner_shadow as scanner
        require(file("scanner.mjs") == scanner.OUTPUTS["scanner.mjs"], "different scanner")
        stages = report("timings.json")["records"]
        require(len(stages) == 68 and all(x["status"] == "passed" for x in stages), "incomplete verifier")
        named = [x["name"] for x in stages if not x["name"].startswith("command:")]
        require(fingerprint(named) == "a5c39833478286a18c897c649a707b695d1afa228bd553063f61b189d0e63176",
                "missing or duplicate stage")
        file("certificate-timings.jsonl")
        records = [json.loads(line) for line in (stage / "certificate-timings.jsonl").read_bytes().splitlines()]
        for script in ("verify_aeneas_todo_clean", "verify_aeneas_ordered", "verify_aeneas_named",
                       "verify_aeneas_revised_source"):
            require([x["status"] for x in records if "/" + script + ".mjs " in x["name"]] == ["passed"], script)
        replay = report("compact/replay/report.json")
        require(replay["complete"] is True and replay["proofRevision"] == replay["compilerRevision"]
                == expected["sha"], "scanner replay")
        for name, value in SCANNERS.items():
            require(file("compact/replay/" + name) == replay["artifacts"][name]["sha256"] == value, name)
        for route in ("llbc", "aeneas"):
            browser("compact/replay/browser-" + route, f"SCANNER UNIT {route.upper()} PASS")
    return canonical(dict(expected, evidence=hashes))


def join(stage, expected):
    path = stage / "receipt.json"
    require(path.is_file() and not path.is_symlink() and path.read_bytes() == receipt(stage, expected),
            "missing or mismatched receipt")


def main():
    p = argparse.ArgumentParser()
    p.add_argument("action", choices=["run", "join"])
    p.add_argument("lane", choices=["todo", "cli"])
    p.add_argument("stage", type=Path)
    a = p.parse_args()
    stage = a.stage.resolve()
    os.chdir(ROOT)
    expected = info(a.lane)
    path = stage / "receipt.json"
    if a.action == "run":
        stage.mkdir()
        with (stage / "run.log").open("xb") as log:
            subprocess.run(["bash", f"tools/lane_shadow/{a.lane}.sh", stage],
                           stdout=log, stderr=subprocess.STDOUT, check=True)
        require(expected == info(a.lane), "input drift")
        data = receipt(stage, expected)
        with path.open("xb") as out:
            out.write(data)
    join(stage, expected)
    print("Verified", a.lane, digest(path))


if __name__ == "__main__":
    main()
