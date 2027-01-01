"""Executable schema for the public Vetch progress snapshot, version 1."""
import hashlib
import json
import math
import re
from datetime import datetime


def check(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def blob(raw):
    return hashlib.sha1(b'blob %d\0' % len(raw) + raw).hexdigest()

def exact(root, entries, p):
    check(p in entries, "Unknown source input")
    data = (root/p).read_bytes()
    check(blob(data) == entries[p], 'Unexpected Git blob ' + p)
    return data

def one(items, label):
    items = list(items)
    check(len(items) == 1, 'Expected exactly one ' + label)
    return items[0]

def job(run, name):
    return one((j for j in run['jobs'] if j['name'] == name), name)


PROOF = "Pinned Linux certificates"
FULL = "Pinned Linux verification"
GATE = "Vetch merge gate"
QUICK = "Quick checks"
ASSETS = """CNAME architecture/index.html dist/scalar-add.mjs dist/scanner.mjs
index.html scanner/index.html scanner/kernel.mjs scanner/measurements.json
scanner/run.mjs scanner/scanner-js-vm.mjs scanner/scanner-kernel.bin
scanner/scanner-vm.wasm scanner/scanner-wasm-vm.mjs scanner/scanner.wasm
site-header.css sizes/index.html style.css vetch-pod.svg vetch-wordmark.svg"""
INPUTS = "SYNTAX-ROADMAP.md tools/proof_coverage.json"


def canonical(data):
    return (json.dumps(data, ensure_ascii=False, allow_nan=False, sort_keys=True, indent=2) + "\n").encode()


def fields(obj, names):
    check(type(obj) is dict and set(obj) == set(names.split()), "Expected fields " + names)


def count(value, minimum=1):
    check(type(value) is int and value >= minimum, "Invalid count")


def number(value):
    check(type(value) in (int, float) and math.isfinite(value) and value > 0, "Invalid measurement")


def digest(value, length=64):
    check(type(value) is str and re.fullmatch("[a-f0-9]{%d}" % length, value), "Invalid digest")


def stamp(value):
    check(datetime.strptime(value, "%Y-%m-%dT%H:%M:%SZ").strftime("%Y-%m-%dT%H:%M:%SZ") == value,
          "Expected UTC second")
    return value


def validate_run(run, cutoff):
    fields(run, "attempt branch event id jobs result sha start status workflow")
    count(run["attempt"])
    count(run["id"])
    digest(run["sha"], 40)
    check((run["branch"], run["event"], run["workflow"]) ==
          ("main", "push", ".github/workflows/verify.yml"), "Unexpected workflow")
    check(stamp(run["start"]) <= cutoff, "Run after capture")
    seen = set()
    for j in run["jobs"]:
        fields(j, "attempt end head id name result run runner start status")
        count(j["id"])
        count(j["run"])
        count(j["attempt"])
        check((j["attempt"], j["run"], j["head"], j["runner"]) ==
              (run["attempt"], run["id"], run["sha"], "ubuntu-24.04"), "Job identity")
        check(j["id"] not in seen, "Duplicate job")
        seen.add(j["id"])
        check(run["start"] <= stamp(j["start"]) <= cutoff, "Job start")
        if j["status"] == "completed":
            check(j["start"] <= stamp(j["end"]) <= cutoff and j["result"] == "success",
                  "Incomplete required job")
        else:
            check(j["status"] == "in_progress" and j["name"] in (FULL, GATE)
                  and j["end"] is None and j["result"] is None, "Unverified job")
    complete = (run["status"], run["result"]) == ("completed", "success")
    check(complete or (run["status"], run["result"]) == ("in_progress", None), "Run status")
    names = {QUICK, FULL, PROOF}
    if complete or any(j["name"] == GATE for j in run["jobs"]):
        names.add(GATE)
    check(len(run["jobs"]) == len(names) and {j["name"] for j in run["jobs"]} == names, "Job set")
    check(all(job(run, QUICK)["end"] <= job(run, name)["start"] for name in (FULL, PROOF)),
          "Invalid quick check order")
    if complete or GATE in names:
        check(job(run, FULL)["result"] == "success", "Full verification incomplete")
    if GATE in names:
        check(max(job(run, name)["end"] for name in (FULL, PROOF)) <= job(run, GATE)["start"],
              "Invalid gate order")
    if complete:
        check(job(run, GATE)["result"] == "success", "Missing successful gate")


def validate_source(source):
    fields(source, "schema artifacts as_of assets commits comparisonRun compiler inputs pages proofRun runs")
    check(type(source["schema"]) is int and source["schema"] == 1, "Snapshot schema")
    cutoff = stamp(source["as_of"])
    digest(source["pages"], 40)
    for key, required in (("inputs", INPUTS), ("assets", ASSETS)):
        fields(source[key], required)
        for value in source[key].values():
            digest(value, 40)
    for pr, item in source["commits"].items():
        fields(item, "sha title landed")
        digest(item["sha"], 40)
        check(pr.isdecimal() and stamp(item["landed"]) <= cutoff, "Commit date or number")
        check(isinstance(item["title"], str) and item["title"].isprintable(), "Commit title")
    runs = source["runs"]
    for key, run in runs.items():
        validate_run(run, cutoff)
        check(key == str(run["id"]), "Run key")
    count(source["proofRun"])
    count(source["comparisonRun"])
    proof = runs[str(source["proofRun"])]
    full = runs[str(source["comparisonRun"])]
    check(proof["sha"] == source["compiler"] and full["start"] <= proof["start"], "Revision or run order")
    check(full["result"] == "success", "Incomplete comparison")
    fields(source["artifacts"], "certificates previous verification")
    for role, artifact in source["artifacts"].items():
        fields(artifact, "created expires head id name run sha256 size")
        count(artifact["run"])
        count(artifact["id"])
        count(artifact["size"])
        digest(artifact["sha256"])
        run = proof if role == "certificates" else full
        j = job(run, FULL if role == "verification" else PROOF)
        name = "compiler-verification-log" if role == "verification" else "certificate-shard-log"
        check((artifact["run"], artifact["head"], artifact["name"]) ==
              (run["id"], run["sha"], name), "Artifact scope")
        check(j["result"] == "success" and j["start"] <= stamp(artifact["created"]) <= j["end"]
              and stamp(artifact["expires"]) > artifact["created"], "Artifact attempt or clock")
    if proof["id"] == full["id"]:
        check(source["artifacts"]["certificates"] == source["artifacts"]["previous"], "Certificate identity")


def validate_certificate(c):
    fields(c, "exports exports_without_mutations fixtures local manifest_sha256 mutations omitted_exports "
              "registry_exports scanner_controls")
    digest(c["manifest_sha256"])
    for key in ("exports", "fixtures", "mutations"):
        count(c[key])
    check(c["omitted_exports"] == c["exports_without_mutations"] == [] and
          c["mutations"] >= c["exports"] >= c["fixtures"], "Incomplete controls")
    reg = c["registry_exports"]
    check(type(reg) is list and len(reg) == len(set(reg)) and
          all(re.fullmatch(r"\w+\.\w+", name) for name in reg), "Registry exports")
    loc = c["local"]
    fields(loc, "feature_functions overlap percent shared_aeneas shared_llbc unique")
    for key in ("shared_llbc", "shared_aeneas", "overlap", "unique"):
        count(loc[key], 0)
    count(loc["feature_functions"])
    local = loc["shared_llbc"] + loc["shared_aeneas"]
    check(loc["overlap"] <= min(loc["shared_llbc"], loc["shared_aeneas"]) and
          local - loc["overlap"] == loc["unique"] <= loc["feature_functions"], "Registration overlap")
    check(type(loc["percent"]) in (int, float) and
          loc["percent"] == round(100 * loc["unique"] / loc["feature_functions"], 1), "Registration rate")
    check(local + len(reg) == c["exports"], "Export count")
    controls = c["scanner_controls"]
    fields(controls, "bytes executor parser total")
    for value in controls.values():
        count(value, 0)
    check(controls["total"] == controls["bytes"] + controls["executor"] + controls["parser"] > 0,
          "Scanner controls")


def validate_comparison(p):
    fields(p, "benchmark benchmark_sha256 compiler configuration counter_seeded_per_replay emitter_seconds "
              "replay_file scanner scanner_inputs_sha256")
    count(p["counter_seeded_per_replay"])
    fields(p["configuration"], "lean node rust")
    check(all(isinstance(v, str) and v and v.isprintable() for v in p["configuration"].values()),
          "Missing replay configuration")
    check(re.fullmatch(r"vetch/vetch/target/retirement-[\w-]+/compact/replay/report.json", p["replay_file"]),
          "Replay source")
    fields(p["scanner_inputs_sha256"], "native node scanner_unit.mjs scanner_unit_cases.mjs")
    for value in p["scanner_inputs_sha256"].values():
        digest(value)
    fields(p["scanner"], "llbc aeneas")
    workloads = set()
    for route, s in p["scanner"].items():
        fields(s, "browser histories module mutations todo_abi transitions")
        fields(s["module"], "bytes sha256")
        digest(s["module"]["sha256"])
        count(s["module"]["bytes"])
        for key in ("histories", "mutations", "transitions", "todo_abi"):
            count(s[key])
        check(s["browser"] == f"SCANNER UNIT {route.upper()} PASS", "Scanner replay incomplete")
        workloads.add((s["histories"], s["transitions"]))
    check(len(workloads) == 1, "Scanner scopes differ")
    fields(p["emitter_seconds"], "host wasm")
    for value in p["emitter_seconds"].values():
        if value is not None:
            number(value)
    digest(p["benchmark_sha256"])
    b = p["benchmark"]
    fields(b, "chrome n rounds variants")
    count(b["n"])
    check(b["n"] == 100 and b["chrome"].startswith("Google Chrome for Testing "), "Benchmark setup")
    count(b["rounds"])
    fields(b["variants"], "default shared")
    headings = set()
    for variant in b["variants"].values():
        fields(variant, "sizes timings")
        fields(variant["sizes"], "counter.mjs scanner.mjs todo-app.mjs")
        for sizes in variant["sizes"].values():
            fields(sizes, "raw gzip min min_gzip")
            for value in sizes.values():
                count(value)
        times = variant["timings"]
        fields(times, "add_100 clear_completed filter_30_routes scanner_headings scanner_mib_per_s "
                      "startup_100_saved startup_empty toggle_all_twice toggle_each_100")
        count(times["scanner_headings"])
        headings.add(times["scanner_headings"])
        for value in times.values():
            number(value)
    check(len(headings) == 1, "Benchmark inputs differ")


def validate(d):
    fields(d, "comparison coverage identical_manifest previous_certificate registration source")
    source = d["source"]
    validate_source(source)
    current, previous = d["coverage"], d["previous_certificate"]
    validate_certificate(current)
    validate_certificate(previous)
    same = current["manifest_sha256"] == previous["manifest_sha256"]
    check(d["identical_manifest"] is same, "Manifest identity")
    if same:
        check(all(current[k] == previous[k] for k in ("exports", "fixtures", "mutations")),
              "Inconsistent manifest totals")
    if source["proofRun"] == source["comparisonRun"]:
        check(previous == current, "Conflicting certificate results")
    r = d["registration"]
    fields(r, "registered total percent unregistered_by_file")
    count(r["registered"], 0)
    count(r["total"])
    loc = current["local"]
    check(type(r["percent"]) in (int, float), "Invalid registration percentage")
    check((r["registered"], r["total"], r["percent"]) ==
          (loc["unique"], loc["feature_functions"], loc["percent"]), "Fixture inventory mismatch")
    gaps = r["unregistered_by_file"]
    for path, value in gaps.items():
        check(re.fullmatch(r"tools/[\w/]+\.rs", path), "Unexpected fixture path")
        count(value)
    check(sum(gaps.values()) == r["total"] - r["registered"], "Gap count")
    validate_comparison(d["comparison"])
    check(d["comparison"]["compiler"] == source["runs"][str(source["comparisonRun"])]["sha"],
          "Wrong comparison compiler")

def successor(old, new):
    """A new capture may fill in completed jobs. It cannot roll evidence back."""
    check(new["as_of"] > old["as_of"], "Append a newer snapshot")
    for key in ("proofRun", "comparisonRun"):
        before = old["runs"][str(old[key])]
        after = new["runs"][str(new[key])]
        check(after["start"] >= before["start"], "Run moved backwards")
        if after["id"] == before["id"]:
            check(after["sha"] == before["sha"] and after["attempt"] >= before["attempt"],
                  "Run identity moved backwards")
            if before["result"] == "success" and after["attempt"] == before["attempt"]:
                check(after["result"] == "success", "Lost completed gate")
    for number, entry in old["commits"].items():
        check(new["commits"].get(number) == entry, "Changed historical commit reference")
