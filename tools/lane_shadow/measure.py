"""Measure a completed pilot from GitHub Actions attempt metadata."""
from datetime import datetime
import json
import sys


def stamp(value):
    return datetime.fromisoformat(value.replace("Z", "+00:00")).timestamp()


def measure(run, jobs):
    if run["status"] != "completed" or run["conclusion"] != "success":
        raise ValueError("incomplete or unsuccessful comparison")
    start, end = stamp(run["created_at"]), stamp(run["updated_at"])
    names = ("scanner", "todo", "cli", "fixtures")
    keys = {m + " " + n for m in ("Serial", "Parallel") for n in names} | {"Shadow join"}
    if len(jobs) != len(keys) or {j["name"] for j in jobs} != keys or run["run_attempt"] != 1:
        raise ValueError("requires the nine first-attempt jobs")
    rows = {}
    for job in jobs:
        a, b = stamp(job["started_at"]), stamp(job["completed_at"])
        if (job["run_id"] != run["id"] or job["run_attempt"] != run["run_attempt"]
                or job["head_sha"] != run["head_sha"] or job["conclusion"] != "success"
                or not job["runner_name"] or not start <= a <= b <= end):
            raise ValueError("inconsistent job")
        rows[job["name"]] = dict(start=a, end=b, seconds=b-a)
    result = {"jobs": rows, "total_runner_minutes": sum(j["seconds"] for j in rows.values()) / 60,
              "wall_seconds": end-start}
    ready = start
    for mode in ("Serial", "Parallel", "Shadow"):
        group = sorted((v for k, v in rows.items() if k.startswith(mode + " ")), key=lambda v: v["start"])
        slot = ready
        for job in group:
            if job["start"] < slot:
                raise ValueError("overlap across sequential phases")
            job["dependency_wait"] = job["start"] - ready
            if mode == "Serial":
                job["after_previous_worker"] = job["start"] - slot
                slot = job["end"]
        finish = max(j["end"] for j in group)
        result[mode] = dict(wall_seconds=finish-ready, runner_minutes=sum(j["seconds"] for j in group)/60)
        ready = finish
    return result


if __name__ == "__main__":
    with open(sys.argv[1]) as f, open(sys.argv[2]) as g:
        run, page = json.load(f), json.load(g)
    if page["total_count"] != len(page["jobs"]):
        raise ValueError("incomplete job metadata")
    print(json.dumps(measure(run, page["jobs"]), indent=2))
