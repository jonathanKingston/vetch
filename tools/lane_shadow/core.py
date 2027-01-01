"""Produce local shadow copies with only the audited operations moved out."""
import argparse
import os
from pathlib import Path
import subprocess

from lanes import ROOT, digest, require

# One-based, inclusive source spans. Fail on any upstream edit, including context.
PINS = {
    "build.sh": "0e3ac6691f0cf34ec6488018bbdf967154671bfa7f37614c4d6271496a5aa160",
    "verify.py": "38a8d885de871fa33d26a10129143e54b04d29d5e0125efcb34a4ff2e35d063a",
}
MOVES = {
    "build.sh": [(1083, 1083, "scanner", "historical_scanner.sh"),
                 (1257, 1259, "fixtures", "certify_aeneas_units.py")],
    "verify.py": [(46, 47, "cli", "verify_cli_package.browser"),
                  (1078, 1080, "cli", "cli_parity/run.sh"),
                  (1081, 1083, "cli", "cli_equivalence/verify.sh")],
}
SAVE_BUILD = """
for item in original-todo dom-bindings.json functional-app functional-named functional-removal \\
            revised-teardown-source revised-named-source revised-full-source todo-dom.llbc; do
    mv "$staged/$item" "$PILOT_OUT/$item"
done
"""
SAVE_VERIFY = """
    dest = Path(os.environ["PILOT_OUT"])
    for src, name in ((shared_todo, "original-llbc"), (revised_todo, "revised-llbc"),
                      (aeneas_todo / "browser", "browser"), (aeneas_todo / "proof", "proof"),
                      (revised_aeneas, "revised-aeneas"), (retirement / "compact", "compact")):
        shutil.move(str(src), dest / name)
    shutil.copyfile(ROOT / "dist/scanner.mjs", dest / "scanner.mjs")
"""


def render(name):
    source = ROOT / "tools" / name
    require(digest(source) == PINS[name], "unaudited upstream edits")
    lines = source.read_text().splitlines(keepends=True)
    for start, end, lane, marker in MOVES[name]:
        require(marker in "".join(lines[start - 1:end]), "wrong source span")
        for index in range(start - 1, end):
            lines[index] = "\n"
        print(f"{name} {start}-{end} -> {lane} {marker}")
    text = "".join(lines)
    if name == "build.sh":
        return text + SAVE_BUILD
    require(text.count('"tools/build.sh"') == 1 and text.count('if __name__ ==') == 1, "wrong entry")
    return text.replace('"tools/build.sh"', '"target/four-build.sh"').replace(
        "if __name__ ==", SAVE_VERIFY + "\nif __name__ ==")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("action", choices=["audit", "run"])
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    out = args.output.resolve()
    os.chdir(ROOT)
    paths = {}
    for name in PINS:
        dest = (ROOT / "target" if args.action == "run" else out) / ("four-" + name)
        dest.parent.mkdir(exist_ok=True, parents=True)
        with dest.open("x") as stream:
            stream.write(render(name))
        paths[name] = dest
    subprocess.run(["bash", "-n", paths["build.sh"]], check=True)
    cmd = ["python3", "-B", paths["verify.py"]]
    env = dict(os.environ, PYTHONPATH=str(ROOT / "tools"), PILOT_OUT=str(out))
    if args.action == "audit":
        subprocess.run([*cmd, "--help"], env=env, check=True)
        return
    env["VALIDATION_PROFILE_JSONL"] = str(out / "certificate-timings.jsonl")
    subprocess.run([*cmd, "--aeneas-dir", env["AENEAS_DIR"], "--chrome", env["CHROME"],
                    "--chrome-no-sandbox", "--aeneas-todo", "--timings-json", out / "timings.json"],
                   check=True, env=env)
    subprocess.run(["git", "diff", "--exit-code", "--", "proof/generated"], check=True)
    require(not subprocess.check_output(["git", "ls-files", "--others", "--exclude-standard",
                                         "--", "proof/generated"]), "untracked generated proofs")


if __name__ == "__main__":
    main()
