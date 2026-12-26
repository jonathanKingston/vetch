"""Run the historical scanner in isolation or join its same-attempt evidence."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import tempfile

# Main run 49832096689, artifact 17031285210. The JS digest is also in compact
# replay. The original verifier compares the certificate to the production tree.
OUTPUTS = {
    "scanner.mjs": "6119d910169423da293418b9bb1601edc86a2a1df9b394a1f6cd31b038394c61",
    "ScannerArtifact.lean": "80cb4d08da2e6339da9a004f6634af5fa98f6646e2f2cd9d14e774ba62680451",
}
SUCCESS = b"Lean scanner validator rejected 22 mutations; kernel rejected a forged certificate."
BUNDLE = {
    "charon": "2bc9a7f815e715332521ae6d6da5814c1a39509795264d4cd4523ad8392f086f",
    "charon-driver": "f9ac7900cb954dd3c7c912a9cbeda03c791bd95060184e6a95fe183aa401bfd8",
    "aeneas": "9d89ef81d2e098791828cbe3ae45f2d38d92a65d82664c0aff0c3ebe354a94af",
    "backends/lean/.lake/build/lib/lean/Aeneas.olean":
        "21ea9b9a701b4d1883608d83c02b4db4dee0ec158289e5b51c5b509dba114562",
}
# Native rehearsal is explicitly distinct from hosted evidence.
if platform.system() == "Darwin" and not os.getenv("GITHUB_ACTIONS"):
    BUNDLE.update({
        "charon": "57f186433b9b4c87f1ee35206ed0b0bc09e02ab4ca2e7b1ad36c78e7f546c090",
        "charon-driver": "ac210e763bf32655e6532349c4c938a69f05eb56c26d8711df43ceff5a20020a",
        "aeneas": "cf7c980c950a298595c48ecd9fab49df04a05494d77c3fb5698687180ee3c059",
    })
LEAN = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
RUST = "739adecd444342128b4ef32cbbd8352856cb1651"
NODE = "v24.22.1"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read(*cmd):
    return subprocess.check_output(cmd, text=True).strip()


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def identity():
    sha = read("git", "rev-parse", "HEAD")
    require(sha == os.environ["GITHUB_SHA"], "wrong checkout")
    require(not read("git", "status", "--porcelain", "--untracked-files=all"), "dirty checkout")
    run, attempt = (int(os.environ[k]) for k in ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT"))
    require(run > 0 and attempt > 0, "invalid run identity")
    mode = os.environ["PILOT_MODE"]
    require(mode in ("serial", "parallel"), "wrong comparison mode")
    entries = subprocess.check_output(["git", "ls-tree", "-rz", "HEAD"]).split(b"\0")
    excluded = (b"tools/lane_shadow/", b"tools/scanner_shadow/")
    production = b"".join(line + b"\0" for line in entries if line and
                          not line.split(b"\t", 1)[1].startswith(excluded)
                          and line.split(b"\t", 1)[1] != b".github/workflows/four-shadow.yml")
    require(hashlib.sha256(production).hexdigest() ==
            "02f16792ef60b473e1615c0b9e18adb4142e7110cb42a6b63d585ff21f5fd11b",
            "production tree changed since e3a53e91")
    return dict(mode=mode, lane="historical-scanner", sha=sha, tree=read("git", "rev-parse", "HEAD^{tree}"),
                run=run, attempt=attempt, lean=LEAN, rust=RUST, node=NODE,
                oracle="3769bd9cf01e5d05ab036a0cef144ded7c1ea92b",
                bundle=BUNDLE, outputs=OUTPUTS, passed=True)


def evidence(folder, expected):
    for name, checksum in OUTPUTS.items():
        require(digest(folder / name) == checksum, "baseline mismatch: " + name)
    log = folder / "scanner.log"
    require(log.read_bytes().splitlines().count(SUCCESS) == 1, "missing mutation result")
    return json.dumps(dict(expected, log=digest(log)), sort_keys=True) + "\n"


def join(folder, expected):
    require({p.name for p in folder.iterdir()} == {*OUTPUTS, "scanner.log", "receipt.json"}
            and all(p.is_file() and not p.is_symlink() for p in folder.iterdir()), "wrong inventory")
    require((folder / "receipt.json").read_bytes() == evidence(folder, expected).encode(),
            "wrong receipt")


def produce(folder, expected):
    bundle = Path(os.environ["AENEAS_DIR"])
    measured = {name: digest(bundle / name) for name in BUNDLE}
    require(measured == expected["bundle"], "bundle mismatch")
    require(LEAN in read("lean", "--version") and RUST in read("rustc", "-vV")
            and read("node", "--version") == NODE, "toolchain mismatch")
    folder.mkdir()
    with tempfile.TemporaryDirectory() as tmp:
        stage = Path(tmp).resolve()
        with (folder / "scanner.log").open("xb") as log:
            subprocess.run(["bash", "tools/scanner_shadow/scanner.sh", stage],
                           stdout=log, stderr=subprocess.STDOUT, check=True)
        shutil.copyfile(stage / "audit/dist/scanner.mjs", folder / "scanner.mjs")
        shutil.copyfile(stage / "audit/proof/generated/ScannerArtifact.lean", folder / "ScannerArtifact.lean")
    require(identity() == expected, "changed checkout")
    (folder / "receipt.json").write_text(evidence(folder, expected))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("action", choices=["run", "join"])
    parser.add_argument("folder", type=Path)
    args = parser.parse_args()
    expected = identity()
    if args.action == "run":
        produce(args.folder, expected)
    join(args.folder, expected)
    print("Verified", (args.folder / "receipt.json").read_text())


if __name__ == "__main__":
    main()
