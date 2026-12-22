"""Run Aeneas tree exports in one preloaded Lean source environment."""
import json
import os
from pathlib import Path
import re
import tempfile


# Run the exporter against the environment Lean already loaded for these imports.
# Only the checked module identifier enters Lean syntax. Paths, flags and root
# names stay in JSON beside the command, even when a path contains Lean syntax.
EXPORT_BATCH = """import ExportAeneasScalar
import @IMPORT@
open Lean Elab Command in
run_cmd do
  let some folder := (System.FilePath.mk (← getFileName)).parent
    | throwError "expected exporter batch directory"
  let requests ← match Json.parse (← IO.FS.readFile (folder / "requests.json")) >>= fromJson? (α := List (List String)) with
    | .ok requests => pure requests
    | .error message => throwError "{message}"
  unless !requests.isEmpty && requests.length ≤ 256 && requests.all (fun r => r.head? == some "@MODULE@") do
    throwError "expected 1..256 requests for one source module"
  let env ← getEnv
  let mut results := #[]
  for request in requests do
    let result ← liftIO do
      try
        let code ← AeneasExport.fromEnvironment env request
        pure (Json.mkObj [("exit_code", toJson code.toNat), ("error", toJson "")])
      catch error =>
        pure (Json.mkObj [("exit_code", toJson (1 : Nat)), ("error", toJson (toString error))])
    results := results.push result
  IO.FS.writeFile (folder / "report.json") (Json.compress (.arr results))
"""


def run_export_batch(run, env, requests, *, keep=None):
    """Return ordered outcomes. Only an explicit failed request is a soft refusal.

    keep is the public certificate's pair of receipt paths. The temporary
    command and its inputs never enter the Lean source or certificate tree.
    """
    if (not 1 <= len(requests) <= 256 or any(len(r) < 5 for r in requests)
            or any(r[0] != requests[0][0] for r in requests)):
        raise AssertionError("expected 1..256 requests for one source module")
    name = requests[0][0]
    if not isinstance(name, str) or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*", name):
        raise AssertionError("invalid source module name")
    module = ".".join(f"«{part}»" for part in name.split("."))
    paths = [Path(path) for request in requests for path in request[2:4]]
    if keep:
        paths.extend(keep)
    for path in paths:
        if os.path.lexists(path):
            raise AssertionError(f"export output already exists: {path}")
    if len({path.resolve() for path in paths}) != len(paths):
        raise AssertionError("duplicate export output paths")

    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        script = work / "ExportBatch.lean"
        script.write_text(EXPORT_BATCH.replace("@IMPORT@", module).replace("@MODULE@", name), encoding="utf-8")
        manifest = json.dumps([[str(arg) for arg in request] for request in requests]).encode()
        (work / "requests.json").write_bytes(manifest)
        result = run(["lean", "-j1", "-M8192", "-DElab.async=false", "-DwarningAsError=true",
                      f"--root={work}", script], env)
        if result.stdout or result.stderr:
            raise AssertionError(f"unexpected exporter output: {result.stdout}{result.stderr}")
        try:
            report = (work / "report.json").read_bytes()
            entries = json.loads(report)
        except (OSError, ValueError) as exc:
            raise AssertionError("missing or malformed exporter batch report") from exc

    if not isinstance(entries, list) or len(entries) != len(requests):
        raise AssertionError("incomplete exporter report")
    for request, entry in zip(requests, entries, strict=True):
        if (not isinstance(entry, dict) or entry.keys() != {"exit_code", "error"}
                or type(entry["exit_code"]) is not int or entry["exit_code"] not in (0, 1)
                or not isinstance(entry["error"], str) or (not entry["exit_code"] and entry["error"])):
            raise AssertionError(f"invalid exporter report for {request[1]}")
        if entry["exit_code"] == 0:
            for path in map(Path, request[2:4]):
                if path.is_symlink() or not path.is_file():
                    raise AssertionError(f"missing export output: {path}")
    if keep:
        for path, data in zip(keep, (manifest, report), strict=True):
            with path.open("xb") as destination:
                destination.write(data)
    return entries
