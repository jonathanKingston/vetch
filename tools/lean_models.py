"""Static proof batches in tools/build.sh and the focused lean-models runner."""
import argparse
from collections import deque
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import os
from pathlib import Path
import subprocess
import sys

# Direct local imports. The tooling tests compare these with Lean's parser.
IMPORTS = {
    "ScalarBitOps": ("CoreScalar",),
    "ScalarWrapping": ("ScalarBitOps",),
    "ScalarCompare": ("CoreScalar",),
    "CoreUnsignedValues": ("CoreScalar",),
    "LlbcUnsigned": ("CoreUnsignedValues",),
    "LiveRecordUpdates": ("LiveWordFields",),
    "CoreByteBoundsReuse": ("CoreScalar", "CoreByteSlices"),
    "LlbcFixedArray": ("CoreScalar", "CoreArrays"),
    "LlbcProjectedRecord": ("CoreRecordStorage",),
    "CoreStorageEffects": ("CoreRecordStorage",),
    "CoreRecordPaths": ("CoreRecords",),
    "CoreCalls": ("CoreScalar",),
    "CoreControl": ("CoreCalls",),
    "ScalarCallLinking": ("CoreCalls",),
    "CoreAddJs": ("CoreScalar",),
    "CoreScalarJs": ("CoreAddJs",),
    "LlbcCheckedAdd": ("ScalarEmitter",),
    "BrowserGuards": ("BrowserWire",),
    "TodoSnapshot": ("BrowserGuards",),
    "BrowserJson": ("BrowserGuards",),
    "BrowserBoundary": ("BrowserPlatform", "TodoSnapshot", "BrowserJson"),
    "CoreHostResult": ("BrowserBoundary",),
    "CoreRenderer": ("CoreHostResult",),
    "CoreInitialObservation": ("LlbcDelegatedSave",),
}


def models(names, flags=(), *, emit=False):
    return [(name, flags, emit) for name in names.split()]


SINGLE = ("-j1",)
LIMITED = ("-j1", "-M2048", "-DElab.async=false")

# In serial build order. Keep the barriers around the temporary proof, scalar
# bindings and browser generation in build.sh. Only named outputs are written.
BATCHES = {
    "core": [
        *models("CoreScalar ScalarBitOps", emit=True),
        *models("ScalarWrapping ScalarRanges ScalarIterators ScalarCompare ScalarUnwrap"),
        *models("CoreUnsignedValues LlbcUnsigned", emit=True),
        *models("""CoreOwnedText CoreStrTrim CoreVectorLength CoreVectorIndex CoreVectorAppend
            CoreOptionalRecord CoreOptionalU32 CoreHostCall CoreExternalRemove CoreDispatchPrefix"""),
        *models("""LlbcLivePayloads LiveWordVectors LiveRecordVectors NestedVectorRead ClosedSections
            LiveResultInputs TextResultFlow ProductOperators FreshTextVector TextVectorTransfer
            ScalarOptionReads OptionalRecordBoundary""", LIMITED),
        *models("LiveWordFields", LIMITED, emit=True),
        *models("LiveRecordUpdates LiveScalarFields IndexedForward", LIMITED),
        *models("LlbcClosedTextCall"),
        *models("CoreByteSlices CoreByteBoundsReuse CoreInitialization CoreArrays", emit=True),
        *models("LlbcFixedArray", SINGLE),
    ],
    "scalar": [
        *models("CoreRecords CoreRecordStorage", emit=True),
        *models("LlbcProjectedRecord"),
        *models("CoreStorageEffects CoreRecordPaths CoreCalls CoreControl ScalarCallLinking CoreAddJs",
                emit=True),
        *models("CoreScalarJs"),
        *models("ScalarEmitter LlbcCheckedAdd ScalarBranching", emit=True),
    ],
    "browser": [
        *models("BrowserPlatform BrowserWire BrowserGuards TodoSnapshot BrowserJson BrowserBoundary CoreHostResult",
                emit=True),
        *models("CoreRenderer"),
        *models("CoreStringPatterns LlbcDelegatedSave", emit=True),
        *models("CoreInitialObservation"),
    ],
}


def schedule(names, jobs, check):
    """Dispatch only after imports succeed. Join all running workers on failure."""
    if jobs == 1:
        for name in names:
            check(name)
        return
    # A dependency outside this batch was emitted by an earlier build phase.
    graph = TopologicalSorter({name: [dep for dep in IMPORTS.get(name, ()) if dep in names]
                               for name in names})
    graph.prepare()
    ready, running = deque(), {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while graph.is_active():
            ready.extendleft(reversed(graph.get_ready()))
            while ready and len(running) < jobs:
                name = ready.popleft()
                running[pool.submit(check, name)] = name
            done, _ = wait(running, return_when=FIRST_COMPLETED)
            for task in done:
                task.result()
                graph.done(running.pop(task))


def build(batch, staged):
    # The parent build owns this fresh directory for all three batches.
    workers = os.environ.get("VETCH_LEAN_BUILD_WORKERS", "2")
    if workers not in ("1", "2"):
        raise SystemExit("VETCH_LEAN_BUILD_WORKERS must be 1 or 2")
    env = dict(os.environ, LEAN_PATH=str(staged))
    specs = {name: (flags, emit) for name, flags, emit in BATCHES[batch]}

    def check(name):
        flags, emit = specs[name]
        output = ["-o", staged / f"{name}.olean"] if emit else []
        subprocess.run(["lean", *flags, "-DwarningAsError=true", "--root=proof",
                        *output, f"proof/{name}.lean"], env=env, check=True)

    schedule(specs, int(workers), check)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("batch", choices=BATCHES)
    parser.add_argument("staged", type=Path)
    args = parser.parse_args()
    try:
        build(args.batch, args.staged)
    except subprocess.CalledProcessError as error:
        print(error, file=sys.stderr)
        sys.exit(error.returncode if error.returncode > 0 else 128 - error.returncode)
