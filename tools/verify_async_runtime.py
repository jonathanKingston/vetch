"""Replay the same native Rust histories against each shared JS emitter."""

import shutil
import tempfile
from pathlib import Path

import compile_async
from validation_timing import TIMINGS


FIXTURES = ("noawait", "ready", "pending", "suspended", "wake_once", "controlled", "sequence")


def verify(root, bundle, env, modules, *, alternate=None):
    """Use the prepared compact modules and optionally re-emit their LLBC."""
    examples = root / "examples/async-proof-spike"
    compact = compile_async.BIN / "llbc-emit-js"
    emitters = [compact]
    with tempfile.TemporaryDirectory(prefix="vetch-async-runtime-") as directory:
        stage = Path(directory)
        with TIMINGS.stage("build async native host"):
            extern = compile_async.build_host(stage, env)

        def history(name, *args):
            native = stage / name
            TIMINGS.run(["rustc", "--edition=2024", "-Dwarnings", "-Funsafe-code",
                         "-C", "overflow-checks=on", "--cfg", "vetch_async_external", *extern,
                         examples / f"{name}.rs", "-o", native], cwd=root, env=env, check=True)
            trace = native.with_suffix(".tsv")
            with trace.open("wb") as output:
                TIMINGS.run([native, *args], cwd=root, env=env, check=True, stdout=output)
            return trace

        trace = history("native_trace", "--controlled")
        pair = history("sequence_trace")

        def replay(folder):
            TIMINGS.run(["node", examples / "compare.mjs", folder, trace, "--controlled"],
                        cwd=root, env=env, check=True)
            TIMINGS.run(["node", examples / "sequence_compare.mjs", folder / "sequence.mjs", pair],
                        cwd=root, env=env, check=True)
            TIMINGS.run(["node", root / "tools/verify_async_sequence.mjs", folder / "sequence.mjs"],
                        cwd=root, env=env, check=True)

        replay(modules)
        if alternate is not None:
            bindings = stage / "bindings.json"
            bindings.write_text('{"imports":{},"exports":{}}\n')
            for name in FIXTURES:
                TIMINGS.run([alternate, modules / f"{name}.llbc", stage / f"{name}.mjs", bindings],
                            cwd=root, env=env, check=True)
                declaration = f"{name}.d.mts"
                if (stage / declaration).read_bytes() != (modules / declaration).read_bytes():
                    raise ValueError(f"shared profiles disagree on {declaration}")
            replay(stage)
            # Check both profiles' identical declarations once. A missing
            # type error in any negative call fails TypeScript's expect-error.
            for source in (examples / "driver.d.mts", examples / "browser.d.mts", root / "tools/async_types.mts"):
                shutil.copyfile(source, stage / source.name)
            TIMINGS.run(["node", root / "node_modules/typescript/bin/tsc", "--strict", "--noEmit",
                         "--module", "NodeNext", stage / "async_types.mts"], cwd=root, env=env, check=True)
            emitters.append(alternate)

    # The variants harness compiles each renamed or multi-export Rust
    # fixture once, then checks every requested profile on identical LLBC.
    TIMINGS.run(["node", root / "tools/verify_async_variants.mjs", bundle,
                 compile_async.BIN / "async-lower", *emitters], cwd=root, env=env, check=True)
