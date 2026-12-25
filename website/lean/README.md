# Lean proof explorer

A static viewer for Lean proof states. The three included examples illustrate predicate intersection, induction on natural numbers and divisibility by witness. The SVGs are explanations keyed to the selected tactic state, not proof artifacts or proof search.

## Rebuild the examples

With Lean 4.36.0 installed, run `node capture.mjs /path/to/lean` from this directory. Each source file is compiled with the CLI; the generator verifies that every displayed state has the matching `trace_state` source position. After solving the final goal Lean records an empty trace; the viewer describes it as no goals.

## Open a local trace

Add `trace_state` after tactics in a file you know and trust, then run `lake env lean --json MyProof.lean > goals.jsonl` in that Lean project. Select the resulting file in the explorer. It reads a maximum of 256 KiB and 200 goal states; traces with errors are rejected. Nothing is compiled in the browser, and imported states are never presented as verified.
