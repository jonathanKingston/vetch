# Capture Lean tactics for the Vetch proof viewer

Requires Node.js and Lean 4.36.0. From your Lean project's root:

```sh
lake env node /path/to/vetch/tools/lean-trace/capture.mjs MyProof.lean > goals.jsonl
```

For a standalone file, use `node` directly with Lean on your PATH (or set `LEAN` to the pinned executable). For a project, build its dependencies first; the capture uses Lake's import paths but does not build dependencies or run Lake's per-module setup. Run this only on **trusted** source and dependencies. Lean can execute metaprograms and commands on your computer, with your normal permissions. The browser never runs Lean or reads the project.

Open `goals.jsonl` in the Vetch Lean proof explorer. You do not need to add `trace_state` or change your source. The tool runs Lean's frontend and reads the actual before/after goals attached to source tactics in its InfoTree. These are source-ordered snapshots, not a chronological recording of tactic search. Generated implementation details and term proofs without tactics do not appear. An inner tactic can have no goals while an outer tactic still has another branch.

Capture refuses Lean errors, files above 256 KiB, traces above 256 KiB or 200 states, and elaboration exceeding 30 seconds. Goal strings and one-based source positions are included; the output does not include a copy of your source file. Imported traces are plain text for inspection, not verified proof artifacts.

Test: `node --test tools/lean-trace/capture.test.mjs`. Optionally set `VETCH_TRACE_IMPORTER` to the absolute path to the published viewer's `lean/importer.mjs` to check compatibility.
