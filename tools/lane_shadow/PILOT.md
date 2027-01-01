# Equal-work four-lane pilot

This is a local draft for the full pinned verification tier at
e3a53e91e81cfa873bd936dbc77ea5b9ae040594. Both modes restore
`--aeneas-todo`. Both keep two workers inside the fixture batch. Serial
runs the same four clean jobs with a matrix limit of one. Parallel waits for
a successful serial matrix and allows four. A shared join checks eight
current-attempt artifacts. This compares scheduling of the partitioned
tier. It cannot measure speedup over today's required PR workflow. In
particular, a matrix of four serial jobs pays four setup costs.

## Stage-to-lane audit

| Operation at pinned source lines | Owner in each mode | How the boundary is checked |
|---|---|---|
| verify.yml full-tier lint and tooling tests | todo | Run before the verifier, check exit status |
| verify.py 960–1077, 1084–1099 and helpers except 46–47 | todo | Full verifier with --aeneas-todo and all four original/revised LLBC and Aeneas browser calls, compact replay, retirement, generated proofs, counters, differential checks and benchmarks |
| build.sh except lines 1083 and 1257–1259 | todo | All core checks, including ordered and named callbacks, storage, teardown, revised independent LLBC/Aeneas JS and declaration comparison, loop export, and both current scanner certificates |
| build.sh 1083 | scanner | Historical production checker, byte equality and 22 negative edits plus forged certificate |
| build.sh 1257–1259 | fixtures | Whole certify_aeneas_units.main, 17 fixtures, 73 positive certificates, 183 refused edits, no selection |
| verify.py 1078–1080 | cli | Unmodified cli_parity/run.sh |
| verify.py 1081–1083 | cli | Unmodified cli_equivalence/verify.sh, independent locked production reference, package proof and mutation ledger |
| verify.py 46–47 | cli | Unmodified verify_cli_package.browser on the three packaged pages |
| Reproducibility of proof/generated | todo | Tracked diff and untracked files checked after the verifier |
| PR change classification, Quick checks, proof routing, Vetch merge gate | existing workflow only | Outside both timed matrices. No change to required jobs |

The todo lane retains all residual work because production packaging and
benchmarks read the revised LLBC app. A second standalone TodoMVC rehearsal
would double count its assertions. The cli lane rebuilds just the four compact
candidate inputs needed at the package boundary. Only todo runs the production
compact source acceptance, replay, mutations and Chromium checks. Join checks
the four candidate hashes against the actual replay, then binds the historical
scanner to both the shipped scanner and replay inputs. Each runner prepares
its own prerequisites. No executable, object code or proof from another job
is used to run a check.

core.py verifies both upstream file hashes before generating two temporary
copies under target. It moves exactly the five spans listed in MOVES, changes
the internal build path and saves otherwise temporary outputs. It never
edits tracked verification sources. test_transfer.py checks each move and
the retained calls. The todo receipt requires 68 passing verifier timing
entries and the exact ordered named stages, including both pairs of browser
replays. Raw nested diagnostics contain intentional negative-test failures.
Only their enclosing tests decide success. Fixture observers preserve the
accepted certificates before mutations overwrite the scratch files, recompute
all edits, and reject unrelated driver crashes. The manifest pin comes from
successful generic fixture run 49869801290, artifact 17046047137. No workflow
reads this archive. Re-audit if the base changes.

## Entrypoints

In a fresh checkout with the pinned tools, prepared Aeneas backend, npm ci,
the original TodoMVC and production-oracle checkouts as in four-shadow.yml,
use a unique run ID and an empty target for each matrix cell. For the local
audit and one scanner cell run the following commands.

```bash
set -e
cd -P .
export GITHUB_SHA=$(git rev-parse HEAD) GITHUB_RUN_ID=104 GITHUB_RUN_ATTEMPT=1
export PILOT_MODE=parallel RUSTUP_TOOLCHAIN=nightly-2026-11-25
export LLBC_ORIGINAL_TODO_REPO="$PWD/target/original-todo-repo"
export CARGO_INCREMENTAL=0 CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
python3 -B tools/lane_shadow/core.py audit "$PWD/target/audit"
python3 -B tools/scanner_shadow/scanner_shadow.py run "$PWD/target/shadow-scanner"
python3 -B tools/lane_shadow/test_transfer.py "$PWD/target/shadow-scanner" parallel
```

The other cells use `python3 -B tools/lane_shadow/lanes.py run todo target/shadow-todo`,
`python3 -B tools/lane_shadow/lanes.py run cli target/shadow-cli` and
`python3 -B tools/lane_shadow/fixtures.py run target/shadow-fixtures`.
Export each with `python3 -B tools/lane_shadow/transfer.py export "$LANE" "target/shadow-$LANE" "$DEST"`.
Each new DEST is named four-RUN-ATTEMPT-MODE-LANE in a common empty folder.
The join is `python3 -B tools/lane_shadow/transfer.py join "$FOLDER"`.
Every artifact must match its full receipt before comparing portable output
hashes and verdicts across modes. Logs, clock readings, absolute paths and
host-specific binaries are verified against their own receipt only.
This checks consistency of candidate code, never trust in the PR author.

## Hosted controls and measurement

Keep local until reviewed. The optional trigger is adding github_actions
to a same-repository draft from codex/four-shadow against the pinned base.
Opening the draft also starts ordinary PR verification. Wait until that
work finishes before applying the label. Require permission logs showing
read-only contents and metadata, credential persistence off, matching
actual merge commits and trees, eight successful producers and a passing
join. Reject partial reruns or any missing comparison. Never consume
artifacts from other runs. Do not schedule overlap until an isolated pair
passes and another two-ref experiment is separately approved.

```bash
api="repos/jonathanKingston/vetch/actions/runs/$ID/attempts/1"
gh api "$api" > run.json
gh api "$api/jobs?per_page=100" > jobs.json
python3 -B tools/lane_shadow/measure.py run.json jobs.json
```

Report mode windows, summed runner-minutes including shared join, and
creation-to-final-update wall seconds. Serial root waits include intentional
matrix throttling. Also report gaps after the preceding serial worker. Parallel
waits begin at the last serial completion. Join waits begin at the last parallel
completion. All intervals use recorded timestamps. They do not establish
runner saturation. Neither matrix alone constitutes a completed PR preview.
