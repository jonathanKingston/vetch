# Vetch dashboard

The source of truth is the dated evidence in [snapshots](snapshots), the renderer, the stylesheet and [the engineering changelog](changelog.json). The current site is served from `gh-pages`. Nothing here publishes or changes that branch.

## Rebuild from Git

Use a normal full clone of `jonathanKingston/vetch` including the history of `gh-pages`. Run from the repository root with Git and Python 3.11 or newer. These commands need no network, CI logs, package install or browser.

```sh
python3 tools/dashboard/render.py --check
python3 tools/dashboard/test_dashboard.py
scratch=$(mktemp -d)
python3 tools/dashboard/render.py --out "$scratch/pages" --preview "$scratch/Vetch-progress.html"
```

Open the script-free reading copy directly. The five paths under `pages/` are an overlay for a complete static site. They reuse the existing header, scanner and browser assets. The two homepage links target sections so the demo inventory stays unchanged. The renderer reads pinned blobs from local Git with lazy fetching disabled. For a shallow checkout, supply the exact materialized inputs with `--compiler DIR --site DIR` to `--out`. Use the generated pages only on the reviewed base.

`--check` verifies each dated evidence file and its recorded digest, then rebuilds the latest five site files and reading copy. It fails on drift. To reproduce an older presentation, use a full checkout of the commit that added that snapshot. Find it with `git log --diff-filter=A -- tools/dashboard/snapshots/TIMESTAMP/evidence.json`. The old renderer, CSS and narrative travel with that commit.

## Interpret the data

[The executable schema](schema.py) validates version 1. Each UTC directory contains canonical `evidence.json` and generated SHA-256 digests in `outputs.json`. The public dashboard serves the exact evidence JSON. The `source` object records commit IDs, job IDs, attempts, dates, artifact IDs, sizes, digests and input blob IDs. The page builds GitHub source, job and archive links from these fields.

- Registration counts each local public fixture function once. Subtract the LLBC/Aeneas overlap before dividing by the fixture inventory. This percentage applies only to those fixtures.
- Certified exports, registry exports, mutation refusals and scanner-specific controls have separate scopes. Extraction requires every expected fixture to pass, a matching manifest and complete mutation controls. Some fixtures report group results. No claim transfers to different emitted or minified bytes.
- Timing and replay require a completed main run with successful full verification, certificates and merge gate. A newer certificate result can appear separately while full verification runs. Preserve that distinction. Scanner routes share their input histories. Missing or repeated emitter measurements render as unavailable.
- The comparison includes compiler and browser versions, runner, benchmark rounds and workload. The current benchmark measures two compiler paths on one runner. See the source-linked benchmark script for bundling and compression settings. Recheck all labels and workloads before refreshing.

## Append verified evidence

Use existing public GitHub results. Do not start another workflow for the dashboard. Review the [verification workflow](../../.github/workflows/verify.yml), public support guide, artifact scope, browser assets and changelog sources at the exact revisions. Keep the previous capture if evidence is incomplete or a source changed without review.

1. In a fresh directory outside Git, save the following public GitHub API responses. The table uses paths relative to [the repository API](https://api.github.com/repos/jonathanKingston/vetch). Use the same run attempt across metadata and ZIPs. Store full lists with their original totals. Truncated responses fail.

| Local metadata file | Public endpoint |
| --- | --- |
| `ID.json` | `actions/runs/ID` for the certificate and comparison runs |
| `ID-jobs.json` | `actions/runs/ID/jobs?per_page=100` |
| `ID-artifacts.json` | `actions/runs/ID/artifacts?per_page=100` |
| `SHA-tree.json` | `git/trees/SHA?recursive=1` for the certificate commit and the reviewed Pages commit |
| `SHA-commit.json` | `commits/SHA` if the tree response returns a tree ID instead of the commit ID |
| `NUMBER-pr.json` | `pulls/NUMBER` for each new landed entry |

2. Store the corresponding unmodified ZIPs as `ARTIFACT_ID.zip` in a separate scratch directory. The certificate run supplies `certificate-shard-log`. The completed comparison run supplies both that log and `compiler-verification-log`. Both roles may use the same run. Download via authorized GitHub artifact access before expiry. Never commit ZIPs, raw API responses, logs, personal information or access URLs.
3. Add plain-language entries to `changelog.json` when appropriate. Describe the verified outcome and its boundary. Use `--landed NUMBER` once per new PR when refreshing. A story can link to a verified job pair, a completed run, or a source file. Keep unfinished work under `experimental`. Keep measurements in the evidence.
4. Set the variables below to the reviewed run IDs, Pages commit, scratch directories and actual UTC capture time in `YYYY-MM-DDTHH:MM:SSZ`. Add the applicable `--landed` arguments to the first command.

```sh
python3 tools/dashboard/refresh.py "$metadata" "$scratch/pins.json" \
  --proof "$proof" --completed "$completed" --pages "$pages_sha" --as-of "$captured"
python3 tools/dashboard/render.py --record "$scratch/pins.json" --archives "$archives"
python3 tools/dashboard/test_evidence.py "$archives"
python3 tools/dashboard/render.py --check
python3 tools/dashboard/test_dashboard.py
```

Review the new directory and regenerate into a fresh output path. Inspect the diff, sources, dates and counts. Existing captures stay immutable. GitHub artifact expiry limits re-extraction. The compact checked-in data remains sufficient for offline rendering.

## Review the site separately

Stage only the five generated paths on the exact reviewed Pages source in a disposable checkout. If the reconciled website lives under `website/`, use that complete directory instead. Set `site` to its absolute path. Check the staged files and the ordinary origin, network and site tests with the repository's pinned Playwright installation and its matching browser.

```sh
python3 tools/dashboard/render.py --check --site "$site"
npm --prefix tools/deploy-smoke test
npm --prefix tools/deploy-smoke run network -- "$site"
npm --prefix tools/deploy-smoke run site -- "$site" --pages
```

Check the two homepage links, keyboard navigation, reading with scripts disabled and all four scanner modes at both `/` and `/vetch/`. Compare one-byte and full-input chunks including a split UTF-8 sequence. Changing `## Apples` to `# Apples` should increase the count from two to three. Keep the ordinary review, compiler and deployment requirements. A successful rebuild alone gives no browser or deployment verdict.
