#!/usr/bin/env bash
# Hydrate the Cargo cache from the independently pinned production lockfile.
# The reference build itself remains locked and offline.
set -euo pipefail
cd "$(dirname "$0")/../.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
bash tools/cli_equivalence/archive_oracle.sh "$work/reference"
cargo fetch --locked --manifest-path "$work/reference/emitter/Cargo.toml"
