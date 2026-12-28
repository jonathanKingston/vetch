#!/usr/bin/env bash
# From a public Vetch checkout, run bash tools/smoke-external-rust.sh [full Git SHA].
# Requires Git, rustup with nightly-2026-11-25, Node 20+ and network access.
# Fetch into an empty Cargo home, then build and run the consumer offline.
set -euo pipefail

rev=${1:-$(git rev-parse HEAD)}
if [[ ! $rev =~ ^[0-9a-f]{40}$ || $# -gt 1 ]]; then
    echo "Expected one full public Vetch commit SHA" >&2
    exit 2
fi
url=https://github.com/jonathanKingston/vetch.git
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
export CARGO_HOME="$PWD/cargo" CARGO_TARGET_DIR="$PWD/target"
export CARGO_NET_GIT_FETCH_WITH_CLI=true GIT_TERMINAL_PROMPT=0
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
cargo_cmd=(cargo +nightly-2026-11-25)

mkdir src
cat > Cargo.toml <<EOF
[package]
name = "external-checked-add"
version = "0.0.0"
edition = "2024"
publish = false

[workspace]

[dependencies]
core-ir = { git = "$url", rev = "$rev" }
backend-js = { git = "$url", rev = "$rev" }

[profile.dev]
debug = 0
EOF

# Same checked u32 addition as crates/backend-js/tests/lowering.rs.
cat > src/main.rs <<'RS'
use backend_js::{OVERFLOW_TRAP, lower_checked_u32_add};
use core_ir::*;

fn main() {
    let ty = Type::UInt(UInt::U32);
    let function = Function {
        parameters: vec![ty.clone(), ty.clone()],
        result: ty.clone(),
        blocks: vec![Block {
            parameters: vec![(ValueId(71), ty.clone()), (ValueId(4), ty)],
            instructions: vec![Instruction {
                result: ValueId(900),
                operation: Operation::Binary {
                    ty: UInt::U32,
                    op: Arithmetic::Add,
                    overflow: Overflow::Checked,
                    left: ValueId(71),
                    right: ValueId(4),
                },
            }],
            terminator: Terminator::Return(ValueId(900)),
        }],
    };
    let validated = function.validate(PointerWidth::Bits64).unwrap();
    let module = lower_checked_u32_add(&validated, "run").unwrap();
    std::fs::write("generated.mjs", module.source()).unwrap();
    std::fs::write("overflow.txt", OVERFLOW_TRAP).unwrap();
}
RS

"${cargo_cmd[@]}" fetch
"${cargo_cmd[@]}" metadata --frozen --format-version 1 > metadata.json
"${cargo_cmd[@]}" run --frozen
node --input-type=module - "git+$url?rev=$rev#$rev" <<'JS'
import assert from 'node:assert/strict';
import { readFileSync, statSync } from 'node:fs';
import * as generated from './generated.mjs';

const { packages } = JSON.parse(readFileSync('metadata.json', 'utf8'));
for (const name of ['core-ir', 'backend-js', 'js-tooling']) {
    const sources = packages.filter(p => p.name === name).map(p => p.source);
    assert.deepEqual(sources, [process.argv[2]], name);
}
assert.deepEqual(Object.keys(generated), ['run']);
assert.equal(generated.run(20, 22), 42);
assert.equal(generated.run(0xffffffff, 0), 0xffffffff);
const overflow = readFileSync('overflow.txt', 'utf8');
assert.throws(() => generated.run(0xffffffff, 1), error => error === overflow);
console.log(process.argv[2], statSync('generated.mjs').size, 'bytes, checked addition passed');
JS
