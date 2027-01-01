import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {spawnSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import test from 'node:test';
import {requireMissingWasmRefusal} from './llbc_unsigned_outputs.mjs';
const root = fileURLToPath(new URL('..', import.meta.url));

test('complete source gate refuses a missing wasm32 target before builds', () => {
  const temporary = fs.mkdtempSync(path.join(os.tmpdir(), 'llbc-unsigned-target-refusal-'));
  try {
    fs.writeFileSync(path.join(temporary, 'rustup'), '#!/bin/sh\nprintf "aarch64-apple-darwin\\n"\n', {mode: 0o755});
    fs.writeFileSync(path.join(temporary, 'cargo'), '#!/bin/sh\ntouch "$CARGO_WAS_CALLED"\nexit 99\n', {mode: 0o755});
    const marker = path.join(temporary, 'cargo-was-called');
    const result = spawnSync(process.execPath, [path.join(root, 'tools/verify_llbc_unsigned.mjs'),
      '/unused-bundle', '--require-wasm32', '--output-dir', path.join(temporary, 'artifacts')], {
      encoding: 'utf8', env: {...process.env, PATH: temporary + path.delimiter + process.env.PATH, CARGO_WAS_CALLED: marker},
    });
    requireMissingWasmRefusal(result);
    assert.equal(fs.existsSync(marker), false);
    assert.deepEqual(fs.readdirSync(path.join(temporary, 'artifacts')), []);
  } finally { fs.rmSync(temporary, {recursive: true, force: true}); }
});

test('CI pin parsing retains every component and includes configured targets', () => {
  const setup = fs.readFileSync(path.join(root, 'tools/setup_ci.sh'), 'utf8');
  const startMarker = 'python3 - "$app/rust-toolchain.toml" "$app/lean-toolchain" <<\'PY\'\n';
  const start = setup.indexOf(startMarker);
  assert.ok(start >= 0);
  const begin = start + startMarker.length;
  const end = setup.indexOf('\nPY\n', begin);
  assert.ok(end > begin);
  const parser = setup.slice(begin, end);
  const rust = path.join(root, 'rust-toolchain.toml');
  const lean = path.join(root, 'lean-toolchain');
  const channel = fs.readFileSync(rust, 'utf8').match(/^channel\s*=\s*"([^"]+)"/m)[1];
  const toolchain = fs.readFileSync(lean, 'utf8').trim();

  // Run the actual installer block. The barrier requires both commands to
  // start without relying on timing or on which thread runs first.
  const program = `
import json, subprocess, sys, threading
parser, rust, lean, fail = sys.argv[1:]
sys.argv = ["-", rust, lean]
started = threading.Barrier(2, timeout=10)
calls = []

def install(command, check):
    calls.append([command, check])
    started.wait()
    if command[0] == fail:
        raise subprocess.CalledProcessError(9, command)

subprocess.run = install
try:
    exec(parser)
finally:
    print(json.dumps(sorted(calls)))
`;
  for (const fail of ['', 'rustup', 'elan']) {
    const parsed = spawnSync('python3', ['-c', program, parser, rust, lean, fail],
      {encoding: 'utf8', timeout: 30_000});
    assert.equal(parsed.status, fail ? 1 : 0, parsed.stderr);
    if (fail) assert.match(parsed.stderr, /CalledProcessError: .*non-zero exit status 9/);
    assert.deepEqual(JSON.parse(parsed.stdout), [
      [['elan', 'toolchain', 'install', toolchain], true],
      [['rustup', 'toolchain', 'install', channel, '--profile', 'minimal',
        '--component', 'rustc-dev', '--component', 'rust-src', '--component', 'llvm-tools',
        '--component', 'clippy', '--component', 'rustfmt', '--target', 'wasm32-unknown-unknown'], true],
    ]);
  }
});
