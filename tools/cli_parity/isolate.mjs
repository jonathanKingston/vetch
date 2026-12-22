// Consume the exact locked Cargo build's artifact messages. Do not guess
// hashed rlib paths or pick up stale artifacts from another invocation.
import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync, realpathSync} from 'node:fs';
import {dirname, join, resolve} from 'node:path';
import {hash, read, root, run, success} from './checks.mjs';

const args = process.argv.slice(2);
assert.equal(args.length,2,'expected CARGO_MESSAGES.jsonl NEW_BIN_DIR');
const [messages,dir] = args.map(s=>resolve(s));
const rows = read(messages).trim().split('\n').map(JSON.parse);
assert.deepEqual(rows.at(-1),{reason:'build-finished',success:true});
const artifacts = rows.filter(r=>r.reason==='compiler-artifact');
const dependencyPaths = new Set();
const links = ['llbc_emit_js','core_ir','backend_js','serde','serde_json','sha2'];
const flags = [];
for (const artifact of artifacts) {
  for (const file of artifact.filenames) dependencyPaths.add(dirname(file));
}
for (const name of links) {
  const files = artifacts.filter(a=>a.target.name===name).flatMap(a=>a.filenames.filter(f=>f.endsWith('.rlib') || f.endsWith('.rmeta')));
  assert.equal(files.filter(f=>f.endsWith('.rlib')).length,1,name);
  for (const file of files) flags.push('--extern',name+'='+file);
}
mkdirSync(dir);
for (const [name,src] of [['llbc-emit-js','main.rs'],
  ['llbc-emit-js-legacy-reference','legacy_reference.rs'],['scalar-unit-emit','bin/scalar-unit-emit.rs'],
  ['webidl-dom-bindgen','bin/webidl-dom-bindgen/main.rs']]) {
  const bins = artifacts.filter(a=>a.target.name===name && a.executable);
  assert.equal(bins.length,1,name);
  assert.equal(realpathSync(bins[0].target.src_path),realpathSync(join(root,'emitter/src',src)));
  copyFileSync(bins[0].executable,join(dir,name));
  assert.equal(hash(bins[0].executable),hash(join(dir,name)));
}
const dep = join(dir,'isolated.d');
success(run('rustc',['--edition=2024','-Dwarnings','tools/cli_parity/isolated.rs',
  ...[...dependencyPaths].map(d=>'-Ldependency='+d),...flags,
  '--emit=link,dep-info='+dep,'-o',join(dir,'isolated')]),'standalone adapter build');
assert.match(read(dep),/shared_cli\.rs/);
assert.match(read(dep),/shared_profiles\.rs/);
assert.match(read(dep),/unit_output\.rs/);
assert.doesNotMatch(read(dep),/\/(main|emitter)\.rs/);
