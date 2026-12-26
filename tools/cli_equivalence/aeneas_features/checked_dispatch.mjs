// Build the complete dispatcher replay again on each invocation. The
// linker selects the checked host and Rust provenance, never a JS target.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {appendFileSync, copyFileSync, mkdirSync, readFileSync, realpathSync, writeFileSync} from 'node:fs';
import {dirname, join} from 'node:path';
import {deriveBrowserRoles} from '../../aeneas_todo_witness.mjs';
import {hash, load, root} from '../../cli_parity/checks.mjs';
import {requireProcessSuccess} from '../../lean_rejection.mjs';

const digest = data => createHash('sha256').update(data).digest('hex');
const authority = '0b11bf025daa850cbf928ebf8d43b38c524baf68173f7abefed1f49fa9c620c3';

export function dispatchPins(directory) {
  if (!directory) return null;
  const source = realpathSync(directory);
  const inputs = {
    'source/src/todo.rs':'c5c68b6c394644b31b8fe520cc53efc960a8960e9dd21daad301dac7c357d2b6',
    'source/proof/BrowserPlatform.lean':'34c0b59c599304305b83a7b70755de35250b297a2faf3bd9cf7738fb75ca9fe5',
    'source/proof/BrowserBoundary.lean':'01eb17f4214b5c7afcab6a25c5acc23beb62408813c2619e8a47dd130fb4a7f4',
    'source-revision':hash(join(root,'tools/fixtures/original-todo-revision')),
    'dist/dom-checked.mjs':'e42f38da5c3cde00d43c9924632f12977168c91ef3b6502ac2b7d41a8c9f261c',
  };
  for (const [name, expected] of Object.entries(inputs))
    assert.equal(hash(join(source,name)), expected, 'incorrect dispatch provenance ' + name);
  const proofs = Object.fromEntries(['aeneas_todo_witness','aeneas_parallel','aeneas_mount_restore_prefix',
    'aeneas_todo_mount_closure','aeneas_mount_restore_certificate','aeneas_todo_wire_restore_provenance',
    'aeneas_checked_operands','aeneas_staged_replay','aeneas_borrowed_text_externals','lean_rejection']
    .map(name => [name, hash(join(root,'tools',name + '.mjs'))]));
  return {source, inputs, proofs, authority, worker:hash(import.meta.filename)};
}

// Both browser proofs are recompiled from the pinned application. A
// proof module from the current production app cannot stand in for either.
export function stageDispatchInputs({source, inputs}, dir) {
  mkdirSync(dir);
  for (const [name, expected] of Object.entries(inputs)) {
    const target = join(dir, name);
    mkdirSync(dirname(target), {recursive:true});
    copyFileSync(join(source, name), target);
    assert.equal(hash(target), expected, 'changed dispatch input ' + name);
  }
}

function encode(plan, roles) {
  const chunks = [], entries = [];
  for (const [name, path] of Object.entries(roles)) {
    const data = readFileSync(path);
    assert(data.length > 0, 'empty checked role ' + name);
    entries.push([name,data.length,digest(data)]);
    chunks.push(data);
  }
  const header = Buffer.from(JSON.stringify([digest(plan),entries]) + '\n');
  return Buffer.concat([header, ...chunks]);
}

function files(e) {
  const storage = name => join(e.AENEAS_MOUNT_STORAGE_CERTIFICATE_DIR,name);
  const from = name => e['AENEAS_' + name];
  const mount = name => from('MOUNT_' + name);
  const combined = name => from('COMBINED_' + name);
  for (const role of ['MOUNT_CLOSURE','SUBMIT_ROLE','COMBINED_CLICK_WITNESS',
    'COMBINED_HASH_WITNESS','COMBINED_FINISH_WITNESS']) {
    const replay = role === 'MOUNT_CLOSURE' ? 'MOUNT_CHECKED_CLOSURE' : role.replace(/_WITNESS$/,'') + '_TRUSTED';
    assert.equal(hash(from(role)),hash(from(replay)));
  }
  return {
    source:mount('LEAN'), module:mount('OBJECT'), rust:mount('RUST'), drain:mount('DRAIN'),
    layout:mount('LAYOUT'), caller:mount('CALLER'), listeners:mount('LISTENERS'),
    mount:mount('PRIVATE_IR'), mount_checked:mount('CHECKED_WHOLE_IR'), first_render:mount('OWNED_WITNESS'),
    provenance:mount('SOURCE_PROVENANCE'), closure:mount('CLOSURE'),
    storage_certificate:storage('mount-restore-certificate.json'), restore:storage('restore-witness.json'),
    host:storage('dom-checked.mjs'), stable_proof:storage('AeneasTodoRestoreObservations.lean'),
    stable_object:storage('AeneasTodoRestoreObservations.olean'), locations:storage('source-effect-locations.json'),
    prefixes:storage('live-observations.json'), cleanup:storage('restore-cleanup.stdout'),
    oxc:storage('oxc-runtime.stdout'), storage_js:storage('restore-prefix.mjs'),
    storage_types:storage('restore-prefix.d.mts'), dispatch:from('CHANGE_DISPATCH_WITNESS'),
    set_all:from('CHANGE_SET_ALL_WITNESS'), change:from('CHANGE_SITE_WITNESS'),
    change_apply:from('CHANGE_APPLY_WITNESS'), change_helpers:from('CHANGE_HELPERS_IR'),
    change_helpers_checked:from('CHANGE_HELPERS_TRUSTED'), apply:from('LIVE_APPLY_WITNESS'),
    submit:from('SUBMIT_ROLE'), submit_hosts:from('SUBMIT_HOSTS'), submit_hosts_checked:from('SUBMIT_HOSTS_TRUSTED'),
    click:combined('CLICK_WITNESS'), removal:combined('REMOVAL_WITNESS'),
    double_click:combined('DOUBLE_PRIVATE'), double_body:combined('DOUBLE_BODY'),
    keyboard:combined('FINISH_WITNESS'), keyboard_hosts:combined('KEYDOWN_HOSTS'),
    keyboard_hosts_checked:combined('KEYDOWN_HOSTS_TRUSTED'), title:combined('TITLE_WITNESS'),
    hash:combined('HASH_WITNESS'),
  };
}

export async function checkedDispatch({input, plan, file, identity, names, policy, f, stage, bundle, lean}) {
  assert(identity.dispatch, 'reviewed dispatcher needs the linked Rust and host provenance');
  const {inputs} = identity.dispatch;
  const {input:original, bindings} = JSON.parse(plan);
  assert.equal(original, digest(input));
  assert.equal(original, identity.input);
  assert.equal(digest(bindings), authority);
  const dir = file('origin');
  stageDispatchInputs(identity.dispatch, dir);
  writeFileSync(join(dir,'dom-bindings.json'),bindings,{flag:'wx'});
  writeFileSync(join(dir,'todo-dom.llbc'),input,{flag:'wx'});
  const cargo = file('proof-target');
  // The storage proof replays two existing Rust checks. Build only the
  // verifier ahead of their bounded runs. Neither check builds the app.
  Object.assign(process.env, {CARGO_BUILD_JOBS:'1', CARGO_PROFILE_DEV_DEBUG:'0',
    CARGO_PROFILE_TEST_DEBUG:'0', CARGO_INCREMENTAL:'0', LEAN_PATH:f.leanPath});
  requireProcessSuccess(f.invoke('storage-checker', 'cargo', ['test','--locked','--offline',
    '--manifest-path','emitter/Cargo.toml','--target-dir',cargo,'--lib','--no-run'],undefined,root,900000),
    'build the storage proof checker');
  const output = file('proofs');
  const {replayEnv, report} = await deriveBrowserRoles(stage,dir,bundle,lean,cargo,output,
    label => appendFileSync(file('progress.log'),label + '\n'));
  const roles = files(replayEnv);
  assert.equal(hash(roles.host), inputs['dist/dom-checked.mjs']);
  assert.equal(hash(roles.rust), inputs['source/src/todo.rs']);
  assert.equal(hash(replayEnv.AENEAS_MOUNT_LLBC),original);
  assert.equal(hash(replayEnv.AENEAS_MOUNT_BINDINGS),authority);
  assert.deepEqual(load(join(output,'report.json')).checks, JSON.parse(JSON.stringify(report.checks)));
  const document = encode(plan,roles);
  writeFileSync(file('roles.bin'),document,{flag:'wx'});
  const hashes = {source:hash(roles.source), module:hash(roles.module), document:hash(roles.mount_checked), roles:digest(document),
    ledger:hash(join(output,'report.json')), request:digest(plan)};
  Object.assign(f.receipt,{identity, names, policy, declarations:names, hashes, complete:true});
  return document;
}
