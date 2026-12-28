// Finish the original mount closure after the staged Lean byte/source replay.
// The three bounded loops retain their exact callee claims and use reachable
// source equations. This is an opt-in check for the unchanged app.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {copyFileSync, existsSync, mkdtempSync, readFileSync, realpathSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {fileURLToPath} from 'node:url';
import {basename, delimiter, join} from 'node:path';
import {forgeReference, planClosedReplay, replayClosedCertificate, requireForgedWhole} from './aeneas_staged_replay.mjs';
import {requireKernelFalseClaim, requireLeanSuccess, requireProcessSuccess} from './lean_rejection.mjs';

// Resume a replay directory created by the compiler-owned staged driver.
export function checkMountClosure(leanPath, stagedPath, certificatePath, referencePath) {
  const [lean, staged, certificate, reference] = [leanPath, stagedPath, certificatePath, referencePath]
    .map(path => realpathSync(path));
  const read = path => readFileSync(path, 'utf8');
  const json = path => JSON.parse(read(path));
  const hash = input => createHash('sha256').update(input).digest('hex');
  const document = readFileSync(reference);
  const {functions, source_target: profile} = JSON.parse(document).private_aeneas_result;
  assert.equal(profile.module_name, 'TodoDomLinked');
  assert.equal(profile.pointer_bytes, 8);
  const names = functions.map(func => func.name);
  const plan = planClosedReplay(read(certificate), names.length, basename(reference));
  const report = json(join(staged, 'report.json'));
  assert.equal(report.count, names.length);
  assert.equal(report.inputs.lean, hash(readFileSync(lean)));
  assert.equal(report.inputs.certificate, hash(readFileSync(certificate)));
  assert.equal(report.inputs.reference, hash(document));
  assert.deepEqual(readFileSync(join(staged, basename(reference))), document);
  assert(report.byteComplete, 'Incomplete original byte proofs');
  const bounded = new Map([[12, 'TodoMvcModel.todo.restore_loop'], [20, 'TodoMvcModel.todo.snapshot_loop'],
    [31, 'TodoMvcModel.todo.view_loop']]);
  const checked = [];
  const rejected = [];

  function stage(step, directory = staged, key = step.name) {
    const row = report.stages[key];
    const {status, signal, processError, sha256, exactBodySha256} = row;
    assert.equal(sha256, hash(step.text));
    assert.equal(exactBodySha256, hash(step.contents));
    assert.equal(read(join(directory, step.name + '.lean')), step.text);
    assert.deepEqual(row.needs, step.needs);
    return {
      status, signal, error: processError,
      stdout: read(join(directory, step.name + '.stdout')),
      stderr: read(join(directory, step.name + '.stderr')),
    };
  }

  const qualified = name => "'AeneasCallsArtifact." + name + "' ";
  for (const step of plan) {
    const result = stage(step);
    const source = step.name.match(/^ReplaySource(\d+)$/)?.[1];
    const bytes = step.name.match(/^ReplayBytes(\d+)$/)?.[1];
    if (source !== undefined && bounded.has(Number(source))) {
      assert.equal(names[source], bounded.get(Number(source)));
      assert(!existsSync(join(staged, step.name + '.olean')), 'Unrestricted loop produced an object');
      const diagnostic = requireKernelFalseClaim(result, step.name + ' outside the reachable domain');
      assert.match(diagnostic, /\.length < 4294967295/);
      assert.match(diagnostic, /Result\.fail Error\.maximumSizeExceeded/);
      rejected.push(step.name);
      continue;
    }
    if (source !== undefined) {
      requireLeanSuccess(result, step.name, qualified('callee_eq' + source));
      requireLeanSuccess(result, step.name, qualified('source_eq' + source));
    } else if (bytes !== undefined) {
      requireLeanSuccess(result, step.name, qualified('program_bytes' + bytes));
    } else if (step.name === 'ReplayWhole') {
      requireLeanSuccess(result, step.name, qualified('json_matches'));
    } else {
      requireProcessSuccess(result, step.name);
    }
    const compiled = readFileSync(join(staged, step.name + '.olean'));
    assert.equal(hash(compiled), report.stages[step.name].objectSha256);
    checked.push(step.name);
  }
  const whole = plan.at(-1);
  const forged = join(staged, 'forged');
  assert.deepEqual(readFileSync(join(forged, basename(reference))), forgeReference(document).bytes);
  const line = whole.text.split('\n').findIndex(line => line === '  byte_string_finish') + 1;
  assert(line > 0);
  requireForgedWhole(stage(whole, forged, 'forgedWhole'), join(forged, 'ReplayWhole.lean'), line,
    existsSync(join(forged, 'ReplayWhole.olean')));
  rejected.push('forgedWhole');

  const out = realpathSync(mkdtempSync(join(tmpdir(), 'aeneas-todo-mount-closure-')));
  console.log(out);
  const leanPaths = [out, staged, report.inputs.leanPathPrefix].filter(Boolean);
  const context = {...process.env, LEAN_PATH: leanPaths.join(delimiter)};
  writeFileSync(join(out, 'lean-path'), context.LEAN_PATH + '\n');
  function run(command, args, label, options = {}) {
    const result = spawnSync(command, args, {
      cwd: out, env: context, encoding: 'utf8', timeout: 600_000, maxBuffer: 16 * 1024 * 1024,
    });
    writeFileSync(join(out, label + '.stdout'), result.stdout ?? '');
    writeFileSync(join(out, label + '.stderr'), result.stderr ?? '');
    if (options.reject) {
      const diagnostic = requireKernelFalseClaim(result, label);
      assert.equal((diagnostic.match(/\berror:/g) ?? []).length, options.reject);
      rejected.push(label);
      return result;
    }
    requireProcessSuccess(result, label);
    for (const claim of options.claims ?? []) requireLeanSuccess(result, label, "'" + claim + "' ");
    checked.push(label);
    return result;
  }
  function compile(name, claims, reject) {
    const object = join(out, name + '.olean');
    run(lean, ['-j1', '-M8192', '-DElab.async=false', '-DwarningAsError=true', '--root=' + out,
      '-o', object, join(out, name + '.lean')], name, {claims, reject});
    assert.equal(existsSync(object), !reject, 'Unexpected proof object status: ' + name);
  }
  function fixture(name, claims, reject) {
    copyFileSync(new URL('./fixtures/' + name + '.lean', import.meta.url), join(out, name + '.lean'));
    compile(name, claims, reject);
  }
  function child(script, label, args) {
    const result = run(process.execPath, [realpathSync(fileURLToPath(new URL(script, import.meta.url))), ...args], label);
    const childDirectory = result.stdout.split('\n', 1)[0];
    assert(json(join(childDirectory, 'report.json')).complete, label + ': incomplete replay report');
    // A successful child has checked objects in a fresh, private directory.
    context.LEAN_PATH = childDirectory + delimiter + context.LEAN_PATH;
  }
  for (const [name, dependency] of [['MountCallResolver', 'ReplayResolver'], ['MountFrozenPrograms', 'ReplayPrograms']]) {
    writeFileSync(join(out, name + '.lean'), 'import ' + dependency + '\n');
    compile(name);
  }
  fixture('AeneasTodoRestoreOwnedRank');
  fixture('AeneasTodoRestoreReachableLoop', ['reachable_loop_encoding']);
  child('./aeneas_todo_mount_owned_restore.mjs', 'OwnedRestore',
    [lean, join(out, 'MountCallResolver.olean'), certificate, reference]);
  child('./aeneas_todo_owned_copy_loops.mjs', 'OwnedRenderLoops',
    [lean, join(out, 'lean-path'), out, reference, certificate]);
  fixture('AeneasMountOwnedReplay', ['AeneasMountOwnedReplay.original_first_view']);
  fixture('AeneasMountOwnedComposition', ['AeneasMountOwnedComposition.apply_false_source',
    'AeneasMountOwnedComposition.first_view_under_owned_route']);
  fixture('AeneasMountRenderContinuation', ['AeneasMountRenderContinuation.mounted_apply_with_frozen_renderer',
    'AeneasMountRenderContinuation.mount_owned_render_cut']);
  copyFileSync(new URL('../proof/CoreVectorAppend.lean', import.meta.url), join(out, 'CoreVectorAppend.lean'));
  compile('CoreVectorAppend', ['CoreVectorAppend.capacity_mode_keeps_distinct_failure']);
  fixture('AeneasMountLiveStorage', ['AeneasMountLiveStorage.completed_storage_feeds_exact_renderer',
    'AeneasMountLiveStorage.mount_from_live_storage_refinement']);
  fixture('AeneasMountOwnedSave', ['AeneasCallsArtifact.owned_save_supplies_snapshot_capacity',
    'AeneasCallsArtifact.mount_no_save_ignores_owned_snapshot']);
  fixture('AeneasMountOwnedSaveWrongCapture', [], 1);
  fixture('AeneasMountFirstRender', ['AeneasCallsArtifact.frozen_mount_first_render_prefix',
    'AeneasCallsArtifact.frozen_mount_first_render_arguments']);
  fixture('AeneasMountFirstRenderWrongArguments', [], 2);

  const closure = {
    format: 'aeneas-scoped-mount-closure-v1',
    document: {sha256: hash(document), bytes: document.length},
    functions: names,
    appends: [
      {initializer: 'TodoMvcModel.todo.snapshot', owner: names[20], element: 'TodoMvcModel.todo.SavedTask', arity: 3},
      {initializer: 'TodoMvcModel.todo.view', owner: names[31], element: 'TodoMvcModel.todo.Task', arity: 4},
    ],
  };
  writeFileSync(join(out, 'report.json'), JSON.stringify({complete: true, checked, rejected, inputs: report.inputs}, null, 2) + '\n');
  writeFileSync(join(out, 'closure.json'), JSON.stringify(closure) + '\n');
  return out;
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const args = process.argv.slice(2);
  assert.equal(args.length, 3, 'usage: aeneas_todo_mount_closure.mjs LEAN CERTIFICATE REFERENCE_JSON');
  const [lean, certificate, reference] = args;
  const {out} = await replayClosedCertificate(lean, certificate, reference);
  checkMountClosure(lean, out, certificate, reference);
}
