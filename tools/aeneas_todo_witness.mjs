// Prove the original dispatcher, live storage, mount and teardown roles.
// The retained verification and checked command use exactly this proof sequence.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {copyFileSync, existsSync, mkdirSync, readFileSync, writeFileSync} from 'node:fs';
import {basename, delimiter, dirname, join, resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
import {isMainThread} from 'node:worker_threads';
import {runIndependentGroups} from './aeneas_parallel.mjs';
import {requireKernelFalseClaim, requireLeanRejection, requireLeanSuccess, requireProcessSuccess} from './lean_rejection.mjs';
import {bindBorrowedText} from './aeneas_borrowed_text_externals.mjs';
import {checkedOperands} from './aeneas_checked_operands.mjs';
import {planClosedReplay} from './aeneas_staged_replay.mjs';

const root = fileURLToPath(new URL('..', import.meta.url));
const fixtures = join(root, 'tools/fixtures');
const pins = join(fixtures, 'aeneas-todomvc');

// Only the parent publishes evidence. Preserve both streams and plan order
// even when a child exits early or the event checks finish before mount.
export async function prepareTodoGroups({entry, argv, run, report, log, save}) {
  const prepared = {};
  const previous = report.checks;
  const checks = {mount:[], events:[]};
  const pending = {};
  await runIndependentGroups({
    entry, argv, run, keys:Object.keys(checks),
    onCheckpoint(key, {start, row}) {
      if (start) {
        assert(!pending[key], 'Unfinished TodoMVC check');
        pending[key] = start;
        return log('Aeneas TodoMVC: ' + start);
      }
      assert.equal(row.label, pending[key], 'Mismatched TodoMVC check');
      delete pending[key];
      checks[key].push(row);
      report.checks = [...previous, ...checks.mount, ...checks.events];
      save();
    },
    onFinish(key, result) {
      assert(checks[key].length && !pending[key], 'Incomplete TodoMVC group ' + key);
      prepared[key] = result;
    },
  });
  return prepared;
}

export async function deriveBrowserRoles(stage, original, bundle, lean, cargo, out, log = console.log) {
  if (isMainThread) mkdirSync(out);
  const work = name => {
    const dir = join(out, name);
    mkdirSync(dir);
    return dir;
  };
  const scratch = join(out, 'scratch');
  const source = join(out, 'source');
  const linked = join(out, 'linked');
  const llbc = join(original, 'todo-dom.llbc');
  const bindings = join(original, 'dom-bindings.json');
  const rust = join(original, 'source/src/todo.rs');
  const checkedDom = join(original, 'dist/dom-checked.mjs');

  const read = file => readFileSync(file, 'utf8');
  const json = file => JSON.parse(read(file));
  const write = (file, value) => writeFileSync(file, JSON.stringify(value) + '\n', {flag:'wx'});
  function stamp(file) {
    const bytes = readFileSync(file);
    return {sha256:createHash('sha256').update(bytes).digest('hex'), bytes:bytes.length};
  }
  const env = {
    ...process.env, ELAN_TOOLCHAIN:read(join(root, 'lean-toolchain')).trim(), TMPDIR:scratch,
    LEAN_PATH:[linked, stage, process.env.LEAN_PATH].filter(Boolean).join(delimiter),
  };
  // The storage prefix invokes cargo test inside the mount group.
  if (!isMainThread) env.CARGO_BUILD_JOBS = '1';
  const revision = read(join(original, 'source-revision')).trim();
  assert.equal(revision, read(join(fixtures, 'original-todo-revision')).trim(), 'Original app revision changed');
  assert.equal(stamp(checkedDom).sha256, 'e42f38da5c3cde00d43c9924632f12977168c91ef3b6502ac2b7d41a8c9f261c',
    'Original Lean-generated host boundary changed');
  const report = {complete:false, revision, inputs:{rust:stamp(rust), llbc:stamp(llbc), bindings:stamp(bindings)}, checks:[]};
  const save = () => writeFileSync(join(out, 'report.json'), JSON.stringify(report, null, 2) + '\n');
  const kernel = ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true'];
  let checkpoint;
  function invoke(label, exe, argv, {cwd=out, extra={}, input}={}) {
    if (checkpoint) checkpoint({start:label});
    else log('Aeneas TodoMVC: ' + label);
    const result = spawnSync(exe, argv, {cwd, env:{...env, ...extra}, input, encoding:'utf8',
      timeout:30*60_000, maxBuffer:32*1024*1024});
    for (const stream of ['stdout', 'stderr'])
      writeFileSync(join(out, label + '.' + stream), result[stream] ?? '', {flag:'wx'});
    const row = {label,status:result.status, signal:result.signal, error:result.error?.message};
    if (checkpoint) checkpoint({row});
    else { report.checks.push(row); save(); }
    return result;
  }
  function run(label, exe, argv, options) {
    const result = invoke(label, exe, argv, options);
    try {
      requireProcessSuccess(result, label);
    } catch (error) {
      throw new Error(label + ' failed. See ' + join(out, label + '.stderr'), {cause:error});
    }
    return result;
  }
  function check(label, file, ledger, {object, cwd=out, extra={}, flags=kernel}={}) {
    const result = invoke(label, lean, [...flags, '--root=' + cwd,
      ...(object ? ['-o', object] : []), file], {cwd, extra});
    if (ledger) requireLeanSuccess(result, label, ledger);
    else requireProcessSuccess(result, label);
    if (object) assert(existsSync(object), 'Lean did not emit ' + object);
    return result;
  }
  function compile(name, input=join(fixtures, name + '.lean'), ledger, extra={}) {
    const fixture = join(linked, name + '.lean');
    if (fixture !== input) copyFileSync(input, fixture);
    check(name, fixture, ledger, {object:join(linked, name + '.olean'), cwd:linked, extra});
  }
  function script(name, params) {
    const result = run(name, process.execPath, [join(root, 'tools', name + '.mjs'), ...params]);
    const directory = result.stdout.trim().split('\n').find(line => line.startsWith(scratch + '/'));
    assert(directory, name + ': missing fresh output directory');
    assert.equal(json(join(directory, 'report.json')).complete, true, name + ': incomplete report');
    return directory;
  }
  function substitute(filename, patch, output, expected) {
    run(patch, 'patch', ['--batch', '--fuzz=0', '-o', output, filename, join(pins, patch)], {cwd:source});
    assert.equal(stamp(output).sha256, expected, patch + ': changed source bytes');
  }

  const linkedLean = join(linked, 'TodoDomLinked.lean');
  const linkedObject = join(linked, 'TodoDomLinked.olean');
  const checked = join(source, 'checked');
  const sourceTarget = join(linked, 'source-target.json');
  const imports = join(out, 'lean-path');
  const mode = ['--borrowed-text', '--vector-append', '--private-product-results',
    '--private-vector-parameters', '--private-enum-parameters', '--private-optional-u32',
    '--private-vector-length', '--private-enum-result', '--private-enum-match',
    '--private-str-literals', '--private-optional-record', '--private-optional-u32-match', '--private-vector-index'];
  function exportRoots(label, roots, extra, hosts, directory=out) {
    const document = join(directory, label + '.json');
    const certificate = join(directory, label + '-certificate.lean');
    const argv = ['TodoDomLinked', roots.join(','), document, certificate, label + '.json',
      '--closed-calls', '--source-target64', sourceTarget, llbc, linkedLean, ...extra];
    if (hosts) argv.push('--host-declarations', hosts);
    const driver = join(directory, label + '-export.lean');
    writeFileSync(driver, [
      'import TodoDomLinked', 'import ExportAeneasScalar', 'open Lean Elab Command',
      'run_cmd do', '  let code ← liftIO (AeneasExport.fromEnvironment (← getEnv) ' + JSON.stringify(argv) + ')',
      '  unless code == 0 do throwError "export failed"', '  logInfo "Exported original TodoMVC source"', '',
    ].join('\n'), {flag:'wx'});
    check(label + '-export', driver, 'Exported original TodoMVC source', {cwd:directory});
    assert(stamp(document).bytes && stamp(certificate).bytes);
    return {document, certificate, driver};
  }

  const artifactFile = join(out, 'source-artifacts.json');
  const receipt = folder => join(folder, 'report.json');

  if (isMainThread) {
    for (const dir of [scratch, source, linked]) mkdirSync(dir);
    run('original-translation', join(bundle, 'aeneas'), ['-backend', 'lean', llbc,
      '-dest', source, '-namespace', 'TodoMvcModel']);
    const raw = join(source, 'Todo-dom.lean');
    const repaired = join(source, 'checked', 'TodoDom.lean');
    mkdirSync(join(source, 'checked'));
    assert.equal(stamp(raw).sha256, 'a1edc61cdf7ee4ddad3bb0ea9ce6c0ecb0a6db7b68c5f1b28a17d80350900b14',
      'Unexpected pinned Aeneas printer output');
    // Keep both reviewed patch results as independent exact byte controls.
    const operandOracle=join(source,'expected-operands.lean');
    const externalOracle=join(source,'expected-externals.lean');
    substitute(raw, 'lean-printer.patch', operandOracle, '5180d8dabf5eb5c98c2f8eca8882eaea62d0e9d1cd53905cc800413f56e88b00');
    substitute(operandOracle, 'borrowed-text.patch', externalOracle, '60d4b292dbb785dc396fe15ef772975e9ba53280add9531351b0e6bc849038ac');
    const operands=checkedOperands(read(raw),json(llbc));
    assert.deepEqual(operands.counts,{literals:5,calls:13,branches:2});
    assert.equal(operands.source,read(operandOracle),'derived operands differ from the checked file');
    writeFileSync(repaired,operands.source,{flag:'wx'});
    const externalText=bindBorrowedText(operands.source,{ownedView:true});
    assert.equal(externalText,read(externalOracle),'source-linked text primitives differ from the checked file');
    writeFileSync(linkedLean,externalText,{flag:'wx'});
    report.operands={...operands.counts,printed:stamp(raw),repaired:stamp(repaired),linked:stamp(linkedLean)};
    const fullSourceKernel = ['-j1', '-M8192', '-DElab.async=false', '-DwarningAsError=true'];
    check('TodoDomLinked', linkedLean, null,
      {cwd:linked, object:join(linked, 'TodoDomLinked.olean'), flags:fullSourceKernel});
    check('check-unlinked-source', repaired, null, {cwd:checked, object:join(checked, 'TodoDom.olean'), flags:fullSourceKernel});
    const unlinkedCompletion = join(checked, 'Completion.lean');
    writeFileSync(unlinkedCompletion, [
      'import TodoDom', '#check TodoMvcModel.mount', '#check TodoMvcModel.on_event',
      '#check TodoMvcModel.unmount', 'run_cmd Lean.logInfo "Checked original TodoMVC source roots"', '',
    ].join('\n'), {flag:'wx'});
    check('unlinked-roots', unlinkedCompletion, 'Checked original TodoMVC source roots',
      {cwd:checked, object:join(checked, 'Completion.olean'), extra:{LEAN_PATH:[checked, env.LEAN_PATH].join(delimiter)}});
    write(join(checked, 'input-manifest.json'), {input:stamp(llbc).sha256, generated:stamp(repaired).sha256});
    write(join(checked, 'accepted.json'), {complete:true, manifest:stamp(join(checked, 'input-manifest.json')).sha256,
      generated:stamp(repaired).sha256, objects:{TodoDom:stamp(join(checked, 'TodoDom.olean')).sha256}});

    const targets = json(llbc).translated.target_information;
    assert.equal(targets.length, 1);
    assert.equal(targets[0].value.target_pointer_size, 8);
    write(sourceTarget, {
      version:1, module_name:'TodoDomLinked', target_key:targets[0].key, pointer_bytes:8, lean_pointer_bits:64,
      llbc_sha256:stamp(llbc).sha256, llbc_bytes:stamp(llbc).bytes,
      lean_sha256:stamp(linkedLean).sha256, lean_bytes:stamp(linkedLean).bytes,
    });
    writeFileSync(imports, env.LEAN_PATH + '\n', {flag:'wx'});

    write(artifactFile, {lean:stamp(linkedLean), leanObject:stamp(linkedObject), llbc:stamp(llbc), bindings:stamp(bindings)});
    report.source = {linked:stamp(linkedLean), object:stamp(linkedObject), target:stamp(sourceTarget)};
    save();

    for (const name of ['BrowserPlatform', 'BrowserBoundary'])
      compile(name, join(original, 'source/proof', name + '.lean'));
    compile('CoreHostCall', join(root, 'proof/CoreHostCall.lean'));

    const linkedUnmount = join(linked, 'AeneasTodoUnmount.lean');
    writeFileSync(linkedUnmount, read(join(fixtures, 'AeneasTodoUnmount.lean'))
      .replace(/^import TodoDom$/m, 'import TodoDomLinked'), {flag:'wx'});
    compile('AeneasTodoUnmount', linkedUnmount, 'Checked original Vec::remove and dom_unlisten opacity');
    compile('AeneasVectorRemoveBinding', join(root, 'proof/AeneasVectorRemoveBinding.lean'));
    compile('AeneasDrainWitness', join(root, 'proof/AeneasDrainWitness.lean'));
    compile('AeneasDrainLayout', join(root, 'proof/AeneasDrainLayout.lean'));
    compile('AeneasMountListeners', join(root, 'proof/AeneasMountListeners.lean'));
  }

  function replay(name, variable, modeName, filename, extra, ledger, negatives=[]) {
    const fixture = join(linked, name + '.lean');
    writeFileSync(fixture, read(join(fixtures, name + '.lean')).replace(/^import TodoDom$/m, 'import TodoDomLinked'),
      {flag:'wx'});
    const output = join(out, filename);
    const inputs = {...extra, [variable]:output};
    assert(!existsSync(output));
    check(name + '-emit', fixture, ledger, {cwd:linked,extra:{...inputs,[modeName]:'emit'}});
    assert(stamp(output).bytes, name + ': missing witness');
    check(name + '-replay', fixture, ledger, {cwd:linked,extra:{...inputs,[modeName]:'replay'}});
    for (const [suffix, overrides, diagnostic] of negatives) {
      assert.match(requireLeanRejection(invoke(name + '-' + suffix, lean, [...kernel, '--root=' + linked, fixture],
        {cwd:linked,extra:{...inputs,...overrides}}), name + ' ' + suffix), diagnostic);
    }
    return output;
  }

  // Freeze the shared source modules first. The independent -j1 groups write
  // distinct witnesses and run each child in its own fresh scratch directory.
  function prepareMount() {
    const unmount = script('aeneas_todo_unmount', [lean, imports, checked, bindings]);
    const drain = replay('AeneasDrainWitnessReplay', 'AENEAS_DRAIN_WITNESS', 'AENEAS_DRAIN_MODE', 'drain.json',
      {AENEAS_DRAIN_ARTIFACTS:artifactFile}, 'Checked actual Aeneas drain source, loop, body, and authorized removed-row host',
      [['swapped-host',{AENEAS_DRAIN_MODE:'swapped-host'},/host|unlisten/]]);
    const layout = replay('AeneasDrainLayoutReplay', 'AENEAS_DRAIN_LAYOUT', 'AENEAS_DRAIN_MODE', 'layout.json',
      {}, 'Checked actual Aeneas drain public declaration layout');
    const listeners = replay('AeneasMountListenersReplay', 'AENEAS_MOUNT_LISTENERS', 'AENEAS_MOUNT_MODE', 'listeners.json',
      {AENEAS_MOUNT_ARTIFACTS:artifactFile}, 'Checked original mount registrations, appends, and App return',
      [['wrong-window',{AENEAS_MOUNT_MODE:'wrong-window'},/listener wrapper argument count differs/]]);
    const caller = replay('AeneasMountCallerReplay', 'AENEAS_MOUNT_CALLER_WITNESS', 'AENEAS_MOUNT_CALLER_MODE',
      'caller.json', {AENEAS_MOUNT_CALLER_ARTIFACTS:artifactFile}, 'Checked original mount caller order and rooted listener operands');
    const owned = replay('AeneasMountOwnedReplay', 'AENEAS_MOUNT_OWNED_WITNESS', 'AENEAS_MOUNT_OWNED_MODE',
      'owned.json', {AENEAS_MOUNT_OWNED_ARTIFACTS:artifactFile}, 'Checked original first render and scalar-only route and install operands');

    const mount = exportRoots('mount', ['TodoMvcModel.mount'], [...mode, '--host-wire-records'], join(pins, 'mount-hosts.json'));
    const ownedRestore = exportRoots('restore', ['TodoMvcModel.todo.restore'], [...mode, '--private-nested-optional-record']);
    const sourceProvenance = join(out, 'source-provenance.json');
    const provenance = run('restore-source-provenance', process.execPath, [
      join(root, 'tools/aeneas_todo_wire_restore_provenance.mjs'), llbc, linked, rust, sourceTarget, ownedRestore.document,
    ]);
    writeFileSync(sourceProvenance, provenance.stdout, {flag:'wx'});

    const freshHost = join(out, 'fresh-host.json');
    write(freshHost, {kind:'fresh-original-todomvc', fullAppLlbc:stamp(llbc),
      approvedBindings:{path:bindings,...stamp(bindings)}, hostModule:{path:checkedDom,...stamp(checkedDom)}});
    const linkage = join(out, 'linked-source.json');
    write(linkage, {linkedTodoDom:{leanSourceSha256:stamp(linkedLean).sha256, leanObjectSha256:stamp(linkedObject).sha256}});
    const storage = script('aeneas_mount_restore_prefix', [lean, imports, linked, llbc, freshHost, mount.document,
      linkage, cargo, sourceProvenance, rust]);
    return {unmount, drain, layout, listeners, caller, owned, mount, storage, sourceProvenance};
  }
  function prepareEvents() {
    const eventHosts = json(join(pins, 'event-hosts.json'));
    const eventDir = work('event');
    for (const [name, table] of Object.entries(eventHosts))
      write(join(eventDir, name + '-hosts.json'), table);
    // The captured-index driver checks the two unresolved generic export paths.
    // It needs the original relative output names to prove that refusals emit neither file.
    const eventDriver = join(eventDir, 'OnEvent.lean');
    const requested = ['TodoDomLinked', 'TodoMvcModel.on_event', 'on-event.json', 'on-event-proof.lean', 'on-event.json',
      '--closed-calls', '--source-target64', sourceTarget, llbc, linkedLean, ...mode,
      '--host-wire-records', '--host-declarations', 'on-event-hosts.json'];
    writeFileSync(eventDriver, [
      'import TodoDomLinked', 'import ExportAeneasScalar', 'open Lean Elab Command',
      'run_cmd do', '  let code ← liftIO (AeneasExport.fromEnvironment (← getEnv) [' +
        requested.map(argument => JSON.stringify(argument)).join(', ') + '])',
      '  unless code == 0 do throwError "export failed"', '',
    ].join('\n'), {flag:'wx'});
    const eventPrefix = script('aeneas_todo_event_prefix', [lean, imports, checked, linked, llbc]);
    env.LEAN_PATH = [eventPrefix, env.LEAN_PATH].join(delimiter);
    const eventImports = join(out, 'event-lean-path');
    writeFileSync(eventImports, env.LEAN_PATH + '\n', {flag:'wx'});
    const captured = script('aeneas_todo_captured_index', [lean, eventImports, checked, linked, llbc, eventDriver]);
    env.LEAN_PATH = [captured, env.LEAN_PATH].join(delimiter);
    const indexedImports = join(out, 'indexed-lean-path');
    writeFileSync(indexedImports, env.LEAN_PATH + '\n', {flag:'wx'});
    const setAll = script('aeneas_todo_live_set_all', [lean, indexedImports, linked, llbc, receipt(captured)]);
    const change = script('aeneas_todo_change_set_all', [lean, indexedImports, linked, llbc, bindings, receipt(eventPrefix), receipt(setAll)]);
    const changeApply = script('aeneas_todo_change_apply', [lean, indexedImports, linked, llbc, bindings,
      receipt(change), eventPrefix, setAll]);
    const removal = script('aeneas_todo_live_removal', [lean, indexedImports, linked, llbc, receipt(eventPrefix)]);
    const title = script('aeneas_todo_live_edit', [lean, indexedImports, linked, llbc, receipt(removal)]);
    return {eventDir, eventPrefix, captured, setAll, change, changeApply, removal, title};
  }

  const prepared = await prepareTodoGroups({
    entry:import.meta.url, argv:[stage, original, bundle, lean, cargo, out], report, log, save,
    run(key, notify) {
      const initialPath = env.LEAN_PATH;
      checkpoint = notify;
      try {
        return key === 'mount' ? prepareMount() : prepareEvents();
      } finally {
        checkpoint = undefined;
        env.LEAN_PATH = initialPath;
      }
    },
  });
  if (!isMainThread) return;
  // Join before the staged replay. It retains both slots for parallel leaves.
  const {unmount, drain, layout, listeners, caller, owned, mount, storage, sourceProvenance} = prepared.mount;
  const {eventDir, eventPrefix, captured, setAll, change, changeApply, removal, title} = prepared.events;

  // The staged proofs run each check in a new module, retaining both exact bytes
  // and the genuine rejections of the unrestricted loop claims.
  Object.assign(env, {AENEAS_MOUNT_OWNED_ARTIFACTS:artifactFile, AENEAS_MOUNT_OWNED_WITNESS:owned});
  log('Aeneas TodoMVC: check whole mount proof closure');
  const mountReplay = invoke('whole-mount', process.execPath,
    [join(root, 'tools/aeneas_todo_mount_closure.mjs'), lean, mount.certificate, mount.document]);
  requireProcessSuccess(mountReplay, 'whole mount closure');
  const closure = mountReplay.stdout.trim().split('\n').at(-1);
  const byteReplay = mountReplay.stdout.trim().split('\n')
    .find(line => basename(line).startsWith('aeneas-closed-replay-'));
  assert(byteReplay, 'missing independently replayed mount bytes');
  const exactMount = join(byteReplay, basename(mount.document));
  assert.equal(json(join(closure, 'report.json')).complete, true);
  report.mount = {unmount, drain, layout, listeners, caller, owned, storage, closure};
  save();

  env.LEAN_PATH = [changeApply, change, setAll, captured, eventPrefix, env.LEAN_PATH].join(delimiter);

  function eventProof(name, ledger, replacements=[]) {
    let text = read(join(fixtures, name + '.lean'));
    for (const [old, next] of replacements) {
      assert(text.includes(old), name + ': expected module import missing');
      text = text.replace(old, next);
    }
    const file = join(eventDir, name + '.lean');
    writeFileSync(file, text, {flag:'wx'});
    check(name, file, ledger, {cwd:eventDir, object:join(eventDir, name + '.olean')});
  }
  env.LEAN_PATH = [eventDir, env.LEAN_PATH].join(delimiter);
  eventProof('AeneasTodoCombinedChange', 'AeneasTodoCombinedChange.');
  eventProof('AeneasTodoClick', 'AeneasTodoClick.source_click');
  eventProof('AeneasTodoHashChange', 'AeneasTodoHashChange.source_hash_change');
  eventProof('AeneasTodoKeyDown', 'AeneasTodoKeyDown.source_keydown');
  eventProof('AeneasTodoFocusOut', 'AeneasTodoFocusOut.source_finish_edit');
  eventProof('AeneasTodoSubmitSource', 'TodoSubmitSource.changed_submit_order');
  eventProof('AeneasTodoLiveSubmit', 'TodoSubmitSource.checked_owned_append_uses_original_task');
  eventProof('AeneasTodoLiveFinishReplay', 'AeneasTodoFocusOut.source_focusout');
  // Compare the unlinked source's opaque stdlib edge and the linked
  // source's borrowed-string implementation in independent Lean modules.
  const closestFixture = join(fixtures, 'AeneasTodoClosestHost.lean');
  check('closest-unlinked', closestFixture, 'Checked exact Event::closest host declaration and four opaque boundaries',
    {cwd:fixtures, extra:{LEAN_PATH:[checked, env.LEAN_PATH].join(delimiter)}});
  eventProof('AeneasTodoClosestHost', 'AeneasTodoClosestHost.closest_binding', [
    ['import TodoDom\n','import TodoDomLinked\n'],
    ['`TodoMvcModel.alloc.string.String.as_str, ', ''],
  ]);
  const linkedBorrowProof = join(eventDir, 'LinkedClosestBorrow.lean');
  writeFileSync(linkedBorrowProof, [
    'import AeneasTodoClosestHost', 'open Aeneas.Std',
    'example : TodoMvcModel.alloc.string.String.as_str = AeneasBorrowedText.borrowOwned := rfl', '',
  ].join('\n'), {flag:'wx'});
  check('closest-linked-borrow', linkedBorrowProof, null, {cwd:eventDir});
  eventProof('AeneasTodoBeginEdit', 'AeneasTodoBeginEdit.');
  eventProof('AeneasTodoClosestCaller', 'AeneasTodoClosestCaller.');

  function roleForgery(file, label, variable, extra, mutate, diagnostic) {
    const path = join(eventDir, label + '-forged.json');
    const original = json(file);
    const changed = structuredClone(original);
    mutate(changed);
    assert.notDeepEqual(changed, original);
    write(path, changed);
    const fixture = join(linked, label + '.lean');
    assert.match(requireLeanRejection(invoke(label + '-forged', lean, [...kernel, '--root=' + linked, fixture],
      {cwd:linked, extra:{...extra,[variable]:path}}), label + ' forged replay'), diagnostic);
  }
  const liveApply = replay('AeneasTodoLiveApplyReplay', 'AENEAS_LIVE_APPLY_WITNESS', 'AENEAS_LIVE_APPLY_MODE',
    'live-apply.json', {AENEAS_LIVE_APPLY_ARTIFACTS:artifactFile}, 'AeneasTodoLiveApplyReplay.original_schedule');
  const liveClick = replay('AeneasTodoLiveClickReplay', 'AENEAS_LIVE_CLICK_WITNESS', 'AENEAS_LIVE_CLICK_MODE',
    'live-click.json', {AENEAS_LIVE_CLICK_ARTIFACTS:artifactFile}, 'original_click_binding');
  const liveHash = replay('AeneasTodoLiveHashChangeReplay', 'AENEAS_LIVE_HASH_WITNESS', 'AENEAS_LIVE_HASH_MODE',
    'live-hash.json', {AENEAS_LIVE_HASH_ARTIFACTS:artifactFile}, 'original_hash_change_binding');
  roleForgery(liveApply, 'AeneasTodoLiveApplyReplay', 'AENEAS_LIVE_APPLY_WITNESS',
    {AENEAS_LIVE_APPLY_ARTIFACTS:artifactFile}, changed => { changed.key = 'wrong-storage'; },
    /differs from exact checked source roles/);
  roleForgery(liveClick, 'AeneasTodoLiveClickReplay', 'AENEAS_LIVE_CLICK_WITNESS',
    {AENEAS_LIVE_CLICK_ARTIFACTS:artifactFile}, changed => { changed.destroySelector = '.edit'; },
    /differs from exact checked source roles/);
  roleForgery(liveHash, 'AeneasTodoLiveHashChangeReplay', 'AENEAS_LIVE_HASH_WITNESS',
    {AENEAS_LIVE_HASH_ARTIFACTS:artifactFile}, changed => { changed.labels.reverse(); },
    /differs from exact checked source roles/);


  function eventCertificate(label, lines, ledger, compile = false) {
    const file = join(eventDir, label + '.lean');
    writeFileSync(file, [...lines, ''].join('\n'), {flag:'wx'});
    check(label, file, ledger, {cwd:eventDir, object:compile ? join(eventDir, label + ".olean") : undefined});
  }
  function roleBytes(prefix, module, forbidden) {
    const header = prefix + '-role-header.json-fragment';
    const stampsFile = prefix + '-stamps.json-fragment';
    const stamps = JSON.stringify(json(artifactFile));
    writeFileSync(join(eventDir, stampsFile), stamps, {flag:'wx'});
    const witness = join(eventDir, prefix + '-role.json');
    writeFileSync(witness, read(join(eventDir, header)) + stamps + '}\n', {flag:'wx'});
    const proofs = [
      'import ' + module, 'set_option maxRecDepth 8192', 'open ' + module,
      'private def stamps : String := ' + JSON.stringify(stamps),
      'theorem exact_header : roleHeader = include_str "' + header + '" := by rfl',
      'theorem exact_stamps : stamps = include_str "' + stampsFile + '" := by rfl',
      'theorem fresh_role_bytes : document stamps = (include_str "' + header + '") ++ (include_str "' +
        stampsFile + '") ++ "}\\n" := by rw [document, exact_header, exact_stamps]',
      '#print axioms fresh_role_bytes',
    ];
    eventCertificate(prefix + '-bytes', proofs, "'fresh_role_bytes'");
    const wrong = prefix + '-forged-header.json-fragment';
    const before = read(join(eventDir, header));
    const after = before.replace(...forbidden);
    assert.notEqual(after, before);
    writeFileSync(join(eventDir, wrong), after, {flag:'wx'});
    const negative = join(eventDir, prefix + '-forged.lean');
    writeFileSync(negative, proofs.join('\n').replaceAll(header, wrong) + '\n', {flag:'wx'});
    assert.match(requireKernelFalseClaim(invoke(prefix + '-forged', lean, [...kernel, negative], {cwd:eventDir}),
      prefix + ' role forgery'), /rfl|not definitionally equal/);
    return witness;
  }
  const submitRole = roleBytes('submit', 'AeneasTodoLiveSubmit', ['[46,110,101,119,45,116,111,100,111]', '[47,110,101,119,45,116,111,100,111]']);
  const finishRole = roleBytes('finish', 'AeneasTodoLiveFinishReplay', ['"saveOnFocusOut":true', '"saveOnFocusOut":false']);

  const todo = 'TodoMvcModel.';
  const simple = ['--borrowed-text'];
  function checkExport(label, declarations, options) {
    const generated = exportRoots(label, declarations.map(name => todo + name), options,
      join(eventDir, label + '-hosts.json'), eventDir);
    const result = invoke(label + '-certificate', process.execPath, [
      join(root, 'tools/aeneas_staged_replay.mjs'), lean, generated.certificate, generated.document,
    ], {extra:{...env}});
    requireProcessSuccess(result, label + ' staged source and bytes');
    const directory = result.stdout.trim().split('\n').find(line => basename(line).startsWith('aeneas-closed-replay-'));
    assert.equal(json(receipt(directory)).complete, true, label + ': incomplete proof');
    const checked = join(directory, basename(generated.document));
    assert.deepEqual(readFileSync(generated.document), readFileSync(checked));
    return {candidate:generated.document, checked};
  }
  const keyboardHosts = checkExport('keyboard',
    ['js_dom.Event.from_host', 'js_dom.Event.key', 'js_dom.text_eq', 'js_dom.Event.prevent_default'], simple);
  const submitHosts = checkExport('submit',
    ['js_dom.Event.prevent_default', 'js_dom.Element.value', 'js_dom.Element.set_value'], simple);
  const changeHelpers = checkExport('change',
    ['matches', 'target_id', 'js_dom.Element.checked', 'js_dom.Event.from_host'],
    [...simple, '--private-product-results', '--private-optional-u32', '--private-str-literals', '--private-optional-record']);
  const matches = checkExport('matches', ['matches'], [...simple, '--host-wire-records']);

  const doubleClick = exportRoots('double-click', ['TodoMvcModel.begin_edit'], [...mode, '--host-wire-records'],
    join(eventDir, 'double-click-hosts.json'), eventDir);
  const privateUnit = json(doubleClick.document).private_aeneas_result;
  assert.equal(privateUnit.functions[0].name, 'TodoMvcModel.begin_edit');
  const doubleDir = work('double-click');
  const doubleEnv = {LEAN_PATH:[doubleDir, env.LEAN_PATH].join(delimiter)};
  for (const step of planClosedReplay(read(doubleClick.certificate), privateUnit.functions.length,
    basename(doubleClick.document))) {
    if (!['ReplayCodecs', 'ReplayPrograms', 'ReplayResolver', 'ReplaySource0', 'ReplayBytes0'].includes(step.name))
      continue;
    const sourceFile = join(doubleDir, step.name + '.lean');
    writeFileSync(sourceFile, step.text, {flag:'wx'});
    const ledger = {ReplaySource0:'AeneasCallsArtifact.source_eq0', ReplayBytes0:'AeneasCallsArtifact.program_bytes0'}[step.name];
    check('double-' + step.name, sourceFile, ledger,
      {cwd:doubleDir, extra:doubleEnv, object:join(doubleDir, step.name + '.olean')});
  }
  const doubleBody = join(eventDir, 'doubleclick-body.json');
  writeFileSync(doubleBody, JSON.stringify(privateUnit.functions[0].body), {flag:'wx'});
  const doubleProof = [
    'import ReplaySource0', 'import ReplayBytes0',
    'set_option maxRecDepth 32768',
    'open AeneasScalar AeneasCallsArtifact',
    'theorem exact_begin_edit_body : encode program0 = include_str "doubleclick-body.json" := by',
    '  rw [program_bytes0]', '#print axioms exact_begin_edit_body',
  ];
  env.LEAN_PATH = doubleEnv.LEAN_PATH;
  eventCertificate('DoubleClickSource', doubleProof, "'exact_begin_edit_body'", true);
  eventProof('AeneasTodoDoubleClickLive', 'AeneasTodoDoubleClickLive.target_or_write_failure_precedes_projection');
  const originalBody = read(doubleBody);
  const wrongBody = originalBody.replace('[46,116,111,100,111,45', '[47,116,111,100,111,45');
  assert.notEqual(wrongBody, originalBody);
  writeFileSync(join(eventDir, 'doubleclick-forged.json'), wrongBody, {flag:'wx'});
  const doubleForgery = join(eventDir, 'ForgedDoubleClickBody.lean');
  writeFileSync(doubleForgery, doubleProof.join('\n').replace('doubleclick-body.json', 'doubleclick-forged.json')
      .replace('  rw [program_bytes0]', '  rw [program_bytes0]\n  rfl') + '\n',
    {flag:'wx'});
  requireKernelFalseClaim(invoke('forged-doubleclick-body', lean, [...kernel, doubleForgery], {cwd:eventDir}),
    'changed DoubleClick body');

  function checkedInputs(dir, files) {
    write(join(dir, 'checked-inputs.json'), Object.fromEntries(Object.entries(files)
      .map(([name, path]) => [name, {path, ...stamp(path)}])));
  }
  const setAllWitness = join(setAll, 'set-all-witness.json');
  const changeInputs = work('checked-change');
  checkedInputs(changeInputs, {lean:linkedLean, lean_object:linkedObject, llbc, bindings,
    change_roles:join(change, 'change-roles.json'), set_all_witness:setAllWitness, set_all_replay:setAllWitness});
  const doubleInputs = work('checked-double-click');
  checkedInputs(doubleInputs, {llbc, lean:linkedLean, bindings, private_unit:doubleClick.document, matches:matches.checked,
    edit_body:doubleBody});

  const application = join(out, 'emitted');
  const closureFile = join(closure, 'closure.json');
  const replayEnv = {
    AENEAS_MOUNT_LEAN:linkedLean, AENEAS_MOUNT_OBJECT:linkedObject, AENEAS_MOUNT_LLBC:llbc,
    AENEAS_MOUNT_BINDINGS:bindings, AENEAS_MOUNT_RUST:rust, AENEAS_MOUNT_DRAIN:drain, AENEAS_MOUNT_LAYOUT:layout,
    AENEAS_MOUNT_CALLER:caller, AENEAS_MOUNT_LISTENERS:listeners,
    AENEAS_MOUNT_PRIVATE_IR:mount.document, AENEAS_MOUNT_CHECKED_WHOLE_IR:exactMount,
    AENEAS_MOUNT_OWNED_WITNESS:owned, AENEAS_MOUNT_STORAGE_CERTIFICATE_DIR:storage,
    AENEAS_MOUNT_SOURCE_PROVENANCE:sourceProvenance, AENEAS_MOUNT_CLOSURE:closureFile,
    AENEAS_MOUNT_CHECKED_CLOSURE:closureFile,
    AENEAS_CHANGE_SET_ALL_ARTIFACTS:changeInputs, AENEAS_DOUBLE_CLICK_ARTIFACTS:doubleInputs,
    AENEAS_CHANGE_LINKED:linked, AENEAS_CHANGE_LLBC:llbc, AENEAS_CHANGE_BINDINGS:bindings,
    AENEAS_CHANGE_DISPATCH_WITNESS:join(eventPrefix, 'event-prefix-witness.json'),
    AENEAS_CHANGE_SET_ALL_WITNESS:setAllWitness, AENEAS_CHANGE_SITE_WITNESS:join(change, 'change-set-all-witness.json'),
    AENEAS_CHANGE_OWNED_MOUNT_IR:mount.document,
    AENEAS_CHANGE_APPLY_WITNESS:join(changeApply, 'change-apply-witness.json'), AENEAS_LIVE_APPLY_WITNESS:liveApply,
    AENEAS_CHANGE_HELPERS_IR:changeHelpers.candidate, AENEAS_CHANGE_HELPERS_TRUSTED:changeHelpers.checked,
    AENEAS_CHANGE_EVENT_HOST_IR:keyboardHosts.candidate, AENEAS_CHANGE_EVENT_HOST_TRUSTED:keyboardHosts.checked,
    AENEAS_CHANGE_CLOSEST_IR:matches.checked,
    AENEAS_SUBMIT_ROLE:submitRole, AENEAS_SUBMIT_ROLE_TRUSTED:submitRole,
    AENEAS_SUBMIT_HOSTS:submitHosts.candidate, AENEAS_SUBMIT_HOSTS_TRUSTED:submitHosts.checked,
    AENEAS_COMBINED_CLICK_WITNESS:liveClick, AENEAS_COMBINED_CLICK_TRUSTED:liveClick,
    AENEAS_COMBINED_REMOVAL_WITNESS:join(removal, 'indexed-removal-witness.json'),
    AENEAS_COMBINED_HASH_WITNESS:liveHash, AENEAS_COMBINED_HASH_TRUSTED:liveHash,
    AENEAS_COMBINED_DOUBLE_PRIVATE:doubleClick.document, AENEAS_COMBINED_DOUBLE_BODY:doubleBody,
    AENEAS_COMBINED_FINISH_WITNESS:finishRole, AENEAS_COMBINED_FINISH_TRUSTED:finishRole,
    AENEAS_COMBINED_KEYDOWN_HOSTS:keyboardHosts.candidate, AENEAS_COMBINED_KEYDOWN_HOSTS_TRUSTED:keyboardHosts.checked,
    AENEAS_COMBINED_TITLE_WITNESS:join(title, 'title-edit-witness.json'),
  };
  report.rolesComplete = true;
  save();
  return {application, exactMount, linkedLean, pins, replayEnv, report, root, run, save,
    sourceTarget, stamp, work, write};
}

// Re-enter only this verifier's own workers. The caller has already prepared
// the immutable source, and only that caller may update the root report.
if (!isMainThread && process.argv[1] === import.meta.filename)
  await deriveBrowserRoles(...process.argv.slice(2));
