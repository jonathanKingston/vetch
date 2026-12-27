// Recheck the original DoubleClick queries before the live App integration.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { copyFileSync, existsSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { delimiter, dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { requireKernelFalseClaim, requireLeanRejection, requireLeanSuccess, requireProcessSuccess } from './lean_rejection.mjs';
import { replay } from './fixtures/aeneas_todo_event_replay.mjs';

assert.equal(process.argv.length, 12, [
  'usage: node tools/aeneas_todo_event_queries.mjs',
  'LEAN LEAN_PATH_FILE ORIGINAL LINKED LLBC BINDINGS DOM_CHECKED LEGACY EMITTER RUSTC',
].join(' '));
const [lean, importsFile, original, linked, llbc, bindings, host, legacy, emitter, rustc] =
  process.argv.slice(2).map(path => resolve(path));
const root = fileURLToPath(new URL('..', import.meta.url));
const out = mkdtempSync(join(tmpdir(), 'aeneas-todo-event-query-check-'));
console.log(out);
const read = path => readFileSync(path, 'utf8');
const json = path => JSON.parse(read(path));
const sha = path => createHash('sha256').update(readFileSync(path)).digest('hex');
const save = (name, contents) => writeFileSync(join(out, name), contents);
const write = (name, value) => save(name, JSON.stringify(value, null, 2) + '\n');

const originalSource = join(original, 'TodoDom.lean');
const originalObject = join(original, 'TodoDom.olean');
const acceptedPath = join(original, 'accepted.json');
const inputManifest = join(original, 'input-manifest.json');
const accepted = json(acceptedPath);
assert(accepted.complete && accepted.checks.every(check => check.status === 0 && check.fresh_object));
assert.equal(sha(inputManifest), accepted.manifest);
assert.equal(sha(llbc), json(inputManifest).input);
assert.equal(sha(originalSource), accepted.generated);
assert.equal(sha(originalObject), accepted.objects.TodoDom);

const linkedSource = join(linked, 'TodoDomLinked.lean');
const linkedObject = join(linked, 'TodoDomLinked.olean');
const sourceTarget = join(linked, 'source-target.json');
assert.equal(sha(linkedSource), json(sourceTarget).lean_sha256);
assert.equal(sha(llbc), json(sourceTarget).llbc_sha256);
function handlerSection(path) {
  const text = read(path);
  const start = text.indexOf('/-- [todomvc::target_id]:');
  const end = text.indexOf('/-- [todomvc::finish_edit]:', start);
  assert(start >= 0 && end > start);
  return text.slice(start, end);
}
assert.equal(handlerSection(originalSource), handlerSection(linkedSource));

assert.equal(sha(bindings), '352088312b288a5566b80afecfc01b9929cb6a2c9538614e985a0e70c31b0280');
assert.equal(sha(host), 'e42f38da5c3cde00d43c9924632f12977168c91ef3b6502ac2b7d41a8c9f261c');
assert.equal(sha(legacy), '8acf4d2038ae858505bd134c1064477c6727807bb67fdab05eee91fc755ff277');
const legacyScalar = join(dirname(legacy), 'scalar.mjs');
assert.equal(sha(legacyScalar), '07df53f42ac5278b4e66dce07da1d23de65230cff752d1f3abc7432379b2a18f');
for (const [symbol, signature] of Object.entries({
  dom_closest: [['u32', 'text'], 'u32'], dom_get_id: [['u32'], 'u32'],
})) {
  const { imports, host_signatures: signatures } = json(bindings);
  assert.deepEqual(signatures[symbol], signature);
  assert.deepEqual(imports[symbol], ['./dom-checked.mjs', symbol]);
}

const search = [out, linked, ...read(importsFile).trim().split(delimiter).filter(Boolean)];
const exporter = search.map(path => join(path, 'ExportAeneasScalar.olean')).find(existsSync);
assert(exporter, 'missing checked Aeneas exporter');
const proofFixture = join(root, 'tools/fixtures/AeneasTodoBeginEdit.lean');
const nativeFixture = join(root, 'tools/fixtures/aeneas_todo_event_native.rs');
const app = join(root, 'browser-rust/todomvc/src/lib.rs');
const jsDom = join(root, 'browser-rust/js-dom/src/lib.rs');
const inputs = [lean, importsFile, originalSource, originalObject, acceptedPath, inputManifest, linkedSource,
  linkedObject, sourceTarget, llbc, bindings, host, legacy, legacyScalar, exporter, proofFixture,
  nativeFixture, app, jsDom, emitter, rustc, fileURLToPath(import.meta.url),
  fileURLToPath(new URL('./fixtures/aeneas_todo_event_replay.mjs', import.meta.url))];
const report = {
  complete: false,
  scope: 'Original Aeneas query certificates and original legacy DoubleClick replay',
  inputs: inputs.map(path => ({ path, sha256: sha(path) })),
  checks: [],
};
const env = { ...process.env, LEAN_PATH: search.join(delimiter), TODO_EVENT_APP: app };
function invoke(label, command, args) {
  const result = spawnSync(command, args, { cwd: out, env, timeout: 90_000, encoding: 'utf8' });
  save(label + '.stdout', result.stdout ?? '');
  save(label + '.stderr', result.stderr ?? '');
  report.checks.push({ label, command, args, status: result.status, signal: result.signal, error: result.error?.message });
  write('report.json', report);
  return result;
}
const kernel = (label, name, args = []) => invoke(label, lean, [
  '-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true', '--root=' + out,
  ...args, join(out, name + '.lean'),
]);
report.revision = requireProcessSuccess(invoke('revision', 'git', ['-C', root, 'rev-parse', 'HEAD'])).trim();

const spec = {
  matches: { root: 'matches', symbols: ['dom_closest'], flags: ['--borrowed-text', '--host-wire-records'] },
  target: { root: 'target_id', symbols: ['dom_closest', 'dom_get_id'],
    flags: ['--borrowed-text', '--private-product-results', '--private-optional-u32', '--private-str-literals', '--private-optional-record'] },
};
for (const [label, {root: name, symbols, flags}] of Object.entries(spec)) {
  const part = `TodoMvcModel.${name}`;
  const ir = label + '.json';
  const proof = label + '-proof';
  const hosts = label + '-hosts.json';
  write(hosts, symbols.map(symbol => ({name: 'TodoMvcModel.js_dom.' + symbol, symbol})));
  const args = ['TodoDomLinked', part, ir, proof + '.lean', ir, '--closed-calls',
    '--source-target64', sourceTarget, llbc, linkedSource, ...flags, '--host-declarations', hosts];
  save(label + '.lean', [
    'import TodoDomLinked', 'import ExportAeneasScalar', 'open Lean Elab Command',
    'run_cmd do',
    '  let code ← liftIO (AeneasExport.fromEnvironment (← getEnv) ' + JSON.stringify(args) + ')',
    '  unless code == 0 do throwError "export failed"', '',
  ].join('\n'));
  requireProcessSuccess(kernel(label + '-export', label), part + ' extraction');
  const proofText = read(join(out, proof + '.lean'));
  if (label === 'matches') {
    const ledger = requireLeanSuccess(kernel('matches-kernel', proof), part,
      "'AeneasCallsArtifact.json_matches' depends on axioms");
    for (const kind of ['source', 'callee']) {
      for (let i = 0; i < 3; i++) {
        assert(ledger.includes(`'AeneasCallsArtifact.${kind}_eq${i}' depends on axioms`));
      }
    }
    save('forged-matches.json', ' ' + read(join(out, ir)));
    save('ForgedMatches.lean', proofText.replace('include_str "matches.json"', 'include_str "forged-matches.json"'));
    const refused = requireLeanRejection(kernel('matches-byte-refusal', 'ForgedMatches'), 'altered certificate bytes');
    assert.match(refused, /Tactic `rfl` failed|type mismatch/);
  } else {
    // The monolithic target_id byte theorem exceeds the bounded interpreter on
    // this staging build. Check every extracted source and callee equation.
    const stop = proofText.indexOf('\ntheorem bytes_chunk0 ');
    assert(stop > 0);
    save('TargetSource.lean', proofText.slice(0, stop) + '\nend AeneasCallsArtifact\n');
    const ledger = requireLeanSuccess(kernel('target-source-kernel', 'TargetSource'), part,
      "'AeneasCallsArtifact.source_eq3' depends on axioms");
    for (const [kind, count] of [['source', 4], ['callee', 4]]) {
      for (let i = 0; i < count; i++) {
        assert(ledger.includes(`'AeneasCallsArtifact.${kind}_eq${i}' depends on axioms`));
      }
    }
  }
  write(label + '-manifest.json', {
    roots: [part],
    exports: [{name, function: 0}],
    boundary: 'checked_rust_text',
    source_artifacts: {module_name: 'TodoDomLinked', llbc: read(llbc), lean_module: read(linkedSource)},
  });
  const compiled = invoke(label + '-core', emitter, ['aeneas', ir, label + '-manifest.json',
    label + '.mjs', '--host-bindings', bindings]);
  const reason = label === 'matches'
    ? 'scalar unit refused: Aeneas host call requires the original authorized declaration and signature'
    : 'scalar unit refused: Aeneas scalar JSON: unknown field `private_aeneas_result`';
  requireLeanRejection(compiled, part + ' boundary', reason);
  assert.equal(compiled.stdout, '');
  assert(!existsSync(join(out, label + '.mjs')) && !existsSync(join(out, label + '.d.mts')));
}

save('AeneasTodoBeginEdit.lean', read(proofFixture));
requireLeanSuccess(kernel('begin-edit-source', 'AeneasTodoBeginEdit', ['-o', 'AeneasTodoBeginEdit.olean']),
  'original begin_edit source schedule', "'AeneasTodoBeginEdit.apply_observes_updated_editing'");
save('ForgedTarget.lean', [
  'import AeneasTodoBeginEdit',
  'open Aeneas.Std TodoMvcModel',
  'example (event : js_dom.Event) :',
  '    target_id event = (do',
  '      let selected ← js_dom.Event.closest event (toStr ".todo-list label")',
  '      match selected with',
  '      | none => .ok none',
  '      | some node =>',
  '        let id ← js_dom.Element.id node',
  '        if id = 0#u32 then .ok none else .ok (some id)) :=',
  '  AeneasTodoBeginEdit.target_id_uses_selected_node event',
  '',
].join('\n'));
requireKernelFalseClaim(kernel('target-selector-refusal', 'ForgedTarget'), 'substituted target selector');

requireProcessSuccess(invoke('native-dom', rustc, ['--edition=2024', '--crate-type=rlib', '--crate-name=js_dom',
  jsDom, '-o', 'libjs_dom.rlib']), 'original js_dom');
requireProcessSuccess(invoke('native-build', rustc, ['--edition=2024', '--extern=js_dom=libjs_dom.rlib',
  nativeFixture, '-o', 'native']), 'original Rust event query helpers');
const native = requireProcessSuccess(invoke('native', join(out, 'native'), []), 'original Rust event query replay');
copyFileSync(host, join(out, 'dom-checked.mjs'));
copyFileSync(legacyScalar, join(out, 'scalar.mjs'));
save('legacy.mjs', read(legacy) + '\nexport { $f_matches as matches, $f_target_id as targetId };\n');
const load = name => import(pathToFileURL(join(out, name)));
report.replay = replay(await load('dom-checked.mjs'), await load('legacy.mjs'), native);
report.outputs = Object.fromEntries([
  'matches.json', 'matches-proof.lean', 'matches-kernel.stdout',
  'target.json', 'target-proof.lean', 'target-source-kernel.stdout', 'begin-edit-source.stdout',
  'native.stdout', 'legacy.mjs',
].map(name => [name, sha(join(out, name))]));
report.complete = true;
write('report.json', report);
const { queries, doubleClick } = report.replay;
console.log(`Checked original DoubleClick source order, ${queries.length} native/legacy query traces and ${Object.keys(doubleClick).length} legacy event traces.`);
