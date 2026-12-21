// Replay the checked Aeneas caller and its closest host boundary against an integrated emitter.
import { llbcDecls, llbcPath } from './llbc.mjs';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { basename, delimiter, dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { requireLeanRejection, requireLeanSuccess, requireProcessSuccess } from './lean_rejection.mjs';
import { replay } from './fixtures/aeneas_todo_event_replay.mjs';

assert.equal(process.argv.length, 7, [
  'usage: node tools/aeneas_todo_closest_caller.mjs',
  'QUERY_REPORT LEAN_PATH_FILE INTEGRATED_EMITTER DOUBLE_CLICK_IR DOUBLE_CLICK_CERTIFICATE',
].join(' '));
const [previous, leanPath, emitter, doubleClick, doubleClickProof] = process.argv.slice(2).map(path => resolve(path));
const root = fileURLToPath(new URL('..', import.meta.url));
const out = mkdtempSync(join(tmpdir(), 'aeneas-closest-caller-check-'));
console.log(out);
const read = path => readFileSync(path, 'utf8');
const json = path => JSON.parse(read(path));
const sha = path => createHash('sha256').update(readFileSync(path)).digest('hex');
const save = (name, contents) => writeFileSync(join(out, name), contents);
const write = (name, value) => save(name, JSON.stringify(value, null, 2) + '\n');
const prior = json(previous);
assert(prior.complete);
function retained(name) {
  const entry = prior.inputs.find(file => basename(file.path) === name);
  assert(entry, 'missing retained input ' + name);
  assert.equal(sha(entry.path), entry.sha256);
  return entry.path;
}
function priorFile(name) {
  return join(dirname(previous), name);
}
const lean = retained('lean');
const llbc = retained('todo-dom.llbc');
const linked = retained('TodoDomLinked.lean');
retained('TodoDomLinked.olean');
retained('source-target.json');
const bindings = retained('dom-bindings.json');
const host = retained('dom-checked.mjs');
assert.equal(sha(bindings), '352088312b288a5566b80afecfc01b9929cb6a2c9538614e985a0e70c31b0280');
assert.equal(sha(host), 'e42f38da5c3cde00d43c9924632f12977168c91ef3b6502ac2b7d41a8c9f261c');
const declarations = llbcDecls(json(llbc).translated.fun_decls).filter(Boolean);
const hostDecl = declarations.filter(decl => decl.body?.Extern?.symbol === 'dom_closest');
assert.equal(hostDecl.length, 1);
assert.deepEqual(llbcPath(hostDecl[0].item_meta.name), [{Ident: ['js_dom', 0]}, {Ident: ['dom_closest', 0]}]);

const search = [out, dirname(linked), ...read(leanPath).trim().split(delimiter).filter(Boolean)];
const model = name => {
  const file = search.map(dir => join(dir, name + '.olean')).find(existsSync);
  assert(file, 'missing checked Lean object ' + name);
  return file;
};
const closestFixture = join(root, 'tools/fixtures/AeneasTodoClosestHost.lean');
const callerFixture = join(root, 'tools/fixtures/AeneasTodoClosestCaller.lean');
const beginFixture = retained('AeneasTodoBeginEdit.lean');
const report = {
  complete: false,
  scope: 'Exact matches document and DoubleClick root body, conditional closest source refinement, closed public admission',
  inputs: [previous, lean, leanPath, emitter, llbc, linked, bindings, host, doubleClick, doubleClickProof,
    closestFixture, beginFixture, callerFixture, fileURLToPath(import.meta.url),
    ...['ExportAeneasScalar', 'AeneasBorrowedText', 'BrowserBoundary', 'CoreHostCall'].map(model)]
    .map(path => ({path, sha256: sha(path)})),
  checks: [],
};
const env = {...process.env, LEAN_PATH: search.join(delimiter)};
function invoke(label, command, args) {
  const result = spawnSync(command, args, {cwd: out, env, timeout: 90_000, encoding: 'utf8'});
  save(label + '.stdout', result.stdout ?? '');
  save(label + '.stderr', result.stderr ?? '');
  report.checks.push({label, command, args, status: result.status, signal: result.signal, error: result.error?.message});
  write('report.json', report);
  return result;
}
const kernel = (label, module, output = []) => invoke(label, lean, [
  '-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true', '--root=' + out,
  ...output, join(out, module + '.lean'),
]);
function checkFixture(name, text, witness) {
  save(name + '.lean', text);
  const ledger = requireLeanSuccess(kernel(name, name, ['-o', name + '.olean']), name, witness);
  for (const [, claim] of text.matchAll(/^#print axioms (\w+)$/gm)) assert(ledger.includes(`'${name}.${claim}'`));
}

// Recheck the original theorem with the linked app. String::as_str has a body in
// that app, so only the closest opacity check applies to this replay.
const closest = read(closestFixture);
const opacity = /    let declarations : List Name := \[`TodoMvcModel\.js_dom\.dom_closest[\s\S]+?\n    for declaration in declarations do/;
assert.match(closest, opacity);
checkFixture('AeneasTodoClosestHost',
  closest.replace('import TodoDom\n', 'import TodoDomLinked\n')
    .replace(opacity, '    let declarations : List Name := [`TodoMvcModel.js_dom.dom_closest]\n    for declaration in declarations do'),
  "'AeneasTodoClosestHost.closest_refines'");
checkFixture('AeneasTodoBeginEdit', read(beginFixture), "'AeneasTodoBeginEdit.source_begin_edit'");
checkFixture('AeneasTodoClosestCaller', read(callerFixture), "'AeneasTodoClosestCaller.matches_refines'");

for (const name of ['matches.lean', 'matches-hosts.json', 'matches-manifest.json']) save(name, read(priorFile(name)));
requireProcessSuccess(kernel('matches-export', 'matches'), 'actual matches extraction');
assert.equal(sha(join(out, 'matches.json')), prior.outputs['matches.json']);
const matchesLedger = requireLeanSuccess(kernel('matches-proof', 'matches-proof'), 'actual matches bytes',
  "'AeneasCallsArtifact.json_matches' depends on axioms");
for (const kind of ['source', 'callee']) {
  for (let i = 0; i < 3; i++) assert(matchesLedger.includes(`'AeneasCallsArtifact.${kind}_eq${i}'`));
}

const privateUnit = json(doubleClick).private_aeneas_result;
assert.deepEqual(privateUnit.source_target, json(join(out, 'matches.json')).source_target);
assert.equal(privateUnit.functions[0].name, 'TodoMvcModel.begin_edit');
const exactBody = JSON.stringify(privateUnit.functions[0].body);
const unitText = read(doubleClick);
assert.equal(unitText.split('"body":' + exactBody).length, 2);
save('doubleclick-body.json', exactBody);
const proof = read(doubleClickProof);
function between(text, first, end) {
  const start = text.indexOf(first);
  const stop = text.indexOf(end, start + first.length);
  assert(start >= 0 && stop > start, 'missing generated proof section ' + first);
  return text.slice(start, stop);
}
// The scoped resolver uses the original generated clauses for every call in the
// edit frame. Render and other downstream equations stay outside this check.
const prefix = proof.slice(0, proof.indexOf('def program0 : Tree'));
const program = between(proof, 'def program0 : Tree', '\ndef program1 : Tree');
const resolver = between(proof, 'noncomputable def calls : CallResolver', 'theorem callee_eq0');
const resolverRows = resolver.split(/(?=^  \| )/m);
const required = ['begin_edit', 'matches', 'target_id', 'apply'].map(name => `TodoMvcModel.${name}`);
const retainedRows = resolverRows.slice(1, -1).filter(row => required.includes(row.split('"')[1]));
assert.deepEqual(retainedRows.map(row => row.split('"')[1]).sort(), required.sort());
const sourceProof = prefix + program + '\n' + resolverRows[0] + retainedRows.join('') + resolverRows.at(-1)
  + between(proof, 'theorem callee_eq0', 'theorem callee_eq1') + 'end AeneasCallsArtifact\n';
save('DoubleClickSource.lean', sourceProof);
const sourceLedger = requireLeanSuccess(kernel('doubleclick-source', 'DoubleClickSource', ['-o', 'DoubleClickSource.olean']),
  'actual DoubleClick root', "'AeneasCallsArtifact.source_eq0'");
assert(sourceLedger.includes("'AeneasCallsArtifact.callee_eq0'"));

const byteRule = /^theorem program_bytes0 .*using bytes_chunk(\d+)$/m.exec(proof);
assert(byteRule);
const byteProof = [
  'import DoubleClickSource',
  'set_option maxRecDepth 32768',
  'open Aeneas Aeneas.Std AeneasScalar',
  'namespace AeneasCallsArtifact',
  between(proof, 'theorem bytes_chunk0 ', `theorem bytes_chunk${Number(byteRule[1]) + 1} `).trimEnd(),
  byteRule[0],
  'theorem double_click_body_matches : encode program0 = include_str "doubleclick-body.json" := by',
  '  rw [program_bytes0]',
  '#print axioms double_click_body_matches',
  'end AeneasCallsArtifact', '',
].join('\n');
save('DoubleClickBytes.lean', byteProof);
requireLeanSuccess(kernel('doubleclick-bytes', 'DoubleClickBytes'), 'actual DoubleClick body bytes',
  "'AeneasCallsArtifact.double_click_body_matches'");
const selector = JSON.stringify([...Buffer.from('.todo-list label')]);
assert.equal(exactBody.split(selector).length, 2);
save('wrong-selector.json', exactBody.replace(selector, JSON.stringify([...Buffer.from('.todo-list input')])));
save('ForgedDoubleClickBytes.lean', byteProof.replace('doubleclick-body.json', 'wrong-selector.json'));
const wrongSelector = requireLeanRejection(kernel('wrong-selector', 'ForgedDoubleClickBytes'), 'changed DoubleClick selector');
assert.match(wrongSelector, /error: unsolved goals/);

const manifest = json(join(out, 'matches-manifest.json'));
assert.equal(manifest.source_artifacts.llbc, read(llbc));
assert.equal(manifest.source_artifacts.lean_module, read(linked));
write('doubleclick-manifest.json', {...manifest, roots: ['TodoMvcModel.begin_edit'], exports: [{name: 'begin_edit', function: 0}]});
function refuse(label, input, manifest, table, expected) {
  const compiled = invoke(label, emitter, ['aeneas', input, manifest, label + '.mjs', '--host-bindings', table]);
  requireLeanRejection(compiled, label, expected);
  assert.equal(compiled.stdout, '');
  assert(!existsSync(join(out, label + '.mjs')) && !existsSync(join(out, label + '.d.mts')));
}
refuse('matches-core', 'matches.json', 'matches-manifest.json', bindings,
  'scalar unit refused: Aeneas host call requires the original authorized declaration and signature');
refuse('doubleclick-core', doubleClick, 'doubleclick-manifest.json', bindings,
  'scalar unit refused: Aeneas scalar JSON: unknown field `private_aeneas_result`');
const schema = 'scalar unit refused: host schema disagrees with authorized capability: dom_closest';
for (const [label, mutate, expected] of [
  ['forged-result', table => { table.host_signatures.dom_closest[1] = 'bool'; }, schema],
  ['forged-selector-type', table => { table.host_signatures.dom_closest[0][1] = 'u32'; }, schema],
  ['forged-export', table => { table.imports.dom_closest[1] = 'dom_query'; },
    'scalar unit refused: host import must preserve authorized symbol'],
]) {
  const forged = json(bindings);
  mutate(forged);
  const name = label + '.json';
  write(name, forged);
  refuse(label, 'matches.json', 'matches-manifest.json', join(out, name), expected);
}

const legacy = retained('legacy.mjs');
assert.equal(sha(priorFile('dom-checked.mjs')), sha(host));
assert.equal(sha(priorFile('scalar.mjs')), sha(retained('scalar.mjs')));
assert.equal(sha(priorFile('legacy.mjs')), prior.outputs['legacy.mjs']);
assert(read(priorFile('legacy.mjs')).startsWith(read(legacy)));
assert.equal(sha(priorFile('native.stdout')), prior.outputs['native.stdout']);
const checked = await import(pathToFileURL(priorFile('dom-checked.mjs')));
report.replay = replay(checked, await import(pathToFileURL(priorFile('legacy.mjs'))), read(priorFile('native.stdout')));
report.outputs = Object.fromEntries(['matches.json', 'matches-proof.lean', 'doubleclick-body.json',
  'DoubleClickSource.lean', 'DoubleClickBytes.lean', 'AeneasTodoClosestCaller.stdout']
  .map(name => [name, sha(join(out, name))]));
report.complete = true;
write('report.json', report);
console.log('Checked the actual Aeneas closest caller, exact scoped bytes, and four forged inputs.');
