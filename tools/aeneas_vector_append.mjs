// Reuse the historical overlay's checks for the integrated opt-in command.
// Only the historical mode consumes a separate candidate binary and receipt.
import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import { functionalFixture } from './aeneas_functional_fixture.mjs';
import { mkdirSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { mutateProgramCertificate, withoutSourceProofs } from './aeneas_certificate.mjs';
import { requireClosedCompletion } from './aeneas_completion.mjs';
import { requireKernelFalseClaim } from './lean_rejection.mjs';

const args = process.argv.slice(2);
const integrated = args.at(-1) === '--fresh-vectors';
const flags = integrated ? ['--fresh-vectors'] : [];
assert.equal(args.length, integrated ? 5 : 7, integrated
  ? 'usage: aeneas_vector_append.mjs STAGE BUNDLE LEAN BIN --fresh-vectors'
  : 'usage: aeneas_vector_append.mjs STAGE BUNDLE LEAN BASE_EMITTER CANDIDATE_EMITTER CHECKER OVERLAY_RECEIPT');
const [stage, bundle, lean, path] = args.slice(0, 4).map(value => resolve(value));
const [baseline, emitter, checker, overlay] = integrated
  ? ['scalar-unit-emit', 'scalar-unit-emit', 'scalar-unit-check'].map(name => join(path, name))
  : args.slice(3).map(value => resolve(value));
const root = fileURLToPath(new URL('..', import.meta.url));
const out = integrated ? join(root, 'target/browser-fixtures/aeneas-records/fresh')
  : mkdtempSync(join(tmpdir(), 'aeneas-vector-append-check-'));
if (integrated) mkdirSync(out);
console.log(out);
const {kernel, receipt, sha, save, invoke, run, extract, exportArgs, refused} =
  functionalFixture({root, stage, bundle, lean, out, integrated});

receipt.revision = run('commit', 'git', ['-C', root, 'rev-parse', 'HEAD']).trim();
if (integrated) {
  receipt.mode = 'fresh-vectors';
} else {
  receipt.overlay = JSON.parse(readFileSync(overlay, 'utf8'));
  assert.equal(receipt.overlay.aeneasSource, receipt.revision);
  assert.equal(receipt.overlay.candidate, '8ff84d271e136c8c001b649dacaad792f6d50953');
}
receipt.tools = Object.fromEntries(Object.entries({
  charon: join(bundle, 'charon'), aeneas: join(bundle, 'aeneas'), baseline, emitter, checker, lean,
  exporter: join(stage, 'ExportAeneasScalar.olean'), model: join(stage, 'AeneasVectorAppend.olean'),
}).map(([name, path]) => [name, sha(path)]));
receipt.fixture = extract('Append', 'AppendSource', join(root, 'tools/fixtures/aeneas-vector-append.rs'));
const names = ['append_two', 'append_flag', 'append_record'];
const roots = names.map(name => 'AppendSource.' + name);
const nominalCall = 'expected monomorphic direct functional call: Aeneas.Std.alloc.vec.Vec.push';
const vectorMode = ['--vector-append'];
const ext = 'uncaught exception: ';
refused(invoke('without-opt-in', lean, exportArgs('Append', [roots[0]], 'legacy', ['--borrowed-text'])),
  nominalCall, ext, 'legacy', ['.json', '.lean']);
refused(invoke('external-vector', lean, exportArgs('Append', ['AppendSource.append_external'], 'external', vectorMode)),
  'functional vector parameters require a separate decoder', ext, 'external', ['.json', '.lean']);
run('vector-export', lean, exportArgs('Append', roots, 'vector', vectorMode));
const document = join(out, 'vector.json');
const certificate = join(out, 'vector.lean');
const original = readFileSync(document, 'utf8');
const proof = readFileSync(certificate, 'utf8');
const checked = invoke('source-and-bytes', lean, [...kernel, certificate]);
requireClosedCompletion(checked, proof, 'Owned append whole source and bytes', names.length);
const standard = new Set(['propext', 'Classical.choice', 'Quot.sound']);
for (const [, axioms] of checked.stdout.matchAll(/depends on axioms: \[([^\]]*)\]/g))
  assert(axioms.split(',').every(axiom => standard.has(axiom.trim())), axioms);

const altered = mutateProgramCertificate(proof, 0, '(.param 1)', '(.param 0)', '["param",1]', '["param",0]');
const wrongSource = JSON.parse(original);
assert.deepEqual(wrongSource.functions[0].body[3], ['vector_append', 'u32', ['local', 0], ['param', 1]]);
wrongSource.functions[0].body[3][3] = ['param', 0];
try {
  writeFileSync(document, JSON.stringify(wrongSource));
  requireKernelFalseClaim(invoke('stale-bytes', lean, [...kernel, certificate]), 'stale append bytes');
  writeFileSync(certificate, withoutSourceProofs(altered));
  requireClosedCompletion(invoke('coherent-bytes', lean, [...kernel, certificate]),
    withoutSourceProofs(altered), 'Coherent typed append mutation', names.length, 'callee-only');
  writeFileSync(certificate, altered);
  const wrongClaim = requireKernelFalseClaim(invoke('wrong-source', lean, [...kernel, certificate]),
    'append repeats the first argument');
  assert.match(wrongClaim, /^⊢ p0\.bv = p1\.bv$/m);
  assert.match(wrongClaim, /^'AeneasCallsArtifact\.json_matches' depends on axioms:/m);
} finally {
  writeFileSync(document, original);
  writeFileSync(certificate, proof);
}

requireClosedCompletion(invoke('restored-source', lean, [...kernel, certificate]),
  proof, 'Restored append whole source and bytes', names.length);
const manifest = join(out, 'manifest.json');
writeFileSync(manifest, JSON.stringify({
  roots, exports: names.map((name, i) => ({ name, function: i })), boundary: 'checked_rust_scalars',
}));
const cliRefusal = 'scalar unit refused: ';
refused(invoke('baseline-runtime', baseline, ['aeneas', document, manifest, join(out, 'baseline.mjs')]),
  'unsupported Aeneas result/effect node', cliRefusal, 'baseline', ['.mjs', '.d.mts']);
const wrongTag = JSON.parse(original);
wrongTag.functions[0].body[3][1] = 'bool';
const taggedDocument = join(out, 'wrong-tag.json');
writeFileSync(taggedDocument, JSON.stringify(wrongTag));
refused(invoke('typed-append-check', emitter, ['aeneas', taggedDocument, manifest, join(out, 'wrong-tag.mjs'), ...flags]),
  integrated ? 'functional vector append element type mismatch' : 'functional vector append type mismatch', cliRefusal, 'wrong-tag', ['.mjs', '.d.mts']);

const module = join(out, 'vector.mjs');
run('candidate-oxc', emitter, ['aeneas', document, manifest, module, ...flags]);
const functions = await import(pathToFileURL(module).href);
const declarations = join(out, 'vector.d.mts');
assert.match(readFileSync(declarations, 'utf8'), /append_two\(p0: number, p1: number\): Array<number>/);
assert.match(readFileSync(declarations, 'utf8'), /append_flag\(p0: boolean\): Array<boolean>/);
const rows = [[0, 0, 0], [0, 0xffffffff, 3], [0, 3, 0xffffffff], [0, 77, 77],
  [1, true], [1, false], [2, 0xffffffff, false], [2, 9, true], [2, 0, false]];
const input = rows.map(row => row.join(' ')).join('\n') + '\n';
const native = join(out, 'native');
run('native-build', 'rustc', ['--edition=2024', '-C', 'overflow-checks=on',
  join(root, 'tools/aeneas_vector_append_native.rs'), '-o', native], undefined, root);
const nativeRows = run('native', native, [], input).trimEnd().split('\n').map(JSON.parse);
const coreRows = run('candidate-core', checker, [...flags, 'aeneas', document, manifest], input).trimEnd().split('\n').map(JSON.parse);
assert.deepEqual(coreRows, nativeRows);
assert.deepEqual(rows.map(([id, ...args]) => functions[names[id]](...args)), nativeRows);
const detached = functions.append_record(9, true);
detached[0].id = 99;
detached.push({ id: 1, active: false });
assert.deepEqual(functions.append_record(9, true), [{ id: 9, active: true }]);

if (integrated) {
  const {checkFreshVectors} = await import('./aeneas_fresh_vector_checks.mjs');
  receipt.invalidCalls = checkFreshVectors(functions);
  const {observe} = await import('./cli_equivalence/push_observer.mjs');
  const llbcManifest = join(out, 'append-llbc.json');
  writeFileSync(llbcManifest, JSON.stringify({roots:names, boundary:'checked_rust_scalars',
    exports:names.map((name,i) => ({name,function:i}))}));
  const llbcJS = join(out, 'append-llbc.mjs'), input = join(out, 'Append.llbc');
  run('fresh-llbc', emitter, ['llbc',input,llbcManifest,llbcJS]);
  const llbc = await import(pathToFileURL(llbcJS));
  assert.equal(sha(llbcJS),sha(module));
  assert.equal(sha(join(out, 'append-llbc.d.mts')),sha(declarations));
  assert.deepEqual(rows.map(([id, ...args]) => llbc[names[id]](...args)), nativeRows);
  assert.equal(checkFreshVectors(llbc),receipt.invalidCalls);
  let histories = 0, cuts = 0;
  for (const [name, args, expected] of [
    ['append_two',[0xffffffff,2],[0xffffffff,2]],
    ['append_flag',[false],[false]],
    ['append_record',[5,true],[{id:5,active:true}]],
  ]) {
    for (const mode of ['normal','skip','replace','reenter']) {
      assert.deepEqual(observe(functions[name], args, expected, mode), observe(llbc[name], args, expected, mode));
      histories++;
    }
    for (let i=0; i<2*expected.length; i++) {
      assert.deepEqual(observe(functions[name], args, expected, 'replace', i), observe(llbc[name], args, expected, 'replace', i));
      cuts++;
    }
  }
  const raw = readFileSync(input,'utf8');
  const badRow = [
    ['bool-copy', (a,b) => { b[1] = a[1]; }],
    ['word-copy', (a,b) => { a[1] = b[1]; }],
    ['forged-formal', (a,b) => { b[0].kind.Local = a[0].kind.Local; }],
    ['forged-type', (a,b) => { b[0].ty = a[0].ty; }],
    ['duplicate-move', (_a,_b,fields) => { fields[1] = fields[0]; }],
  ];
  for (const [id, change] of badRow) {
    const data = JSON.parse(raw);
    const decl = llbcDecls(data.translated.fun_decls).find(f=>f?.item_meta.name.Untagged.elem.Ident?.[0]==='append_record');
    const assignments = decl.body.Structured.body.statements.map(s=>s.kind.Assign?.[1]).filter(Boolean);
    const copies = assignments.map(x=>x.Use?.[0].Copy).filter(Boolean);
    assert.equal(copies.length,2);
    assert.notDeepEqual(copies[0][1],copies[1][1]);
    change(...copies,assignments.find(x=>x.Aggregate).Aggregate[1]);
    assert.notDeepEqual(data,JSON.parse(raw));
    const source = join(out,id+'.llbc');
    writeFileSync(source, JSON.stringify(data));
    refused(invoke(id,emitter,['llbc',source,llbcManifest,join(out,id+'.mjs')]),
      'expected a private fresh Vec with ordered scalar appends',cliRefusal,id,['.mjs','.d.mts']);
  }
  receipt.observed = {histories,cuts,llbc:sha(llbcJS),rowRefusals:badRow.length};
  const {checkTextSequence, hiddenCallReceipts} = await import('./aeneas_fresh_text.mjs');
  receipt.text = await checkTextSequence({root, out, kernel, lean, emitter, checker,
    run, invoke, refused, exportArgs, extract, sha});
  const repeat = join(out, 'repeat.mjs');
  run('repeat-oxc', emitter, ['aeneas', document, manifest, repeat, ...flags]);
  assert.equal(sha(repeat), sha(module));
  assert.equal(sha(join(out, 'repeat.d.mts')), sha(declarations));
  const cases = [
    ['stale', d => { d.functions[0].body[3][2] = ['vector_empty', 'u32']; },
      'expected empty vector or preceding append result'],
    ['hidden-call', d => { d.functions[0].body[3][3] = ['call', roots[1], []]; },
      'fresh vector item must be a scalar parameter or flat record of parameters'],
    ['external', d => { d.functions[0].parameters[0] = {vector:'u32'}; }, 'unsupported fresh vector signature'],
    ['forged-record', d => { d.functions[2].body[3][1] = 1; },
      'fresh vector item must be a scalar parameter or flat record of parameters'],
    ['foreign', d => { d.functions.push({...d.functions[1], name:'unselected'}); },
      'fresh vectors require closed roots and flat scalar records'],
  ];
  for (const [key, change, diagnostic] of cases) {
    const sample = JSON.parse(original);
    change(sample);
    const file = join(out, key + '.json');
    writeFileSync(file, JSON.stringify(sample));
    refused(invoke(key, emitter, ['aeneas', file, manifest, join(out, key + '.mjs'), ...flags]),
      diagnostic, cliRefusal, key, ['.mjs', '.d.mts']);
  }
  receipt.additionalRefusals = cases.length;
  receipt.hiddenCalls = hiddenCallReceipts(out, sha);
  const ts = join(out, 'types.mts');
  writeFileSync(ts, [
    'import {append_two,append_flag,append_record} from "./vector.mjs";',
    'const pair: number[] = append_two(1, 4294967295);',
    'const flags: boolean[] = append_flag(false);',
    'const rows: {id:number,active:boolean}[] = append_record(0, true);',
    '// @ts-expect-error wrong element',
    'const invalid: number[] = append_flag(true);',
    '// @ts-expect-error wrong parameter',
    'append_record(true, 1);',
  ].join('\n'));
  run('typescript', process.execPath, [join(root, 'node_modules/typescript/bin/tsc'),
    '--strict', '--noEmit', '--target', 'es2022', '--module', 'nodenext', ts]);
}

receipt.todo = extract('Todo', 'TodoCoreModel', join(root, 'src/todo.rs'), true);
const add = invoke('actual-add', lean, exportArgs('Todo.Funs', ['TodoCoreModel.add'], 'actual-add',
  ['--borrowed-text', ...vectorMode]));
refused(add, 'public product signatures are outside current admission', ext, 'actual-add', ['.json', '.lean']);
Object.assign(receipt, {
  complete: true, nativeCoreOxcRows: rows.length, sourceCalleeByteLedgers: 7, detachedReturnControls: 1,
  exactFixtureAndRuntimeRefusals: 4, staleAndCoherentSourceRefusals: 2, actualAddRefusal: add.stderr.trimEnd(),
  document: sha(document), certificate: sha(certificate), javascript: sha(module), declarations: sha(declarations),
});
save();
console.log('Aeneas Vec::push source and candidate runtime controls passed');
