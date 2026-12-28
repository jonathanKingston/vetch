// Full-LLBC readonly-byte-slice compiler admission controls. This is tooling,
// not a compiler rewrite, source proof, performance test, or borrow-validity proof.
import { llbcDecls, llbcPath } from './llbc.mjs';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import {spawnSync} from 'node:child_process';
import {pathToFileURL} from 'node:url';
import {requireLeanRejection, requireProcessSuccess} from './lean_rejection.mjs';
const sha = bytes => crypto.createHash('sha256').update(bytes).digest('hex');
const clone = value => structuredClone(value);
const scalar = width => ({Untagged: {Scalar: {Integer: {Unsigned: width}}}});
const constant = (width, value) => ({Const: {Untagged: {kind: {Integer: {Unsigned: [width, String(value)]}}, ty: scalar(width)}}});
const boolean = value => ({Untagged: {kind: {Bool: value}, ty: {Untagged: {Scalar: 'Bool'}}}});
const functionId = call => call.call.func.Regular.kind.Fun;
const lastIdent = declaration => declaration.item_meta.name.Untagged.elem?.Ident?.[0];
function walk(block, visitor) {
  for (const [index, statement] of block.statements.entries()) {
    visitor(statement, block, index);
    if (statement.kind?.Loop) walk(statement.kind.Loop, visitor);
    if (statement.kind?.Switch) for (const branch of statement.kind.Switch.branches) walk(branch, visitor);
  }
}
function selected(document, manifest) {
  const declarations = llbcDecls(document.translated.fun_decls).filter(Boolean);
  const roots = manifest.roots.map(root => {
    const found = declarations.filter(d => d.item_meta.is_local && !d.item_meta.is_extern && d.src === 'Normal' && lastIdent(d) === root);
    assert.equal(found.length, 1, `root must resolve uniquely: ${root}`);
    return found[0];
  });
  const reachable = new Map(roots.map(d => [d.def_id, d]));
  for (const declaration of reachable.values()) {
    assert(declaration.body?.Structured?.body, 'selected source must be structured');
    walk(declaration.body.Structured.body, statement => {
      const call = statement.kind?.Call;
      if (!call) return;
      const callee = declarations.find(d => d.def_id === functionId(call));
      if (callee?.item_meta.is_local && callee.src === 'Normal') reachable.set(callee.def_id, callee);
    });
  }
  return [...reachable.values()];
}
function sites(document, manifest) {
  const found = {};
  for (const owner of selected(document, manifest)) walk(owner.body.Structured.body, (statement, block, index) => {
    const borrow = statement.kind?.Assign?.[1]?.Ref;
    if (borrow?.kind === 'Shared' && borrow.place?.kind?.Projection?.[1] === 'Deref' && borrow.ptr_metadata?.Read) found.borrow ??= borrow;
    const call = statement.kind?.Call;
    if (!call) return;
    const declaration = llbcDecls(document.translated.fun_decls).find(d => d?.def_id === functionId(call));
    if (declaration?.item_meta.lang_item === 'SliceLen') found.length ??= {owner, call, declaration};
    const names = llbcPath(declaration?.item_meta.name).map(p => p.Ident?.[0]);
    if (names?.length === 5 && names[0] === 'core' && names[1] === 'slice' && names[2] === 'index' && names[4] === 'index') {
      const receiver = call.call.args[1]?.Move ?? call.call.args[1]?.Copy?.[0];
      if (receiver?.ty?.Untagged?.Ref?.[1]?.Untagged?.Slice?.[0]?.Untagged?.Scalar?.Integer?.Unsigned === 'U8') {
        found.index ??= {owner, call, declaration, block, index};
      }
    }
  });
  assert(found.borrow && found.length && found.index, 'full selected input must contain shared byte reborrow, length, and index primitives');
  return found;
}
function freshId(document) {
  return Math.max(...llbcDecls(document.translated.fun_decls).filter(Boolean).map(d => d.def_id)) + 1;
}
function clonedLength(document, manifest) {
  const {length} = sites(document, manifest);
  const declaration = clone(length.declaration);
  declaration.def_id = freshId(document);
  document.translated.fun_decls.push({Ok: declaration});
  return {declaration, length};
}
function addDeadLength(document, manifest) {
  const {declaration, length} = clonedLength(document, manifest);
  const locals = length.owner.body.Structured.locals;
  const parameter = locals.locals.find(l => l.index >= 1 && l.index <= locals.arg_count && l.ty?.Untagged?.Ref?.[1]?.Untagged?.Slice?.[0]?.Untagged?.Scalar?.Integer?.Unsigned === 'U8');
  assert(parameter, 'dead-control source requires a byte-slice parameter');
  const call = clone(length.call);
  call.call.func.Regular.kind.Fun = declaration.def_id;
  call.call.args = [{Move: {kind: {Local: parameter.index}, ty: clone(parameter.ty)}}];
  const statement = {kind: {Switch: {
    data: {scrutinee: {Value: {Const: boolean(false)}}, branches: [[boolean(false), 1]], fallback: 0},
    branches: [{statements: [{kind: {Call: call}}]}, {statements: []}],
  }}};
  length.owner.body.Structured.body.statements.unshift(statement);
  return declaration;
}
export function casesFor(document, manifest) {
  const mutation = (name, reason, mutate) => ({name, expected: `scalar unit refused: ${reason}\n`, mutate});
  return [
    {name: 'baseline', mutate() {}},
    {name: 'unused-valid-foreign-candidate', sameAsBaseline: true, mutate(d) { clonedLength(d, manifest); }},
    {name: 'unused-invalid-foreign-candidate', sameAsBaseline: true, mutate(d) { clonedLength(d, manifest).declaration.signature.output = scalar('U32'); }},
    {name: 'valid-constant-dead-intrinsic', mutate(d) { addDeadLength(d, manifest); }},
    mutation('linked-index-declaration', 'byte slice index declaration mismatch', d => { sites(d, manifest).index.declaration.src.TraitImpl.reuses_default = true; }),
    mutation('length-signature', 'byte slice length declaration mismatch', d => { sites(d, manifest).length.declaration.signature.output = scalar('U32'); }),
    mutation('linked-trait-signature', 'byte slice trait index signature mismatch', d => {
      const {declaration} = sites(d, manifest).index;
      const trait = llbcDecls(d.translated.trait_decls).find(t => t?.def_id === declaration.src.TraitImpl.trait_ref.id);
      trait.methods.find(m => m.kind?.TraitMethod?.[1] === 4).skip_binder.signature.output = scalar('U8');
    }),
    mutation('linked-implementation-method', 'byte slice index implementation mismatch', d => {
      const {declaration} = sites(d, manifest).index;
      const implementation = llbcDecls(d.translated.trait_impls).find(t => t?.def_id === declaration.src.TraitImpl.impl_ref.id);
      implementation.methods.find(m => m.kind?.TraitMethod?.[1] === 4).skip_binder.id = freshId(d);
    }),
    mutation('fat-metadata-wrong-base', 'byte slice pointer metadata base/type mismatch', d => {
      const borrow = sites(d, manifest).borrow;
      const base = borrow.place.kind.Projection[0].kind.Local;
      borrow.ptr_metadata.Read.kind.Projection[0].kind.Local = base + 1;
    }),
    mutation('fat-metadata-unit', 'byte slice requires fat pointer metadata read', d => { sites(d, manifest).borrow.ptr_metadata = 'Unit'; }),
    mutation('byte-reference-escape', 'byte index reference local/occurrence mismatch', d => {
      const {call, block, index} = sites(d, manifest).index;
      block.statements.splice(index + 2, 0, {kind: {Borrowck: {FakeRead: clone(call.dest)}}});
    }),
    mutation('wrong-index-width', 'byte slice intrinsic operand type mismatch', d => { sites(d, manifest).index.call.call.args[0] = constant('U32', 0); }),
    mutation('mixed-index-unwind', 'byte slice intrinsic unwind mismatch', d => { sites(d, manifest).index.call.on_unwind.statements.push({kind: 'UnwindResume'}); }),
    mutation('length-unknown-unwind-local', 'unknown unwind storage local', d => {
      const {call, owner} = sites(d, manifest).length;
      call.on_unwind.statements.unshift({kind: {StorageDead: Math.max(...owner.body.Structured.locals.locals.map(l => l.index)) + 1}});
    }),
    mutation('index-safety', 'byte slice intrinsic call metadata mismatch', d => { sites(d, manifest).index.call.call.safety = 'Unsafe'; }),
    mutation('index-argument-order', 'byte slice intrinsic operand type mismatch', d => { sites(d, manifest).index.call.call.args.reverse(); }),
    mutation('index-element-instantiation', 'byte slice intrinsic call metadata mismatch', d => { sites(d, manifest).index.call.call.func.Regular.generics.types = [scalar('U32')]; }),
    mutation('unknown-callee', 'scalar Core refuses generic calls', d => { sites(d, manifest).index.call.call.func.Regular.kind.Fun = freshId(d); }),
    mutation('dead-only-malformed-intrinsic', 'byte slice length declaration mismatch', d => { addDeadLength(d, manifest).signature.output = scalar('U32'); }),
  ];
}
export function requireAbsentPair(module, declarations, label) {
  assert(!fs.existsSync(module), `${label}: JS output must be absent`);
  assert(!fs.existsSync(declarations), `${label}: declaration output must be absent`);
}
export function requireSliceRefusal(result, label, diagnostic) {
  requireLeanRejection(result, label, diagnostic);
  assert.equal(result.stdout, '', `${label}: refusal stdout must be empty`);
  assert.equal(result.stderr, diagnostic, `${label}: unexpected refusal diagnostic`);
}
export function runControl({emitter, input, manifest, output, expected, spawn = spawnSync}) {
  const declarations = output.replace(/\.mjs$/, '.d.mts');
  assert.notEqual(output, declarations, 'control output must have .mjs suffix');
  requireAbsentPair(output, declarations, 'before compiler');
  const result = spawn(emitter, ['llbc', input, manifest, output], {encoding: 'utf8', timeout: 120_000, maxBuffer: 16 * 1024 * 1024});
  if (expected) {
    requireAbsentPair(output, declarations, 'after compiler refusal');
    requireSliceRefusal(result, path.basename(output), expected);
  } else {
    requireProcessSuccess(result, path.basename(output));
    assert.equal(result.stdout, '', 'successful compiler stdout must be empty');
    assert.equal(result.stderr, '', 'successful compiler stderr must be empty');
    for (const file of [output, declarations]) assert(fs.statSync(file).isFile() && fs.statSync(file).size > 0, 'successful compiler output must exist and be nonempty');
  }
  return result;
}
export function run({emitter, input, manifest, outputDir, source}) {
  assert(!fs.existsSync(outputDir), 'refusal output directory must be fresh');
  fs.mkdirSync(outputDir, {recursive: true});
  const bytes = fs.readFileSync(input), document = JSON.parse(bytes);
  assert(document.translated.files && document.translated.ordered_decls && document.translated.short_names, 'use the full retained/extracted LLBC, not the reduced unit fixture');
  const manifestBytes = fs.readFileSync(manifest), manifestData = JSON.parse(manifestBytes);
  const report = {valid: false, input: {path: path.resolve(input), sha256: sha(bytes)}, manifest: {path: path.resolve(manifest), sha256: sha(manifestBytes)}, source: source ? {path: path.resolve(source), sha256: sha(fs.readFileSync(source))} : null, emitter: {path: path.resolve(emitter), sha256: sha(fs.readFileSync(emitter))}, runnerSha256: sha(fs.readFileSync(new URL(import.meta.url))), cases: []};
  fs.writeFileSync(path.join(outputDir, 'original.llbc'), bytes);
  fs.writeFileSync(path.join(outputDir, 'manifest.json'), manifestBytes);
  const controls = casesFor(document, manifestData);
  try {
    for (const control of controls) {
      const mutated = clone(document); control.mutate(mutated);
      const caseDir = path.join(outputDir, control.name); fs.mkdirSync(caseDir);
      const caseInput = path.join(caseDir, 'input.llbc'), output = path.join(caseDir, 'output.mjs');
      fs.writeFileSync(caseInput, JSON.stringify(mutated));
      let processResult;
      const artifacts = () => ({js: fs.existsSync(output), declarations: fs.existsSync(output.replace(/\.mjs$/, '.d.mts'))});
      const row = {name: control.name, expected: control.expected ?? 'success', inputSha256: sha(fs.readFileSync(caseInput)), artifactsBefore: artifacts(), valid: false};
      report.cases.push(row);
      try {
        processResult = runControl({emitter, input: caseInput, manifest, output, expected: control.expected, spawn(...args) {
          const result = spawnSync(...args);
          fs.writeFileSync(path.join(caseDir, 'stdout'), result.stdout ?? '');
          fs.writeFileSync(path.join(caseDir, 'stderr'), result.stderr ?? '');
          fs.writeFileSync(path.join(caseDir, 'process.json'), JSON.stringify({status: result.status, signal: result.signal, error: result.error ? String(result.error) : null, argv: [args[0], ...args[1]], stdoutSha256: sha(result.stdout ?? ''), stderrSha256: sha(result.stderr ?? '')}, null, 2));
          return result;
        }});
        row.status = processResult.status; row.signal = processResult.signal;
        if (!control.expected) {
          row.moduleSha256 = sha(fs.readFileSync(output)); row.declarationsSha256 = sha(fs.readFileSync(output.replace(/\.mjs$/, '.d.mts')));
          if (control.sameAsBaseline) {
            assert.equal(row.moduleSha256, report.cases[0].moduleSha256, 'unused foreign candidate changed JS');
            assert.equal(row.declarationsSha256, report.cases[0].declarationsSha256, 'unused foreign candidate changed declarations');
          }
        }
        row.valid = true;
      } finally { row.artifactsAfter = artifacts(); fs.writeFileSync(path.join(outputDir, 'report.json'), JSON.stringify(report, null, 2) + '\n'); }
    }
    for (const [file, expected] of [[input, report.input.sha256], [manifest, report.manifest.sha256], [emitter, report.emitter.sha256]]) assert.equal(sha(fs.readFileSync(file)), expected, 'control input/binary changed during run');
    if (source) assert.equal(sha(fs.readFileSync(source)), report.source.sha256, 'source changed during run');
    assert.equal(sha(fs.readFileSync(new URL(import.meta.url))), report.runnerSha256, 'runner changed during run');
    report.valid = true;
  } catch (error) { report.failure = String(error); throw error; }
  finally { fs.writeFileSync(path.join(outputDir, 'report.json'), JSON.stringify(report, null, 2) + '\n'); }
  return report;
}
async function selfTest() {
  const {test} = await import('node:test');
  const os = await import('node:os');
  const expected = 'scalar unit refused: byte slice index declaration mismatch\n';
  test('strict compiler refusal excludes status/signal/resource/extra-output failures', () => {
    const good = {status: 1, signal: null, stdout: '', stderr: expected};
    requireSliceRefusal(good, 'positive rejection control', expected);
    for (const fatal of ['out-of-memory','failed to allocate','resource temporarily unavailable','uncaught exception','internal compiler error']) {
      for (const stream of ['stdout','stderr']) for (const before of [true,false]) {
        const bad={...good,[stream]:before?fatal+'\n'+good[stream]:good[stream]+fatal+'\n'};
        assert.throws(()=>requireSliceRefusal(bad,'resource failure',expected),/process\/resource failure is not semantic rejection/);
      }
    }
    for (const bad of [{...good,status:0},{...good,status:2},{...good,status:124},{...good,status:125},{...good,signal:'SIGABRT'},{...good,error:new Error('spawn failed')},{...good,stdout:'unexpected'},...['out-of-memory','failed to allocate','resource temporarily unavailable','uncaught exception','internal compiler error'].map(fatal=>({...good,stderr:expected+fatal+'\n'})),{...good,stderr:'other refusal\n'}]) assert.throws(()=>requireSliceRefusal(bad,'bad process',expected));
  });
  test('either stale artifact prevents the subprocess from starting', () => {
    const dir = fs.mkdtempSync(path.join(os.tmpdir(),'slice-stale-'));
    try {
      const output = path.join(dir,'output.mjs'), declarations=path.join(dir,'output.d.mts');
      for (const stale of [output,declarations]) {
        fs.writeFileSync(stale,'sentinel'); let calls=0;
        assert.throws(()=>runControl({emitter:'unused',input:'unused',manifest:'unused',output,expected,spawn(){calls++;}}));
        assert.equal(calls,0); assert.equal(fs.readFileSync(stale,'utf8'),'sentinel'); fs.unlinkSync(stale);
      }
    } finally { fs.rmSync(dir,{recursive:true,force:true}); }
  });
  test('a refusal leaving either artifact is invalid even with the expected diagnostic', () => {
    const dir=fs.mkdtempSync(path.join(os.tmpdir(),'slice-after-'));
    try {
      const output=path.join(dir,'output.mjs');
      for (const artifact of [output,output.replace(/\.mjs$/,'.d.mts')]) {
        assert.throws(()=>runControl({emitter:'unused',input:'unused',manifest:'unused',output,expected,spawn(){fs.writeFileSync(artifact,'unexpected');return {status:1,signal:null,stdout:'',stderr:expected};}}));
        fs.unlinkSync(artifact);
      }
    } finally { fs.rmSync(dir,{recursive:true,force:true}); }
  });
}
if (process.argv[1] && import.meta.url === pathToFileURL(path.resolve(process.argv[1])).href) {
  if (process.argv[2] === '--self-test') await selfTest();
  else {
    const [emitter,input,manifest,outputDir,source,...extra] = process.argv.slice(2);
    assert(emitter && input && manifest && outputDir && extra.length === 0, 'usage: node tools/scanner_slice_refusals.mjs EMITTER FULL.llbc MANIFEST.json FRESH_OUTPUT_DIR [SOURCE.rs]');
    console.log(JSON.stringify(run({emitter,input,manifest,outputDir,source})));
  }
}
