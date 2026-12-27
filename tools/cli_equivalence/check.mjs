// Compare the pinned public legacy command with the actual packaged shared
// command, never treating a successful old request as a negative control.
import {llbcDecls} from '../llbc.mjs';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {copyFileSync,cpSync,mkdirSync} from 'node:fs';
import {join,relative,resolve} from 'node:path';
import ts from 'typescript-legacy-parser';
import {absent,artifacts,Contracts,hash,load,matchPair,moduleAt,pair,read,refusal,root,run,save,success} from '../cli_parity/checks.mjs';
import {matrix} from './matrix.mjs';
import {checkPackages} from './packages.mjs';
import {verifyNative} from './native.mjs';
import {controls} from './controls.mjs';
import {checkOptional} from './optional.mjs';

const args = process.argv.slice(2).map(p=>resolve(p));
assert([4,5].includes(args.length),'expected RUN BUILD PACKAGE NEW_AUDIT [STRICT_AUDIT]');
const [work,build,pkg,dir,strict=join(work,'strict-audit')] = args;
const inputs = join(work,'inputs'),extra = join(work,'extra');
const reference = join(work,'target-reference/debug/llbc-emit-js');
const shared = join(pkg,'llbc-emit-js-shared');
const profile = load(join(pkg,'package.json'));
assert.equal(hash(shared),profile.sha256);
const report = {reference:'3769bd9cf01e5d05ab036a0cef144ded7c1ea92b',legacy:hash(reference),
  referenceAdapter:hash(join(root,'tools/cli_equivalence/charon-343.patch')),
  runtimeDifferences:[],package:profile,strict:hash(join(strict,'report.json')),cases:{},gaps:[],invalidLegacy:[],refusals:[],sharedOnly:[]};
const types = new Contracts(dir);
const files = {};
const output = (side,id)=>{
  if (id==='original'||id==='revised') return join(dir,id,side,'dist/todo-dom.mjs');
  const name = {core:'counter-core','scanner-host':'scanner'}[id]??id;
  return join(dir,side,'dist',name+'.mjs');
};
mkdirSync(dir);
mkdirSync(join(dir,'requests'));
for (const side of ['legacy','shared','direct']) {
  const dist = join(dir,side,'dist');
  mkdirSync(dist,{recursive:true});
  if (side==='direct') continue;
  const browser=join(dir,side,'browser');
  mkdirSync(browser);
  copyFileSync(join(root,'browser/host.mjs'),join(browser,'host.mjs'));
  for (const name of ['original','revised']) {
    const dest=join(dir,name,side,'dist');
    mkdirSync(dest,{recursive:true});
    for (const f of ['dom-checked.mjs','todo-entry.mjs']) copyFileSync(join(inputs,name,'dist',f),join(dest,f));
    if (name==='revised') copyFileSync(join(strict,'idl/dom-idl.mjs'),join(dest,'dom-idl.mjs'));
    if (side==='legacy') copyFileSync(join(inputs,'scalar.mjs'),join(dest,'scalar.mjs'));
  }
  for (const f of ['typed-host-platform.mjs','host-callbacks-platform.mjs']) {
    copyFileSync(join(strict,'legacy',f),join(dist,f));
  }
  if (side==='legacy') {
    for (const f of ['scalar.mjs','scalar-add.mjs']) copyFileSync(join(inputs,f),join(dist,f));
  }
}
cpSync(join(root,'node_modules/d3-format'),join(dir,'node_modules/d3-format'),{recursive:true});

function invoke(bin,argv,js,id,reason,prefix='LLBC emission failed: ') {
  absent(pair(js));
  const result = run(bin,argv,{PATH:''});
  if (reason) {
    refusal(result,id,prefix+reason,pair(js));
    return {refused:reason};
  }
  assert.equal(success(result,id),'');
  assert.equal(result.stderr,'');
  const tree=ts.createSourceFile(js,read(js),ts.ScriptTarget.ES2024);
  assert.deepEqual(tree.parseDiagnostics,[]);
  const imports=[...new Set(tree.statements.filter(ts.isImportDeclaration).map(s=>s.moduleSpecifier.text))].sort();
  return {artifacts:artifacts(js),imports};
}
function renamed(js) {
  return pair(js).map(path=>{
    const text=Buffer.from(read(path).replaceAll('$rust_','$f_'));
    return {sha256:createHash('sha256').update(text).digest('hex'),bytes:text.length};
  });
}
function direct(row,before,after,table,variant) {
  // Reference declaration order is independent of shared root discovery.
  const exports=[...read(pair(before)[1]).matchAll(/^export function (\w+)\(/gm)].map(m=>m[1]);
  assert(exports.length>0,row.id);
  const inverse = new Map(Object.entries(table.exports??{}).map(([rust,js])=>[js,rust]));
  const flags=row.flags??[];
  const options=flags.includes('--checked-options');
  const spec=save(join(dir,'requests',row.id+'-unit.json'),{
    roots:exports.map(key=>inverse.get(key)??key),
    exports:exports.map((name,i)=>({name,function:i})),boundary:options?'checked_rust_options':'checked_rust_scalars',
  });
  const js=join(dir,'direct/dist',row.id+'.mjs');
  const bin=join(build,variant,'scalar-unit-emit');
  const mode=flags.filter(f=>f!=='--checked-options');
  if (!flags.length) {
    mode.push(table.readable_locals && table.compact_locals?'--compact-byte-reads':'--checked-byte-reads');
    if (row.id.startsWith('scanner-')) {
      // Retain the original independent guard-reuse byte and getter checks.
      const prior=join(dir,'direct/dist',row.id+'-guarded.mjs');
      invoke(bin,['llbc',row.source,spec,prior],prior,'guarded '+row.id,null,'scalar unit refused: ');
    }
  }
  invoke(bin,['llbc',row.source,spec,js,...mode],js,'unit '+row.id,null,'scalar unit refused: ');
  matchPair(after,js);
}

// The original compiler rejected Result::unwrap. Exercise the newly
// admitted scalar extraction and challenge the required Debug evidence.
async function checkUnwrap(source,bindings,output) {
  types.compare('{force:(value:number)=>number}',await types.surface(output,['force']),{force:'force'});
  const {force}=await moduleAt(output);
  for (const value of [1,17,0xffffffff]) assert.equal(force(value),value);
  assert.throws(()=>force(0),/^Error: Rust panic$/);
  for (const value of [-1,0x100000000,1.5]) assert.throws(()=>force(value),RangeError);
  const malformed=load(source);
  const functions=llbcDecls(malformed.translated.fun_decls);
  const method=functions.find(f=>f?.item_meta.name.Untagged.elem.Ident?.[0]==='unwrap');
  const caller=functions.find(f=>f?.item_meta.name.Untagged.elem.Ident?.[0]==='force');
  const target=caller.body.Structured.body.statements
    .map(s=>s.kind.Call?.call.func.Regular).find(p=>p?.kind.Fun===method.def_id);
  assert.equal(target.generics.trait_refs.length,1);
  target.generics.trait_refs=[];
  const bad=save(join(dir,'requests/unwrap-without-debug.llbc'),malformed);
  const js=join(dir,'shared/dist/unwrap-without-debug.mjs');
  invoke(shared,[bad,js,bindings],js,'Result::unwrap without Debug','invalid standard Option or Result extraction');
}

function display(file) {
  if (file.startsWith('--')) return file;
  return file.startsWith(root)?'repo/'+relative(root,file):'run/'+relative(work,file);
}
for (const row of matrix({inputs,strict,extra,dir,work})) {
  const {id,source,bindings,flags=[],args=[]}=row;
  const before=output('legacy',id),after=output('shared',id);
  const entry=report.cases[id]={input:row.input,bindings:row.table};
  const original=[source,before,bindings,...args];
  const candidate=[source,after,bindings,...args,...flags];
  if (flags[0]==='--host-bindings') entry.authority=hash(flags[1]);
  entry.reference=invoke(reference,original,before,'3769bd9c '+id,row.legacy);
  entry.reference.argv=original.map(display);
  if (row.oracle) matchPair(before,row.oracle);
  // The default emitter now names private functions `$f_` where the frozen
  // reference printed `$rust_`; the pinned bytes are the reference's after
  // exactly that rename.
  if (row.reference) assert.deepEqual([renamed(before)],row.reference,id+' pinned legacy output drift');
  entry.shared=invoke(shared,candidate,after,'package '+id,row.reason);
  entry.shared.argv=candidate.map(display);
  if (entry.authority) assert.equal(hash(flags[1]),entry.authority);
  assert.equal(hash(source),row.input);
  assert.equal(hash(bindings),row.table);
  if (row.legacy) {
    report.refusals.push(id);
    if (!row.reason) {
      assert.equal(id,'result_unwrap');
      await checkUnwrap(source,bindings,after);
      report.sharedOnly.push(id);
    }
    continue;
  }
  files[id]={before,after};
  const names=Object.keys(await moduleAt(before));
  entry.exports=names;
  const table=load(bindings);
  const variant=table.compact_locals?'control':table.readable_locals?'dispatch':'strict';
  entry.profile=variant;
  if (row.invalid) report.invalidLegacy.push({id,reason:row.invalid});
  if (id==='keywords') {
    const decl=pair(before)[1],text=read(decl);
    const diagnostics=ts.createSourceFile(decl,text,ts.ScriptTarget.ES2024).parseDiagnostics;
    assert.deepEqual(diagnostics.map(d=>[d.code,text.slice(d.start,d.start+d.length)]),[[1359,'default'],[1005,';'],[1359,'class'],[1005,'('],[1005,';']]);
    const api=await moduleAt(after);
    types.compare(await types.surface(files.counter.before,['update','update_mut']),
      await types.surface(after,['default','class']),{update:'default',update_mut:'class'});
    for (const name of names) assert.equal(api[name](9,true),(await moduleAt(before))[name](9,true));
  } else {
    const left=await types.surface(before,names);
    if (row.gap) report.gaps.push({id,reason:row.gap,diagnostic:row.reason});
    if (row.reason) continue;
    types.compare(left,await types.surface(after,names),Object.fromEntries(names.map(n=>[n,n])));
  }
  const runtime = entry.reference.imports.filter(name=>name==='./scalar.mjs'||name==='./scalar-add.mjs');
  assert.deepEqual(entry.shared.imports,entry.reference.imports.filter(name=>!runtime.includes(name)),id);
  if (runtime.length) report.runtimeDifferences.push({id,embedded:runtime});
  entry.byteEquality=entry.reference.artifacts.map((a,i)=>a.sha256===entry.shared.artifacts[i].sha256);
  direct(row,before,after,table,variant);
}
const context={report,dir,inputs,strict,build,shared,files,work};
report.controls=controls(context);
report.optional=await checkOptional(context);
types.check();
report.contracts=hash(join(dir,'contracts.mts'));
report.packages=await checkPackages(context);
report.native=verifyNative(context);
const rows=Object.values(report.cases);
report.summary={commands:rows.length,legacySuccess:rows.filter(r=>r.reference.artifacts).length,
  sharedPairs:rows.filter(r=>r.reference.artifacts&&r.shared.artifacts).length,positiveGaps:report.gaps.length,
  sharedOnly:report.sharedOnly.length,
  invalidLegacy:report.invalidLegacy.length,refusals:report.refusals.length};
report.summary.validSuccess=report.summary.legacySuccess-report.summary.invalidLegacy;
report.summary.validPairs=report.summary.validSuccess-report.summary.positiveGaps;
report.summary.inlineRuntime=report.runtimeDifferences.length;
assert.equal(report.summary.legacySuccess+report.summary.refusals,rows.length);
assert.equal(report.summary.sharedPairs+report.summary.positiveGaps+report.invalidLegacy.filter(r=>report.cases[r.id].shared.refused).length,
  report.summary.legacySuccess);
// A missing positive case must not disappear into the diagnostic inventory.
assert.deepEqual(report.gaps,[]);
assert.equal(report.summary.validPairs,101);
assert.equal(report.summary.refusals,46);
assert.deepEqual(report.sharedOnly,['result_unwrap']);
assert.deepEqual(report.invalidLegacy.map(r=>r.id).sort(),['keywords','partial']);
save(join(dir,'report.json'),report);
console.log(report.summary,report.gaps.map(r=>r.id),report.invalidLegacy);
