import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {copyFileSync,mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {names,expected,check} from './aeneas_boolean_map_cases.mjs';
import {certifyMap,mapCertificate} from './aeneas_boolean_map_proof.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {target64} from './aeneas_target64_fixture.mjs';
import {requireKernelFalseClaim,requireLeanRejection} from './lean_rejection.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';

assert.equal(process.argv.length,7);
const [stage,bundle,bin,out,runtime]=process.argv.slice(2).map(v=>resolve(v));
const file=n=>join(out,n);
mkdirSync(out);
const f=functionalFixture({root,stage,bundle,out,lean:'lean',integrated:true});
const rust=join(root,'tools/llbc_set_all_source_fixture.rs');
const roles={module:'MapSource',namespace:'AuditSource',root:'set_all',model:'Collection',row:'Entry',items:'entries',flag:'selected'};
const roots=['AuditSource.set_all'];
f.receipt.extraction=f.extract(roles.module,roles.namespace,rust,false,'llbc_set_all_source_fixture');
const {artifacts,header,flags,llbc}=target64(f,file,roles.module);
for (const [name,options,error] of [
  ['ordinary',[],'unsupported or erased nominal functional type: Aeneas.Std.UScalar Aeneas.Std.UScalarTy.Usize'],
  ['target',flags,"unsupported scalar expression: Lean.Expr.app\n  (Lean.Expr.app\n    (Lean.Expr.const `Aeneas.Std.alloc.vec.Vec.len [Lean.Level.zero])\n    (Lean.Expr.const `AuditSource.Entry []))\n  (Lean.Expr.app (Lean.Expr.const `AuditSource.Collection.entries []) (Lean.Expr.bvar 3))"],
]) {
  f.refused(f.invoke(name,'lean',f.exportArgs(roles.module,roots,name,options)),
    error,'uncaught exception: ',name,['.json','.lean']);
}
const {output:doc,text,exact,kernel}=certifyMap(f,file,roles,header);
function change(s,a,b) {
  assert.equal(s.split(a).length,2);
  return s.replace(a,b);
}
const forged=change(text,'index + 1#u32','index + 2#u32');
const wrong=save(file('WrongStep.lean'),forged);
const stepFailure=requireLeanRejection(kernel('wrong-step',wrong),'wrong step');
const errors=s=>s.split('\n').filter(l=>l.includes('error:'));
const stepLine=forged.split('\n').findIndex(l=>l.includes('= step value owner changed index := by'))+1;
assert.equal(errors(stepFailure).length,1);
assert(errors(stepFailure)[0].startsWith(wrong+':'+stepLine+':'));
assert(errors(stepFailure)[0].endsWith('error: unsolved goals'));
assert(stepFailure.includes('index + 1#u32') && stepFailure.includes('index + 2#u32'));
assert(stepFailure.includes("'BooleanMapArtifact.source_step' depends on axioms: [propext, sorryAx,"));
const wrongBody=change(text,'``AuditSource.set_all_loop.body','``AuditSource.set_all');
const callee=save(file('WrongCallee.lean'),wrongBody);
const calleeFailure=requireLeanRejection(kernel('wrong-callee',callee),'wrong callee');
const roleLine=wrongBody.split('\n').indexOf('run_cmd do')+1;
assert.deepEqual(errors(calleeFailure),[callee+':'+roleLine+':0: error: Set All loop body callee or captured operands differ']);
save(file('forged.json'),change(read(doc),'"boolField":1','"boolField":0'));
const stalePath=save(file('BadBytes.lean'),change(exact,'unit.json','forged.json'));
const byteFailure=requireKernelFalseClaim(kernel('bad-bytes',stalePath),'changed field');
assert.equal(errors(byteFailure).length,1);
assert(errors(byteFailure)[0].startsWith(stalePath+':5:'));
assert(byteFailure.includes('BooleanMapArtifact.json_matches') && byteFailure.includes('sorryAx'));
for (const key of Object.keys(roles)) assert.throws(()=>mapCertificate({...roles,[key]:'a.b'}),/simple source identifier/);

const target={roots,exports:[{name:'set_all',function:0}],boundary:'checked_rust_scalars'};
const spec=save(file('selection.json'),{...target,source_artifacts:artifacts});
const mode='--live-boolean-map',emit=join(bin,'scalar-unit-emit');
const js=file('aeneas.mjs');
for(const dest of [js,file('repeat.mjs')]) {
  absent(pair(dest));
  f.run('emit-'+dest.split('/').at(-1),emit,['aeneas',doc,spec,dest,mode]);
}
matchPair(js,file('repeat.mjs'));
const policy=save(file('empty.json'),{imports:{},host_signatures:{}});
const original=save(file('llbc.json'),{...target,roots:names});
const direct=file('direct.mjs');
absent(pair(direct));
f.run('direct',emit,['llbc',llbc,original,direct,'--host-bindings',policy,'--wire-views','--external-views']);
matchPair(js,direct);
const privateError='Aeneas scalar JSON: unknown field `conditional_bool_map`, expected one of `version`, `functions`, `records`, `enums`, `hosts`, `source_target` at line 1 column 23';
for (const [id,opts,error] of [
  ['unflagged',[],privateError],
  ['ordinary-update',['--live-record-updates'],privateError],
  ['pair',['--live-pair-updates'],'expected an exact single-field state pair'],
  ['dispatch',['--live-scalar-dispatch'],'Aeneas scalar dispatch: unknown field `conditional_bool_map`, expected `private_aeneas_result` at line 1 column 23'],
]) {
  const dest=file(id+'.mjs');
  absent(pair(dest));
  refusal(f.invoke(id,emit,['aeneas',doc,spec,dest,...opts]),id,'scalar unit refused: '+error,pair(dest));
}

const source='expected the checked Boolean traversal of the original public receiver';
const bad='Boolean traversal layout differs from the original record';
const position='Boolean traversal requires the original vector and Boolean field';
const invalidExport='expected the original Boolean traversal export';
const stale='Aeneas source artifact byte binding mismatch';
const traversal='bounded Vec traversal data flow mismatch';
function editRust(change) {
  return (_,m,d)=>{
    const input=JSON.parse(m.source_artifacts.llbc);
    const decl=llbcDecls(input.translated.fun_decls).find(fn=>fn?.item_meta.name.Untagged.elem.Ident?.[0]==='set_all');
    const body=decl.body.Structured.body.statements[8].kind.Loop.statements;
    change(body.map(s=>s.kind),decl,body);
    const bytes=m.source_artifacts.llbc=JSON.stringify(input);
    d.source_target.llbc_sha256=createHash('sha256').update(bytes).digest('hex');
    d.source_target.llbc_bytes=Buffer.byteLength(bytes);
  };
}
const row=r=>r.layout.fields[0].type.element;
const reject=[
 ['wrong-output',(_,m)=>m.exports[0].name='other',invalidExport],
 ['wrong-number',(_,m)=>m.exports[0].function=1,invalidExport],
 ['wrong-boundary',(_,m)=>m.boundary='checked_rust_text',invalidExport],
 ['missing',(_,m)=>delete m.source_artifacts,'pointer-aware Aeneas requires source_artifacts'],
 ['stale-llbc',(_,m)=>m.source_artifacts.llbc+=' ',stale],
 ['stale-lean',(_,m)=>m.source_artifacts.lean_module+=' ',stale],
 ['tamper-width',(_,m,d)=>d.source_target.pointer_bytes=4,'Aeneas pointer admission requires explicit matching 64-bit source and Lean widths'],
 ['version',r=>r.format='aeneas-live-set-all-v2',source],
 ['root',r=>r.declaration+='2',source],
 ['loop',r=>r.body=r.declaration,source],
 ['vector',r=>r.vectorField=1,position],
 ['item',r=>r.boolField=0,position],
 ['owner',r=>r.layout.nominal=row(r).nominal,bad],
 ['vector-name',r=>r.layout.fields[0].name='other',bad],
 ['row',r=>row(r).nominal+='Other',bad],
 ['field',r=>row(r).fields[1].name='other',bad],
 ['guard',r=>row(r).fields[0].type.kind='bool',bad],
 ['omitted',r=>row(r).fields.pop(),position],
 ['private',editRust((_,decl)=>decl.item_meta.attr_info.public=false),source],
 ['comparison',editRust(ops=>ops[34].Assign[1].BinaryOp[0]='Eq'),traversal],
 ['borrow',editRust(ops=>ops[18].Assign[1].Ref.kind='Shared'),traversal],
 ['operand',editRust(ops=>ops[21].Assign[1].Use[0].Copy[0].kind.Local=3),traversal],
 ['cleanup',editRust(ops=>ops[24].Call.on_unwind.statements[0].kind={StorageDead:2}),traversal],
 ['overflow',editRust(ops=>ops[37].Assign[1].BinaryOp[0].Add='Wrap'),traversal],
 ['failure-order',editRust((_,decl,body)=>[body[35],body[37]]=[body[37],body[35]]),'bounded Vec traversal source shape mismatch'],
 ['backedge',editRust(ops=>ops[42].Continue=1),traversal],
];
for (const [label,alter,error] of reject) {
  const d=load(doc),m=load(spec);
  alter(d.conditional_bool_map,m,d);
  const js=file(label+'.mjs');
  absent(pair(js));
  const args=['aeneas',save(file(label+'-unit.json'),d),save(file(label+'-spec.json'),m),js,mode];
  refusal(f.invoke(label,emit,args),label,'scalar unit refused: '+error,pair(js));
}

const bindings=save(file('bindings.json'),{owned_collections:true,export_only:names});
copyFileSync(runtime,file('scalar.mjs'));
assert.equal(hash(file('scalar.mjs')),hash(runtime));
const legacy=file('legacy.mjs');
f.run('legacy',legacyReference(bin),[llbc,legacy,bindings]);
const native=file('native');
f.run('rustc','rustc',['--edition=2024','-C','overflow-checks=on',
  join(root,'tools/cli_equivalence/boolean_map_native.rs'),'-o',native]);
const rows=f.run('rows',native,[]);
for (const path of [legacy,direct,js]) assert.deepEqual(check(await moduleAt(path),rows),expected);
f.receipt.result=expected;
f.receipt.refusals={export:2,proof:3,other:4,traversal:reject.length};
f.receipt.hashes=Object.fromEntries(['MapSource.llbc','MapSource.lean','unit.json','MapProof.lean',
  'MapBytes.lean','ReadMap.lean','header.json','selection.json','empty.json','llbc.json','bindings.json',
  'rows.stdout','scalar.mjs','direct.mjs','direct.d.mts','legacy.mjs','legacy.d.mts','aeneas.mjs','aeneas.d.mts'].map(n=>[n,hash(file(n))]));
f.receipt.complete=true;
f.save();
console.log('Aeneas conditional Boolean map',expected,f.receipt.refusals);
