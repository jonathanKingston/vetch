import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {copyFileSync,mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {names,expected,individual,check} from './aeneas_indexed_edits_cases.mjs';
import {certifyIndexed,indexedTemplates} from './aeneas_indexed_edits_proof.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {requireKernelFalseClaim,requireLeanRejection} from './lean_rejection.mjs';
import {absent,hash,load,matchPair,moduleAt,pair,read,refusal,root,save} from './cli_parity/checks.mjs';

assert.equal(process.argv.length,7);
const [stage,bundle,bin,out,runtime]=process.argv.slice(2).map(v=>resolve(v));
const file=n=>join(out,n);
mkdirSync(out);
const f=functionalFixture({root,stage,bundle,out,lean:'lean',integrated:true});
const crate='llbc_indexed_removal_source_fixture';
const roles={module:'Linked',original:'Pristine',namespace:'AuditSource',model:'Model',row:'Task',items:'tasks',
  key:'id',flag:'done',remove:'remove',toggle:'toggle',change:'change',clear:'clear_completed'};
for (const key of Object.keys(roles)) assert.throws(()=>indexedTemplates({...roles,[key]:'a.b'}),/simple indexed role/);
f.receipt.extraction=f.extract(roles.original,roles.namespace,join(root,'tools',crate+'.rs'),false,crate);
const {artifacts,output:doc,kernel,sites,proof,roleBytes,unitBytes,flags,llbc}=certifyIndexed(f,file,roles);

for (const op of names) {
  const id='target-'+op;
  const error="unsupported scalar expression: Lean.Expr.app\n  (Lean.Expr.app\n    (Lean.Expr.const `Aeneas.Std.alloc.vec.Vec.len [Lean.Level.zero])\n    (Lean.Expr.const `AuditSource.Task []))\n  (Lean.Expr.app (Lean.Expr.const `AuditSource.Model.tasks []) (Lean.Expr.bvar "+(op===roles.clear?3:5)+"))";
  f.refused(f.invoke(id,'lean',f.exportArgs(roles.module,['AuditSource.'+op],id,flags)),
    error,'uncaught exception: ',id,['.json','.lean']);
}

function change(s,a,b) {
  assert.equal(s.split(a).length,2);
  return s.replace(a,b);
}
const errors=s=>s.split('\n').filter(l=>l.includes('error:'));
const step=change(proof,'cursor + 1#u32) fun next => .ok (.cont next)','cursor + 2#u32) fun next => .ok (.cont next)');
const wrong=save(file('WrongStep.lean'),step);
const failure=requireLeanRejection(kernel('wrong-step',wrong),'wrong step');
const line=step.split('\n').findIndex(l=>l.endsWith('= changeStep owner wanted erase cursor := by'))+1;
assert.equal(errors(failure).length,1);
assert(errors(failure)[0].startsWith(wrong+':'+line+':'));
assert(errors(failure)[0].endsWith('error: unsolved goals'));
assert(failure.includes('cursor + 1#u32') && failure.includes('cursor + 2#u32'));
assert(failure.includes("'IndexedArtifact.change_step' depends on axioms: [propext, sorryAx,"));
for (const [name,from,to,reason] of [
  ['WrongBody','``AuditSource.change_loop.body','``AuditSource.clear_completed_loop.body',
    'indexed removal requires the exact call to AuditSource.clear_completed_loop.body'],
  ['WrongToggle','mkConst ``Bool.false','mkConst ``Bool.true','toggle must select the exact false specialization of change'],
]) {
  const src=save(file(name+'.lean'),change(sites,from,to));
  const problem=requireLeanRejection(kernel(name,src),name);
  assert.deepEqual(errors(problem),[src+':'+(sites.split('\n').indexOf('run_cmd do')+1)+':0: error: '+reason]);
}
for (const [name,bytes,path,claim] of [
  ['WrongRole',roleBytes,'roles.json','indexed_sites_match'],
  ['WrongUnit',unitBytes,'unit.json','indexed_document_matches'],
]) {
  const bad='forged-'+path;
  save(file(bad),change(read(file(path)),'"doneField":1','"doneField":0'));
  const src=save(file(name+'.lean'),change(bytes,path,bad));
  const problem=requireKernelFalseClaim(kernel(name,src),name);
  assert.equal(errors(problem).length,1);
  assert(errors(problem)[0].startsWith(src+':3:'));
  assert(problem.includes("'"+claim+"' depends on axioms: [sorryAx]"));
}

const mode='--live-indexed-edits',emit=join(bin,'scalar-unit-emit');
const manifest=selected=>({
  roots:selected.map(name=>'AuditSource.'+name),
  exports:selected.map((name,i)=>({name,function:i})),
  boundary:'checked_rust_text',source_artifacts:artifacts,
});
const spec=save(file('selection.json'),manifest(names));
const inputs=['Pristine.llbc','Pristine.lean','Linked.llbc','Linked.lean','unit.json','roles.json',
  'IndexedSites.lean','IndexedProof.lean','RoleBytes.lean','UnitBytes.lean','header.json','selection.json',
  'rows.stdout','scalar.mjs'];
for(const name of ['aeneas',...names]) {
  const selected=name==='aeneas'?spec:save(file(name+'.json'),manifest([name]));
  const dest=file(name+'.mjs'),repeat=file(name+'-repeat.mjs');
  for (const path of [dest,repeat]) {
    absent(pair(path));
    f.run('emit-'+path.split('/').at(-1),emit,['aeneas',doc,selected,path,mode]);
  }
  matchPair(dest,repeat);
  inputs.push(name+'.mjs',name+'.d.mts');
  if(selected!==spec) inputs.push(name+'.json');
}
const privateError='Aeneas scalar JSON: unknown field `indexed_updates`, expected one of `version`, `functions`, `records`, `enums`, `hosts`, `source_target` at line 1 column 18';
for(const [id,opts,error] of [
  ['unflagged',[],privateError],
  ['ordinary-update',['--live-record-updates'],privateError],
  ['map',['--live-boolean-map'],'expected one Boolean traversal export'],
  ['dispatch',['--live-scalar-dispatch'],'expected one scalar dispatch export'],
]) {
  const dest=file(id+'.mjs');
  absent(pair(dest));
  refusal(f.invoke(id,emit,['aeneas',doc,spec,dest,...opts]),id,'scalar unit refused: '+error,pair(dest));
}

const site='expected the checked indexed operations and their original callees';
const source='indexed update requires the original public wrappers and private worker';
const bad='indexed update fields disagree with the original receivers';
const invalidExport='expected original named indexed update exports';
const stale='Aeneas source artifact byte binding mismatch';
const link='indexed update requires the canonical ordered Vec removal binding';
const traversal='bounded Vec traversal data flow mismatch';
function editRust(name,change) {
  return (_,m,d)=>{
    const input=JSON.parse(m.source_artifacts.llbc);
    const decl=llbcDecls(input.translated.fun_decls).find(fn=>fn?.item_meta.name.Untagged.elem.Ident?.[0]===name);
    const body=decl.body.Structured.body.statements;
    const ops=body.find(s=>s.kind.Loop)?.kind.Loop.statements ?? body;
    change(ops.map(s=>s.kind),decl);
    const bytes=m.source_artifacts.llbc=JSON.stringify(input);
    d.source_target.llbc_sha256=createHash('sha256').update(bytes).digest('hex');
    d.source_target.llbc_bytes=Buffer.byteLength(bytes);
  };
}
function editLink(_,m,d) {
  const bytes=m.source_artifacts.lean_module=change(m.source_artifacts.lean_module,
    '@AeneasVectorRemove.removeOwned T','@AeneasVectorRemove.removeOwned U');
  d.source_target.lean_sha256=createHash('sha256').update(bytes).digest('hex');
  d.source_target.lean_bytes=Buffer.byteLength(bytes);
}
const row=r=>r.sites.layout.fields[0].type.element;
const reject=[
  ['wrong-output',(_,m)=>m.exports[0].name='other',invalidExport],
  ['wrong-number',(_,m)=>m.exports[0].function=1,invalidExport],
  ['wrong-boundary',(_,m)=>m.boundary='checked_rust_scalars',invalidExport],
  ['leaked-worker',(_,m)=>{m.roots[0]='AuditSource.change';m.exports[0].name='change';},site],
  ['missing',(_,m)=>delete m.source_artifacts,'pointer-aware Aeneas requires source_artifacts'],
  ['stale-llbc',(_,m)=>m.source_artifacts.llbc+=' ',stale],
  ['stale-lean',(_,m)=>m.source_artifacts.lean_module+=' ',stale],
  ['tamper-width',(_,m,d)=>d.source_target.pointer_bytes=4,'Aeneas pointer admission requires explicit matching 64-bit source and Lean widths'],
  ['link',editLink,link],
  ['version',r=>r.sites.format+='2',site],
  ['cursor',r=>r.sites.cursorBits=64,site],
  ['narrow',r=>r.sites.indexBits=32,site],
  ['wrong-worker',r=>r.change=r.toggle,site],
  ['loop',r=>r.sites.remove.body=r.sites.clear.body,site],
  ['clear-root',r=>r.sites.clear.declaration=r.toggle,site],
  ['stale-namespace',r=>r.toggle='Foreign.toggle',site],
  ['callee',r=>r.sites.vecRemove='AuditSource.other.remove',site],
  ['vector',r=>r.sites.vectorField=1,bad],
  ['id',r=>r.sites.idField=1,bad],
  ['done',r=>r.sites.doneField=0,bad],
  ['owner',r=>r.sites.layout.nominal=row(r).nominal,bad],
  ['vector-name',r=>r.sites.layout.fields[0].name='other',bad],
  ['row',r=>row(r).nominal+='Other',bad],
  ['field',r=>row(r).fields[1].name='other',bad],
  ['guard',r=>row(r).fields[0].type.kind='bool',bad],
  ['omitted',r=>row(r).fields.pop(),bad],
  ['exposed',editRust('change',(_,decl)=>decl.item_meta.attr_info.public=true),source],
  ['private',editRust('toggle',(_,decl)=>decl.item_meta.attr_info.public=false),source],
  ['def-id',editRust('clear_completed',(_,decl)=>decl.def_id++),source],
  ['flip',editRust('toggle',ops=>ops[5].Call.call.args[2].Const.Untagged.kind.Bool=true),traversal],
  ['erase',editRust('remove',ops=>ops[5].Call.call.args[2].Const.Untagged.kind.Bool=false),traversal],
  ['wrong-callee',editRust('toggle',ops=>ops[5].Call.call.func.Regular.kind.Fun++),traversal],
  ['comparison',editRust('change',ops=>ops[11].Assign[1].BinaryOp[0]='Eq'),traversal],
  ['predicate',editRust('change',ops=>ops[31].Assign[1].BinaryOp[0]='Ne'),traversal],
  ['cleanup',editRust('change',ops=>ops[25].Call.on_unwind.statements[0].kind={StorageDead:2}),traversal],
  ['overflow',editRust('change',ops=>ops[37].Assign[1].BinaryOp[0].Add='Wrap'),traversal],
  ['clear-edge',editRust('clear_completed',ops=>ops[31].Continue=1),
    'indexed removal requires its original live captures, typed cursor and allocation-only release'],
  ['clear-guard',editRust('clear_completed',ops=>ops[11].Assign[1].BinaryOp[0]='Eq'),'clear completed bounds and index: '+traversal],
];

for (const [label,alter,error] of reject) {
  const d=load(doc),m=load(spec);
  alter(d.indexed_updates,m,d);
  const dest=file(label+'.mjs');
  absent(pair(dest));
  const args=['aeneas',save(file(label+'-unit.json'),d),save(file(label+'-spec.json'),m),dest,mode];
  refusal(f.invoke(label,emit,args),label,'scalar unit refused: '+error,pair(dest));
}

copyFileSync(runtime,file('scalar.mjs'));
assert.equal(hash(file('scalar.mjs')),hash(runtime));
const native=file('native');
f.run('rustc','rustc',['--edition=2024','-C','overflow-checks=on',
  join(root,'tools/cli_equivalence/indexed_edits_native.rs'),'-o',native]);
const rows=f.run('rows',native,[]);
for (const name of ['aeneas',...names]) {
  const single=name!=='aeneas',prefix=single?name+'-':'';
  const bindings=save(file(prefix+'bindings.json'),single?{owned_collections:true,export_only:[name]}:{owned_collections:true});
  const legacy=file(prefix+'legacy.mjs');
  f.run(prefix+'legacy',legacyReference(bin),[llbc,legacy,bindings]);
  const selected=single?[name]:names;
  const result=check(await moduleAt(legacy),rows,selected);
  assert.deepEqual(check(await moduleAt(file(name+'.mjs')),rows,selected),result);
  assert.deepEqual(result,single?individual[name]:expected);
  inputs.push(prefix+'bindings.json',prefix+'legacy.mjs',prefix+'legacy.d.mts');
}
f.receipt.result=expected;
f.receipt.refusals={export:3,proof:5,other:4,traversal:reject.length};
f.receipt.hashes=Object.fromEntries(inputs.map(n=>[n,hash(file(n))]));
f.receipt.complete=true;
f.save();
console.log('Aeneas live indexed edits',expected,f.receipt.refusals);
