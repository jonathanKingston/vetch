import { llbcDecls } from './llbc.mjs';
import {createHash} from 'node:crypto';
import {requireKernelFalseClaim,requireLeanRejection} from './lean_rejection.mjs';
import * as copies from './aeneas_live_copy_cases.mjs';
import * as selections from './aeneas_live_selection_cases.mjs';
import assert from 'node:assert/strict';
import {copyFileSync,mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {certifySnapshot,certifySelection,snapshotTemplate,selectionTemplate} from './aeneas_live_copy_proof.mjs';
import {absent,hash,load,matchPair,moduleAt,pair,read,refusal,root,save} from './cli_parity/checks.mjs';

const profile=process.argv[7];
assert([undefined,'--filtered','--second-source'].includes(profile));
const filtered=profile!==undefined, second=profile==='--second-source';
assert.equal(process.argv.length,filtered?8:7);
const [stage,bundle,bin,out,runtime]=process.argv.slice(2,7).map(v=>resolve(v));
const {names,expected,check,lateInvalid}=filtered?selections:copies;
const [template,certify]=filtered?[selectionTemplate,certifySelection]:[snapshotTemplate,certifySnapshot];
const file=n=>join(out,n);
mkdirSync(out);
const f=functionalFixture({root,stage,bundle,out,lean:'lean',integrated:true});
const crate=second?'llbc_live_view_fixture':filtered?'llbc_conditional_vector_traversal_fixture':
  'llbc_bounded_vec_traversal_fixture';
const roles=filtered?{module:'Linked',namespace:'AuditSource',model:'Model',row:'Task',items:'tasks',
  key:'id',done:'done',text:'title',selector:'filter',filter:'Filter',all:'All',active:'Active',
  completed:'Completed',output:'View',copy:'task_copy',root:'view'}:{module:'Linked',namespace:'AuditSource',model:'Model',row:'Task',items:'tasks',
  key:'id',done:'done',text:'title',next:'next_id',saved:'SavedTask',output:'Snapshot',
  version:'snapshot_version',number:1,root:'snapshot'};
for (const key of Object.keys(roles)) {
  assert.throws(()=>template({...roles,[key]:'a.b'}),key==='number'?assert.AssertionError:/simple (?:copy|selection) identifier/);
}
f.receipt.extraction=f.extract('Pristine',roles.namespace,join(root,'tools',crate+'.rs'),false,crate);
const {artifacts,output:doc,proof,exact,kernel,flags,llbc}=certify(f,file,roles);
const roots=['AuditSource.'+roles.root];
const manifest={roots,exports:[{name:roles.root,function:0}],boundary:'checked_rust_text',source_artifacts:artifacts};
const spec=save(file('selection.json'),manifest);
const mode='--live-copy',emit=join(bin,'scalar-unit-emit');
for (const name of ['aeneas','aeneas-repeat']) {
  const dest=file(name+'.mjs');
  absent(pair(dest));
  f.run(name,emit,['aeneas',doc,spec,dest,mode]);
}
matchPair(file('aeneas.mjs'),file('aeneas-repeat.mjs'));

const targetError="unsupported scalar expression: Lean.Expr.app\n  (Lean.Expr.app\n    (Lean.Expr.const `Aeneas.Std.alloc.vec.Vec.len [Lean.Level.zero])\n    (Lean.Expr.const `AuditSource.Task []))\n  (Lean.Expr.app (Lean.Expr.const `AuditSource.Model.tasks []) (Lean.Expr.bvar "+(filtered?4:5)+"))";
for (const [id,args,reason] of [
  ['ordinary',[],'unsupported or erased nominal functional type: Aeneas.Std.UScalar Aeneas.Std.UScalarTy.Usize'],
  ['target',flags,targetError],
]) {
  f.refused(f.invoke(id,'lean',f.exportArgs(roles.module,roots,id,args)),reason,
    'uncaught exception: ',id,['.json','.lean']);
}

const errors=s=>s.split('\n').filter(l=>l.includes('error:'));
function forged(name,src,bytes=false) {
  const path=save(file(name+'.lean'),src);
  const result=kernel(name,path);
  const log=bytes?requireKernelFalseClaim(result,name):requireLeanRejection(result,name);
  return {path,log,lines:errors(log)};
}
if (filtered) {
  for(const [id,from,to,claim] of [
    ['WrongStep','let next ← i + 1#u32','let next ← i + 2#u32','source_step'],
    ['WrongCount','else active + 1#u32','else active + 2#u32','source_step'],
    ['WrongSelector','Active, ¬ row.done','Active, row.done','source_step'],
    ['WrongCopy','row.id row.done text','row.id (!row.done) text','source_copy'],
    ['WrongTail','rows active total last','rows total active last','source_eq'],
  ]) {
    const {path,log,lines}=forged(id,replace(proof,from,to),true);
    const src=proof.split('\n');
    const statement=src.findIndex(s=>s.startsWith('theorem '+claim+' '));
    assert(statement>=0);
    const line=src.indexOf('  rfl',statement)+1;
    assert.equal(lines.length,1);
    assert(lines[0].startsWith(path+':'+line+':2: error: Tactic `rfl` failed'));
    assert(log.includes("'SelectionArtifact."+claim+"' depends on axioms: [propext, sorryAx,"));
  }
  for(const [id,from,to,reason] of [
    ['WrongOrder','``AuditSource.Filter.Active, ``AuditSource.Filter.Completed',
      '``AuditSource.Filter.Completed, ``AuditSource.Filter.Active',
      'live selection requires the original constructor order'],
    ['WrongCallee','``AuditSource.view_loop.body ``AuditSource.task_copy',
      '``AuditSource.view_loop.body ``AuditSource.view_loop',
      'live copy requires exactly one call to AuditSource.view_loop in AuditSource.view_loop.body'],
  ]) {
    const {path,lines}=forged(id,replace(proof,from,to));
    assert.deepEqual(lines,[path+':'+(proof.split('\n').indexOf('run_cmd do')+1)+':0: error: '+reason]);
  }
} else {
{
  const altered=replace(proof,'let next ← i + 1#u32','let next ← i + 2#u32');
  const {path,log,lines}=forged('WrongStep',altered,true);
  assert.equal(lines.length,1);
  const line=proof.split('\n').indexOf('  rfl')+1;
  assert(lines[0].startsWith(path+':'+line+':2: error: Tactic `rfl` failed'));
  assert(log.includes("'SnapshotArtifact.source_step' depends on axioms: [propext, sorryAx,"));
}
{
  const altered=replace(proof,'snapshot_version = .ok (1#u32)','snapshot_version = .ok (2#u32)');
  const {path,log,lines}=forged('WrongVersion',altered);
  assert.equal(lines.length,2);
  assert(lines.every(s=>s.startsWith(path+':')&&s.endsWith('error: unsolved goals')));
  assert(log.includes('⊢ Result.ok 1#u32 = Result.ok 2#u32'));
  for (const n of ['source_version','source_eq'])
    assert(log.includes("'SnapshotArtifact."+n+"' depends on axioms: [propext, sorryAx,"));
}
for (const [id,caller,actual,wrong] of [
  ['WrongLoop','snapshot_loop','snapshot_loop.body','snapshot_version'],
  ['WrongCallee','snapshot','snapshot_version','snapshot_loop.body'],
]) {
  const prefix='``AuditSource.'+caller+' ``AuditSource.';
  const {path,lines}=forged(id,replace(proof,prefix+actual,prefix+wrong));
  const line=proof.split('\n').indexOf('run_cmd do')+1;
  assert.deepEqual(lines,[path+':'+line+':0: error: live copy requires exactly one call to AuditSource.'+
    wrong+' in AuditSource.'+caller]);
}
}
{
  save(file('forged.json'),replace(read(doc),'"fields":[0,1,2]','"fields":[1,0,2]'));
  const {path,log,lines}=forged('WrongBytes',replace(exact,'unit.json','forged.json'),true);
  assert.equal(lines.length,1);
  assert(lines[0].startsWith(path+':3:'));
  assert(log.includes("'copy_document_matches' depends on axioms: [sorryAx]"));
}

const privateError='Aeneas scalar JSON: unknown field `live_copy`, expected one of `version`, `functions`, `records`, `enums`, `hosts`, `source_target` at line 1 column 12';
for (const [id,args,reason] of [
  ['unflagged',[],privateError],
  ['wrong-role',['--live-boolean-map'],'expected the original Boolean traversal export'],
]) {
  const dest=file(id+'.mjs');
  absent(pair(dest));
  refusal(f.invoke(id,emit,['aeneas',doc,spec,dest,...args]),id,'scalar unit refused: '+reason,pair(dest));
}

const entry=filtered?'live selection requires the original public traversal and private copy':'live copy requires the original public traversal and its version helper';
const reads=filtered?'live selection requires the source selector, fields and exact case actions':'live copy fields or version disagree with the borrowed traversal';
const layout='live copy layout differs from the selected source records';
const link='live copy requires the linked String view and owned UTF-8 copy';
const stale='Aeneas source artifact byte binding mismatch';
const boundary='expected the original named live copy at the text boundary';
const flow='bounded Vec traversal data flow mismatch';

function replace(s,a,b) {
  assert.equal(s.split(a).length,2,a);
  return s.replace(a,b);
}
function editSource(change) {
  return (_,m,d)=>{
    const source=JSON.parse(m.source_artifacts.llbc);
    const find=name=>llbcDecls(source.translated.fun_decls).find(fn=>fn?.item_meta.name.Untagged.elem.Ident?.[0]===name);
    const decl=find(roles.root),helper=find(roles.copy??roles.version);
    const body=decl.body.Structured.body.statements;
    const ops=body.find(s=>s.kind.Loop).kind.Loop.statements;
    change(ops.map(s=>s.kind),decl,helper,body.map(s=>s.kind));
    const bytes=m.source_artifacts.llbc=JSON.stringify(source);
    d.source_target.llbc_sha256=createHash('sha256').update(bytes).digest('hex');
    d.source_target.llbc_bytes=Buffer.byteLength(bytes);
  };
}
function editLink(a,b) {
  return (_,m,d)=>{
    const bytes=m.source_artifacts.lean_module=replace(m.source_artifacts.lean_module,a,b);
    d.source_target.lean_sha256=createHash('sha256').update(bytes).digest('hex');
    d.source_target.lean_bytes=Buffer.byteLength(bytes);
  };
}
const row=r=>r.model.fields[0].type.element;
const saved=r=>r.result.fields[filtered?0:2].type.element;
const reject=[
  ['alias',(_,m)=>m.exports[0].name='other',boundary],
  ['hidden',(_,m)=>m.exports=[], 'expected one live copy export'],
  ['wrong-index',(_,m)=>m.exports[0].function=1,boundary],
  ['wrong-boundary',(_,m)=>m.boundary='checked_rust_scalars',boundary],
  ['missing',(_,m)=>delete m.source_artifacts,'pointer-aware Aeneas requires source_artifacts'],
  ['stale-lean',(_,m)=>m.source_artifacts.lean_module+=' ',stale],
  ['stale-llbc',(_,m)=>m.source_artifacts.llbc+=' ',stale],
  ['tamper-width',(_,m,d)=>d.source_target.pointer_bytes=4,'Aeneas pointer admission requires explicit matching 64-bit source and Lean widths'],
  ['format',r=>r.format+='1',entry],
  ['root',r=>r.declaration='AuditSource.other',entry],
  ['body',r=>r.body=r.declaration,entry],
  ...(filtered?[
    ['callee',r=>r.copy=r.declaration,entry],
    ['tags',r=>r.model.fields[2].type.discriminants.reverse(),reads],
    ['filter-name',r=>r.model.fields[2].type.nominal+='X',reads],
    ['tail-tag',r=>r.result.fields[3].type.discriminants.reverse(),layout],
    ['tail-enum',r=>r.result.fields[3].type.nominal+='Other',layout],
  ]:[
    ['callee',r=>r.version=r.declaration,entry],
    ['version',r=>r.value++,reads],
  ]),
  ['cursor',r=>r.items=1,reads],
  ['tail',r=>r[filtered?'selector':'next']=0,reads],
  ['order',r=>r.fields.reverse(),reads],
  ['duplicate',r=>r.fields[2]=1,reads],
  ['owner',r=>r.model.nominal+='X',layout],
  ['input',r=>row(r).nominal+='X',layout],
  ['element',r=>saved(r).nominal=filtered?'AuditSource.Other':row(r).nominal,layout],
  ['output',r=>r.result.nominal+='X',layout],
  ['title',r=>row(r).fields[2].type.kind='bool',layout],
  ['field',r=>saved(r).fields[1].name=filtered?'completed':'done',layout],
  ['guard',r=>r.model.fields.pop(),filtered?reads:layout],
  ['wrong-vector',r=>r.result.fields[filtered?0:2].type={kind:'u32'},layout],
  ['text-view',editLink('AeneasBorrowedText.borrowOwned','AeneasBorrowedText.trim'),link],
  ['text-copy',editLink('AeneasBorrowedText.toOwned','AeneasBorrowedText.isEmpty'),link],
  ['opaque',editLink('namespace AuditSource','namespace AuditSource\naxiom copyTrust : True'),link],
  ['private',editSource((_,decl)=>decl.item_meta.attr_info.public=false),entry],
  ['exposed',editSource((_,__,helper)=>helper.item_meta.attr_info.public=true),entry],
  ['compare',editSource(ops=>ops[11].Assign[1].BinaryOp[0]='Le'),flow],
  ['cast',editSource(ops=>ops[3].Assign[1].Use[0].Copy[0].kind.Local=5),flow],
  ['loan',editSource(ops=>ops[18].Assign[1].Ref.kind='Mut'),flow],
  ...(filtered?[
    ['tamper-read',editSource(ops=>ops[30].Assign[1].Use[0].Copy[0].kind.Projection[1].Field[1]=0),flow],
    ['all',editSource(ops=>ops[35].Switch.branches[0].statements[0].kind.Assign[1].Use[0].Const.Untagged.kind.Bool=false),reads],
    ['selector',editSource(ops=>ops[35].Switch.data.scrutinee.Discriminant.kind.Projection[1].Field[1]=1),flow],
    ['active',editSource(ops=>ops[31].Switch.branches[1].statements[0].kind.Assign[1].BinaryOp[0]={Sub:'Panic'}),flow],
    ['tail-read',editSource((_,d,h,body)=>body[23].Assign[1].Use[0].Copy[0].kind.Projection[1].Field[1]=1),flow],
    ['increment',editSource(ops=>ops[41].Assign[1].BinaryOp[0]={Sub:'Panic'}),flow],
    ['drop',editSource((_,d,h,body)=>body[28].Drop.place.kind.Local=4),flow],
    ['continue',editSource(ops=>ops[47].Continue=1),flow],
    ['copy-call',editSource((ops,d)=>ops[39].Switch.branches[0].statements[6].kind.Call.call.func.Regular.kind.Fun=d.def_id),flow],
  ]:[
    ['tamper-read',editSource(ops=>ops[34].Assign[1].Use[0].Copy[0].kind.Projection[1].Field[1]=1),flow],
  ['title-loan',editSource(ops=>ops[40].Assign[1].Ref.kind='Mut'),flow],
  ['increment',editSource(ops=>ops[54].Assign[1].BinaryOp[0]={Sub:'Panic'}),flow],
  ['drop',editSource(ops=>ops[46].Drop.place.kind.Local=18),flow],
  ['continue',editSource(ops=>ops[59].Continue=1),flow],
  ['callback',editSource((_,decl,__,body)=>body[13].Call.call.func.Regular.kind.Fun=decl.def_id),flow],  ]),
];
for (const [id,alter,reason] of reject) {
  const d=load(doc),m=load(spec);
  alter(d.live_copy,m,d);
  const dest=file(id+'.mjs');
  absent(pair(dest));
  const args=['aeneas',save(file(id+'-unit.json'),d),save(file(id+'-spec.json'),m),dest,mode];
  refusal(f.invoke(id,emit,args),id,'scalar unit refused: '+reason,pair(dest));
}
const policy=save(file('empty.json'),{imports:{},host_signatures:{}});
const original=save(file('llbc.json'),{roots:names,exports:manifest.exports,boundary:'checked_rust_scalars'});
const direct=file('direct.mjs');
absent(pair(direct));
f.run('direct',emit,['llbc',llbc,original,direct,'--host-bindings',policy,'--wire-views','--external-views']);
matchPair(file('aeneas.mjs'),direct);
copyFileSync(runtime,file('scalar.mjs'));
assert.equal(hash(file('scalar.mjs')),hash(runtime));
const native=file('native');
f.run('rustc','rustc',['--edition=2024','-C','overflow-checks=on',
  ...(second?['--cfg','second_source']:[]),
  join(root,'tools/cli_equivalence',filtered?'live_selection_native.rs':'live_copy_native.rs'),'-o',native]);
const rows=f.run('rows',native,[]);
for (const [label,settings] of [
  ['legacy',{owned_collections:true}],['selected',{owned_collections:true,export_only:names}],
]) {
  const bindings=save(file(label==='legacy'?'bindings.json':'selected.json'),settings);
  const dest=file(label+'.mjs');
  absent(pair(dest));
  f.run(label,legacyReference(bin),[llbc,dest,bindings]);
}
matchPair(file('legacy.mjs'),file('selected.mjs'));
for (const name of ['legacy','selected','direct','aeneas']) {
  const api=await moduleAt(file(name+'.mjs'));
  assert.deepEqual(check(api,rows),expected);
  lateInvalid(api,name==='legacy'||name==='selected');
}
f.receipt.result=expected;
f.receipt.stricterLateRefusals=filtered?4:3;
f.receipt.refusals={export:2,proof:filtered?8:5,other:2,traversal:reject.length};
f.receipt.hashes=Object.fromEntries(['Pristine.llbc','Pristine.lean','Linked.llbc','Linked.lean',
  'AeneasLiveCopy.lean',filtered?'SelectionProof.lean':'SnapshotProof.lean','Bytes.lean','unit.json','header.json','selection.json',
  'rows.stdout','scalar.mjs','bindings.json','selected.json','llbc.json','empty.json',
  ...['legacy','selected','direct','aeneas'].flatMap(n=>[n+'.mjs',n+'.d.mts'])].map(n=>[n,hash(file(n))]));
f.receipt.complete=true;
f.save();
console.log('Aeneas live copy',crate,expected,f.receipt.refusals);
