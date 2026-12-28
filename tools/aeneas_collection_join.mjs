// Joined unit checks share the generated Lean module and its compiled
// dependencies. The child still has its own certificate and exact bytes.
import {legacyReference} from './aeneas_legacy_reference.mjs';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {copyFileSync,mkdirSync} from 'node:fs';
import {join} from 'node:path';
import {falseClaim} from './aeneas_certificate.mjs';
import {actionCertificate} from './aeneas_collection_source.mjs';
import {updates} from './aeneas_collection_writes.mjs';
import {projections} from './aeneas_collection_views.mjs';
import {changeSource,state} from './aeneas_collection_restore.mjs';
import * as model from './aeneas_collection_model_cases.mjs';
import * as views from './aeneas_collection_view_cases.mjs';
import * as writes from './aeneas_collection_write_cases.mjs';
import {verifyCollectionLedger} from './aeneas_collection_ledger.mjs';
import {absent,hash,matchPair,moduleAt,pair,read,refusal,save} from './cli_parity/checks.mjs';

export async function joined({f,out,bin,codec,program,artifacts,header,driver},group) {
  const suite={model,views,writes}[group];
  const readers=suite!==writes,restore=suite===model;
  const dir=join(out,group);
  mkdirSync(dir);
  const file=n=>join(dir,n);
  const {module}=program;
  const source=artifacts.lean_module;
  const prefix=codec?'todo.':'';
  const p=structuredClone(program);
  p.writes=updates(source,p,writes.names.slice(1).map(n=>prefix+n));
  if(readers)p.reads=projections(source,p,views.names.slice(4).map(n=>prefix+n));
  if(restore)p.restore=state(source,p,[prefix+model.names[0],prefix+model.names.at(-1)]);
  const {data,proof,names}=actionCertificate(p,header);
  const unit=save(file('unit.json'),JSON.stringify(data));
  const cert=save(file('Certificate.lean'),proof);
  const start=f.receipt.commands.length;
  const kernel=(label,path)=>f.invoke(group+'-'+label,'lean',[...f.kernel,path]);
  const ok=kernel('positive',cert);
  verifyCollectionLedger(ok, module, names);
  const wrong=structuredClone(p);
  if(restore)wrong.restore.counter++;
  else if(readers)wrong.reads[0][1].select.cases[1][2]='flag';
  else wrong.writes[0][1].edit.remove=p.arms[1][2].search.callee;
  const expectedClaim=restore?'empty_eq':readers?'select_body':'source_eq1';
  const bad=actionCertificate(wrong,header);
  const other=file('wrong');
  mkdirSync(other);
  save(join(other,'unit.json'),JSON.stringify(bad.data));
  const path=save(join(other,'Wrong.lean'),bad.proof);
  const result=kernel('wrong',path);
  falseClaim(result,group+' inconsistent branch',path,expectedClaim);
  assert.deepEqual([...result.stdout.matchAll(/^'CollectionWitness\.(\w+)' depends on axioms: \[([^\]]*sorryAx[^\]]*)\]/gm)]
    .map(m=>m[1]),[expectedClaim]);
  assert.match(result.stdout,/^'CollectionWitness\.json_matches' depends on axioms: \[[^\]]+\]$/m);
  const mutations=restore?[
    ['ordering','restore_body','prev < t.','prev != t.'],
    ['id','restore_body','i + 1#u32','i + 2#u32'],
    ['zero','restore_eq','= 0#u32 then','= 1#u32 then'],
  ]:readers?[
    ['active','select_body','then ok a else a + 1#u32','then ok a else a + 2#u32'],
    ['version','version_eq','ok 1#u32','ok 2#u32'],
    ['advance','map_body','i + 1#u32','i + 2#u32'],
  ]:[
    ['increment','clear_body','},true,i))'],
    ['write','assign_body','ok (true,b)'],
    ['title','edit_body','ok (done (true, rows, m.'],
  ];
  for(const [label,key,marker,alternative] of mutations) {
    const from=proof.indexOf('theorem '+key+' '), to=proof.indexOf('#print axioms '+key,from);
    assert(from>0 && to>from);
    const body=proof.slice(from,to);
    assert.equal(body.split(marker).length,2);
    const changed=body.replace(marker,alternative??marker.replace('true','false'));
    const mutant=save(file(label+'.lean'),proof.slice(0,from)+changed+proof.slice(to));
    falseClaim(kernel(label,mutant),label,mutant,key);
  }

  const roots=[p.root,...p.writes.map(([n])=>n),...(p.reads??[]).map(([n])=>n)];
  if(restore){roots.unshift(p.restore.empty);roots.push(p.restore.load);}
  const selection={roots,
    exports:suite.names.map((name,i)=>({name,function:i})),boundary:'checked_rust_scalars',source_artifacts:artifacts};
  const manifest=save(file('manifest.json'),selection);
  const bindings=save(file('bindings.json'),{export_only:suite.names,owned_collections:true});
  const compiler=join(bin,'scalar-unit-emit'),mode='--collection-actions';
  const changes=restore?{
    counter:d=>d.restore.counter++,
    role:d=>d.restore.version=d.root,
    tag:d=>d.restore.initial[1]++,
    filter:d=>d.restore.initial[0]=d.receiver[0],
    constructor:d=>d.restore.initial[2]+='Other',
    selector:d=>d.restore.initial=d.reads[0][1].select.cases[1].slice(0,2)
      .toSpliced(0,0,d.restore.initial[0]),
    fields:d=>d.reads[1][1].map.fields.reverse(),
    saved:d=>d.reads[1][1].map.element=d.row,
    repeat:d=>d.restore.counter=0,
    constant:d=>d.restore.version=d.restore.empty,
  }:readers?{
    test:d=>d.reads[0][1].select.cases[1][2]='flag',
    duplicate:d=>d.reads[0][1].select.cases[2]=d.reads[0][1].select.cases[0],
    helper:d=>d.reads[0][1].select.copy=d.root,
    filter:d=>d.reads[0][1].select.field=1,
    output:d=>d.reads[0][1].select.output[1].reverse(),
    version:d=>d.reads[1][1].map.version[1]++,
    cursor:d=>d.reads[1][1].map.counter=2,
    element:d=>d.reads[1][1].map.element=d.row,
    mapping:d=>d.reads[1][1].map.fields.reverse(),
    swapped:d=>d.reads.reverse(),
  }:{
    empty:d=>d.writes[0][1].edit.remove=wrong.writes[0][1].edit.remove,
    worker:d=>d.writes[0][1].edit.worker=program.root,
    key:d=>d.writes[0][1].edit.key=1,
    title:d=>d.writes[0][1].edit.text=0,
    conditional:d=>d.writes[1][1].assign_if_different.flag=0,
    clear:d=>d.writes[2][1].retain_false.vector=1,
    skipped:d=>d.writes.pop(),swapped:d=>d.writes.reverse(),
    nominal:d=>d.writes[0][0]=d.writes[0][0].replace(module,module+'Other'),
    order:d=>[d.writes[1][1],d.writes[2][1]]=[d.writes[2][1],d.writes[1][1]],
  };
  for(const [id,apply] of Object.entries(changes)) {
    const changed=structuredClone(data);
    apply(changed.program);
    const bad=save(file(id+'.json'),changed),js=file(id+'.mjs');
    absent(pair(js));
    const result=f.invoke(group+'-'+id,compiler,['aeneas',bad,manifest,js,mode]);
    refusal(result,id,'scalar unit refused: functional collection dispatch disagrees with the live source',pair(js));
  }
  let refusals=Object.keys(changes).length;
  const variants=[];
  if(restore)for(const which of ['seed',0,1,2,'step']){
    const label='source-'+which;
    const candidate=structuredClone(data), spec=structuredClone(selection);
    const role=which==='seed'?p.restore.empty:p.restore.load;
    const llbc=changeSource(artifacts.llbc,role,which);
    spec.source_artifacts.llbc=llbc;
    candidate.source_target.llbc_sha256=createHash('sha256').update(llbc).digest('hex');
    candidate.source_target.llbc_bytes=Buffer.byteLength(llbc);
    const bad=save(file(label+'.json'),candidate),js=file(label+'.mjs');
    const changed=save(file(label+'-manifest.json'),spec);
    variants.push(label+'.json',label+'-manifest.json');
    absent(pair(js));
    const result=f.invoke(group+'-'+label,compiler,['aeneas',bad,changed,js,mode]);
    refusal(result,label,'scalar unit refused: functional collection dispatch disagrees with the live source',pair(js));
    refusals++;
  }
  const full=file(module+'.llbc');
  copyFileSync(join(out,module+'.llbc'),full);
  copyFileSync(join(out,'scalar.mjs'),file('scalar.mjs'));
  const rows=f.run(group+'-rows',join(out,'native'),[readers?group:'updates']);
  save(file('rows.stdout'),rows);
  const js=file('aeneas.mjs'),repeat=file('repeat.mjs'),legacy=file('legacy.mjs');
  for(const dest of [js,repeat]){
    absent(pair(dest));
    f.run(group+(dest===js?'-emit':'-again'),compiler,['aeneas',unit,manifest,dest,mode]);
  }
  matchPair(js,repeat);
  f.run(group+'-legacy',legacyReference(bin),[full,legacy,bindings]);
  for (const path of [js,legacy]) assert.deepEqual(suite.check(await moduleAt(path),rows),suite.expected);
  assert.equal(read(unit),JSON.stringify(data));
  assert.equal(read(cert),proof);
  assert.equal(read(full),artifacts.llbc);
  const hashes=Object.fromEntries([module+'.llbc','unit.json','Certificate.lean','manifest.json','bindings.json',
    'legacy.mjs','legacy.d.mts','aeneas.mjs','aeneas.d.mts','rows.stdout','scalar.mjs','wrong/unit.json',
    'wrong/Wrong.lean',...variants,...mutations.map(([label])=>label+'.lean')].map(n=>[n,hash(file(n))]));
  save(file('report.json'),{complete:true,result:suite.expected,driver:hash(driver),hashes,claims:names,
    refusals,commands:f.receipt.commands.slice(start)});
  console.log('Joined',group,module,suite.expected,refusals,'refusals');
}
