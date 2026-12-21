// The same unhosted public function in the plain model and larger codec crate.
import {legacyReference} from './aeneas_legacy_reference.mjs';
import assert from 'node:assert/strict';
import {copyFileSync,mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {joined} from './aeneas_collection_join.mjs';
import {actionCertificate,actions} from './aeneas_collection_source.mjs';
import {check,expected} from './aeneas_collection_cases.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {target64} from './aeneas_target64_fixture.mjs';
import {falseClaim} from './aeneas_certificate.mjs';
import {requireLeanSuccess} from './lean_rejection.mjs';
import {absent,hash,load,matchPair,moduleAt,pair,read,refusal,root,save} from './cli_parity/checks.mjs';

assert.equal(process.argv.length,7);
const [stage,bundle,bin,base,runtime]=process.argv.slice(2).map(s=>resolve(s));
for (const codec of [false,true]) {
  const module=codec?'TodoMvcModel':'Action';
  const entry=codec?'todo.dispatch':'dispatch';
  const out=join(base,codec?'aeneas-codec-actions':'aeneas-collection-actions');
  mkdirSync(out);
  const file=n=>join(out,n);
  const f=functionalFixture({root,stage,bundle,out,integrated:true,lean:'lean'});
  const full=file(module+'.llbc'), lean=file(module+'.lean');
  if (codec) {
    // Only consume a completed, independently checked pattern specialization.
    const prior=name=>join(base,'aeneas-standalone-json',name);
    const receipt=load(prior('report.json'));
    assert.equal(receipt.complete,true);
    for (const name of ['Full.llbc','TodoDom.lean','Standalone.llbc','patterns.json'])
      assert.equal(hash(prior(name)),receipt.hashes[name]);
    copyFileSync(prior('Full.llbc'),full);
    copyFileSync(prior('TodoDom.lean'),lean);
  } else {
    f.run('charon',join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default',
      '--no-dedup-serialized-ast','--dest-file='+full,'--','--crate-type=lib','--crate-name=todo',
      '--edition=2024','--out-dir='+out,'-C','overflow-checks=on','src/todo.rs'],undefined,root);
    for (const label of ['first','second']) {
      const dir=file(label);
      mkdirSync(dir);
      const log=f.run(label,join(bundle,'aeneas'),['-backend','lean',full,'-namespace',module,
        '-dest',dir,'-no-progress-bar']);
      assert.doesNotMatch(log+read(file(label+'.stderr')),/partial file|ignoring the body|could not translate/i);
      const generated=join(dir,module+'.lean');
      if(label==='first') copyFileSync(generated,lean);
      else assert.equal(hash(lean),hash(generated));
    }
  }
  f.run('kernel','lean',[...f.kernel,'-o',file(module+'.olean'),lean]);
  const {artifacts,header}=target64(f,file,module);
  const program=actions(read(lean),module,entry);
  const {data,proof,names}=actionCertificate(program,header);
  const unit=save(file('unit.json'),JSON.stringify(data));
  const cert=save(file('Certificate.lean'),proof);
  const kernel=(label,path)=>f.invoke(label,'lean',[...f.kernel,path]);
  const ok=kernel('positive',cert);
  requireLeanSuccess(ok,module,"'CollectionWitness.json_matches' depends on axioms:");
  const ledger=[...ok.stdout.matchAll(/^'CollectionWitness\.(\w+)' depends on axioms: \[([^\]]*)\]/gm)];
  assert.deepEqual(ledger.map(m=>m[1]),names);
  const string=['core.str.Str.trim','core.str.Str.is_empty','alloc.string.String.Insts.CoreConvertFromShared0Str.from'];
  const remove=['alloc.vec.Vec.remove'];
  for (const [,name,list] of ledger) {
    const deps=list.split(/,\s*/).filter(x=>!['propext','Quot.sound','Classical.choice'].includes(x));
    const allowed=name==='source_eq0'?[...string,...remove]:name==='callee_eq0'?string:
      ['body_eq','loop_eq','worker_eq','callee_eq1','callee_eq2'].includes(name)?remove:[];
    assert.deepEqual(deps.sort(),allowed.map(x=>module+'.'+x).sort(),name);
  }

  // Mutate a callee and the exact encoding together, then check stale
  // serialization alone. Process failures must never satisfy these checks.
  const bad=structuredClone(program);
  bad.arms[1][2].search.remove=true;
  const forged=actionCertificate(bad,header), wrong=file('wrong');
  mkdirSync(wrong);
  save(join(wrong,'unit.json'),JSON.stringify(forged.data));
  for (const [label,body,claim] of [['Callee',forged.proof,'callee_eq1'],['Stale',proof,'json_matches']]) {
    const path=save(join(wrong,label+'.lean'),body);
    const failed=kernel(label,path);
    falseClaim(failed,label,path,claim);
    assert.deepEqual([...failed.stdout.matchAll(/^'CollectionWitness\.(\w+)' depends on axioms: \[([^\]]*sorryAx[^\]]*)\]/gm)].map(m=>m[1]),[claim]);
    if(label==='Callee')assert.match(failed.stdout,/^'CollectionWitness\.json_matches' depends on axioms: \[[^\]]+\]$/m);
  }
  // Swap two calls together with their wrapper definitions. Both wrappers
  // still agree with the source and the exact bytes check independently.
  const misrouted=structuredClone(program);
  const [first,second]=misrouted.arms.slice(1,3);
  [first[2],second[2]]=[second[2],first[2]];
  const altered=actionCertificate(misrouted,header), misroute=file('misroute');
  mkdirSync(misroute);
  save(join(misroute,'unit.json'),JSON.stringify(altered.data));
  const caller=save(join(misroute,'Caller.lean'),altered.proof);
  const failed=kernel('Caller',caller);
  falseClaim(failed,'wrong action target',caller,'source_eq0');
  assert.deepEqual([...failed.stdout.matchAll(/^'CollectionWitness\.(\w+)' depends on axioms: \[([^\]]*sorryAx[^\]]*)\]/gm)].map(m=>m[1]),['source_eq0']);
  assert.match(failed.stdout,/^'CollectionWitness\.json_matches' depends on axioms: \[[^\]]+\]$/m);
  const spec={roots:[program.root],exports:[{name:'dispatch',function:0}],
    boundary:'checked_rust_scalars',source_artifacts:artifacts};
  const manifest=save(file('manifest.json'),spec);
  const bindings=save(file('bindings.json'),{export_only:['dispatch'],owned_collections:true});
  const option='--collection-actions',compiler=join(bin,'scalar-unit-emit');
  const mismatch='functional collection dispatch disagrees with the live source';
  let refusals=0;
  function reject(label,mutate,why=mismatch) {
    const candidate=structuredClone(data), selected=structuredClone(spec);
    mutate(candidate.program,selected,candidate.source_target);
    const input=save(file(label+'.json'),candidate);
    const selection=save(file(label+'-manifest.json'),selected);
    const path=file(label+'.mjs');
    absent(pair(path));
    refusal(f.invoke(label,compiler,['aeneas',input,selection,path,option]),label,'scalar unit refused: '+why,pair(path));
    refusals++;
  }
  reject('flag',p=>p.arms[1][2].search.remove=true);
  reject('worker',p=>p.arms[2][2].search.worker=p.root);
  reject('forward',p=>p.arms[1][2].search.callee=p.arms[2][2].search.callee);
  reject('counter',p=>p.arms[0][2].append.counter=0);
  reject('capture',p=>p.arms[1][2].search.vector=1);
  reject('write',p=>p.arms[1][2].search.flag=2);
  reject('key',p=>p.arms[1][2].search.key=1);
  reject('missing',p=>p.arms.pop());
  reject('duplicate',p=>p.arms[2]=p.arms[1]);
  reject('selector',p=>p.arms[1][1]=p.arms[2][1]);
  reject('inner',p=>p.arms[3][2].set.variants[1][0]=2);
  reject('row',p=>p.row[0]=p.receiver[0]);
  reject('layout',p=>p.receiver[1].reverse());
  reject('export',(_,m)=>m.exports[0].name='edit');
  reject('source',(_,m)=>m.source_artifacts.lean_module+='\n','Aeneas source artifact byte binding mismatch');
  reject('receiver',(_,m)=>m.source_artifacts.llbc+=' ','Aeneas source artifact byte binding mismatch');
  reject('width',(_,m,h)=>h.pointer_bytes=4,
    'Aeneas pointer admission requires explicit matching 64-bit source and Lean widths');

  copyFileSync(runtime,file('scalar.mjs'));
  const driver=join(root,'tools/aeneas_collection_native.rs');
  f.run('rustc','rustc',['--edition=2024','-Dwarnings','-C','overflow-checks=on',driver,'-o',file('native')]);
  const rows=f.run('rows',file('native'),[]);
  const js=file('aeneas.mjs'), repeat=file('repeat.mjs'),legacy=file('legacy.mjs');
  for(const dest of [js,repeat]){
    absent(pair(dest));
    f.run(dest===js?'emit':'again',compiler,['aeneas',unit,manifest,dest,option]);
  }
  matchPair(js,repeat);
  f.run('legacy',legacyReference(bin),[full,legacy,bindings]);
  for (const path of [js,legacy]) assert.deepEqual(check(await moduleAt(path),rows),expected);
  assert.equal(read(unit),JSON.stringify(data));
  assert.equal(read(cert),proof);
  assert.equal(read(full),artifacts.llbc);
  assert.equal(read(lean),artifacts.lean_module);
  const group={f,out,bin,codec,program,artifacts,header,driver};
  for(const kind of ['writes','views','model'])await joined(group,kind);
  f.receipt.driver=hash(driver);
  f.receipt.result=expected;
  f.receipt.refusals=refusals;
  f.receipt.claims=names;
  f.receipt.hashes=Object.fromEntries([module+'.llbc',module+'.lean','unit.json','Certificate.lean',
    'manifest.json','bindings.json','legacy.mjs','legacy.d.mts','aeneas.mjs','aeneas.d.mts',
    'rows.stdout','scalar.mjs','wrong/unit.json','wrong/Callee.lean','wrong/Stale.lean',
    'misroute/unit.json','misroute/Caller.lean','writes/report.json','views/report.json','model/report.json'].map(n=>[n,hash(file(n))]));
  f.receipt.complete=true;
  f.save();
  console.log('Collection actions',module,expected,refusals,'refusals');
}
