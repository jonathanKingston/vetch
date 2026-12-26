// The success-state pair and the Charon effect schedule are independent
// requirements. A private product by itself cannot supply a public setter.
import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {mkdirSync,copyFileSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {pairRoles,checkPair} from './aeneas_pair_checks.mjs';
import {requireAeneasExporterRejection} from './lean_rejection.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {falseClaim,mutateProgramCertificate,withoutSourceProofs} from './aeneas_certificate.mjs';
import {replaceUnique} from './record_rejection_checks.mjs';
import {absent,Contracts,hash,load,matchPair,moduleAt,pair,read,refusal,root,run,save,success} from './cli_parity/checks.mjs';

const [bundle,bin,out,scalar]=process.argv.slice(2).map(s=>resolve(s));
assert.equal(process.argv.length,6);
mkdirSync(out);
const file=name=>join(out,name);
const source='tools/aeneas_pair_fixture.rs',mode='--live-pair-updates';
const rust={RUSTUP_TOOLCHAIN:read(join(root,'rust-toolchain.toml')).match(/channel = "([^"]+)"/)[1]};
const opts=['--edition=2024','-C','overflow-checks=on'];
const kernel=['-j1','-M4096','-DElab.async=false','-DwarningAsError=true','--root='+out];
const env={LEAN_PATH:out+':'+process.env.LEAN_PATH};
const llbc=file('Updates.llbc'),lean=file('Updates.lean');
success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',
  '--dest-file='+llbc,'--','--crate-type=lib','--out-dir='+out,...opts,source],rust),'pair Charon');
success(run(join(bundle,'aeneas'),['-backend','lean',llbc,'-dest',out,'-namespace','Mutable'],rust),'pair Aeneas');
success(run('lean',[...kernel,'-o',file('Updates.olean'),lean],env),'pair source');
const width=save(file('Width.lean'),'def main : IO Unit := IO.println System.Platform.numBits\n');
const bits=Number(success(run('lean',[...kernel,'--run',width],env),'target width').trim());
const t=load(llbc).translated.target_information;
assert.equal(bits,64);
assert.equal(t.length,1);
assert.equal(t[0].value.target_pointer_size,8);
const header={version:1,module_name:'Updates',target_key:t[0].key,pointer_bytes:8,lean_pointer_bits:bits,
  llbc_sha256:hash(llbc),llbc_bytes:Buffer.byteLength(read(llbc)),lean_sha256:hash(lean),lean_bytes:Buffer.byteLength(read(lean))};
const target=save(file('header.json'),header);
const names=pairRoles.map(r=>r.name);
const bindings=save(file('bindings.json'),{owned_collections:true,export_only:names});
const legacy=file('legacy.mjs');
copyFileSync(scalar,file('scalar.mjs'));
success(run(legacyReference(bin),[llbc,legacy,bindings],{PATH:''}),'original emission');
const native=file('native');
success(run('rustc',[...opts,'--cfg','native_oracle',source,'-o',native],rust),'pair native compilation');
const rows=success(run(native,[]),'native pair states').trim().split('\n').map(s=>JSON.parse(s));
assert.deepEqual([0,1].map(id=>rows.filter(r=>r[0]===id).length),[9,81]);
save(file('native.json'),rows);
const contracts=new Contracts(out);
const before=await contracts.surface(legacy,names);
const original=await moduleAt(legacy);
const report={revision:success(run('git',['rev-parse','HEAD']),'revision').trim(),source:hash(source),
  native:rows.length,checks:{},inputs:{},refused:[]};
function prove(path,portion='whole'){
  const checked=run('lean',[...kernel,path],env);
  if(checked.status!==0)success(checked,path);
  const ledger=requireClosedCompletion(checked,read(path),path,1,portion);
  for(const [,axioms] of ledger.matchAll(/depends on axioms: \[([^\]]*)\]/g))
    assert(axioms.split(',').every(a=>['propext','Classical.choice','Quot.sound'].includes(a.trim())),path);
  save(path+'.log',ledger);
}
const written=['Updates.llbc','Updates.lean','scalar.mjs','native.json','bindings.json','legacy.mjs','legacy.d.mts'];
for(const role of pairRoles){
  const {name,steps,reset}=role,roots=['Mutable.'+name];
  mkdirSync(file(name));
  const path=k=>join(out,name,k);
  const spec={roots,exports:[{name,function:0}],boundary:'checked_rust_scalars',
    source_artifacts:{module_name:'Updates',llbc:read(llbc),lean_module:read(lean)}};
  const selection=save(path('selection.json'),spec);
  const exportAs=(document,proof,flags)=>run('lean',['-j1','-DwarningAsError=true','--run',
    'proof/RunAeneasScalar.lean','Updates',roots[0],path(document),path(proof),document,
    '--closed-calls','--source-target64',target,llbc,lean,...flags],env);
  const ordinary=exportAs('ordinary.json','Ordinary.lean',[]);
  requireAeneasExporterRejection(ordinary,name+' plain product',{kind:'public-product-signature'});
  absent([path('ordinary.json'),path('Ordinary.lean')]);
  save(path('ordinary.log'),ordinary.stderr);
  report.refused.push(name+'/ordinary-export');
  success(exportAs('private.json','Private.lean',['--private-product-results']),name+' private export');
  prove(path('Private.lean'));
  success(exportAs('unit.json','Artifact.lean',[mode]),name+' live export');
  const cert=path('Artifact.lean'),document=path('unit.json');
  prove(cert);
  const code=read(cert),unit=load(document).live_aeneas_pair;
  assert.deepEqual(unit,load(path('private.json')).private_aeneas_result);
  assert.deepEqual(unit.source_target,header);
  assert.deepEqual(unit.functions.map(f=>f.name),roots);
  const emit=(doc,s,dest,flags=[mode])=>run(join(bin,'scalar-unit-emit'),['aeneas',doc,s,dest,...flags],{PATH:''});
  const js=path('aeneas.mjs');
  for(const dest of [js,path('repeat.mjs')]){
    absent(pair(dest));
    success(emit(document,selection,dest),name+' live emission');
  }
  matchPair(js,path('repeat.mjs'));
  contracts.compare(before,await contracts.surface(js,[name]),{[name]:name});
  const api=await moduleAt(js);
  report.checks[name]=checkPair(role,original,api);
  for(const impl of [original,api])for(const [op,a,b,x,y] of rows){
    if(op===0&&steps){
      const cell={value:a};
      if(b===null)assert.throws(()=>impl.advance(cell),{name:'Error',message:'Rust panic'});
      else assert.equal(impl.advance(cell),b);
      assert.equal(cell.value,x);
    }else if(op===1&&!steps){
      const dst={amount:a},src={amount:b};
      assert.equal(impl.transfer(dst,src),undefined);
      assert.deepEqual([dst.amount,src.amount],[x,y]);
    }
  }
  for(const item of ['unit.json','Artifact.lean','private.json','Private.lean','aeneas.mjs','aeneas.d.mts'])
    written.push(name+'/'+item);

  // Change the actual literal in both the IR and every byte witness.
  // A coherent byte proof alone must not justify the wrong Rust function.
  const old=steps?steps[0]:reset,next=old+1;
  const literal=n=>'.literal ⟨'+n+', by decide⟩',encoded=n=>JSON.stringify(['literal',n]);
  const changed=mutateProgramCertificate(code,0,literal(old),literal(next),encoded(old),encoded(next));
  const altered=join(out,name,'altered');
  mkdirSync(altered);
  const wrongBytes=save(join(altered,'unit.json'),replaceUnique(read(document),encoded(old),encoded(next),'pair operand'));
  prove(save(join(altered,'Bytes.lean'),withoutSourceProofs(changed)),'callee-only');
  for(const [kind,body,claim] of [['Source',changed,'source_eq0'],['Stale',code,'json_matches']]){
    const f=save(join(altered,kind+'.lean'),body),check=run('lean',[...kernel,f],env);
    save(f+'.log',(check.stdout??'')+(check.stderr??''));
    falseClaim(check,name+'/'+kind,f,claim);
    report.refused.push(name+'/'+kind);
  }
  const shape='expected an exact single-field state pair';
  const bodyError='expected a transfer with reset or two checked writes and a return';
  const signature='expected a closed scalar field update';
  const binding='Aeneas source artifact byte binding mismatch';
  function refuse(tag,reason,doc,sel=selection,flags){
    const dest=path(tag+'.mjs');
    absent(pair(dest));
    refusal(emit(doc,sel,dest,flags),name+'/'+tag,'scalar unit refused: '+reason,pair(dest));
    report.refused.push(name+'/'+tag);
  }
  function change(tag,reason,mutate){
    const [u,s]=[structuredClone(unit),structuredClone(spec)];
    mutate(u,s);
    assert.notDeepEqual([u,s],[unit,spec]);
    const altered=save(path(tag+'.json'),{live_aeneas_pair:u});
    refuse(tag,reason,altered,save(path(tag+'-selection.json'),s));
  }
  function forge(tag,reason,mutate){
    change(tag,reason,(u,s)=>{
      const source=JSON.parse(s.source_artifacts.llbc);
      const f=llbcDecls(source.translated.fun_decls).find(d=>d?.item_meta.name.Untagged.elem.Ident?.[0]===name);
      mutate(f,f.body.Structured.body.statements);
      const bytes=JSON.stringify(source);
      s.source_artifacts.llbc=bytes;
      u.source_target.llbc_sha256=createHash('sha256').update(bytes).digest('hex');
      u.source_target.llbc_bytes=Buffer.byteLength(bytes);
    });
  }
  const other="Aeneas scalar JSON: unknown field `live_aeneas_pair`, expected one of `version`, `functions`, `records`, `enums`, `hosts`, `source_target` at line 1 column 19";
  refuse('ordinary-emitter',other,document,selection,[]);
  refuse('record-emitter',other,document,selection,['--live-record-updates']);
  refuse('private',shape,path('private.json'));
  refuse('wrong-literal',steps?'state pair disagrees with the Rust checked writes or final load':
    'transfer disagrees with the Rust load, store or reset',wrongBytes);
  change('wrong-boundary','state pairs require a scalar boundary',(_,s)=>s.boundary='checked_rust_text');
  change('unbound','pointer-aware Aeneas requires source_artifacts',(_,s)=>delete s.source_artifacts);
  change('changed-source',binding,(_,s)=>s.source_artifacts.lean_module+=' ');
  change('changed-llbc',binding,(_,s)=>s.source_artifacts.llbc+=' ');
  change('wrong-width','Aeneas pointer admission requires explicit matching 64-bit source and Lean widths',u=>u.source_target.lean_pointer_bits=32);
  change('wrong-root','expected a unique mutable product in the selected extraction namespace',(_,s)=>s.roots[0]='Mutable.other');
  change('wrong-field','functional product does not match the original Rust record',u=>u.records[0].fields[0].name='other');
  change('wrong-tuple',shape,u=>u.records[1].name='Mutable.Struct');
  change('wrong-order',shape,u=>u.records[1].fields.reverse());
  change('wrong-record',shape,u=>u.records[1].fields[1].ty.record=1);
  change('wrong-return',bodyError,u=>{
    const body=u.functions[0].body;
    if(steps)body[3][3][1][2][0]=['local',0];
    else body[1][2][0]=['param',0];
  });
  forge('shared-borrow',signature,f=>f.signature.inputs[0].Untagged.Ref[2]='Shared');
  forge('changed-binder',signature,f=>f.generics.regions[0].late_bound=false);
  forge('extern','standalone updates require an unhosted source',f=>f.item_meta.is_extern=true);
  if(steps){
    change('stale-write',bodyError,u=>u.functions[0].body[3][3][1][2][1][2][0]=['local',0]);
    forge('no-final-load','invalid word update storage or value',(_,s)=>s.splice(7,1));
  }else{
    forge('shared-source',signature,f=>f.signature.inputs[1].Untagged.Ref[2]='Shared');
    forge('no-reset',signature,(_,s)=>s.splice(5,1));
  }
}
contracts.check();
for(const name of written)report.inputs[name]=hash(file(name));
report.complete=true;
save(file('report.json'),report);
console.log('Live state pairs with checked sources, bytes and strict TS',report.native,report.refused.length,report.checks);
