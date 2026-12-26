// Aeneas keeps the Option private. Only the selected, newly allocated
// record crosses the public scalar boundary.
import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import {mkdirSync,copyFileSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {target64} from './aeneas_target64_fixture.mjs';
import {checkFreshRecord} from './aeneas_fresh_record_checks.mjs';
import {falseClaim,mutateProgramCertificate} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {replaceUnique} from './record_rejection_checks.mjs';
import {Contracts,absent,hash,load,matchPair,moduleAt,pair,read,refusal,root,save} from './cli_parity/checks.mjs';

assert.equal(process.argv.length,7);
const [stage,bundle,bin,compact,out]=process.argv.slice(2).map(v=>resolve(v));
mkdirSync(out);
const file=n=>join(out,n);
const f=functionalFixture({root,stage,bundle,out,lean:'lean',integrated:true});
const module='MovedSlots',namespace='MoveSource',mode='--fresh-records';
const roots=[namespace+'.select'];
f.receipt.extraction=f.extract(module,namespace,join(root,'tools/llbc_moved_slots_fixture.rs'),false,'llbc_moved_slots_fixture');
const {artifacts,header,llbc,flags}=target64(f,file,module);
const args=(stem,options,names=roots)=>f.exportArgs(module,names,stem,options);
const shape='expected a fresh record with one word vector and a private record option';
for (const [key,options,selected,expected] of [
  ['unflagged',[],roots,'unsupported option payload type'],
  ['helper',[...flags,mode],[namespace+'.increment'],shape],
]) {
  f.refused(f.invoke(key,'lean',args(key,options,selected)),expected,'uncaught exception: ',key,['.json','.lean']);
}
f.run('export','lean',args('unit',[...flags,mode]));
const doc=file('unit.json'),cert=file('unit.lean'),text=read(cert);
const raw=load(doc),unit=raw.fresh_aeneas_record;
assert.deepEqual(Object.keys(raw),['fresh_aeneas_record']);
assert.deepEqual(unit.source_target,header);
assert.deepEqual(unit.functions.map(d=>d.name),['select','open','increment','with_count','fresh'].map(n=>namespace+'.'+n));
const kernel=(key,path)=>f.invoke(key,'lean',[...f.kernel,path]);
const positive=kernel('positive',cert);
requireClosedCompletion(positive,text,'fresh record',5);
const ledgers=[...positive.stdout.matchAll(/'AeneasCallsArtifact\.(\w+)' depends on axioms: \[([^\]]+)\]/g)];
assert.equal(ledgers.length,12);
assert.equal(ledgers[0][1],'optional_record_match0');
for (const [,key,list] of ledgers)
  assert.deepEqual(list.split(/,\s*/).sort(),['Classical.choice','Quot.sound','propext'],key);

// A changed checked addition and the matching byte proof can agree.
// Their agreement must still leave the Rust fallback equation false.
const wrong=file('wrong');
mkdirSync(wrong);
const altered=structuredClone(raw);
const one=altered.fresh_aeneas_record.functions[2].body[2][2];
assert.deepEqual(one,['literal',1]);
one[1]=2;
save(join(wrong,'unit.json'),JSON.stringify(altered));
const forged=mutateProgramCertificate(text,2,'.literal ⟨1,','.literal ⟨2,','["literal",1]','["literal",2]');
const coherent=forged.replace(/^theorem source_eq2\b[\s\S]*?^#print axioms source_eq2\n/m,'');
requireClosedCompletion(kernel('coherent',save(join(wrong,'Coherent.lean'),coherent)),coherent,
  'changed count',5,{kind:'source-excluded',index:2});
for (const [key,source,claim] of [['ChangedCount',forged,'source_eq2'],['Stale',text,'json_matches']]) {
  const path=save(join(wrong,key+'.lean'),source);
  falseClaim(kernel(key,path),key,path,claim);
}
const badCall=replaceUnique(text,'calls "MoveSource.increment" [Value.uint p0] = (do return',
  'calls "MoveSource.increment" [Value.uint 0#u32] = (do return','changed callee parameter');
const callee=save(file('Mismatch.lean'),badCall);
falseClaim(kernel('Mismatch',callee),'Mismatch',callee,'callee_eq2');

const scalar={roots:['select'],exports:[{name:'select',function:0}],boundary:'checked_rust_scalars'};
const selection={...scalar,roots,source_artifacts:artifacts};
const spec=save(file('selection.json'),selection),plain=save(file('llbc.json'),scalar);
const emit=join(bin,'scalar-unit-emit');
const signature='fresh record does not match the bound Rust declarations';
function reject(key,input,expected,manifest=spec,options=[mode]) {
  const js=file(key+'.mjs');
  absent(pair(js));
  refusal(f.invoke(key,emit,['aeneas',input,manifest,js,...options]),key,'scalar unit refused: '+expected,pair(js));
}
reject('ordinary',doc,'Aeneas scalar JSON: unknown field `fresh_aeneas_record`, expected one of `version`, `functions`, `records`, `enums`, `hosts`, `source_target` at line 1 column 22',spec,[]);
reject('bare',save(file('bare.json'),unit),shape);
reject('private',save(file('private.json'),{private_aeneas_result:unit}),shape);
reject('width',doc,'Aeneas source artifact byte binding mismatch',save(file('stale.json'),
  {...selection,source_artifacts:{...artifacts,lean_module:artifacts.lean_module+' '}}));
reject('absent',doc,'fresh records require source_artifacts',save(file('absent.json'),{...scalar,roots}));
reject('boundary',doc,'fresh records require one checked scalar export',save(file('text.json'),
  {...selection,boundary:'checked_rust_text'}));
for (const [key,reason,edit] of [
  ['optional-root',shape,d=>d.functions[0].result={optional_record:0}],
  ['second-vector',shape,d=>d.records[0].fields[0].ty={vector:'u32'}],
  ['shared-input',shape,d=>d.functions[0].parameters[1]={record:0}],
  ['other-name',signature,d=>d.records[0].name='MoveSource.Counter'],
  ['reversed-layout',signature,d=>d.records[0].fields.reverse()],
  ['other-signature',signature,d=>d.functions[0].parameters.reverse()],
  ['wrong-helper',signature,d=>d.functions[1].name='Foreign.open'],
  ['wrong-payload','functional optional record layout mismatch',d=>d.functions[0].body[3][2][1].item='bool'],
  ['wrong-identity','functional optional record layout mismatch',d=>d.functions[0].body[3][1]=1],
  ['missing-helper','missing functional root/callee',d=>d.functions.pop()],
  ['unreachable',shape,d=>d.functions[0].body[3][5]=['call','MoveSource.with_count',[['param',1]]]],
  ['extra-write',shape,d=>d.functions[4].body=['vector_append','u32',['vector_empty','u32'],['literal',0]]],
]) {
  const copy=structuredClone(raw);
  edit(copy.fresh_aeneas_record);
  reject(key,save(file(key+'.json'),copy),reason);
}
// A coherent digest cannot authorize a private function as the public root.
const rust=load(llbc);
const sourceFn=llbcDecls(rust.translated.fun_decls).find(fn=>fn?.item_meta.name.Untagged.elem?.Ident?.[0]==='select');
assert.equal(sourceFn.item_meta.attr_info.public,true);
sourceFn.item_meta.attr_info.public=false;
const replacement=save(file('altered.llbc'),rust);
const forgedUnit=structuredClone(raw);
Object.assign(forgedUnit.fresh_aeneas_record.source_target,{
  llbc_sha256:hash(replacement),llbc_bytes:Buffer.byteLength(read(replacement)),
});
reject('nonpublic',save(file('hidden.json'),forgedUnit),signature,save(file('forged.json'),
  {...selection,source_artifacts:{...artifacts,llbc:read(replacement)}}));

const inputs=[0,1,2,17,0x7fffffff,0x80000000,0xfffffffe,0xffffffff].flatMap(n=>[[true,n],[false,n]]);
const expected=inputs.map(([saved,n])=>!saved && n===0xffffffff?'panic':{count:saved?n:n+1,items:[]});
const native=file('native');
f.run('native-build','rustc',['--edition=2024','-C','overflow-checks=on',join(root,'tools/llbc_moved_slots_native.rs'),'-o',native],undefined,root);
const check=join(bin,'scalar-unit-check');
for (const [key,cmd,argv] of [
  ['native',native,[]],['llbc-core',check,['llbc',llbc,plain]],['aeneas-core',check,[mode,'aeneas',doc,spec]],
]) {
  const lines=inputs.map(([b,n])=>key==='native'?Number(b)+' '+n:'0 '+b+' '+n);
  const reply=f.run(key,cmd,argv,lines.join('\n')+'\n');
  assert.deepEqual(reply.trim().split('\n').map(row=>row==='panic'?row:JSON.parse(row)),expected,key);
}
// The existing emitter imports the checked scalar runtime for the fallback.
copyFileSync(join(stage,'dist/scalar.mjs'),file('scalar.mjs'));
const contracts=new Contracts(out), hashes={unit:hash(doc),certificate:hash(cert)};
let baseline;
for (const name of ['legacy','selected','llbc','ordinary','compact']) {
  const js=file(name+'.mjs');
  if (name==='legacy'||name==='selected') {
    const config={owned_collections:true};
    if (name==='selected') config.export_only=['select'];
    f.run('emit-'+name,legacyReference(bin),[llbc,js,save(file(name+'-bindings.json'),config)]);
  } else if (name==='llbc') f.run('emit-llbc',emit,['llbc',llbc,plain,js]);
  else {
    const repeat=file(name+'-repeat.mjs');
    for (const path of [js,repeat]) {
      absent(pair(path));
      f.run('emit-'+path.split('/').at(-1),name==='compact'?compact:emit,['aeneas',doc,spec,path,mode]);
    }
    matchPair(js,repeat);
  }
  const surface=await contracts.surface(js,['select']);
  if (baseline) contracts.compare(baseline,surface,{select:'select'});
  else baseline=surface;
  const {select}=await moduleAt(js);
  for (const [i,input] of inputs.entries()) {
    if (expected[i]==='panic') assert.throws(()=>select(...input),{name:'Error',message:'Rust panic'});
    else assert.deepEqual(select(...input),expected[i]);
  }
  assert.deepEqual(checkFreshRecord(select),{returned:13,panics:1,invalid:30});
  hashes[name]=pair(js).map(hash);
}
contracts.check();
f.receipt.hashes=hashes;
f.receipt.complete=true;
f.save();
console.log('Aeneas fresh record matched native, both Core paths and both original selections, including lazy overflow and fresh arrays.');
