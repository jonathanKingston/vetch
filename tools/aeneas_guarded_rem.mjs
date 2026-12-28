// The pinned IScalar.rem and Rust disagree at MIN % -1. Keep their
// equations separate and require an independent checked Charon witness.
import { llbcDecls } from './llbc.mjs';
import {replaySelection} from './aeneas_selection_replay.mjs';
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {target64} from './aeneas_target64_fixture.mjs';
import {checkRemainder,expected,inputs,minimum} from './aeneas_guarded_rem_checks.mjs';
import {requireKernelFalseClaim} from './lean_rejection.mjs';
import {falseClaim,mutateProgramCertificate} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {replaceUnique} from './record_rejection_checks.mjs';
import {Contracts,absent,hash,load,matchPair,moduleAt,pair,read,refusal,root,save} from './cli_parity/checks.mjs';

// Parse each complete shared file in the kernel. The changed guard must
// return a concrete wrong value, without relying on refusal or timeout.
async function sharedEdges(file,symbol,checked,guard) {
  const changed=replaceUnique(read(file('compact.mjs')),'=== -1','=== -3','signed remainder guard');
  const js=save(file('changed-guard.mjs'),changed);
  const rem=(await moduleAt(js))[symbol];
  assert(Object.is(rem(minimum,-1),0));
  if(checked) assert.equal(rem(minimum,-3),7);
  else assert.throws(()=>rem(minimum,-3),{name:'Error',message:'Rust panic'});

  const template=name=>read(join(root,'tools/direct_checks',name+'.lean.in'));
  const modules={Llbc:'llbc.mjs',Ordinary:'ordinary.mjs',Compact:'compact.mjs',Changed:'changed-guard.mjs'};
  const parsed=Object.entries(modules).map(([name,path])=>
    template('Parsed').replaceAll('@module@',name).replace('@filename@',path));
  const proof=read(join(root,'tools/signed_words/GuardedRem.lean.in')).replace('@quote@',template('Quote'))
    .replace('@parsed@',parsed.join('\n')).replaceAll('@symbol@',symbol)
    .replace('@guard@',guard).replaceAll('@failure@',checked?'.ok (.num 7)':'.error .thrown');
  const claims=[...Object.keys(modules).map(name=>name+'.parsed'),'sharedEdges','changedGuard'];
  return {proof,names:claims.map(name=>'RemEdges.'+name)};
}

const checked=process.argv[7]==='--checked-method';
const selected=process.argv[7]==='--selected-i32';
assert.equal(process.argv.length,checked||selected?8:7);
const symbol=checked?'checked_rem_i32':selected?'rem_i32':'mod_signed';
const [stage,bundle,bin,compact,out]=process.argv.slice(2,7).map(v=>resolve(v));
mkdirSync(out);
const file=n=>join(out,n);
const f=functionalFixture({root,stage,bundle,out,lean:'lean',integrated:true});
const module='SignedRem',namespace='RemSource',mode='--signed-remainder';
const roots=[namespace+'.'+symbol];
const inventory=read(join(root,'tools/cli_equivalence/inventory/isolated.jsonl')).trim().split('\n').map(JSON.parse);
const rows=inventory.filter(r=>r.name==='numbers_10');
assert.equal(rows.length,1);
const path=join(root,'tools/signed_float.rs');
const source=save(file('fixture.rs'),selected?read(path):checked?read(join(root,'tools/wrapping_checked.rs')):rows[0].rust);
if(selected){
  // Charon sees the real source file. The native harness imports an exact
  // copy of the same file as its fixture module, including the float siblings.
  assert.equal(hash(source),'4a2d4b596c09ec1ac8690f3b3eb6240ed88b59dddff2b1d96ee82c7094821788');
  assert.equal(hash(source),hash(path));
  f.receipt.extraction=f.extract(module,namespace,path,false,'signed_float',[symbol]);
  replaySelection(f, file, bundle, path, 'signed_float', namespace, [symbol], file(module+'.lean'));
}else{
  f.receipt.extraction=f.extract(module,namespace,source,false,checked?'wrapping_checked':rows[0].name);
}
const {artifacts,header,llbc,flags}=target64(f,file,module);
const args=(stem,options)=>f.exportArgs(module,roots,stem,options);
const shape='expected an ordered direct signed remainder';
f.refused(f.invoke('unflagged','lean',args('unflagged',[])),
  'unsupported or erased nominal functional type: Aeneas.Std.I32','uncaught exception: ','unflagged',['.json','.lean']);
f.run('export','lean',args('unit',[...flags,mode]));
const doc=file('unit.json'),cert=file('unit.lean'),text=read(cert);
const raw=load(doc);
const operation=body=>checked?body[2]:body;
const direct=['signed_rem',['param',0],['param',1]];
const optional=['bind',{option:'i32'},['try_signed_rem',['param',0],['param',1]],
  ['match_option',['local',0],['ret',['signed_literal',7]],['ret',['local',1]]]];
assert.deepEqual(raw,{guarded_signed_rem:{source_target:header,version:1,functions:[
  {name:roots[0],parameters:['i32','i32'],result:'i32',body:checked?optional:direct},
]}});
const kernel=(key,path)=>f.invoke(key,'lean',[...f.kernel,path]);
const positive=kernel('positive',cert);
requireClosedCompletion(positive,text,'signed remainder',1);
const ledgers=[...positive.stdout.matchAll(/'AeneasCallsArtifact\.(\w+)' depends on axioms: \[([^\]]+)\]/g)];
assert.deepEqual(ledgers.map(m=>m[1]),['callee_eq0','source_eq0','checked_eq0','json_matches']);
for (const [,key,list] of ledgers)
  assert.deepEqual(list.split(/,\s*/).sort(),['Classical.choice','Quot.sound','propext'],key);

// A coherent byte witness cannot justify reusing the dividend as divisor.
// Remove the downstream guard theorem to isolate the false source claim.
const wrong=file('wrong');
mkdirSync(wrong);
const altered=structuredClone(raw);
operation(altered.guarded_signed_rem.functions[0].body)[2][1]=0;
save(join(wrong,'unit.json'),JSON.stringify(altered));
const forged=mutateProgramCertificate(text,0,'.param 1','.param 0','["param",1]','["param",0]')
  .replace(/^theorem checked_eq0\b[\s\S]*?^#print axioms checked_eq0\n/m,'');
const coherent=forged.replace(/^theorem source_eq0\b[\s\S]*?^#print axioms source_eq0\n/m,'');
requireClosedCompletion(kernel('coherent',save(join(wrong,'Coherent.lean'),coherent)),coherent,
  'changed divisor',1,{kind:'source-excluded',index:0});
const badCall=replaceUnique(text,'calls "RemSource.'+symbol+'" [Value.signed p0,Value.signed p1] = (do return',
  'calls "RemSource.'+symbol+'" [Value.signed p0,Value.signed p0] = (do return','changed callee parameter');
// The generated method proof splits on I32.checked_rem, so the divisor
// forgery must refute both alternatives at that exact proof step.
function bothArms(result,path) {
  const output=requireKernelFalseClaim(result,'ChangedDivisor');
  const failures=[...output.matchAll(/^(.+?\.lean):(\d+):\d+: error: Tactic .apply. failed: could not unify the conclusion of the term/gm)];
  assert.equal(failures.length,2);
  assert.equal(output.split('error:').length,3);
  const lines=read(path).split('\n');
  for(const [i,m] of failures.entries()) {
    assert.equal(m[1],path);
    const n=Number(m[2])-1;
    assert.match(lines[n],/^  cases hr : I32\.checked_rem p0 p1 <;> scalar_finish /);
    assert.equal(lines[n+1],'#print axioms source_eq0');
    const part=output.slice(m.index,failures[i+1]?.index);
    assert.match(part,i===0?/^case none$/m:/^case some$/m);
    assert.match(part,/p0\.checked_rem p0/);
  }
}

// A concrete matched pair avoids relying on failure of a simplifier.
// The unchanged source, guard and byte theorems are present in both runs.
function methodGuard() {
  const claim=text.match(/^theorem checked_eq0 \(p0 p1 : I32\) : (.*) := by$/m);
  assert(claim);
  const min='((-2147483648)#i32)',minusOne='((-1)#i32)';
  const goal=claim[1].replaceAll('p0',min).replaceAll('p1',minusOne);
  const lemma='theorem guardAtMinimum : '+goal+` := by
  have h : RemSource.checked_rem_i32 ((-2147483648)#i32) ((-1)#i32) = .ok 0#i32 := by
    have hr : I32.checked_rem ((-2147483648)#i32) ((-1)#i32) = some 0#i32 := by rfl
    simp [RemSource.checked_rem_i32, Aeneas.Std.lift, hr]
  rw [source_eq0, h]
  rfl
#print axioms guardAtMinimum
`;
  const marker='#print axioms checked_eq0';
  const control=replaceUnique(text,marker,lemma+marker,'specialize guarded remainder');
  const proof=kernel('GuardControl',save(file('GuardControl.lean'),control));
  requireClosedCompletion(proof,control,'specialized guard',1);
  assert.match(proof.stdout,/^'AeneasCallsArtifact.guardAtMinimum' depends on axioms: \[propext, Classical.choice, Quot.sound\]$/m);
  return replaceUnique(control,'guardSignedRem '+min+' '+minusOne,'guardSignedRem '+minusOne+' '+min,'transposed guard');
}
const badGuard=checked?methodGuard():replaceUnique(text,'guardSignedRem p0 p1 (evalCalls','guardSignedRem p1 p0 (evalCalls','transposed guard');
for(const [key,body,claim,dir] of [
  ['ChangedDivisor',forged,'source_eq0',wrong],['Stale',text,'json_matches',wrong],
  ['Mismatch',badCall,'callee_eq0',out],['WrongGuard',badGuard,checked?'guardAtMinimum':'checked_eq0',out],
]) {
  const path=save(join(dir,key+'.lean'),body);
  const checkedProof=kernel(key,path);
  if(checked && key==='ChangedDivisor') bothArms(checkedProof,path);
  else falseClaim(checkedProof,key,path,claim);
}

const scalar={roots:[symbol],exports:[{name:symbol,function:0}],boundary:'checked_rust_scalars'};
const selection={...scalar,roots,source_artifacts:artifacts};
const spec=save(file('selection.json'),selection),plain=save(file('llbc.json'),scalar);
const emit=join(bin,'scalar-unit-emit');
const signature='missing matching checked Rust remainder';
function reject(key,input,expected,manifest=spec,options=[mode]) {
  const js=file(key+'.mjs');
  absent(pair(js));
  refusal(f.invoke(key,emit,['aeneas',input,manifest,js,...options]),key,'scalar unit refused: '+expected,pair(js));
}
reject('ordinary',doc,'Aeneas scalar JSON: unknown field `guarded_signed_rem`, expected one of `version`, `functions`, `records`, `enums`, `hosts`, `source_target` at line 1 column 21',spec,[]);
reject('bare',save(file('bare.json'),raw.guarded_signed_rem),shape);
reject('width',doc,'Aeneas source artifact byte binding mismatch',save(file('stale.json'),
  {...selection,source_artifacts:{...artifacts,lean_module:artifacts.lean_module+' '}}));
reject('absent',doc,'signed remainder requires source_artifacts',save(file('absent.json'),{...scalar,roots}));
reject('boundary',doc,'signed remainder requires one checked scalar export',save(file('text.json'),
  {...selection,boundary:'checked_rust_text'}));
for (const [key,edit] of [
  ['renamed',d=>d.name='Foreign.'+symbol],['result',d=>d.result='u32'],
  ['parameters',d=>d.parameters[0]='u32'],['dividend',d=>operation(d.body)[1][1]=1],
  ['swapped',d=>operation(d.body).splice(1,2,['param',1],['param',0])],
  ['operation',d=>operation(d.body)[0]='signed_div'],['extra',d=>d.body.push(['param',0])],
]) {
  const copy=structuredClone(raw);
  edit(copy.guarded_signed_rem.functions[0]);
  reject(key,save(file(key+'.json'),copy),shape);
}
reject('forged',join(wrong,'unit.json'),shape);
if(checked) {
  const copy=structuredClone(raw);
  copy.guarded_signed_rem.functions[0].body[3][2][1][1]=8;
  reject('different-fallback',save(file('different-fallback.json'),copy),signature);
  copy.guarded_signed_rem.functions[0].body[3][3]=['ret',['param',1]];
  reject('different-payload',save(file('different-payload.json'),copy),shape);
}

// Update target digests too. Reject coherent replacements of the checked
// operation, its operands and the public declaration supplying the guard.
for(const key of [checked?'constant':'division','reversed','nonpublic']) {
  const rust=load(llbc);
  const fn=llbcDecls(rust.translated.fun_decls).find(d=>d?.item_meta.name.Untagged.elem?.Ident?.[0]===symbol);
  const steps=fn.body.Structured.body.statements;
  if (checked) {
    const call=steps.map(s=>s.kind.Call?.call).find(Boolean);
    const literal=steps.map(s=>s.kind.Assign?.[1]?.Use?.[0]?.Const?.Untagged?.kind?.Integer?.Signed).find(Boolean);
    assert.deepEqual(literal,['I32','7']);
    if(key==='constant') literal[1]='8';
    if(key==='reversed') call.args.reverse();
  } else {
    const binary=steps.map(s=>s.kind.Assign?.[1]?.BinaryOp).find(Boolean);
    assert.deepEqual(binary[0],{Rem:'Panic'});
    if(key==='division') binary[0]={Div:'Panic'};
    if(key==='reversed') [binary[1],binary[2]]=[binary[2],binary[1]];
  }
  if(key==='nonpublic') fn.item_meta.attr_info.public=false;
  const replacement=save(file(key+'.llbc'),rust);
  const forgedUnit=structuredClone(raw);
  Object.assign(forgedUnit.guarded_signed_rem.source_target,{
    llbc_sha256:hash(replacement),llbc_bytes:Buffer.byteLength(read(replacement)),
  });
  reject(key,save(file(key+'.json'),forgedUnit),signature,save(file(key+'-manifest.json'),
    {...selection,source_artifacts:{...artifacts,llbc:read(replacement)}}));
}
const native=file('native');
const driver=save(file('native.rs'),`mod fixture;
use std::io::BufRead;
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for row in std::io::stdin().lock().lines() {
        let line = row.unwrap();
        let (x, y) = line.split_once(' ').unwrap();
        let (x, y) = (x.parse().unwrap(), y.parse().unwrap());
        match std::panic::catch_unwind(|| fixture::${symbol}(x, y)) {
            Ok(v) => println!("{v}"),
            Err(_) => println!("panic"),
        }
    }
}
`);
f.run('native-build','rustc',['--edition=2024','-C','overflow-checks=on',driver,'-o',native]);
const check=join(bin,'scalar-unit-check');
for (const [key,cmd,argv] of [
  ['native',native,[]],['llbc-core',check,['--trap-kind','llbc',llbc,plain]],
  ['aeneas-core',check,['--trap-kind',mode,'aeneas',doc,spec]],
]) {
  const lines=inputs.map(([x,y])=>(key==='native'?'':'0 ')+x+' '+y);
  const reply=f.run(key,cmd,argv,lines.join('\n')+'\n');
  assert.deepEqual(reply.trim().split('\n'),inputs.map(([x,y])=>{
    const value=expected(x,y,checked);
    return key==='native'&&typeof value==='string'?'panic':String(value);
  }),key);
}
const contracts=new Contracts(out), hashes={unit:hash(doc),certificate:hash(cert)};
let baseline;
for (const name of ['legacy','owned','llbc','ordinary','compact']) {
  const js=file(name+'.mjs');
  if (name==='legacy'||name==='owned') {
    const config={owned_collections:name==='owned',export_only:[symbol]};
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
  const surface=await contracts.surface(js,[symbol]);
  if (baseline) contracts.compare(baseline,surface,{[symbol]:symbol});
  else baseline=surface;
  const api=await moduleAt(js);
  assert.deepEqual(checkRemainder(api[symbol],checked),{cases:196,panics:checked?0:15,invalid:26});
  hashes[name]=pair(js).map(hash);
}
contracts.check();

// Reuse the existing counterexample kernel run, after both profiles have been emitted.
const guard=checked?'remOr 7#i32 (checkedSignedRem ((-2147483648)#i32) ((-1)#i32)) = .ok (.signed 7#i32)':
  'checkedSignedRem ((-2147483648)#i32) ((-1)#i32) = .fail .integerOverflow';
const edges=selected||checked?await sharedEdges(file,symbol,checked,guard):null;
const counterexample=save(file('Counterexample.lean'),`import SignedRem
import AeneasScalar
${edges ? "import JsCore.Reflect" : ""}
open Aeneas Aeneas.Std AeneasScalar
theorem actualMinimum : RemSource.${symbol} ((-2147483648)#i32) ((-1)#i32) = .ok 0#i32 := by
  ${checked?`have h : I32.checked_rem ((-2147483648)#i32) ((-1)#i32) = some 0#i32 := by rfl
  simp [RemSource.checked_rem_i32, Aeneas.Std.lift, h]`:'rfl'}
theorem actualChecked : ${guard} := by rfl
#print axioms actualMinimum
#print axioms actualChecked
#print axioms guardSignedRem_spec
#print axioms guardSignedRem_agrees
#print axioms guardTryRem_spec
${edges?.proof??''}
`);
const laws=f.run('counterexample','lean',[...f.kernel,counterexample]);
const names=['actualMinimum','actualChecked','AeneasScalar.guardSignedRem_spec','AeneasScalar.guardSignedRem_agrees','AeneasScalar.guardTryRem_spec',
  ...(edges?.names??[])];
const rowsChecked=laws.trim().split('\n');
assert.equal(rowsChecked.length,names.length);
for(const [i,name] of names.entries()) {
  const row=rowsChecked[i];
  if(row==="'"+name+"' does not depend on any axioms") continue;
  const match=/^'([^']+)' depends on axioms: \[([^\]]+)\]$/.exec(row);
  assert.equal(match?.[1],name);
  for(const axiom of match[2].split(/,\s*/)) assert(['Classical.choice','Quot.sound','propext'].includes(axiom),axiom);
}

f.receipt.hashes=hashes;
f.receipt.complete=true;
f.save();
console.log(symbol,'passed both source equations, Rust, LLBC, guarded Aeneas, and both original selections.');
