import {requireClosedCompletion} from './aeneas_completion.mjs';
// Fresh Rust -> Aeneas -> certified Option<u32>/Option<bool> -> Core -> Oxc.
// The LLBC fixture source is reused so both frontends compile the same Rust.
import {execFileSync,spawnSync} from 'node:child_process';
import {mkdirSync,writeFileSync,readFileSync,rmSync} from 'node:fs';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
import assert from 'node:assert/strict';
import {requireAeneasExporterRejection,requireKernelFalseClaim,requireProcessSuccess} from './lean_rejection.mjs';
import {replaceUnique,writeChanged,requireAbsent} from './record_rejection_checks.mjs';
import {mutateProgramCertificate,withoutSourceProofs} from './aeneas_certificate.mjs';
const [stage,root,bundle]=process.argv.slice(2);
assert(stage&&root&&bundle,'usage: aeneas_options.mjs STAGE ROOT AENEAS_BUNDLE');
const out=join(root,'target/browser-fixtures/aeneas-options');
rmSync(out,{recursive:true,force:true});
mkdirSync(out,{recursive:true});
const rustEnv={...process.env,RUSTUP_TOOLCHAIN:readFileSync(join(root,'rust-toolchain.toml'),'utf8').match(/channel = "([^"]+)"/)[1]};
for(const key of ['DYLD_LIBRARY_PATH','DYLD_FALLBACK_LIBRARY_PATH','LD_LIBRARY_PATH'])delete rustEnv[key];
const leanEnv={...process.env,LEAN_PATH:out+':'+stage+':'+process.env.LEAN_PATH};
const run=(command,args,env=process.env)=>execFileSync(command,args,{cwd:root,env,stdio:'inherit'});
const source=join(root,'tools/llbc_optional_scalar_fixture.rs');
const llbc=join(out,'Options.llbc');
run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',`--dest-file=${llbc}`,'--','--crate-name=optional_scalar_fixture','--crate-type=lib','--edition=2024','-C','overflow-checks=on',source],rustEnv);
run(join(bundle,'aeneas'),['-backend','lean',llbc,'-dest',out,'-namespace','OptionSource'],rustEnv);
run('lean',['-DwarningAsError=true',`--root=${out}`,'-o',join(out,'Options.olean'),join(out,'Options.lean')],leanEnv);
const roots=['OptionSource.read','OptionSource.wrap','OptionSource.either'];
const doc=join(out,'unit.json'),cert=join(out,'Artifact.lean');
const exporter=join(root,'proof/RunAeneasScalar.lean');
const proofArgs=['-j1','-M4096','-DElab.async=false','-DwarningAsError=true'];
run('lean',['-DwarningAsError=true','--run',exporter,'Options',roots.join(','),doc,cert,'unit.json','--closed-calls'],leanEnv);
const functions=JSON.parse(readFileSync(doc,'utf8')).functions;
assert.deepEqual(functions.map(f=>f.name),[...roots,'OptionSource.load']);
assert.deepEqual(functions.map(f=>f.result),['u32',{option:'u32'},{option:'bool'},{option:'u32'}]);
{const checked=spawnSync('lean',[...proofArgs,cert],{cwd:root,env:leanEnv,encoding:'utf8'});requireClosedCompletion(checked,readFileSync(cert,'utf8'),'Whole option certificate',functions.length);process.stdout.write(checked.stdout);}
const originalJSON=readFileSync(doc,'utf8'),originalCert=readFileSync(cert,'utf8');
const rejectedLean=label=>requireKernelFalseClaim(spawnSync('lean',[...proofArgs,cert],{cwd:root,env:leanEnv,encoding:'utf8'}),label);
try{
 // A coherent changed fallback keeps every byte witness valid; only the
 // source theorem can reject it.
 const changedCert=mutateProgramCertificate(originalCert,0,'⟨23, by decide⟩','⟨24, by decide⟩','["literal",23]','["literal",24]');
 const changedJSON=replaceUnique(originalJSON,'["literal",23]','["literal",24]','option fallback JSON');
 writeChanged(doc,originalJSON,changedJSON,'option fallback JSON');
 const bytesOnly=withoutSourceProofs(changedCert);
 writeChanged(cert,originalCert,bytesOnly,'option fallback byte-only certificate');
 const control=spawnSync('lean',[...proofArgs,cert],{cwd:root,env:leanEnv,encoding:'utf8'});
 requireClosedCompletion(control,bytesOnly,'Option coherent byte-only control',functions.length,'callee-only');
 writeChanged(cert,bytesOnly,changedCert,'option fallback source certificate');
 rejectedLean('option fallback forgery');
 // Swapped arms: the none arm cannot read a payload, and the some arm would
 // return the fallback.
 const armsFrom='(.matchOption (.local 0) (.ret (.literal ⟨23, by decide⟩)) (.ret (.local 1)))';
 const armsTo='(.matchOption (.local 0) (.ret (.local 1)) (.ret (.literal ⟨23, by decide⟩)))';
 const jsonFrom='["match_option",["local",0],["ret",["literal",23]],["ret",["local",1]]]';
 const jsonTo='["match_option",["local",0],["ret",["local",1]],["ret",["literal",23]]]';
 writeChanged(doc,changedJSON,replaceUnique(originalJSON,jsonFrom,jsonTo,'option arms JSON'),'option arms JSON');
 writeChanged(cert,changedCert,mutateProgramCertificate(originalCert,0,armsFrom,armsTo,jsonFrom,jsonTo),'option arms certificate');
 rejectedLean('option arm swap');
}finally{writeFileSync(doc,originalJSON);writeFileSync(cert,originalCert)}
// Ordinary export still excludes Option parameters, record fields and loop states.
writeFileSync(join(out,'OptionParameter.lean'),'import Options\nopen Aeneas Aeneas.Std\ndef OptionParameter.take (o : Option U32) : Result U32 := match o with | none => .ok 0#u32 | some v => .ok v\n');
run('lean',['-DwarningAsError=true',`--root=${out}`,'-o',join(out,'OptionParameter.olean'),join(out,'OptionParameter.lean')],leanEnv);
const refused=join(out,'refused.json'),refusedCert=join(out,'Refused.lean');
requireAbsent([refused,refusedCert],'option parameter before');
requireAeneasExporterRejection(spawnSync('lean',['-DwarningAsError=true','--run',exporter,'OptionParameter','OptionParameter.take',refused,refusedCert,'refused.json','--closed-calls'],{cwd:root,env:leanEnv,encoding:'utf8'}),'option parameter',{kind:'option-parameter'});
requireAbsent([refused,refusedCert],'option parameter after');
// Both frontends compile the same Rust to the same Core/Oxc behavior.
const emitter=join(root,'target/emitter/debug/scalar-unit-emit');
const checker=join(root,'target/emitter/debug/scalar-unit-check');
const names=['read','wrap','either'];
const words=[0,1,23,4294967295];
const cases=[];
for(const index of [0,1])for(const flag of [false,true])for(const word of words)cases.push([index,flag,word]);
for(const left of [false,true])for(const right of [false,true])cases.push([2,left,right]);
const input=cases.map(c=>c.join(' ')).join('\n')+'\n';
const native=join(out,'native');
run('rustc',['--edition=2024','-C','overflow-checks=on',join(root,'tools/llbc_optional_scalar_native.rs'),'-o',native],rustEnv);
const expected=execFileSync(native,[],{input,encoding:'utf8'}).trim().split('\n').map(line=>JSON.parse(line));
assert.equal(expected.length,cases.length);
const modules={};
for(const frontend of ['aeneas','llbc']){
 const manifest=join(out,`${frontend}.json`);
 writeFileSync(manifest,JSON.stringify({roots:frontend==='aeneas'?roots:names,exports:names.map((name,i)=>({name,function:i})),boundary:'checked_rust_scalars'}));
 const reference=spawnSync(checker,[frontend,frontend==='aeneas'?doc:llbc,manifest],{encoding:'utf8',input});
 requireProcessSuccess(reference,frontend+' Core options');
 assert.deepEqual(reference.stdout.trim().split('\n').map(line=>JSON.parse(line)),expected);
 const module=join(out,`${frontend}.mjs`);
 run(emitter,[frontend,frontend==='aeneas'?doc:llbc,manifest,module]);
 modules[frontend]=await import(pathToFileURL(module));
 assert.deepEqual(cases.map(([index,...args])=>modules[frontend][names[index]](...args)),expected);
 assert.notEqual(modules[frontend].wrap(true,1),modules[frontend].wrap(true,1));
 assert.throws(()=>modules[frontend].read(1,7),TypeError);
 assert.throws(()=>modules[frontend].wrap(true,-1),RangeError);
}
assert.equal(readFileSync(join(out,'aeneas.d.mts'),'utf8'),readFileSync(join(out,'llbc.d.mts'),'utf8'));
console.log(`${cases.length} fresh Aeneas Option<u32>/Option<bool> cases matched native Rust, both Core interpreters and both Oxc paths; four source bodies and exact body bytes kernel checked, with fallback/arm forgery and option-parameter refusal checks.`);
