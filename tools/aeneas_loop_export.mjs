import {requireClosedCompletion} from './aeneas_completion.mjs';
// Actual extracted source -> certified functional loops -> Core -> Oxc.
// No synthetic JSON or handwritten target adapter is used for the positive path.
import assert from 'node:assert/strict';
import {execFileSync,spawnSync} from 'node:child_process';
import {mkdirSync,readFileSync,writeFileSync,rmSync,copyFileSync,existsSync} from 'node:fs';
import {join} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {pathToFileURL} from 'node:url';
import {requireKernelFalseClaim,requireAeneasExporterRejection} from './lean_rejection.mjs';
import {withoutSourceProofs} from './aeneas_certificate.mjs';
import {forgeLoopCertificate,withoutLoopSourceProofs,repairLeafWitnesses} from './loop_certificate.mjs';
import {forgeProductDecoder,withoutSelectedDecoderClaims} from './product_certificate.mjs';
import {checkProductAliases} from './product_alias_checks.mjs';
import {checkAeneasLoops,loopNames,loopArguments,loopRequests,checkSyntheticPredicates,normalizeLoopRow} from './aeneas_loop_checks.mjs';
const [stage,root]=process.argv.slice(2);
// aeneas_loop_state.mjs freshly extracted and checked this source in this gate.
const source=join(root,'target/aeneas-loop-proof');
const out=join(root,'target/aeneas-loop-export');
rmSync(out,{recursive:true,force:true});mkdirSync(out,{recursive:true});
const env={...process.env,LEAN_PATH:out+':'+source+':'+stage+':'+process.env.LEAN_PATH};
const nativeEnv={...process.env,RUSTUP_TOOLCHAIN:readFileSync(join(root,'rust-toolchain.toml'),'utf8').match(/channel = "([^"]+)"/)[1]};
for(const key of ['DYLD_LIBRARY_PATH','DYLD_FALLBACK_LIBRARY_PATH','LD_LIBRARY_PATH'])delete nativeEnv[key];
const run=(command,args,input,e=env)=>execFileSync(command,args,{cwd:root,env:e,input,encoding:'utf8'});
const doc=join(out,'unit.json'),certificate=join(out,'Artifact.lean');
run('lean',['-DwarningAsError=true','--run',join(root,'proof/RunAeneasScalar.lean'),'LoopProofSource',loopNames.map(name=>'LoopProof.'+name).join(','),doc,certificate,'unit.json','--closed-calls']);
const proofArgs=['-j1','-M4096','-DElab.async=false','-DwarningAsError=true'];
const check=()=>{const checked=spawnSync('lean',[...proofArgs,certificate],{cwd:root,env,encoding:'utf8'});return requireClosedCompletion(checked,readFileSync(certificate,'utf8'),'Whole loop certificate',JSON.parse(readFileSync(doc,'utf8')).functions.length)};
process.stdout.write(check());
const originalJSON=readFileSync(doc,'utf8'),originalCert=readFileSync(certificate,'utf8');
assert.equal(JSON.parse(originalJSON).functions.length,24);
process.stdout.write(run('node',[join(root,'tools/exporter_reuse.mjs'),root,out,'LoopProofSource','LoopProof','record','complex','--closed-calls','--refusal=record_loop']));
function rejected(){requireKernelFalseClaim(spawnSync('lean',[...proofArgs,certificate],{cwd:root,env,encoding:'utf8'}),'Forged automatic loop source/byte certificate');}
try{
 writeFileSync(doc,originalJSON+' ');rejected();writeFileSync(doc,originalJSON);
 for(const [from,to,jsonFrom,jsonTo] of [
  ['(.cont [(.local 3),(.local 2),(.local 1)])','(.cont [(.local 3),(.local 1),(.local 2)])','["continue",[["local",3],["local",2],["local",1]]]','["continue",[["local",3],["local",1],["local",2]]]'],
  ['(.add (.param 1) (.literal ⟨1, by decide⟩))','(.ret (.param 1))','["add",["param",1],["literal",1]]','["ret",["param",1]]'],
 ]){
  const mutation=forgeLoopCertificate(originalCert,originalJSON,from,to,jsonFrom,jsonTo);
  writeFileSync(doc,mutation.json);
  let forged=mutation.certificate;
  if(to==='(.ret (.param 1))'){
   // Changing node kind also changes its local encoder law. Re-prove this small
   // forged leaf by definitional equality; parent witnesses remain compositional.
   forged=repairLeafWitnesses(forged,mutation.program,to,'encode_add_bytes',1);
  }
  // First prove the forged IR still matches its exact bytes. A stale witness
  // must not count as rejection of the actual-source equivalence obligation.
  const byteOnly=withoutLoopSourceProofs(forged);
  writeFileSync(certificate,byteOnly);
  requireClosedCompletion(spawnSync('lean',[...proofArgs,certificate],{cwd:root,env,encoding:'utf8'}),byteOnly,'Byte-coherent loop control',JSON.parse(mutation.json).functions.length,'callee-only');
  writeFileSync(certificate,forged);rejected();
 }
}finally{writeFileSync(doc,originalJSON);writeFileSync(certificate,originalCert)}
// Change only the selected result decoder. The positive control removes its
// two codec laws and dependent source claim, retaining all unrelated claims.
const decoderMutation=forgeProductDecoder(originalCert,originalJSON,'LoopProof.record_loop');
try{
 writeFileSync(certificate,withoutSelectedDecoderClaims(decoderMutation));
 requireClosedCompletion(spawnSync('lean',[...proofArgs,certificate],{cwd:root,env,encoding:'utf8'}),withoutSelectedDecoderClaims(decoderMutation),'Selected wrong-decoder byte control',JSON.parse(originalJSON).functions.length,{kind:'source-excluded',index:decoderMutation.program});
 writeFileSync(certificate,decoderMutation.certificate);rejected();
}finally{writeFileSync(certificate,originalCert)}
// Products are internal aggregates; keep the existing public Rust ABI policy.
const refusedJSON=join(out,'public-product.json'),refusedCert=join(out,'PublicProduct.lean');
assert.equal(existsSync(refusedJSON),false,'Public product JSON must not preexist');
assert.equal(existsSync(refusedCert),false,'Public product certificate must not preexist');
const refused=spawnSync('lean',['-DwarningAsError=true','--run',join(root,'proof/RunAeneasScalar.lean'),'LoopProofSource','LoopProof.record_loop',refusedJSON,refusedCert,'public-product.json','--closed-calls'],{cwd:root,env,encoding:'utf8'});
requireAeneasExporterRejection(refused,'Public product signature',{kind:'public-product-signature'});
assert.equal(existsSync(refusedJSON),false);assert.equal(existsSync(refusedCert),false);
const manifest=join(out,'manifest.json'),module=join(out,'module.mjs');
writeFileSync(manifest,JSON.stringify({roots:loopNames.map(name=>'LoopProof.'+name),exports:loopNames.map((name,functionId)=>({name,function:functionId})),boundary:'checked_rust_scalars'}));
run(join(root,'target/emitter/debug/scalar-unit-emit'),['aeneas',doc,manifest,module]);
const native=join(out,'native');run('rustc',['--edition=2024','-C','overflow-checks=on',join(root,'tools/aeneas_loop_native.rs'),'-o',native],undefined,nativeEnv);
const requests=loopRequests();
assert.equal(requests.length,400);
const expected=run(native,[],requests.map(row=>row.join(' ')).join('\n')+'\n',nativeEnv).trim().split('\n').map(normalizeLoopRow);
const coreInput=requests.map(row=>[row[0],...loopArguments(row)].join(' ')).join('\n')+'\n';
const core=run(join(root,'target/emitter/debug/scalar-unit-check'),['aeneas',doc,manifest],coreInput).trim().split('\n').map(normalizeLoopRow);
assert.deepEqual(core,expected);
const m=await import(pathToFileURL(module));
const legacy=join(out,'legacy.mjs'),legacyManifest=join(out,'legacy.json');
writeFileSync(legacyManifest,JSON.stringify({owned_collections:true,export_only:loopNames}));
run(legacyReference(join(root,'target/emitter/debug')),[join(source,'LoopProofSource.llbc'),legacy,legacyManifest]);
copyFileSync(join(stage,'dist/scalar.mjs'),join(out,'scalar.mjs'));
copyFileSync(join(stage,'dist/scalar-add.mjs'),join(out,'scalar-add.mjs'));
checkAeneasLoops(m,requests,expected);
checkAeneasLoops(await import(pathToFileURL(legacy)),requests,expected);
writeFileSync(join(out,'types.mts'),`import * as m from './module.mjs';
const n:number=m.rotate(1,2,3);const unit:void=m.captured(n,7);const flag:boolean=m.flip(n,false);
const classified:number=m.classify(n,7);const called:number=m.calls(n,7);const guarded:void=m.guarded(n,7);const nested:void=m.nested(n,3,7);
// @ts-expect-error The loop flag requires Boolean.
m.flip(n,1);
const state:{value:number,enabled:boolean}=m.record(n,7);const snap=m.snapshot(n,state.value);
const pair:typeof snap=m.multi(n,7,9);const updated:typeof snap=m.complex(n,7,9);
// @ts-expect-error A nested Boolean field is not numeric.
const wrong:number=snap.after.enabled;
void pair;void updated;void wrong;
void flag;void classified;void called;void guarded;void nested;
// @ts-expect-error u32 inputs use Number.
m.rotate(1n,2,3);
// @ts-expect-error A Unit result is not numeric.
const bad:number=m.captured(0,7);
// @ts-expect-error The extracted loop header remains private.
m.rotate_loop(1,2,3);
void unit;
`);
run('node',[join(root,'node_modules/typescript/bin/tsc'),'--noEmit','--strict','--module','NodeNext',join(out,'types.mts')]);
writeFileSync(join(out,'cases.json'),JSON.stringify({requests,expected}));
// Separate handwritten functional-source coverage for logical And/Or,
// Boolean And/Not and non-loop guard lowering. Never count these as native Rust.
const predicateSource=join(root,'proof/AeneasPredicateSourceTests.lean');
run('lean',[...proofArgs,`--root=${join(root,'proof')}`,'-o',join(out,'AeneasPredicateSourceTests.olean'),predicateSource]);
const predicateJSON=join(out,'predicates.json'),predicateCert=join(out,'PredicateArtifact.lean');
run('lean',['-DwarningAsError=true','--run',join(root,'proof/RunAeneasScalar.lean'),'AeneasPredicateSourceTests','PredicateSource.predicate,PredicateSource.proposition',predicateJSON,predicateCert,'predicates.json','--closed-calls']);
{const checked=spawnSync('lean',[...proofArgs,predicateCert],{cwd:root,env,encoding:'utf8'});requireClosedCompletion(checked,readFileSync(predicateCert,'utf8'),'Whole predicate certificate',JSON.parse(readFileSync(predicateJSON,'utf8')).functions.length);process.stdout.write(checked.stdout);}
const predicateText=readFileSync(predicateJSON,'utf8'),predicateProof=readFileSync(predicateCert,'utf8');
const andTerm='(.branch (.atom (.param 0)) (.branch (.atom (.param 1)) (.ret .unit) .assertFail) .assertFail)';
const orTerm='(.branch (.atom (.param 0)) (.ret .unit) (.branch (.atom (.param 1)) (.ret .unit) .assertFail))';
const andJSON='["branch",["param",0],["branch",["param",1],["ret",["unit"]],["assert_fail"]],["assert_fail"]]';
const orJSON='["branch",["param",0],["ret",["unit"]],["branch",["param",1],["ret",["unit"]],["assert_fail"]]]';
assert(predicateText.includes(andJSON));assert(predicateProof.includes(andTerm));
try{
 const mutation=forgeLoopCertificate(predicateProof,predicateText,andTerm,orTerm,andJSON,orJSON);
 const forged=repairLeafWitnesses(mutation.certificate,mutation.program,orTerm,'encode_branch_bytes',1);
 writeFileSync(predicateJSON,mutation.json);
 writeFileSync(predicateCert,withoutSourceProofs(forged));
 requireClosedCompletion(spawnSync('lean',[...proofArgs,predicateCert],{cwd:root,env,encoding:'utf8'}),withoutSourceProofs(forged),'Byte-coherent predicate control',JSON.parse(mutation.json).functions.length,'callee-only');
 writeFileSync(predicateCert,forged);
 requireKernelFalseClaim(spawnSync('lean',[...proofArgs,predicateCert],{cwd:root,env,encoding:'utf8'}),'Forged conjunction-as-disjunction source certificate');
}finally{writeFileSync(predicateJSON,predicateText);writeFileSync(predicateCert,predicateProof)}
const predicateManifest=join(out,'predicates-manifest.json'),predicateModule=join(out,'predicates.mjs');
writeFileSync(predicateManifest,JSON.stringify({roots:['PredicateSource.predicate','PredicateSource.proposition'],exports:[{name:'predicate',function:0},{name:'proposition',function:1}],boundary:'checked_rust_scalars'}));
run(join(root,'target/emitter/debug/scalar-unit-emit'),['aeneas',predicateJSON,predicateManifest,predicateModule]);
checkSyntheticPredicates(await import(pathToFileURL(predicateModule)));
checkProductAliases(stage,root,out,env);
console.log('Handwritten functional-predicate source certificates and eight Boolean truth-table cases passed; a coherent conjunction-as-disjunction forgery was rejected.');
console.log(`${requests.length} actual Aeneas loop cases matched native Rust, Core, Oxc and the legacy emitter; automatic whole-source and byte certificates, coherent forgeries, captured overflow, simultaneous swaps and stack/boundary checks passed.`);
