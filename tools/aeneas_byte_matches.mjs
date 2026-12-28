// Actual extracted U8-match cohort; no scanner/slice/performance claim.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {readFileSync,writeFileSync,mkdirSync,mkdtempSync,existsSync,rmSync,copyFileSync} from 'node:fs';
import {join,basename} from 'node:path';
import {pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {requireKernelFalseClaim,requireAeneasExporterRejection,requireLeanSuccess,requireProcessSuccess} from './lean_rejection.mjs';
import {mutateProgramCertificate,withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireAbsent} from './record_rejection_checks.mjs';
import {runUnsignedRefusal} from './aeneas_unsigned_controls.mjs';
import {names,requests,checkBoundary,wrongByteArgumentDecoder} from './aeneas_byte_matches_checks.mjs';
const [stage,root,bundle,...options]=process.argv.slice(2);assert(stage&&root&&bundle);assert(options.every(x=>x==='--capture-only'));
const outputRoot=join(root,'target/aeneas-byte-matches');mkdirSync(outputRoot,{recursive:true});rmSync(join(outputRoot,'latest-report.json'),{force:true});const out=mkdtempSync(join(outputRoot,'run-'));mkdirSync(join(out,'processes'));
const h=p=>createHash('sha256').update(readFileSync(p)).digest('hex');
const report={scope:'Fresh U8-match source cohort; not productionU8-public-ABI parity, scanner support or timing',complete:false,runDirectory:basename(out),sourceFunctions:6,publicFunctions:5,wholeLedgers:13,coherentLedgers:7,cases:0,commands:[],sourceHashes:{}};
for(const file of['proof/ExportAeneasScalar.lean','proof/RunAeneasScalar.lean','proof/AeneasScalarMatcher.lean','tools/aeneas_byte_matches_fixture.rs','tools/aeneas_byte_matches_native.rs','tools/aeneas_byte_matches_checks.mjs'])report.sourceHashes[file]=h(join(root,file));
const save=()=>writeFileSync(join(out,'report.json'),JSON.stringify(report,null,2)+'\n');save();
const flags=['-j1','-M4096','-DElab.async=false','-DwarningAsError=true'];
const env={...process.env,LEAN_PATH:[out,stage,process.env.LEAN_PATH].join(':')};
const rustEnv={...env,RUSTUP_TOOLCHAIN:readFileSync(join(root,'rust-toolchain.toml'),'utf8').match(/channel = "([^"]+)"/)[1]};for(const key of['DYLD_LIBRARY_PATH','DYLD_FALLBACK_LIBRARY_PATH','LD_LIBRARY_PATH'])delete rustEnv[key];
function invoke(label,cmd,args,environment=env,input){const result=spawnSync(cmd,args,{cwd:root,env:environment,input,encoding:'utf8',maxBuffer:64*1024*1024});const prefix=join(out,'processes',String(report.commands.length).padStart(3,'0')+'-'+label);for(const stream of['stdout','stderr'])writeFileSync(prefix+'.'+stream,result[stream]??'');report.commands.push({label,cmd,args,cwd:root,status:result.status,signal:result.signal,error:result.error?.message??null,stdout:basename(prefix)+'.stdout',stderr:basename(prefix)+'.stderr',stdoutSha256:h(prefix+'.stdout'),stderrSha256:h(prefix+'.stderr')});save();return result;}
function run(label,cmd,args,environment=env,input){const result=invoke(label,cmd,args,environment,input);requireProcessSuccess(result,label);return result;}
const exporter=join(root,'proof/RunAeneasScalar.lean');
function exportArgs(module,selected,json,cert){return ['-DwarningAsError=true','--run',exporter,module,selected,json,cert,basename(json),'--closed-calls'];}
try{
 const llbc=join(out,'ByteMatches.llbc');run('charon',join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast','--dest-file='+llbc,'--','--crate-name=aeneas_byte_matches_fixture','--crate-type=lib','--edition=2024','-C','overflow-checks=on',join(root,'tools/aeneas_byte_matches_fixture.rs')],rustEnv);
 run('aeneas',join(bundle,'aeneas'),['-backend','lean',llbc,'-dest',out,'-namespace','ByteMatchSource'],rustEnv);
 run('compile-source','lean',[...flags,'--root='+out,'-o',join(out,'ByteMatches.olean'),join(out,'ByteMatches.lean')]);assert(existsSync(join(out,'ByteMatches.olean')));
 // Synthetic Lean source admission controls; not falsely labelled extracted Rust.
 const malformed=join(out,'Malformed.lean');writeFileSync(malformed,`import Aeneas
import Lean
open Aeneas Aeneas.Std Result
set_option Aeneas.customDoElab false
namespace ByteMatchMalformed
def range (value : U8) : Result U32 := do
  match value with
  | 256#uscalar => ok 7#u32
  | _ => ok 13#u32
def dead_range (gate : Bool) (value : U8) : Result U32 := do
  if gate then ok 0#u32 else
    match value with
    | 256#uscalar => ok 7#u32
    | _ => ok 13#u32
def dead_shift (gate : Bool) (value : U8) : Result U32 := do
  if gate then ok 0#u32 else
    let _ ← value <<< value
    ok 1#u32
def unused_shift (value : U8) : Result U32 := do
  let _ ← value <<< value
  ok 1#u32
def wide (value : U16) : Result U16 := ok value
end ByteMatchMalformed
run_meta Lean.logInfo "BYTE MATCH MALFORMED INPUT MODULE COMPLETE"
`);
 const compiled=invoke('compile-malformed','lean',[...flags,'--root='+out,'-o',join(out,'Malformed.olean'),malformed]);requireLeanSuccess(compiled,'Synthetic malformed input module','BYTE MATCH MALFORMED INPUT MODULE COMPLETE');assert(existsSync(join(out,'Malformed.olean')));
 // Typed Lean BitVec patterns wrap before reification. These are genuine
 // kernel-positive controls for synthetic Lean only, not Rust256u8 admission.
 for(const name of['range','dead_range']){
  const json=join(out,name+'.json'),cert=join(out,name+'.lean');requireAbsent([json,cert],name+' before');
  run(name,'lean',exportArgs('Malformed','ByteMatchMalformed.'+name,json,cert));
  assert(existsSync(json)&&existsSync(cert));const text=readFileSync(json,'utf8');
  assert(text.includes('["byte_literal",0]'));assert(!text.includes('["byte_literal",256]'));
  requireClosedCompletion(invoke(name+'-whole','lean',[...flags,cert]),readFileSync(cert,'utf8'),'Synthetic typed wrapped pattern '+name,1);
 }
 if(options.includes('--capture-only')){report.captureOnly=true;report.syntheticWrappedSourcePositives=2;save();console.log('U8 NORMALIZED PATTERN CAPTURED '+out);process.exit(0);}
 const doc=join(out,'unit.json'),cert=join(out,'Artifact.lean');run('export','lean',exportArgs('ByteMatches',names.map(n=>'ByteMatchSource.'+n).join(','),doc,cert));
 const json=readFileSync(doc,'utf8'),proof=readFileSync(cert,'utf8'),document=JSON.parse(json);const expected=[...names.map(n=>'ByteMatchSource.'+n),'ByteMatchSource.looping_loop'];assert.equal(document.functions.length,6);assert.deepEqual(document.functions.map(f=>f.name),expected);const functionCount=document.functions.length;
 requireClosedCompletion(invoke('whole','lean',[...flags,cert]),proof,'Whole byte-match source/byte certificate',functionCount);
 try{
  writeFileSync(doc,json+' ');requireKernelFalseClaim(invoke('wrong-bytes','lean',[...flags,cert]),'Stale byte document');writeFileSync(doc,json);
  const termFrom='(.byteLiteral ⟨0, by decide⟩)',termTo='(.byteLiteral ⟨2, by decide⟩)',jsonFrom='["byte_literal",0]',jsonTo='["byte_literal",2]';
  const forged=mutateProgramCertificate(proof,0,termFrom,termTo,jsonFrom,jsonTo);const changed=JSON.parse(json);const body=JSON.stringify(changed.functions[0].body);assert.equal(body.split(jsonFrom).length,2);changed.functions[0].body=JSON.parse(body.replace(jsonFrom,jsonTo));
  // Preserve exact document formatting; only the selected first function changes.
  const head=json.indexOf(jsonFrom);assert(head>=0);const forgedJSON=json.slice(0,head)+jsonTo+json.slice(head+jsonFrom.length);assert.deepEqual(JSON.parse(forgedJSON),changed);
  writeFileSync(cert,forged);requireKernelFalseClaim(invoke('stale-ir','lean',[...flags,cert]),'Changed IR with unchanged document');
  writeFileSync(doc,forgedJSON);const byteOnly=withoutSourceProofs(forged);writeFileSync(cert,byteOnly);requireClosedCompletion(invoke('coherent-bytes','lean',[...flags,cert]),byteOnly,'Coherent byte-match bytes',functionCount,'callee-only');
  writeFileSync(cert,forged);requireKernelFalseClaim(invoke('coherent-source','lean',[...flags,cert]),'Wrong selected tag/source equality');
  writeFileSync(doc,json);
  const wrong=wrongByteArgumentDecoder(proof,'ByteMatchSource.boundary');
  // Check the identical mutated declarations independently before treating any
  // failed theorem as a semantic decoder control. No ill-typed pattern counts.
  const separator='\ntheorem callee_eq0 ';assert.equal(wrong.split(separator).length,2);
  const definitions=wrong.split(separator)[0]+'\nend AeneasCallsArtifact\nrun_meta Lean.logInfo "BYTE DECODER DEFINITIONS TYPECHECKED"\n';
  const definitionFile=join(out,'DecoderDefinitions.lean'),definitionObject=join(out,'DecoderDefinitions.olean');requireAbsent([definitionFile,definitionObject],'decoder definition control before');writeFileSync(definitionFile,definitions);
  requireLeanSuccess(invoke('wrong-decoder-typechecked','lean',[...flags,'--root='+out,'-o',definitionObject,definitionFile]),'Identical wrong-decoder declarations','BYTE DECODER DEFINITIONS TYPECHECKED');assert(existsSync(definitionObject));
  writeFileSync(cert,wrong);requireKernelFalseClaim(invoke('wrong-decoder','lean',[...flags,cert]),'Well-typed byte decoder discards actual input');
 }finally{writeFileSync(doc,json);writeFileSync(cert,proof);}
 for(const name of['unsupported_add','unsupported_usize']){const dir=join(out,name);mkdirSync(dir);const j=join(dir,'refused.json'),c=join(dir,'Refused.lean');runUnsignedRefusal(name,[j,c],()=>invoke(name,'lean',exportArgs('ByteMatches','ByteMatchSource.'+name,j,c)));}
 for(const name of['dead_shift','unused_shift','wide']){const j=join(out,name+'.json'),c=join(out,name+'.lean');requireAbsent([j,c],name+' before');requireAeneasExporterRejection(invoke(name,'lean',exportArgs('Malformed','ByteMatchMalformed.'+name,j,c)),name,name==='wide'?{kind:'erased-nominal',declaration:'Aeneas.Std.U16'}:{kind:'shift-width'});requireAbsent([j,c],name+' after');}
 const manifest=join(out,'manifest.json');writeFileSync(manifest,JSON.stringify({roots:names.map(n=>'ByteMatchSource.'+n),exports:names.map((name,functionId)=>({name,function:functionId})),boundary:'checked_rust_scalars'}));
 const emitter=join(root,'target/emitter/debug/scalar-unit-emit'),checker=join(root,'target/emitter/debug/scalar-unit-check'),moduleFile=join(out,'aeneas.mjs');report.binaryHashes=Object.fromEntries([emitter,checker].map(p=>[basename(p),h(p)]));
 run('emit',emitter,['aeneas',doc,manifest,moduleFile]);const module=await import(pathToFileURL(moduleFile));const native=join(out,'native');run('compile-native','rustc',['--edition=2024','-C','overflow-checks=on',join(root,'tools/aeneas_byte_matches_native.rs'),'-o',native],rustEnv);
 const nativeRows=run('native',native,[],rustEnv,requests.map(([n,a])=>n+' '+a.join(' ')).join('\n')+'\n').stdout.trim().split('\n');
 const coreRows=run('core',checker,['aeneas',doc,manifest],env,requests.map(([n,a])=>names.indexOf(n)+' '+a.join(' ')).join('\n')+'\n').stdout.trim().split('\n');assert.equal(nativeRows.length,requests.length);assert.equal(coreRows.length,requests.length);
 requests.forEach(([n,a],i)=>{const expected=JSON.parse(nativeRows[i]);assert.deepEqual(JSON.parse(coreRows[i]),expected);assert.deepEqual(module[n](...a),expected);});checkBoundary(module,assert);report.cases=requests.length;writeFileSync(join(out,'native-results.json'),JSON.stringify(nativeRows.map(x=>JSON.parse(x))));
 writeFileSync(join(out,'types.mts'),`import * as m from './aeneas.mjs'; const n:number=m.boundary(255);const b:number=m.grouped(0);const c:number=m.looping(255,7);void n;void b;void c;\n// @ts-expect-error U8 inputs are Number values.\nm.boundary(1n);\n// @ts-expect-error loop counts are u32 Numbers.\nm.looping(0,'7');\n// @ts-expect-error refused functions remain private.\nm.unsupported_add(0,1);\n`);
 run('typescript','node',[join(root,'node_modules/typescript/bin/tsc'),'--noEmit','--strict','--module','NodeNext',join(out,'types.mts')]);
 report.files=Object.fromEntries(['ByteMatches.llbc','ByteMatches.lean','Malformed.lean','unit.json','Artifact.lean','aeneas.mjs','aeneas.d.mts','manifest.json','native-results.json'].map(name=>[name,{bytes:readFileSync(join(out,name)).length,sha256:h(join(out,name))}]));report.complete=true;save();copyFileSync(join(out,'report.json'),join(outputRoot,'latest-report.json'));console.log('AENEAS BYTE MATCHES COMPLETE '+out);
}catch(error){report.failure=String(error);save();throw error;}
