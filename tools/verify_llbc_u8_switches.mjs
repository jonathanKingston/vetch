#!/usr/bin/env node
// Actual source correctness only; handwritten orchestration is not compiler output.
import assert from 'node:assert/strict';import fs from 'node:fs';import os from 'node:os';import path from 'node:path';import {spawnSync} from 'node:child_process';import {fileURLToPath} from 'node:url';import {createHash} from 'node:crypto';
import {requireProcessSuccess,requireLeanRejection} from './lean_rejection.mjs';
import {freshRunDirectory,requireAbsent,publishProfiles,missingWasmDiagnostic} from './llbc_unsigned_outputs.mjs';
import {names,cases,bridgeCases} from './llbc_u8_switch_assertions.mjs';import {checkMutations} from './llbc_u8_switch_mutations.mjs';
const root=fileURLToPath(new URL('..',import.meta.url)),argv=process.argv.slice(2),bundle=argv.shift();assert(bundle,'usage: verify_llbc_u8_switches.mjs BUNDLE [--target-dir DIR] [--output-dir DIR]');
let target=path.join(root,'target/lint'),output;while(argv.length){const option=argv.shift();if(option==='--target-dir')target=path.resolve(argv.shift());else if(option==='--output-dir')output=path.resolve(argv.shift());else throw Error('unknown option '+option);}
output??=fs.mkdtempSync(path.join(os.tmpdir(),'llbc-u8-switches-'));fs.mkdirSync(output,{recursive:true});
let attempt;const commands=[];const hash=file=>createHash('sha256').update(fs.readFileSync(file)).digest('hex');
function invoke(args,{input,diagnostic}={}){
 if(attempt)fs.writeFileSync(path.join(attempt,'report.json'),JSON.stringify({complete:false,phase:args.map(String),runDirectory:attempt})+'\n');
 const result=spawnSync(args[0],args.slice(1).map(String),{cwd:root,input,encoding:'utf8',maxBuffer:16*1024*1024});
 if(attempt){const id=commands.length;for(const stream of ['stdout','stderr'])fs.writeFileSync(path.join(attempt,`command-${id}.${stream}`),result[stream]??'');if(input!==undefined)fs.writeFileSync(path.join(attempt,`command-${id}.input`),input);commands.push({argv:args.map(String),status:result.status,signal:result.signal,error:result.error?.message,diagnostic});fs.writeFileSync(path.join(attempt,'commands.json'),JSON.stringify(commands,null,2)+'\n');}
 if(diagnostic===undefined)requireProcessSuccess(result,'LLBC U8 source '+args[0]);else{requireLeanRejection(result,'LLBC U8 refusal',diagnostic);assert.equal(result.stdout,'');}
 return result.stdout;
}
const installed=invoke(['rustup','target','list','--installed']).trim().split('\n');if(!installed.includes('wasm32-unknown-unknown'))throw Error(missingWasmDiagnostic.slice('Error: '.length));
attempt=freshRunDirectory(output);console.log('Fresh LLBC U8 switch attempt: '+attempt);
const inputs=['tools/verify_llbc_u8_switches.mjs','tools/llbc_u8_switch_fixture.rs','tools/llbc_u8_switch_bridge.rs','tools/llbc_u8_switch_native.rs','tools/llbc_u8_switch_wasm.rs','tools/llbc_u8_switch_assertions.mjs','tools/llbc_u8_switch_checks.mjs','tools/llbc_u8_switch_mutations.mjs','tools/lean_rejection.mjs','tools/llbc_unsigned_outputs.mjs','dist/scalar.mjs'];
const sourceInputHashes=Object.fromEntries(inputs.map(file=>[file,hash(path.join(root,file))]));
invoke(['cargo','build','--locked','--manifest-path','emitter/Cargo.toml','--target-dir',target,
 '--features','legacy-reference','--bin','scalar-unit-emit','--bin','scalar-unit-check','--bin','llbc-emit-js-legacy-reference']);
const emit=path.join(target,'debug/scalar-unit-emit'),checker=path.join(target,'debug/scalar-unit-check'),legacy=path.join(target,'debug/llbc-emit-js-legacy-reference');
const rows=cases(),bridgeRows=bridgeCases(),native=path.join(attempt,'native'),wasm=path.join(attempt,'control.wasm');
invoke(['rustc','--edition=2024','-C','overflow-checks=on','tools/llbc_u8_switch_native.rs','-o',native]);
invoke(['rustc','--edition=2024','--target=wasm32-unknown-unknown','--crate-type=cdylib','-C','overflow-checks=on','tools/llbc_u8_switch_wasm.rs','-o',wasm]);
const observations=text=>text.trimEnd().split('\n');
const nativeInput=data=>data.map(row=>[row.name,...row.args].join(' ')).join('\n')+'\n';
assert.deepEqual(observations(invoke([native],{input:nativeInput(rows)})),rows.map(row=>String(row.expected)));
assert.deepEqual(observations(invoke([native],{input:nativeInput(bridgeRows)})),bridgeRows.map(row=>String(row.expected)));
const copiedRuntime=path.join(attempt,'scalar.mjs');
fs.copyFileSync(path.join(root,'dist/scalar.mjs'),copiedRuntime);
assert.equal(hash(copiedRuntime),sourceInputHashes['dist/scalar.mjs'],'runtime changed between source hash and copy');
function extract(label,source,expectedProfile,targetName){
 const file=path.join(attempt,label+'.llbc');requireAbsent([file]);invoke([path.join(bundle,'charon'),'rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast','--dest-file='+file,'--','--crate-name=llbc_u8_switch_fixture','--crate-type=lib','--edition=2024','-C','overflow-checks=on',...(targetName?['--target='+targetName]:[]),path.join(root,source)]);
 const data=JSON.parse(fs.readFileSync(file));assert.equal(data.charon_version,'0.1.336');assert.equal(data.has_errors,false);const targets=data.translated.target_information;assert.equal(targets.length,1);assert(targets[0].key.length>0);assert.equal(targets[0].value.target_pointer_size*8,expectedProfile);if(targetName)assert.equal(targets[0].key,targetName);return {file,data,target:targets[0].key};
}
function manifest(label,roots){const file=path.join(attempt,label+'.json');fs.writeFileSync(file,JSON.stringify({roots,exports:roots.map((name,functionId)=>({name,function:functionId})),boundary:'checked_rust_scalars'}));return file;}
function emitModule(file,selected,module,diagnostic){const outputs=[module,module.replace(/\.mjs$/,'.d.mts')];requireAbsent(outputs);invoke([emit,'llbc',file,selected,module],{diagnostic});if(diagnostic)requireAbsent(outputs);else for(const output of outputs)assert(fs.statSync(output).isFile()&&fs.statSync(output).size>0);}
const profiles=[];
for(const [label,profile,targetName] of [['host',64,null],['wasm32',32,'wasm32-unknown-unknown']]){
 const extracted=extract(label,'tools/llbc_u8_switch_fixture.rs',profile,targetName),selected=manifest(label,names),module=path.join(attempt,label+'.mjs');emitModule(extracted.file,selected,module);
 const coreInput=rows.map(row=>[names.indexOf(row.name),...row.args].join(' ')).join('\n')+'\n';assert.deepEqual(observations(invoke([checker,'llbc',extracted.file,selected],{input:coreInput})),rows.map(row=>String(row.expected)));
 assert.equal(invoke(['node','tools/llbc_u8_switch_checks.mjs',module,'source',...(targetName?[wasm]:[])]),'U8 SWITCH SOURCE COMPLETE '+rows.length+'\n');
 const oldConfig=path.join(attempt,label+'-old-abi.json');fs.writeFileSync(oldConfig,JSON.stringify({owned_collections:true,readable_locals:true,export_only:names}));const direct=path.join(attempt,label+'-old-abi.mjs');requireAbsent([direct,direct.replace(/\.mjs$/,'.d.mts')]);invoke([legacy,extracted.file,direct,oldConfig]);
 assert.equal(invoke(['node','tools/llbc_u8_switch_checks.mjs',direct,'source',...(targetName?[wasm]:[])]),'U8 SWITCH SOURCE COMPLETE '+rows.length+'\n');
 const bridge=extract(label+'-bridge','tools/llbc_u8_switch_bridge.rs',profile,targetName),bridgeManifest=manifest(label+'-bridge',['bridge']),bridgeModule=path.join(attempt,label+'-bridge.mjs');emitModule(bridge.file,bridgeManifest,bridgeModule);
 assert.deepEqual(observations(invoke([checker,'llbc',bridge.file,bridgeManifest],{input:bridgeRows.map(row=>[0,...row.args].join(' ')).join('\n')+'\n'})),bridgeRows.map(row=>String(row.expected)));
 const oldBridge=path.join(attempt,label+'-legacy.mjs'),oldBridgeConfig=path.join(attempt,label+'-legacy.json');fs.writeFileSync(oldBridgeConfig,JSON.stringify({owned_collections:true,readable_locals:true,export_only:['bridge']}));requireAbsent([oldBridge,oldBridge.replace(/\.mjs$/,'.d.mts')]);invoke([legacy,bridge.file,oldBridge,oldBridgeConfig]);
 for(const file of [bridgeModule,oldBridge])assert.equal(invoke(['node','tools/llbc_u8_switch_checks.mjs',file,'bridge',...(targetName?[wasm]:[])]),'U8 SWITCH BRIDGE COMPLETE 256\n');
 const directory=path.join(attempt,label+'-negative');fs.mkdirSync(directory);const refusals=checkMutations(extracted.data,(name,data,diagnostic)=>{const input=path.join(directory,name+'.llbc');fs.writeFileSync(input,JSON.stringify(data));emitModule(input,selected,path.join(directory,name+'.mjs'),diagnostic);});assert.equal(refusals,28);
 const types=path.join(attempt,label+'-types.mts');fs.writeFileSync(types,`import * as m from './${label}.mjs';const a:number=m.boundary(255);const b:number=m.looping(1,3);\n// @ts-expect-error primitive numeric byte\nm.boundary(1n);\n// @ts-expect-error numeric count\nm.byte_state(0,true);\n`);invoke(['node',path.join(root,'node_modules/typescript/bin/tsc'),'--noEmit','--strict','--module','NodeNext',types]);
 profiles.push({label,profile,target:extracted.target,sourceCases:rows.length,sourceControl:targetName?'genuine Rust wasm32 (handwritten bounded scalar adapters)':'native host Rust',legacyBridgeCases:256,legacyBridge:'separate handwritten public-U32/private-byte source; current preserved legacy emitter, not direct public byte ABI',oldPublicByteAbi:'legacy emitter accepts the public byte ABI; same source cases',strictSwitchMutations:refusals,sourceSha256:hash(extracted.file),bridgeSourceSha256:hash(bridge.file)});
}
const rustcBinary=invoke(['rustup','which','rustc']).trim();assert(fs.statSync(rustcBinary).isFile());
const toolVersions={rustc:invoke([rustcBinary,'--version','--verbose']),cargo:invoke(['cargo','--version']),node:process.version};
const toolHashes=Object.fromEntries([emit,checker,legacy,rustcBinary,path.join(bundle,'charon'),path.join(bundle,'charon-driver')].map(file=>[file,hash(file)]));
const controlHashes={native:hash(native),wasm:hash(wasm),copiedRuntime:hash(copiedRuntime)};assert.equal(controlHashes.copiedRuntime,sourceInputHashes['dist/scalar.mjs']);
const publishedFiles=publishProfiles(output,attempt,profiles);
const report={complete:true,runDirectory:attempt,harnessSourceSha256:hash(fileURLToPath(import.meta.url)),sourceInputHashes,toolVersions,toolHashes,rustcBinary,controlHashes,reports:profiles,publishedFiles,target32:'checked genuine extraction/Wasm',limits:'behavioral source/native/Wasm/Core/Oxc evidence; no source/TypeFact/native JS/Oxc preservation proof; no scanner/slice admission'};
const bytes=JSON.stringify(report,null,2)+'\n';fs.writeFileSync(path.join(attempt,'report.json'),bytes);fs.writeFileSync(path.join(output,'report.json'),bytes);console.log('LLBC U8 SWITCH SOURCE COMPLETE\n'+bytes);
