// Light orchestration/static controls; no source extraction or compiler execution.
import test from 'node:test';import assert from 'node:assert/strict';import fs from 'node:fs';import os from 'node:os';import path from 'node:path';import {spawnSync} from 'node:child_process';import {fileURLToPath} from 'node:url';
import {cases,bridgeCases,names} from './llbc_u8_switch_assertions.mjs';import {checkMutations} from './llbc_u8_switch_mutations.mjs';import {requireMissingWasmRefusal} from './llbc_unsigned_outputs.mjs';
const root=fileURLToPath(new URL('..',import.meta.url));
test('complete byte corpus retains every input and separately bounded loop histories/bridge',()=>{
 const rows=cases();assert.equal(rows.length,2560);assert.equal(bridgeCases().length,256);
 for(const name of names)assert.equal(new Set(rows.filter(row=>row.name===name).map(row=>row.args[0])).size,256);
 assert.deepEqual(rows.filter(row=>row.name==='byte_state'&&row.args[0]===255).map(row=>row.expected),[255,1,1]);
 assert.equal(rows.find(row=>row.name==='local'&&row.args[0]===3).expected,31);
});
test('required real Wasm target refuses before cargo, retaining canonical prior report',()=>{
 const d=fs.mkdtempSync(path.join(os.tmpdir(),'u8-switch-target-'));try{
  fs.writeFileSync(path.join(d,'rustup'),'#!/bin/sh\nprintf "aarch64-apple-darwin\\n"\n',{mode:0o755});const marker=path.join(d,'cargo-called');fs.writeFileSync(path.join(d,'cargo'),'#!/bin/sh\ntouch "$CARGO_MARKER"\nexit 99\n',{mode:0o755});const output=path.join(d,'out');fs.mkdirSync(output);fs.writeFileSync(path.join(output,'report.json'),'prior accepted report');
  const result=spawnSync(process.execPath,[path.join(root,'tools/verify_llbc_u8_switches.mjs'),'/unused-bundle','--output-dir',output],{encoding:'utf8',env:{...process.env,PATH:d+path.delimiter+process.env.PATH,CARGO_MARKER:marker}});requireMissingWasmRefusal(result);assert(!fs.existsSync(marker));assert.equal(fs.readFileSync(path.join(output,'report.json'),'utf8'),'prior accepted report');assert.deepEqual(fs.readdirSync(output),['report.json']);
 }finally{fs.rmSync(d,{recursive:true,force:true});}
});
test('live/dead mutation adapter retains 28 distinct controls and matched positives',()=>{
 const source=JSON.parse(fs.readFileSync(path.join(root,'emitter/tests/fixtures/switches/u32.llbc'),'utf8').replaceAll('\"U32\"','\"U8\"'));source.translated.fun_decls[0].Ok.item_meta.name.Untagged.elem.Ident[0]='boundary';
 const original=structuredClone(source),rows=[];assert.equal(checkMutations(source,(name,data,diagnostic)=>rows.push({name,data,diagnostic})),28);assert.deepEqual(source,original);assert.equal(rows.filter(row=>row.diagnostic===undefined).length,2);assert.equal(rows.length,30);assert.equal(new Set(rows.map(row=>row.name)).size,30);
 const duplicate=structuredClone(source);duplicate.translated.fun_decls.push({Ok: structuredClone(duplicate.translated.fun_decls[0].Ok)});assert.throws(()=>checkMutations(duplicate,()=>{}));
});
test('mandatory hooks retain strict guards, report-last publication and legacy public byte ABI check',()=>{
 const script=fs.readFileSync(path.join(root,'tools/verify_llbc_u8_switches.mjs'),'utf8');for(const needle of ['requireProcessSuccess(result','requireLeanRejection(result','freshRunDirectory(output)','publishProfiles(output,attempt,profiles)',"invoke([legacy,extracted.file,direct,oldConfig])",'sourceInputHashes','strictSwitchMutations:refusals'])assert(script.includes(needle),needle);
 assert(!script.includes('rmSync'));assert(!script.includes('requireLeanSuccess'));
 const gate=fs.readFileSync(path.join(root,'tools/verify.py'),'utf8');assert(gate.includes('verify_llbc_u8_switches(args.aeneas_dir.resolve(), native_env)'));assert(gate.includes('LLBC U8 SWITCH PASS'));
});

test('second u32 argument boundary checks are noncoercive and full width',()=>{
 const text=fs.readFileSync(path.join(root,'tools/llbc_u8_switch_assertions.mjs'),'utf8');
 assert(text.includes("['looping','byte_state']"));assert(text.includes('module[name](1,value)'));assert(text.includes('2**32'));
 const controller=fs.readFileSync(path.join(root,'tools/verify_llbc_u8_switches.mjs'),'utf8');
 for(const needle of ['dist/scalar.mjs','hash(copiedRuntime)',"['rustup','which','rustc']",'rustcBinary,','native:hash(native)','wasm:hash(wasm)'])assert(controller.includes(needle),needle);
});
