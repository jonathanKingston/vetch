import test from 'node:test';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {profileCases} from './aeneas_scanner_controls.mjs';
test('profile mutations are distinct and preserve original inputs',()=>{
 const doc={source_target:{version:1,pointer_bytes:8,lean_pointer_bits:64,llbc_bytes:2,llbc_sha256:'a'.repeat(64),lean_sha256:'b'.repeat(64),target_key:'actual'}};
 const manifest={source_artifacts:{module_name:'Scanner',lean_module:'module',llbc:JSON.stringify({has_errors:false,charon_version:'0.1.343',translated:{preset:'Aeneas',target_information:[{key:'actual',value:{target_pointer_size:8}}]}})}};
 const before=JSON.stringify([doc,manifest]),mutations=new Set();
 for(const control of profileCases()){
  const d=structuredClone(doc),m=structuredClone(manifest);control.mutate(d,m);const result=JSON.stringify([d,m]);assert.notEqual(result,before);assert(!mutations.has(result));mutations.add(result);assert.equal(JSON.stringify([doc,manifest]),before);
  if(m.source_artifacts&&m.source_artifacts.llbc!==manifest.source_artifacts.llbc&&!['llbc-bytes'].includes(control.name)){
   assert.equal(d.source_target.llbc_bytes,Buffer.byteLength(m.source_artifacts.llbc));assert.equal(d.source_target.llbc_sha256,createHash('sha256').update(m.source_artifacts.llbc).digest('hex'));
  }
 }
 assert.equal(mutations.size,21);
});
