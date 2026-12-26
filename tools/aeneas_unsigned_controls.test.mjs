// Synthetic process/text controls only; no compiler, extraction or Lean runs.
import{test}from'node:test';import assert from'node:assert/strict';
import{mkdtempSync,writeFileSync,readFileSync,rmSync}from'node:fs';import{tmpdir}from'node:os';import{join}from'node:path';
import{runUnsignedRefusal,wrongUnsignedLiteral,forgeUnsignedCast,checkUnsignedWhole,checkUnsignedBytes,checkUnsignedFalseClaim,unsignedRefusals}from'./aeneas_unsigned_controls.mjs';
import{names,requests}from'./aeneas_unsigned_checks.mjs';
const chars=s=>'(String.ofList ['+[...s].map(c=>'Char.ofNat '+c.codePointAt(0)).join(',')+'])';
const json='{"functions":[{"body":["ret",["cast","u8",["param",0]]]}]}';
const certificate='def program0 : Tree := (.ret (.cast .u8 (.param 0)))\ntheorem callee_eq0 : True := by trivial\n#print axioms callee_eq0\ntheorem source_eq0 : True := by trivial\n#print axioms source_eq0\ntheorem bytes_chunk0 : encode (.cast .u8 (.param 0)) = '+chars('["cast","u8",["param",0]]')+' := by rfl\n';
const callee="'AeneasCallsArtifact.callee_eq0' depends on axioms: [propext]\n",source="'AeneasCallsArtifact.source_eq0' depends on axioms: [propext]\n",final="'AeneasCallsArtifact.json_matches' depends on axioms: [propext]\n";
const positive=stdout=>({status:0,signal:null,stdout,stderr:''});
test('all fixed-width observations and seeded cases remain present',()=>{assert.equal(names.length,12);assert.equal(requests.length,707);assert.equal(requests.filter(([n])=>n==='widen').length,256);});
test('literal byte mutation requires one actual target',()=>{assert.equal(wrongUnsignedLiteral('["byte_literal",255]'),'["byte_literal",254]');for(const s of['missing','["byte_literal",255]["byte_literal",255]'])assert.throws(()=>wrongUnsignedLiteral(s));});
test('coherent cast control changes IR and every byte witness, preserving callee claims',()=>{
 const m=forgeUnsignedCast(certificate,json);assert(m.json.includes('["cast","u32",["param",0]]'));assert(m.certificate.includes('(.cast .u32 (.param 0))'));assert(!m.byteOnly.includes('theorem source_eq0'));assert(m.byteOnly.includes('theorem callee_eq0'));
 for(const [c,j] of[[certificate,'missing'],['missing',json]])assert.throws(()=>forgeUnsignedCast(c,j));
 checkUnsignedWhole(positive(callee+source+final),certificate,json);checkUnsignedBytes(positive(callee+final),m.byteOnly,m.json);
 for(const result of[positive(''),positive(final),positive(callee+source+final+'sorryAx'),{...positive(callee+source+final),signal:'SIGTERM'}])assert.throws(()=>checkUnsignedWhole(result,certificate,json));
 assert.throws(()=>checkUnsignedBytes(positive(callee+source+final),m.byteOnly,m.json));
});
test('source forgery requires real checking failure and never resource/process outcomes',()=>{
 const good={status:1,signal:null,stdout:'error: Tactic `rfl` failed',stderr:''};checkUnsignedFalseClaim(good);
 for(const change of[{status:0},{status:2},{signal:'SIGKILL'},{error:new Error('spawn')},{stdout:'error: unknown constant'},{stderr:'out of memory'}])assert.throws(()=>checkUnsignedFalseClaim({...good,...change}));
});
test('normal exact exporter refusals remain distinct and every output absence is checked',()=>{
 const dir=mkdtempSync(join(tmpdir(),'unsigned-refusals-'));const paths=[join(dir,'refused.json'),join(dir,'Refused.lean')];
 const diagnostics={unsupported_add:'shifts are currently limited to u32 and u64',unsupported_usize:'unsupported or erased nominal functional type: Aeneas.Std.Usize',unsupported_signed:'unsupported or erased nominal functional type: Aeneas.Std.I32'};
 try{
  for(const name of Object.keys(unsignedRefusals)){
   const good={status:1,signal:null,stdout:'',stderr:'uncaught exception: '+diagnostics[name]+'\n'};runUnsignedRefusal(name,paths,()=>good);
   for(const change of[{status:0},{status:2},{status:137},{signal:'SIGKILL'},{error:new Error('spawn')},{stdout:'out of memory'},{stderr:good.stderr+'unexpected diagnostic\n'}])assert.throws(()=>runUnsignedRefusal(name,paths,()=>({...good,...change})));
   for(const path of paths){writeFileSync(path,'sentinel');let called=false;assert.throws(()=>runUnsignedRefusal(name,paths,()=>{called=true;return good}));assert.equal(called,false);assert.equal(readFileSync(path,'utf8'),'sentinel');rmSync(path);}
   assert.throws(()=>runUnsignedRefusal(name,paths,()=>{writeFileSync(paths[0],'unexpected');return good}));rmSync(paths[0]);
  }
  const stale={status:1,signal:null,stdout:'',stderr:'uncaught exception: shifts are currently limited to u32\n'};
  assert.throws(()=>runUnsignedRefusal('unsupported_add',paths,()=>stale),{
   actual:stale.stderr.trimEnd(),expected:'uncaught exception: '+diagnostics.unsupported_add,
  });
  assert.throws(()=>runUnsignedRefusal('other',paths,()=>assert.fail('unknown refusal invoked')));
 }finally{rmSync(dir,{recursive:true,force:true})}
});
test('the u8 shift control matches the current exporter diagnostic',()=>{
 const source=readFileSync(new URL('../proof/ExportAeneasScalar.lean',import.meta.url),'utf8');assert.equal(source.split('throwError "shifts are currently limited to u32 and u64"').length,2);
 const harness=readFileSync(new URL('./aeneas_unsigned.mjs',import.meta.url),'utf8');assert(harness.includes("mkdtempSync(join(outputRoot,'run-'))"));assert(!harness.includes('rmSync'));assert(harness.indexOf('report.complete=true')<harness.indexOf("copyFileSync(join(out,'report.json')"));assert(harness.includes("exporter=join(root,'proof/RunAeneasScalar.lean')"));assert(harness.includes('requireProcessSuccess(result,label)'));
 const build=readFileSync(new URL('./build.sh',import.meta.url),'utf8');assert(build.indexOf('-o "$1/ExportAeneasScalar.olean"')<build.indexOf('check node "$2/tools/aeneas_unsigned.mjs"'));

});
