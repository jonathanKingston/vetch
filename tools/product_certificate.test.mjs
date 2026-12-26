import { llbcDecls } from './llbc.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
// Lightweight text/control tests; none of these fixtures are Lean proof evidence.
import {test} from 'node:test';
import assert from 'node:assert/strict';
import {forgeProductDecoder,withoutSelectedDecoderClaims} from './product_certificate.mjs';
import {requireAeneasExporterRejection,requireLeanSuccess} from './lean_rejection.mjs';
import {readFileSync,mkdtempSync,writeFileSync,existsSync,rmSync} from 'node:fs';
import {join} from 'node:path';
import {tmpdir} from 'node:os';
import {runInNewContext} from 'node:vm';
import {loopNames,loopRequests,normalizeLoopRow} from './aeneas_loop_checks.mjs';
function fixture(){return [
 'theorem callee_eq0 : True := by trivial',
 '#print axioms callee_eq0',
 'theorem callee_eq1 : True := by trivial',
 '#print axioms callee_eq1',
 'def program0 : Tree := (.ret (.record 0 []))',
 'def loopDecode0 : Value → Option State',
 '  | Value.record 0 [value] => some value',
 '  | _ => none',
 'theorem loopDecode0_roundtrip : True := by trivial',
 'theorem loopDecode0_sound : True := by trivial',
 'theorem loopStep_eq0 : True := by',
 '  scalar_finish [original_source0]',
 'theorem source_eq0 : True := by trivial',
 '#print axioms source_eq0',
 'def loopDecode1 : Value → Option Other',
 '  | Value.record 1 [Value.record 0 [value]] => some value',
 '  | _ => none',
 'theorem loopDecode1_roundtrip : True := by trivial',
 'theorem loopDecode1_sound : True := by trivial',
 'theorem loopStep_eq1 : True := by',
 '  scalar_finish [original_source1]',
 'theorem source_eq1 : True := by trivial',
 '#print axioms source_eq1',
 'theorem bytes_chunk0 : encode program0 = original_bytes := by rfl',
 'theorem program_bytes0 : encode program0 = original_bytes := by rfl',
 'theorem json_matches : True := by trivial',
 ''
 ].join('\n')}
const json=()=>JSON.stringify({functions:[{name:'LoopProof.record_loop',result:{record:0}},{name:'LoopProof.other_loop',result:{record:1}}]});
test('decoder mutation changes only the selected decoder body; bytes/source/siblings remain exact',()=>{
 const before=fixture(),m=forgeProductDecoder(before,json(),'LoopProof.record_loop');
 assert.equal(m.certificate,before.replace('  | Value.record 0 [value]','  | Value.record 1 [value]'));
 assert.equal(m.json,json());assert.equal(m.program,0);
 assert(m.certificate.includes('Value.record 1 [Value.record 0 [value]]'));
 const control=withoutSelectedDecoderClaims(m);
 for(const line of before.split('\n').filter(line=>line.includes('program')||line.includes('bytes_')||line.includes('loopStep_')||line.includes('source_eq1')||line.includes('loopDecode1')||line.includes('original_source')))assert(control.includes(line));
 assert(!control.includes('theorem loopDecode0_roundtrip'));
 assert(!control.includes('theorem loopDecode0_sound'));
 assert(!control.includes('theorem source_eq0'));
 assert(control.includes('theorem json_matches'));
});
test('ambiguous/malformed decoder identity or control boundaries fail before a proof job',()=>{
 const before=fixture();
 for(const text of[before.replace('def loopDecode0 :','def changed0 :'),before+before,before.replace('Value.record 0 [value]','Value.record 2 [value]')])assert.throws(()=>forgeProductDecoder(text,json(),'LoopProof.record_loop'));
 for(const document of[{}, {functions:[]}, {functions:[{name:'LoopProof.record_loop',result:'u32'}]}, {functions:[{name:'LoopProof.record_loop',result:{record:-1}}]}, {functions:[{name:'LoopProof.record_loop',result:{record:0}},{name:'LoopProof.record_loop',result:{record:0}}]}])assert.throws(()=>forgeProductDecoder(before,JSON.stringify(document),'LoopProof.record_loop'));
 const m=forgeProductDecoder(before,json(),'LoopProof.record_loop');
 for(const text of[m.certificate.replace('#print axioms source_eq0','missing marker'),m.certificate.replace('theorem loopStep_eq0','theorem different_step0'),m.certificate.replace('theorem loopDecode0_sound','theorem extra : True := by trivial\ntheorem loopDecode0_sound')])assert.throws(()=>withoutSelectedDecoderClaims({...m,certificate:text}));
});
test('public-product admission accepts only its exact normal exit1 and rejects resource/process failure',()=>{
 const result={status:1,signal:null,stdout:'',stderr:'uncaught exception: public product signatures are outside current admission\n'};
 const reason={kind:'public-product-signature'};
 requireAeneasExporterRejection(result,'public product',reason);
 for(const change of[{status:0},{status:2},{status:124},{status:125},{status:null},{signal:'SIGABRT'},{error:new Error('spawn')},{stderr:result.stderr+'uncaught exception: another failure\n'},{stdout:'error: out-of-memory'},{stdout:'failed to allocate'},{stderr:'uncaught exception: unrelated error\n'}])assert.throws(()=>requireAeneasExporterRejection({...result,...change},'public product',reason));
});
test('expanded cohort is exactly400 distinct total cases, retaining the240-case prefix',()=>{
 const rows=loopRequests();assert.equal(rows.length,400);assert.equal(new Set(rows.map(row=>row.join(','))).size,400);
 assert.deepEqual([...new Set(rows.slice(0,240).map(row=>row[0]))].sort((a,b)=>a-b),[0,1,2,3,4,5,6]);
 assert.deepEqual([...new Set(rows.slice(240).map(row=>row[0]))].sort((a,b)=>a-b),[7,8,9,10]);
 assert.equal(loopNames.length,11);
 assert.deepEqual(loopNames.map((_,id)=>rows.filter(row=>row[0]===id).length),[60,20,10,30,30,30,60,20,20,60,60]);
});
test('snapshot normalization keeps nested fields and scalar observations',()=>{
 assert.equal(normalizeLoopRow('{"b":{"value":7,"enabled":false},"a":0}'),'{"a":0,"b":{"enabled":false,"value":7}}');
 for(const value of['panic','unit','0','4294967295'])assert.equal(normalizeLoopRow(value),value);
});

const completedJSON="'AeneasCallsArtifact.json_matches' depends on axioms:";
function harnessBlock(start,end){
 const source=readFileSync(new URL('./aeneas_loop_export.mjs',import.meta.url),'utf8');
 assert.equal(source.split(start).length,2);assert.equal(source.split(end).length,2);
 return source.slice(source.indexOf(start),source.indexOf(end,source.indexOf(start)));
}
test('actual public-product harness refuses either stale output before spawning; retains paired sentinels',()=>{
 const block=harnessBlock('// Products are internal aggregates;','const manifest=join(out,');
 const out=mkdtempSync(join(tmpdir(),'product-refusal-block-'));let spawned=0;
 const jsonPath=join(out,'public-product.json'),certPath=join(out,'PublicProduct.lean');
 const success={status:1,signal:null,stdout:'',stderr:'uncaught exception: public product signatures are outside current admission\n'};
 const context=spawnSync=>({assert,join,out,root:'/source',env:{},existsSync,requireAeneasExporterRejection,spawnSync});
 try{
  for(const stale of[[jsonPath],[certPath],[jsonPath,certPath]]){
   for(const p of stale)writeFileSync(p,'sentinel:'+p);
   spawned=0;assert.throws(()=>runInNewContext(block,context(()=>{spawned++;return success})),/must not preexist/);
   assert.equal(spawned,0);
   for(const p of stale){assert.equal(readFileSync(p,'utf8'),'sentinel:'+p);rmSync(p);}
  }
  runInNewContext(block,context(()=>{spawned++;return success}));assert.equal(spawned,1);
  for(const output of[jsonPath,certPath]){
   assert.throws(()=>runInNewContext(block,context(()=>{writeFileSync(output,'unexpected');return success})));
   rmSync(output);
  }
 }finally{rmSync(out,{recursive:true,force:true});}
});
test('actual all-claims harness requires final JSON completion on stdout, not quiet exit0',()=>{
 const block=harnessBlock('const proofArgs=','const originalJSON=');
 const result={status:0,signal:null,stdout:'',stderr:''};
 const claims=Array.from({length:24},(_,i)=>['callee_eq','source_eq'].map(kind=>'theorem '+kind+i+' : True := by trivial\n#print axioms '+kind+i+'\n').join('')).join('');
 const context=output=>({spawnSync:()=>output,requireClosedCompletion,readFileSync:p=>p==='/doc'?JSON.stringify({functions:Array(24).fill({})}):claims,doc:'/doc',certificate:'/certificate',root:'/source',env:{},assert,process:{stdout:{write(){}}}});
 for(const output of[result,{...result,stderr:completedJSON}])assert.throws(()=>runInNewContext(block,context(output)),/completion ledger missing/);
 const ledgers=Array.from({length:24},(_,i)=>['callee_eq','source_eq'].map(kind=>"'AeneasCallsArtifact."+kind+i+"' depends on axioms: [propext]\n").join('')).join('');
 for(const change of[ledgers.replace("'AeneasCallsArtifact.callee_eq6' depends on axioms:",'missing'),ledgers+"'AeneasCallsArtifact.source_eq3' depends on axioms:"])assert.throws(()=>runInNewContext(block,context({...result,stdout:change+completedJSON})),/incomplete\/extra checked source ledgers/);
 runInNewContext(block,context({...result,stdout:ledgers+completedJSON+' [propext]\n'}));
});
test('actual wrong-decoder byte-positive harness requires completion and restores the original artifact',()=>{
 const block=harnessBlock('const decoderMutation=','// Products are internal aggregates;');
 for(const completed of[false,true]){
  let rejected=0;const writes=[];
  const context={forgeProductDecoder,withoutSelectedDecoderClaims,originalCert:fixture(),originalJSON:json(),certificate:'/artifact',writeFileSync:(p,text)=>writes.push([p,text]),requireClosedCompletion,spawnSync:()=>({status:0,signal:null,stdout:completed?"'AeneasCallsArtifact.callee_eq0' depends on axioms: [propext]\n'AeneasCallsArtifact.callee_eq1' depends on axioms: [propext]\n'AeneasCallsArtifact.source_eq1' depends on axioms: [propext]\n"+completedJSON:'',stderr:''}),proofArgs:[],root:'/source',env:{},completedJSON,auditClaims:(stdout,omitted)=>{assert.deepEqual(Array.from(omitted),[0]);assert(stdout.includes(completedJSON));},rejected:()=>{rejected++;}};
  if(completed)runInNewContext(block,context);else assert.throws(()=>runInNewContext(block,context),/completion ledger missing/);
  assert.equal(rejected,completed?1:0);
  assert.equal(writes.at(-1)[1],fixture(),'finally restores every source/codec claim');
 }
});
test('shared approved success interface rejects empty/wrong-stream completion and fatal exit0',()=>{
 const result={status:0,signal:null,stdout:completedJSON,stderr:''};
 requireLeanSuccess(result,'complete',completedJSON);
 for(const output of[{...result,stdout:''},{...result,stdout:'',stderr:completedJSON},{...result,stderr:'interrupted'},{...result,stderr:'out-of-memory'},{...result,stdout:completedJSON+' [sorryAx]'},{...result,stderr:'sorryAx'}])assert.throws(()=>requireLeanSuccess(output,'complete',completedJSON));
 assert.throws(()=>requireLeanSuccess(result,'complete',''));
 assert.throws(()=>requireLeanSuccess(result,'complete'));
});

test('handwritten alias fixture pairs remain explicit, distinct and unexecuted',()=>{
 const directory=new URL('./fixtures/product-alias-guard/',import.meta.url);
 const read=name=>JSON.parse(readFileSync(new URL(name,directory),'utf8'));
 const plan=read('cases.json'),translation=read('translation.json'),source=read('source.llbc.json');
 assert.equal(plan.executed,false);assert(plan.scope.includes('not fresh Rust'));
 const lean=readFileSync(new URL('ProductAliasGuard.lean',directory),'utf8');
 for(const line of['abbrev GoodUnit := Unit','abbrev BadWord := U32','abbrev BadFlag := Bool','abbrev BadProduct := U32 × Bool','abbrev OrdinaryProduct := U32 × Bool'])assert(lean.split('\n').includes(line),'fixture alias definition drifted: '+line);
 assert(lean.includes('def private_product (value : BadProduct)'));
 assert(lean.includes('def ordinary_private (value : OrdinaryProduct)'));
 assert.equal(plan.cases.length,5);assert(plan.cases.every(row=>row.diagnosticCaptured===false&&!Object.hasOwn(row,'diagnostic')));
 assert.deepEqual(translation.types.map(row=>row.def_id),llbcDecls(source.translated.type_decls).map(row=>row.def_id));
 assert.equal(new Set(translation.types.map(row=>row.lean_name)).size,4);
 assert(llbcDecls(source.translated.type_decls).every(row=>row.kind.Struct.length===0));
 assert.deepEqual(llbcDecls(source.translated.trait_impls),[]);
 assert(translation.types.some(row=>row.lean_name==='ProductAliasGuard.GoodUnit'));
 assert(!translation.types.some(row=>row.lean_name==='ProductAliasGuard.OrdinaryProduct'));
 assert(plan.cases.some(row=>row.root==='ProductAliasGuard.ordinary_product'&&row.expected==='complete-positive'));
});

// Pinned only after validation-01 captured all3 actual synthetic alias refusals.
test('captured nominal alias invariant requires its exact diagnostic and normal exit1',()=>{
 const result={status:1,signal:null,stdout:'',stderr:'uncaught exception: nominal metadata does not describe a monomorphic Unit alias\n'};
 const reason={kind:'nominal-unit-alias'};
 requireAeneasExporterRejection(result,'registered alias',reason);
 for(const change of[{status:0},{status:2},{status:124},{status:125},{status:null},{signal:'SIGABRT'},{error:new Error('spawn')},{stderr:result.stderr+'uncaught exception: extra\n'},{stdout:'out-of-memory'},{stdout:'out of memory'},{stdout:'failed to allocate'},{stdout:'unexpected checking error'},{stderr:'uncaught exception: another invariant\n'}])assert.throws(()=>requireAeneasExporterRejection({...result,...change},'registered alias',reason));
});
