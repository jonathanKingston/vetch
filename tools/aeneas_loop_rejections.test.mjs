// Lightweight guard tests against retained source-bound diagnostic receipts.
import {test} from 'node:test';
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {requireLoopAdapterRejection} from './aeneas_loop_rejections.mjs';
import {requireKernelFalseClaim} from './lean_rejection.mjs';
const receipt=JSON.parse(readFileSync(new URL('./fixtures/pr46-47-loop-adapter-refusals.json',import.meta.url)));
const byteVariantText=readFileSync(new URL('./fixtures/pr64-loop-result-adapter-refusals.json',import.meta.url),'utf8');
const byteVariant=JSON.parse(byteVariantText);
const sliceVariantText=readFileSync(new URL('./fixtures/scanner-loop-result-adapter-refusals.json',import.meta.url),'utf8');
const sliceVariant=JSON.parse(sliceVariantText);
const vectorText=readFileSync(new URL('./fixtures/vector-loop-result-adapter-refusals.json',import.meta.url),'utf8');
const vectorVariant=JSON.parse(vectorText);
const appendAware=JSON.parse(readFileSync(new URL('./fixtures/append-loop-result-adapter-refusals.json',import.meta.url)));
const optionalAware=JSON.parse(readFileSync(new URL('./fixtures/optional-u32-loop-result-adapter-refusals.json',import.meta.url)));
const vectorLength=JSON.parse(readFileSync(new URL('./fixtures/vector-length-loop-result-adapter-refusals.json',import.meta.url)));
const optionText=readFileSync(new URL('./fixtures/option-loop-result-adapter-refusals.json',import.meta.url),'utf8');
const optionVariant=JSON.parse(optionText);
const actionText=readFileSync(new URL('./fixtures/action-result-loop-result-adapter-refusals.json',import.meta.url),'utf8');
const actionVariant=JSON.parse(actionText);
const combinedText=readFileSync(new URL('./fixtures/combined-option-loop-result-adapter-refusals.json',import.meta.url),'utf8');
const current=JSON.parse(combinedText);
const replayText=readFileSync(new URL('./fixtures/large-encoding-loop-replay.json',import.meta.url));
const replay=JSON.parse(replayText);
const signed=JSON.parse(readFileSync(new URL('./fixtures/signed-fields-loop-replay.json',import.meta.url)));
const resultValues=JSON.parse(readFileSync(new URL('./fixtures/result-values-loop-result-adapter-refusals.json',import.meta.url)));
const hash=text=>createHash('sha256').update(text).digest('hex');
for(const [kind,row] of Object.entries(receipt.cases))test('exact retained loop adapter case '+kind,()=>{
 const file='/fresh/'+row.argv.at(-1).split('/').at(-1);
 const result={status:row.status,signal:row.signal,stdout:row.rawStreams.stdout.replaceAll(row.argv.at(-1),file),stderr:row.rawStreams.stderr};
 for(const stream of ['stdout','stderr'])assert.equal(hash(row.rawStreams[stream]),row[stream+'Sha256']);
 requireLoopAdapterRejection(result,kind,file,row.mutatedSource);
 for(const patch of [{status:0},{status:2},{status:124},{status:125},{status:137},{status:null},{signal:'SIGKILL'},{error:new Error('spawn')},{stdout:result.stdout+'\nout of memory'},{stderr:'maximum number of heartbeats'},{stdout:'error: unsolved goals\n⊢ False'}])assert.throws(()=>requireLoopAdapterRejection({...result,...patch},kind,file,row.mutatedSource));
 assert.throws(()=>requireLoopAdapterRejection(result,kind,file,row.mutatedSource+' '));
 assert.throws(()=>requireLoopAdapterRejection(result,'unknown',file,row.mutatedSource));
 if(kind!=='decoder')assert.throws(()=>requireKernelFalseClaim(result,'global matcher stays narrow'));
});
test('captured adapter mutations match the actual current test-only source',()=>{
 const cases=[['swap','AeneasLoopStateTests.lean','.cont [n1, b, a]','.cont [n1, a, b]'],['unused-effect','AeneasLoopStateTests.lean','let _unused ← value + 1#u32','let _unused := value'],['result','AeneasLoopResultTests.lean','.done (.uint a)','.done (.uint b)'],['decoder','AeneasLoopResultTests.lean','| .uint value => some value','| .uint value => some 0#u32']];
 for(const [kind,file,from,to] of cases){const source=readFileSync(new URL('../proof/'+file,import.meta.url),'utf8');assert.equal(source.split(from).length,2);assert.equal(source.replace(from,to),(resultValues.cases[kind]??current.stateReplay.cases[kind]).mutatedSource)}
});

function checkReplayCapture(capture, kinds, requiredLedgers) {
 assert.deepEqual(Object.keys(capture.cases).sort(),kinds);
 for(const[kind,row]of Object.entries(capture.cases)){
  assert.equal(row.positive.requiredLedgers,requiredLedgers);assert.equal(row.positive.sourceSha256,capture.positiveSourceSha256);
  const file='/fresh/CurrentResultTests.lean',result={status:row.status,signal:row.signal,stdout:row.rawStreams.stdout.replaceAll(row.argv.at(-1),file),stderr:row.rawStreams.stderr};
  assert.equal(row.error,null);for(const stream of['stdout','stderr'])assert.equal(hash(row.rawStreams[stream]),row[stream+'Sha256']);
  requireLoopAdapterRejection(result,kind,file,row.mutatedSource);
  if(kind!=='decoder')assert.throws(()=>requireKernelFalseClaim(result,'global matcher stays narrow for a source-bound goal'));
  for(const patch of[{status:0},{status:2},{status:137},{signal:'SIGKILL'},{error:new Error('spawn')},{stdout:result.stdout+'out of memory'},{stdout:'error: unknown constant'}])assert.throws(()=>requireLoopAdapterRejection({...result,...patch},kind,file,row.mutatedSource));
  assert.throws(()=>requireLoopAdapterRejection(result,kind,file,row.mutatedSource+' '));
 }
}

function checkResultCapture(capture) { checkReplayCapture(capture,['decoder','result'],4); }

test('prior byte-variant result captures stay immutable and use strict refusal guards',()=>{
 assert.equal(hash(byteVariantText),'e5724a390cc4bba08017fa72a4b3b27b977be8f46b5671b3c403cb6d78ae7cac');
 checkResultCapture(byteVariant);
});

test('prior slice-aware captures remain immutable and strictly checked',()=>{assert.equal(hash(sliceVariantText),'233515471f28f17c32090448231a2362cdb12f5146ae9316400f0ddae8248ad4');checkResultCapture(sliceVariant);});

test('combined Option captures bind current model and positive source bytes',()=>{
 assert.deepEqual(Object.keys(current.models).sort(),['AeneasBorrowedText','AeneasEncoding','AeneasLoopResult','AeneasLoopState','AeneasScalar','AeneasSourceTarget','AeneasUnsigned']);
 // Retain both older captures. The signed replay must check every live
 // model and reproduce the original four positive result ledgers.
 assert.equal(hash(replayText),'50da1017128179fb244d2fe4f9d8b299dda220820b51a3b3460f99c4f64a8ee1');
 assert.equal(signed.previousSha256,hash(replayText));
 assert.equal(signed.receiptSha256,hash(combinedText));
 assert.deepEqual(signed.kernelFlags,current.kernelFlags);
 assert.deepEqual(Object.keys(signed.models).sort(),Object.keys(current.models).sort());
 assert.equal(signed.actualSourceSha256,replay.actualSourceSha256);
 assert.deepEqual(signed.positives.AeneasLoopStateTests,replay.positives.AeneasLoopStateTests);
 assert.deepEqual(signed.positives.AeneasLoopResultTests,
    {...replay.positives.AeneasLoopResultTests,sourceSha256:signed.positiveSourceSha256});
 assert.equal(hash(combinedText),'6387f871aeb60736f02ecb0db51b2957e3551b438c11dce1e4edc2ebc5e1d4cb');
 assert.equal(replay.receiptSha256,hash(combinedText));
 assert.deepEqual(replay.kernelFlags,current.kernelFlags);
 assert.deepEqual(Object.keys(replay.models).sort(),Object.keys(current.models).sort());
 // The borrowed choice lemmas affect the model hash. Every positive
 // ledger and normalized negative stream must reproduce exactly.
 const text=JSON.parse(readFileSync(new URL('./fixtures/text-values-loop-replay.json',import.meta.url)));
 assert.equal(text.previousSha256,'e6a80457d5f11c63c7c92e11f725aca0dcb3702c24e182df2eaebb3a601b6614');
 assert.equal(text.previousSha256,hash(readFileSync(new URL('./fixtures/signed-fields-loop-replay.json',import.meta.url))));
 assert.deepEqual(Object.keys(text.models).sort(),Object.keys(signed.models).sort());
 for(const k of ['kernelFlags','receiptSha256','actualSourceSha256','positiveSourceSha256','positives','refusals'])
  assert.deepEqual(text[k],signed[k],k);
 for(const [model,row] of Object.entries(replay.models)){
  // Result<T, E> values changed AeneasScalar and AeneasEncoding; the loop
  // decoder refusals were captured again against them.
  const pinned=resultValues.models[model]??text.models[model];
  assert.equal(hash(readFileSync(new URL('../proof/'+model+'.lean',import.meta.url),'utf8')),pinned.sourceSha256,model);
  if(model!=='AeneasScalar'&&model!=='AeneasEncoding')assert.equal(pinned.sourceSha256,text.models[model].sourceSha256,model);
  if(model!=='AeneasBorrowedText')assert.equal(text.models[model].sourceSha256,signed.models[model].sourceSha256,model);
  if(model!=='AeneasScalar')assert.equal(signed.models[model].sourceSha256,row.sourceSha256,model);
  if(model!=='AeneasEncoding')assert.equal(row.sourceSha256,current.models[model].sourceSha256,model);
 }
 assert.deepEqual(Object.keys(replay.refusals).sort(),['decoder','result','swap','unused-effect']);
 for(const [suite,capture] of [['AeneasLoopStateTests',current.stateReplay],['AeneasLoopResultTests',current]]){
  for(const [kind,row] of Object.entries(capture.cases)){
   assert.deepEqual(replay.positives[suite],row.positive);
   assert.deepEqual(replay.refusals[kind],{
    inputSha256:hash(row.mutatedSource),status:row.status,
    stdoutSha256:hash(row.rawStreams.stdout.replaceAll(row.argv.at(-1),'/fresh/Negative.lean')),
    stderrSha256:hash(row.rawStreams.stderr),
   });
  }
 }
 const resultSource=readFileSync(new URL('../proof/AeneasLoopResultTests.lean',import.meta.url),'utf8');
 assert.equal(hash(resultSource),resultValues.positiveSourceSha256);
 const source=resultSource.replace('  | resOk _ | resErr _ => cases decoded\n','');
 assert.equal(hash(source),signed.positiveSourceSha256);
 assert.equal(hash(source.replace('  | signed _ => cases decoded\n','')),current.positiveSourceSha256);
 assert.deepEqual(Object.keys(signed.refusals).sort(),Object.keys(replay.refusals).sort());
 for(const kind of ['swap','unused-effect']) assert.deepEqual(signed.refusals[kind],replay.refusals[kind]);
 for(const [kind,row] of Object.entries(signed.cases)){
  const old=current.cases[kind];
  const prior=old.rawStreams.stdout.replaceAll(old.argv.at(-1),row.argv.at(-1));
  // The additional impossible case shifts only the later result error by one line.
  assert.equal(row.rawStreams.stdout,kind==='result'?prior.replace(':57:2: error:',':58:2: error:'):prior);
  assert.equal(row.rawStreams.stderr,old.rawStreams.stderr);
  assert.deepEqual(row.positive,signed.positives.AeneasLoopResultTests);
  assert.deepEqual(signed.refusals[kind],{
   inputSha256:hash(row.mutatedSource),status:row.status,
   stdoutSha256:hash(row.rawStreams.stdout.replaceAll(row.argv.at(-1),'/fresh/Negative.lean')),
   stderrSha256:hash(row.rawStreams.stderr),
  });
 }
 checkResultCapture(signed);
 checkResultCapture(current);
});

test('current state-adapter replays retain both exact source-bound failures',()=>{
 const capture=current.stateReplay;
 const source=readFileSync(new URL('../proof/AeneasLoopStateTests.lean',import.meta.url),'utf8');
 assert.equal(hash(source),capture.positiveSourceSha256);
 assert.equal(source.replace('.cont [n1, b, a]','.cont [n1, a, b]'),capture.cases.swap.mutatedSource);
 assert.equal(source.replace('let _unused ← value + 1#u32','let _unused := value'),capture.cases['unused-effect'].mutatedSource);
 checkReplayCapture(capture,['swap','unused-effect'],5);
});

test('prior vector-aware result captures remain immutable',()=>{assert.equal(hash(vectorText),'0b644206e5d532b3b55bba06e251320e44d396ed3871e85fd04c523735277851');checkResultCapture(vectorVariant);});

test('prior append-aware result captures stay strictly checked',()=>{checkResultCapture(appendAware);});

test('prior optional-u32 result captures stay strictly checked',()=>{checkResultCapture(optionalAware);});
test('prior generic Option result captures remain immutable and strictly checked',()=>{
 assert.equal(hash(optionText),'297cd6ed83a6c0b2e027e4054ea28e13f051bcaa8089d215acc73dfbe2d17d8c');
 checkResultCapture(optionVariant);
});

test('prior vector-length result captures stay strictly checked',()=>{checkResultCapture(vectorLength);});

test('prior enum-result captures remain immutable and strictly checked',()=>{
 assert.equal(hash(actionText),'869b31cc957945c9ba7bbf20727b16e6359d9c7ac9411473ab98ea19c91623a5');
 checkResultCapture(actionVariant);
 checkReplayCapture(actionVariant.stateReplay,['swap','unused-effect'],5);
});
