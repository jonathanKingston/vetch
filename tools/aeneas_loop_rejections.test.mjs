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
const replayText=readFileSync(new URL('./fixtures/pre-word-ops-large-encoding-loop-replay.json',import.meta.url));
const replay=JSON.parse(replayText);
const signed=JSON.parse(readFileSync(new URL('./fixtures/pre-word-ops-signed-fields-loop-replay.json',import.meta.url)));
const resultInputs=JSON.parse(readFileSync(new URL('./fixtures/result-inputs-loop-replay.json',import.meta.url)));
const resultValues=JSON.parse(readFileSync(new URL('./fixtures/option-results-loop-replay.json',import.meta.url)));
const realReads=JSON.parse(readFileSync(new URL('./fixtures/f64-reads-loop-replay.json',import.meta.url)));
const scalarResults=JSON.parse(readFileSync(new URL('./fixtures/pre-word-ops-result-values-loop-result-adapter-refusals.json',import.meta.url)));
const sharedResults=JSON.parse(readFileSync(new URL('./fixtures/combined-value-loop-replay.json',import.meta.url)));
const u64Values=JSON.parse(readFileSync(new URL('./fixtures/u64-values-loop-result-adapter-refusals.json',import.meta.url)));
const textMapValues=JSON.parse(readFileSync(new URL('./fixtures/text-map-values-loop-result-adapter-refusals.json',import.meta.url)));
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
 for(const [kind,file,from,to] of cases){const source=readFileSync(new URL('../proof/'+file,import.meta.url),'utf8');assert.equal(source.split(from).length,2);assert.equal(source.replace(from,to),(textMapValues.cases[kind]??current.stateReplay.cases[kind]).mutatedSource)}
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
 const text=JSON.parse(readFileSync(new URL('./fixtures/pre-word-ops-text-values-loop-replay.json',import.meta.url)));
 assert.equal(text.previousSha256,'e6a80457d5f11c63c7c92e11f725aca0dcb3702c24e182df2eaebb3a601b6614');
 assert.equal(text.previousSha256,hash(readFileSync(new URL('./fixtures/pre-word-ops-signed-fields-loop-replay.json',import.meta.url))));
 assert.deepEqual(Object.keys(text.models).sort(),Object.keys(signed.models).sort());
 for(const k of ['kernelFlags','receiptSha256','actualSourceSha256','positiveSourceSha256','positives','refusals'])
  assert.deepEqual(text[k],signed[k],k);
 const fixed=JSON.parse(readFileSync(new URL('./fixtures/fixed-array-loop-replay.json',import.meta.url)));
 assert.equal(fixed.previousSha256,'b2cfd39aabe9f358c536e0d5fd5b34681e11bff6c88020efdb54adddb262e80c');
 assert.equal(fixed.previousSha256,hash(readFileSync(new URL('./fixtures/pre-word-ops-text-values-loop-replay.json',import.meta.url))));
 assert.deepEqual(Object.keys(fixed.models).sort(),Object.keys(text.models).sort());
 for(const k of ['kernelFlags','receiptSha256','actualSourceSha256','positiveSourceSha256','positives','refusals'])
  assert.deepEqual(fixed[k],text[k],k);
 const vectors=JSON.parse(readFileSync(new URL('./fixtures/signed-vector-loop-replay.json',import.meta.url)));
 assert.equal(vectors.previousSha256,'f6856ed5a1b5bdeb5ec19bee96cc9b3021c30c7f609a91aec77ca3070cac0ef2');
 assert.equal(vectors.previousSha256,hash(readFileSync(new URL('./fixtures/fixed-array-loop-replay.json',import.meta.url))));
 assert.deepEqual(Object.keys(vectors.models).sort(),Object.keys(fixed.models).sort());
 for(const k of ['kernelFlags','receiptSha256','actualSourceSha256','positiveSourceSha256','positives','refusals'])
  assert.deepEqual(vectors[k],fixed[k],k);
 // Preparation changed the encoding model. Require all original streams
 // and validate the full current model set against the fresh replay.
 const liveIndexBytes=readFileSync(new URL('./fixtures/live-index-encoding-loop-replay.json',import.meta.url));
 const liveIndex=JSON.parse(liveIndexBytes);
 const textBytes=readFileSync(new URL('./fixtures/pre-word-ops-text-values-loop-replay.json',import.meta.url));
 assert.equal(liveIndex.previousSha256,'b2cfd39aabe9f358c536e0d5fd5b34681e11bff6c88020efdb54adddb262e80c');
 assert.equal(liveIndex.previousSha256,hash(textBytes));
 assert.deepEqual(Object.keys(liveIndex.models).sort(),Object.keys(text.models).sort());
 for(const k of ['kernelFlags','receiptSha256','actualSourceSha256','positiveSourceSha256','positives','refusals'])
  assert.deepEqual(liveIndex[k],text[k],k);
 assert.equal(hash(liveIndexBytes),'282649a078ec50d57ffa44f8580e8302123227598ac36cce397e49790fdac6e3');
 const joined=JSON.parse(readFileSync(new URL('./fixtures/signed-vector-encoding-loop-replay.json',import.meta.url)));
 assert.equal(joined.previousSha256,'8ec1dcf809ee97224aed1422138a4750e28e45f25d3723a609de50e99f8679c1');
 assert.equal(joined.previousSha256,hash(readFileSync(new URL('./fixtures/signed-vector-loop-replay.json',import.meta.url))));
 assert.deepEqual(Object.keys(joined.models).sort(),Object.keys(vectors.models).sort());
 for(const k of ['kernelFlags','receiptSha256','actualSourceSha256','positiveSourceSha256','positives','refusals'])
  assert.deepEqual(joined[k],vectors[k],k);
 const casts=JSON.parse(readFileSync(new URL('./fixtures/signed-cast-loop-replay.json',import.meta.url)));
 assert.equal(casts.previousSha256,'8ec1dcf809ee97224aed1422138a4750e28e45f25d3723a609de50e99f8679c1');
 assert.equal(casts.previousSha256,hash(readFileSync(new URL('./fixtures/signed-vector-loop-replay.json',import.meta.url))));
 assert.deepEqual(Object.keys(casts.models).sort(),Object.keys(vectors.models).sort());
 for(const k of ['kernelFlags','receiptSha256','actualSourceSha256','positiveSourceSha256','positives','refusals'])
  assert.deepEqual(casts[k],vectors[k],k);
 assert.equal(hash(readFileSync(new URL('./fixtures/signed-vector-encoding-loop-replay.json',import.meta.url))),'8650696b935891bbfd6d3bb569981a579e967e9887934608ac9dec8853a0197c');
 const updated=JSON.parse(readFileSync(new URL('./fixtures/signed-cast-encoding-loop-replay.json',import.meta.url)));
 assert.equal(updated.previousSha256,'bf5b9732e540c188d0694689210b1f113a68421bc7b3b519d0b6af2ac61536a1');
 assert.equal(updated.previousSha256,hash(readFileSync(new URL('./fixtures/signed-cast-loop-replay.json',import.meta.url))));
 assert.deepEqual(Object.keys(updated.models).sort(),Object.keys(casts.models).sort());
 for(const k of ['kernelFlags','receiptSha256','actualSourceSha256','positiveSourceSha256','positives','refusals'])
  assert.deepEqual(updated[k],casts[k],k);
 assert.equal(resultValues.previousSha256,'ee81c708f79462820c2abd8a629ba0e9d6aecb719e5ebf79e2a5e70e59909e57');
 assert.equal(resultValues.previousSha256,hash(readFileSync(new URL('./fixtures/signed-cast-encoding-loop-replay.json',import.meta.url))));
 assert.deepEqual(Object.keys(resultValues.models).sort(),Object.keys(updated.models).sort());
 for(const k of ['kernelFlags','receiptSha256','actualSourceSha256'])assert.deepEqual(resultValues[k],updated[k],k);
 assert.deepEqual(resultValues.positives.AeneasLoopStateTests,updated.positives.AeneasLoopStateTests);
 assert.deepEqual(resultValues.positives.AeneasLoopResultTests,
   {...updated.positives.AeneasLoopResultTests,sourceSha256:resultValues.positiveSourceSha256});
 for(const kind of ['swap','unused-effect'])assert.deepEqual(resultValues.refusals[kind],updated.refusals[kind]);
 assert.equal(resultInputs.previousSha256,'7f46b045b79aa8466e8e67fe5857d761f209006fab277234a60c9d6a7c28fb71');
 assert.equal(resultInputs.previousSha256,hash(readFileSync(new URL('./fixtures/option-results-loop-replay.json',import.meta.url))));
 assert.deepEqual(Object.keys(resultInputs.models).sort(),Object.keys(resultValues.models).sort());
 for(const k of ['kernelFlags','receiptSha256','actualSourceSha256','positiveSourceSha256','positives','refusals'])
  assert.deepEqual(resultInputs[k],resultValues[k],k);
 const signedResults=JSON.parse(readFileSync(new URL('./fixtures/signed-results-loop-replay.json',import.meta.url)));
 assert.equal(signedResults.previousSha256,'551ec47aacb0c1bd45a7deb02346a0b73e8b965b1d5b74b2aa49996468fe1807');
 assert.equal(signedResults.previousSha256,hash(readFileSync(new URL('./fixtures/result-inputs-loop-replay.json',import.meta.url))));
 assert.deepEqual(Object.keys(signedResults.models).sort(),Object.keys(resultInputs.models).sort());
 for(const k of ['kernelFlags','receiptSha256','actualSourceSha256','positiveSourceSha256','positives','refusals'])
  assert.deepEqual(signedResults[k],resultInputs[k],k);
 assert.equal(realReads.previousSha256,'7b312374bc90471e639a79cb837784ff6a39f8438375c6fc6d60dc9b5628e719');
 assert.equal(realReads.previousSha256,hash(readFileSync(new URL('./fixtures/signed-results-loop-replay.json',import.meta.url))));
 assert.deepEqual(Object.keys(realReads.models).sort(),Object.keys(signedResults.models).sort());
 for(const k of ['kernelFlags','receiptSha256','actualSourceSha256'])assert.deepEqual(realReads[k],signedResults[k],k);
 assert.deepEqual(realReads.positives.AeneasLoopStateTests,signedResults.positives.AeneasLoopStateTests);
 assert.deepEqual(realReads.positives.AeneasLoopResultTests,
   {...signedResults.positives.AeneasLoopResultTests,sourceSha256:realReads.positiveSourceSha256});
 for(const kind of ['swap','unused-effect'])assert.deepEqual(realReads.refusals[kind],signedResults.refusals[kind]);
 const frontRemoval=JSON.parse(readFileSync(new URL('./fixtures/front-removal-loop-replay.json',import.meta.url)));
 assert.equal(frontRemoval.previousSha256,'73408cc49142047218aceb0d6c2288dfb1cb6fb98fd00c1c3a62b08ea27f3779');
 assert.equal(frontRemoval.previousSha256,hash(readFileSync(new URL('./fixtures/f64-reads-loop-replay.json',import.meta.url))));
 assert.deepEqual(Object.keys(frontRemoval.models).sort(),Object.keys(realReads.models).sort());
 for(const k of ['kernelFlags','receiptSha256','actualSourceSha256','positiveSourceSha256','positives','refusals'])
  assert.deepEqual(frontRemoval[k],realReads[k],k);
 const boundedViews=JSON.parse(readFileSync(new URL('./fixtures/bounded-views-loop-replay.json',import.meta.url)));
 assert.equal(boundedViews.previousSha256,'cdcb04f333c65978545828e78edff72c5e709b8c5d67d15ef8e6889368f54ea1');
 assert.equal(boundedViews.previousSha256,hash(readFileSync(new URL('./fixtures/front-removal-loop-replay.json',import.meta.url))));
 assert.deepEqual(Object.keys(boundedViews.models).sort(),Object.keys(frontRemoval.models).sort());
 for(const k of ['kernelFlags','receiptSha256','actualSourceSha256','positiveSourceSha256','positives','refusals'])
  assert.deepEqual(boundedViews[k],frontRemoval[k],k);
 const bounded=JSON.parse(readFileSync(new URL('./fixtures/combined-bounded-loop-replay.json',import.meta.url)));
 assert.equal(bounded.previousSha256,'fb94204e3c7853f029c974f60b1c8225f142be9efb84346f2ca0f4393a51b5f2');
 assert.equal(bounded.previousSha256,hash(readFileSync(new URL('./fixtures/combined-value-loop-replay.json',import.meta.url))));
 assert.equal(bounded.widthParentSha256,'d903959d7c31ecf3100971464a79871a8ada1dce2f250245455e7b32eacb01d4');
 assert.equal(bounded.widthParentSha256,hash(readFileSync(new URL('./fixtures/bounded-views-loop-replay.json',import.meta.url))));
 assert.deepEqual(Object.keys(bounded.models).sort(),Object.keys(sharedResults.models).sort());
 for(const k of ['kernelFlags','receiptSha256','actualSourceSha256','positiveSourceSha256','positives','refusals'])
  assert.deepEqual(bounded[k],sharedResults[k],k);
 // Main's checked scalar helpers and live Result inputs share one codec.
 // Bind both independent predecessors as well as the fresh combined replay.
 assert.equal(sharedResults.previousSha256,'cdcb04f333c65978545828e78edff72c5e709b8c5d67d15ef8e6889368f54ea1');
 assert.equal(sharedResults.previousSha256,hash(readFileSync(new URL('./fixtures/front-removal-loop-replay.json',import.meta.url))));
 assert.equal(sharedResults.resultValuesSha256,'cf155648465eed85663062dfff7527a4a702bc531e6eef2e0541dd2e0418534d');
 assert.equal(sharedResults.resultValuesSha256,hash(readFileSync(new URL('./fixtures/pre-word-ops-result-values-loop-result-adapter-refusals.json',import.meta.url))));
 assert.deepEqual(Object.keys(sharedResults.models).sort(),Object.keys(frontRemoval.models).sort());
 for(const k of ['kernelFlags','receiptSha256','actualSourceSha256'])assert.deepEqual(sharedResults[k],frontRemoval[k],k);
 assert.deepEqual(sharedResults.positives.AeneasLoopStateTests,frontRemoval.positives.AeneasLoopStateTests);
 assert.deepEqual(sharedResults.positives.AeneasLoopResultTests,
   {...frontRemoval.positives.AeneasLoopResultTests,sourceSha256:sharedResults.positiveSourceSha256});
 for(const kind of ['swap','unused-effect'])assert.deepEqual(sharedResults.refusals[kind],frontRemoval.refusals[kind]);
 const guardedRem=JSON.parse(readFileSync(new URL('./fixtures/guarded-rem-loop-replay.json',import.meta.url)));
 assert.equal(guardedRem.previousSha256,'90f715fab1c997085838a72c5c801cbf58e424f474f1471c31754fafe68b77c2');
 assert.equal(guardedRem.previousSha256,hash(readFileSync(new URL('./fixtures/combined-bounded-loop-replay.json',import.meta.url))));
 assert.deepEqual(Object.keys(guardedRem.models).sort(),Object.keys(bounded.models).sort());
 for(const k of ['kernelFlags','receiptSha256','actualSourceSha256','positiveSourceSha256','positives','refusals'])
  assert.deepEqual(guardedRem[k],bounded[k],k);
 const checkedRem=JSON.parse(readFileSync(new URL('./fixtures/checked-rem-loop-replay.json',import.meta.url)));
 assert.equal(checkedRem.previousSha256,'81708cb556a885ebe212389dc6ac92b39c665c508e508d4606e65029ea68d600');
 assert.equal(checkedRem.previousSha256,hash(readFileSync(new URL('./fixtures/guarded-rem-loop-replay.json',import.meta.url))));
 assert.deepEqual(Object.keys(checkedRem.models).sort(),Object.keys(guardedRem.models).sort());
 for(const k of ['kernelFlags','receiptSha256','actualSourceSha256','positiveSourceSha256','positives','refusals'])
  assert.deepEqual(checkedRem[k],guardedRem[k],k);
 const returnedView=JSON.parse(readFileSync(new URL('./fixtures/returned-view-loop-replay.json',import.meta.url)));
 assert.equal(returnedView.previousSha256,'b8d02b86c8e75953fd5cb70cdc3a7a99f3818c4064c9b28b2c2a4807c60ac68c');
 assert.equal(returnedView.previousSha256,hash(readFileSync(new URL('./fixtures/checked-rem-loop-replay.json',import.meta.url))));
 assert.deepEqual(Object.keys(returnedView.models).sort(),Object.keys(checkedRem.models).sort());
 for(const k of ['kernelFlags','receiptSha256','actualSourceSha256','positiveSourceSha256','positives','refusals'])
  assert.deepEqual(returnedView[k],checkedRem[k],k);
 const nestedVectors=JSON.parse(readFileSync(new URL('./fixtures/vector-nested-loop-replay.json',import.meta.url)));
 assert.equal(nestedVectors.previousSha256,'e5f66cac59faf9503d10c41e3f908630440f26d2363a741f1f2a11b65c2f0410');
 assert.equal(nestedVectors.previousSha256,hash(readFileSync(new URL('./fixtures/returned-view-loop-replay.json',import.meta.url))));
 assert.deepEqual(Object.keys(nestedVectors.models).sort(),Object.keys(returnedView.models).sort());
 for(const k of ['kernelFlags','receiptSha256','actualSourceSha256','positiveSourceSha256','positives','refusals'])
  assert.deepEqual(nestedVectors[k],returnedView[k],k);
 const directWord=JSON.parse(readFileSync(new URL('./fixtures/direct-word-loop-replay.json',import.meta.url)));
 assert.equal(directWord.previousSha256,'ac9c0e839d0496ab0ac7dbbc45f9a32fe691f617434c7d71efc993858438bc43');
 assert.equal(directWord.previousSha256,hash(readFileSync(new URL('./fixtures/vector-nested-loop-replay.json',import.meta.url))));
 assert.deepEqual(Object.keys(directWord.models).sort(),Object.keys(nestedVectors.models).sort());
 for(const k of ['kernelFlags','receiptSha256','actualSourceSha256','positiveSourceSha256','positives','refusals'])
  assert.deepEqual(directWord[k],nestedVectors[k],k);
 const directShift=JSON.parse(readFileSync(new URL('./fixtures/direct-shift-loop-replay.json',import.meta.url)));
 assert.equal(directShift.previousSha256,'7293c56053aedc6027999d69424316b87f1917f60f6f9e6eec174ce579d8d0de');
 assert.equal(directShift.previousSha256,hash(readFileSync(new URL('./fixtures/direct-word-loop-replay.json',import.meta.url))));
 assert.deepEqual(Object.keys(directShift.models).sort(),Object.keys(directWord.models).sort());
 for(const k of ['kernelFlags','receiptSha256','actualSourceSha256','positiveSourceSha256','positives','refusals'])
  assert.deepEqual(directShift[k],directWord[k],k);
 const wrappingWord=JSON.parse(readFileSync(new URL('./fixtures/direct-wrapping-loop-replay.json',import.meta.url)));
 assert.equal(wrappingWord.previousSha256,'eda7c89f78d3ddea3d4ab0e311e4c884601b6ae10d09c8a1909d803d7e301d01');
 assert.equal(wrappingWord.previousSha256,hash(readFileSync(new URL('./fixtures/direct-shift-loop-replay.json',import.meta.url))));
 assert.deepEqual(Object.keys(wrappingWord.models).sort(),Object.keys(directShift.models).sort());
 for(const k of ['kernelFlags','receiptSha256','actualSourceSha256','positiveSourceSha256','positives','refusals'])
  assert.deepEqual(wrappingWord[k],directShift[k],k);
 const arithmeticWord=JSON.parse(readFileSync(new URL('./fixtures/direct-arithmetic-loop-replay.json',import.meta.url)));
 assert.equal(arithmeticWord.previousSha256,'2c69021b9acf3ac4fc0ef56c73be1e9559f3665d7c55da26a5d8ba18e35a546b');
 assert.equal(arithmeticWord.previousSha256,hash(readFileSync(new URL('./fixtures/direct-wrapping-loop-replay.json',import.meta.url))));
 assert.deepEqual(Object.keys(arithmeticWord.models).sort(),Object.keys(wrappingWord.models).sort());
 for(const k of ['kernelFlags','receiptSha256','actualSourceSha256','positiveSourceSha256','positives','refusals'])
  assert.deepEqual(arithmeticWord[k],wrappingWord[k],k);
 const checkedWord=JSON.parse(readFileSync(new URL('./fixtures/checked-method-loop-replay.json',import.meta.url)));
 assert.equal(checkedWord.previousSha256,'9c5b80dd8969fe36b2d14bb0027aab00fe8dcce48d4c42c4ce09c6e83d6531ba');
 assert.equal(checkedWord.previousSha256,hash(readFileSync(new URL('./fixtures/direct-arithmetic-loop-replay.json',import.meta.url))));
 assert.deepEqual(Object.keys(checkedWord.models).sort(),Object.keys(arithmeticWord.models).sort());
 for(const k of ['kernelFlags','receiptSha256','actualSourceSha256','positiveSourceSha256','positives','refusals'])
  assert.deepEqual(checkedWord[k],arithmeticWord[k],k);
 const negateWord=JSON.parse(readFileSync(new URL('./fixtures/negation-word-loop-replay.json',import.meta.url)));
 assert.equal(negateWord.previousSha256,'8c49a27ddb47782d5850d4269e119e18103dc5e6ec6de5771c4c348e4acd2d34');
 assert.equal(negateWord.previousSha256,hash(readFileSync(new URL('./fixtures/checked-method-loop-replay.json',import.meta.url))));
 assert.deepEqual(Object.keys(negateWord.models).sort(),Object.keys(checkedWord.models).sort());
 for(const k of ['kernelFlags','receiptSha256','actualSourceSha256','positiveSourceSha256','positives','refusals'])
  assert.deepEqual(negateWord[k],checkedWord[k],k);
 // The two parents have independent historical captures. The new model
 // must reproduce all nine ledgers and all four normalized refusals.
 const readCapture=name=>readFileSync(new URL('./fixtures/'+name+'.json',import.meta.url));
 const words=JSON.parse(readCapture('word-ops-loop-replay'));
 assert.equal(words.previousSha256,'fb94204e3c7853f029c974f60b1c8225f142be9efb84346f2ca0f4393a51b5f2');
 assert.equal(words.previousSha256,hash(readCapture('combined-value-loop-replay')));
 assert.equal(words.textSha256,hash(readCapture('text-values-loop-replay')));
 assert.equal(words.resultValuesSha256,hash(readCapture('pre-wrapping-shift-result-values-loop-result-adapter-refusals')));
 assert.deepEqual(Object.keys(words.models).sort(),Object.keys(sharedResults.models).sort());
 for(const key of ['kernelFlags','actualSourceSha256','positives','refusals'])
  assert.deepEqual(words[key],sharedResults[key],key);
 const parents=[
  ['large-encoding-loop-replay',replay,'960917b8c3471cb32e71f7a38b9d12f935636b7e2c27f2f87a5a075259796e55'],
  ['signed-fields-loop-replay',signed,'b9c9eb5ccc1b0a14cd5f8c106e4d6250444e090f977f7452a2fa22b2e483bbaf'],
  ['text-values-loop-replay',text,'04238d3bb8d2ccab06dee488cde2d178507e1ed252f932f6a669f38cb0f78b67'],
  ['pre-wrapping-shift-result-values-loop-result-adapter-refusals',scalarResults,'a31733b4bb6a227166b4aad3c544be046614838370bb6c5012519a676361b313'],
 ];
 for(const [i,[name,prior,digest]] of parents.entries()){
  const bytes=readCapture(name);
  assert.equal(hash(bytes),digest);
  const parent=JSON.parse(bytes), expected=structuredClone(prior);
  if(i===1||i===2)expected.previousSha256=parents[i-1][2];
  for(const model of ['AeneasScalar','AeneasEncoding'])
   expected.models[model].sourceSha256=parent.models[model].sourceSha256;
  assert.deepEqual(parent,expected,name);
 }
 const shifts=JSON.parse(readCapture('wrapping-shift-loop-replay'));
 assert.equal(shifts.previousSha256,'a157d5c65d238b5f2e514db6ce5e92daef52afdc31cc11064e0fca24730457b1');
 assert.equal(shifts.previousSha256,hash(readCapture('word-ops-loop-replay')));
 assert.equal(shifts.textSha256,words.textSha256);
 const shiftResultCapture=readCapture('pre-closure-result-values-loop-result-adapter-refusals');
 assert.equal(hash(shiftResultCapture),'2d2cccbc15dfa6d047375e3d56b4c3b85b499703c9a5bd717de45c24cff16977');
 assert.equal(shifts.resultValuesSha256,hash(shiftResultCapture));
 const beforeShift=JSON.parse(readCapture('pre-wrapping-shift-result-values-loop-result-adapter-refusals'));
 beforeShift.models.AeneasScalar.sourceSha256='b6c97a59a8372dad8a706991c146b58497aea6e6a696f5260cdcef9b95c9675d';
 assert.deepEqual(JSON.parse(shiftResultCapture),beforeShift);
 assert.deepEqual(Object.keys(shifts.models).sort(),Object.keys(words.models).sort());
 for(const key of ['kernelFlags','actualSourceSha256','positives','refusals'])
  assert.deepEqual(shifts[key],words[key],key);
 assert.equal(hash(readCapture('wrapping-shift-loop-replay')),'72f60a275533474729b37592aff36e7462d5483d1b791bde7b3238c555de2196');
 const mergedWord=JSON.parse(readCapture('joined-word-loop-replay'));
 assert.equal(mergedWord.previousSha256,'8f5ba9ef0b6ea0b072fc9d9303e67f50d03cf08c507a2eaf18e544e9144e9bf4');
 assert.equal(mergedWord.previousSha256,hash(readCapture('negation-word-loop-replay')));
 assert.equal(mergedWord.wordOpsSha256,'a157d5c65d238b5f2e514db6ce5e92daef52afdc31cc11064e0fca24730457b1');
 assert.equal(mergedWord.wordOpsSha256,hash(readCapture('word-ops-loop-replay')));
 for(const parent of [negateWord,words]){
  assert.deepEqual(Object.keys(mergedWord.models).sort(),Object.keys(parent.models).sort());
  for(const key of ['kernelFlags','actualSourceSha256','positives','refusals'])
   assert.deepEqual(mergedWord[key],parent[key],key);
 }
 const signedOps=JSON.parse(readCapture('signed-operations-loop-replay'));
 assert.equal(signedOps.previousSha256,'064b54e7d88876feea1d89e1547230422d813f5280b747fb22367216ed7bd248');
 assert.equal(signedOps.previousSha256,hash(readCapture('joined-word-loop-replay')));
 assert.equal(signedOps.shiftSha256,hash(readCapture('wrapping-shift-loop-replay')));
 assert.equal(signedOps.resultValuesSha256,hash(shiftResultCapture));
 assert.deepEqual(Object.keys(signedOps.models).sort(),Object.keys(mergedWord.models).sort());
 for(const key of ['kernelFlags','actualSourceSha256','positives','refusals'])
  assert.deepEqual(signedOps[key],mergedWord[key],key);
 const wordCasts=JSON.parse(readCapture('word-casts-loop-replay'));
 assert.equal(wordCasts.previousSha256,'c86de498225596800bab320b1f540a6e67bd21f4dd13cdd164cdeaa671741cd5');
 assert.equal(wordCasts.previousSha256,hash(readCapture('signed-operations-loop-replay')));
 assert.deepEqual(Object.keys(wordCasts.models).sort(),Object.keys(signedOps.models).sort());
 for(const key of ['kernelFlags','actualSourceSha256','positives','refusals','shiftSha256','resultValuesSha256'])
  assert.deepEqual(wordCasts[key],signedOps[key],key);
 const finite=JSON.parse(readCapture('finite-vector-loop-replay'));
 assert.equal(finite.previousSha256,'7b8ce25021c097e5898732169754f771b6c818e63b7b0f5b8da94e036b957f44');
 assert.equal(finite.previousSha256,hash(readCapture('word-casts-loop-replay')));
 assert.deepEqual(Object.keys(finite.models).sort(),Object.keys(wordCasts.models).sort());
 for(const key of ['kernelFlags','actualSourceSha256','positives','refusals','shiftSha256','resultValuesSha256'])
  assert.deepEqual(finite[key],wordCasts[key],key);
 const mainResult=readCapture('pre-multiply-result-values-loop-result-adapter-refusals');
 assert.equal(hash(mainResult),'877bc2e7d6fb4221f1595bff90dd9c4039dd0fcade58c530e875e9beb2b0e211');
 const expectedResult=JSON.parse(shiftResultCapture);
 expectedResult.models.AeneasScalar.sourceSha256='fd08dbdc94bedee064e1a2b3b38c2c771ae6c55bd831949ffe6529b7cfc2facd';
 expectedResult.models.AeneasEncoding.sourceSha256='b7cbbc19113159eb841a7a5a03c89a812a5c38ab3372e2112ff3507b97e7bf00';
 assert.deepEqual(JSON.parse(mainResult),expectedResult);
 const closure=JSON.parse(readCapture('closure-loop-replay'));
 const closureParent=hash(readCapture('wrapping-shift-loop-replay'));
 assert.equal(closureParent,'72f60a275533474729b37592aff36e7462d5483d1b791bde7b3238c555de2196');
 assert.deepEqual(Object.keys(closure.models).sort(),Object.keys(shifts.models).sort());
 assert.deepEqual(closure,{
  ...shifts,previousSha256:closureParent,resultValuesSha256:hash(mainResult),models:closure.models,
  sourceBase:'4985eb23da7145830085f36c7fdb1a01bd59f743',otherParent:'ac84f0c6b338c248d9238416ecee176f923c77f1',
 });
 const combinedClosure=JSON.parse(readCapture('combined-closure-loop-replay'));
 const loopBefore=hash(readCapture('finite-vector-loop-replay'));
 assert.equal(loopBefore,'6c218d2dd46e68de9d044dfb7fb256c44b4e3344f511ea680825ca23a95252a3');
 assert.deepEqual(combinedClosure,{
  ...closure,sourceBase:'69dbcbdcd3e70157ddad36a362be5728e13bbcef',otherParent:'9239ecb373a812b6333620977f58fcb2718a5dec',
  previousSha256:loopBefore,closureSha256:hash(readCapture('closure-loop-replay')),models:combinedClosure.models,
 });
 assert.deepEqual(Object.keys(combinedClosure.models).sort(),Object.keys(finite.models).sort());
 for(const key of ['kernelFlags','actualSourceSha256','positives','refusals'])
  assert.deepEqual(combinedClosure[key],finite[key],key);
 const multiplyResult=readCapture('pre-byte-arithmetic-result-values-loop-result-adapter-refusals');
 assert.equal(hash(multiplyResult),'ba5ef670406a993dfb3450899d67d43a8646b8832494d9bd3a71e8a7d79e4bcd');
 const nextResult=JSON.parse(mainResult);
 nextResult.models.AeneasScalar.sourceSha256='22322520fa94400bbf3a2823db1c69c872e0f96e8242516e2d735b91def3211c';
 nextResult.models.AeneasEncoding.sourceSha256='a86d3d1d02d2b800d379cb52546bb6399664444025db662962e1c7ee71f235a7';
 assert.deepEqual(JSON.parse(multiplyResult),nextResult);
 const multiply=JSON.parse(readCapture('multiply-loop-replay'));
 const multiplyParent=hash(readCapture('closure-loop-replay'));
 assert.equal(multiplyParent,'2cb513769862219a5b5acc0bd15c3ef44472c8ad900d00e74c5a251878ee214c');
 assert.deepEqual(Object.keys(multiply.models).sort(),Object.keys(closure.models).sort());
 assert.deepEqual(multiply,{
  ...closure,previousSha256:multiplyParent,resultValuesSha256:hash(multiplyResult),models:multiply.models,
  sourceBase:'9239ecb373a812b6333620977f58fcb2718a5dec',otherParent:'aed1371deb1b9799813df190363d8522496191b3',
 });
 const checkedMultiply=JSON.parse(readCapture('combined-multiply-loop-replay'));
 const previousCombined=hash(readCapture('combined-closure-loop-replay'));
 const previousMain=hash(readCapture('multiply-loop-replay'));
 assert.equal(previousCombined,'3977d71e2c98c81351a7fdc2835475f853db72d038df4409e84fdfbdcedcc333');
 assert.equal(previousMain,'36c4f7510d65e961e56caa173c66f1896e6fe6b88afefc4d4c7e17b88640a080');
 assert.deepEqual(checkedMultiply,{
  ...multiply,previousSha256:previousCombined,multiplySha256:previousMain,models:checkedMultiply.models,
  sourceBase:'fdc8cf027d99aa5580b376207d75af94e3e63040',otherParent:'cc4622d90356ceca01908b9b780ef4211ff0a372',
 });
 assert.deepEqual(Object.keys(checkedMultiply.models).sort(),Object.keys(combinedClosure.models).sort());
 for(const key of ['kernelFlags','actualSourceSha256','positives','refusals'])
  assert.deepEqual(checkedMultiply[key],combinedClosure[key],key);
 const beforeReplace=hash(readCapture('combined-multiply-loop-replay'));
 assert.equal(beforeReplace,'98f4128790cd32acf003ac8fb479c5c3051c99e1c6a4bc062f8125c64c3160c7');
 const replaceReplay=JSON.parse(readCapture('replace-loop-replay'));
 const prior={...checkedMultiply};
 delete prior.otherParent;
 assert.deepEqual(replaceReplay,{
  ...prior,sourceBase:'f2f38fa55038cb3c84cdea20d057c005a87dc293',previousSha256:beforeReplace,models:replaceReplay.models,
 });
 assert.deepEqual(Object.keys(replaceReplay.models).sort(),Object.keys(checkedMultiply.models).sort());
 const byteResult=readCapture('pre-byte-product-result-values-loop-result-adapter-refusals');
 assert.equal(hash(byteResult),'6b24845e352821ef32ef4d9db5f7490f269f086f0aa2d0608d5e624d68030969');
 const byteAdapter=JSON.parse(multiplyResult);
 byteAdapter.models.AeneasScalar.sourceSha256='b66eda2aecb7cd502c1d5588cf3ae04ac5ea5be47858f3ddcff03e69da6bb811';
 byteAdapter.models.AeneasEncoding.sourceSha256='169b7c9443f7e9635bfef84c2f3b52c74e5d356131f002e03eb66105175e7d78';
 assert.deepEqual(JSON.parse(byteResult),byteAdapter);
 const byteMath=JSON.parse(readCapture('byte-arithmetic-loop-replay'));
 const byteParent=hash(readCapture('multiply-loop-replay'));
 assert.equal(byteParent,'36c4f7510d65e961e56caa173c66f1896e6fe6b88afefc4d4c7e17b88640a080');
 assert.deepEqual(Object.keys(byteMath.models).sort(),Object.keys(multiply.models).sort());
 assert.deepEqual(byteMath,{
  ...multiply,previousSha256:byteParent,resultValuesSha256:hash(byteResult),models:byteMath.models,
  sourceBase:'39f44b5aa57e201e03b1b2e3222466713976b7fa',otherParent:'b66d31bd237c4afdee042a20332caf13fbef8ab3',
 });
 const productResult=readCapture('result-values-loop-result-adapter-refusals');
 assert.equal(hash(productResult),'d4bedb3ffd959b635c0df1506656ab3dda480b3b8e949c359609eb63306e1f1c');
 const productAdapter=JSON.parse(byteResult);
 productAdapter.models.AeneasScalar.sourceSha256='e596c5677207165c460f68d55c3b15ad512b02b91fd30e07be2ffd9a620d9b95';
 assert.deepEqual(JSON.parse(productResult),productAdapter);
 const byteProduct=JSON.parse(readCapture('byte-product-loop-replay'));
 const productParent=hash(readCapture('byte-arithmetic-loop-replay'));
 assert.equal(productParent,'b3362d2ee0e6a062c9712f58bdffbd1fd5ad05df59e6f85e7de3abecf3d72516');
 assert.deepEqual(Object.keys(byteProduct.models).sort(),Object.keys(byteMath.models).sort());
 assert.deepEqual(byteProduct,{
  ...byteMath,previousSha256:productParent,resultValuesSha256:hash(productResult),models:byteProduct.models,
  sourceBase:'df77b3af3723d3133bf255f2ff50844850e9e143',otherParent:'0e886361e780122010a54afd86ccd5945f869ce6',
 });
 assert.equal(byteMath.models.AeneasScalar.sourceSha256,'679b20bf57e176f9fbc2fa0912abf3d0705eca4b926ffe1ba5f9c2fda3724cdb');
 const replaceSha=hash(readCapture('replace-loop-replay'));
 const byteSha=hash(readCapture('byte-arithmetic-loop-replay'));
 assert.equal(replaceSha,'f8c1c436c6154b1c6c6a8f8b3a99a63a5d31de39b4c47c31c181607db7bd137f');
 assert.equal(byteSha,'b3362d2ee0e6a062c9712f58bdffbd1fd5ad05df59e6f85e7de3abecf3d72516');
 const joinedByte=JSON.parse(readCapture('combined-byte-arithmetic-loop-replay'));
 assert.deepEqual(joinedByte,{
  ...replaceReplay,sourceBase:'f61d96f8a06f5496b6673b5239737c4751201221',otherParent:'1cbc1de01b7ff2644ae337212466b8c390722489',previousSha256:replaceSha,
  resultValuesSha256:hash(byteResult),byteSha256:byteSha,models:joinedByte.models,
 });
 assert.deepEqual(Object.keys(joinedByte.models).sort(),Object.keys(replaceReplay.models).sort());
 const earlierCombined=hash(readCapture('combined-byte-arithmetic-loop-replay'));
 const latestByte=hash(readCapture('byte-product-loop-replay'));
 assert.equal(earlierCombined,'3b37a9166b93fd305c448702ab4c64cb4ebf2253e3ed017645195e16160af614');
 assert.equal(latestByte,'5b89b0a7feac6b4254e9f31540484363967657ea6d90271a12bd72dd5500d936');
 const joinedProduct=JSON.parse(readCapture('combined-byte-product-loop-replay'));
 assert.deepEqual(joinedProduct,{
  ...joinedByte,sourceBase:'0364697556003245926cd4a46538114f6d2dcde7',otherParent:'ed1f71eb33630292ce7ae97f593bfd13c1e6c14d',previousSha256:earlierCombined,
  resultValuesSha256:hash(productResult),byteSha256:latestByte,models:joinedProduct.models,
 });
 assert.deepEqual(Object.keys(joinedProduct.models).sort(),Object.keys(joinedByte.models).sort());
 assert.equal(joinedByte.models.AeneasScalar.sourceSha256,'e276631c36fdf529381b06cfc600d676442d90dc724bd1d31a5276e0d6ef469d');
 const earlierProduct=hash(readCapture('combined-byte-product-loop-replay'));
 const u64ValuesSha256=hash(readCapture('u64-values-loop-result-adapter-refusals'));
 assert.equal(earlierProduct,'28c8612d68dd953256a4aa425e2c3b69b8373240842c2fa0ee8640a816c6aa5b');
 assert.equal(u64ValuesSha256,'5c1cb3779cf331c45859938901dc047e166df0960334ac39507d7b43ed8f0125');
 const joined64=JSON.parse(readCapture('combined-u64-loop-replay'));
 // The extra impossible u64 arm changes result source locations. State
 // positives and refusals still belong to the combined product replay.
 const positives={...joinedProduct.positives},refusals={...joinedProduct.refusals};
 assert.deepEqual(u64Values.kernelFlags,joinedProduct.kernelFlags);
 for(const [kind,row] of Object.entries(u64Values.cases)){
  const {compiledSha256,...positive}=row.positive;
  assert.match(compiledSha256,/^[0-9a-f]{64}$/);
  assert.deepEqual(positive,{sourceSha256:u64Values.positiveSourceSha256,requiredLedgers:4,
   stdoutSha256:joinedProduct.positives.AeneasLoopResultTests.stdoutSha256});
  positives.AeneasLoopResultTests={status:0,...positive};
  refusals[kind]={inputSha256:hash(row.mutatedSource),status:row.status,
   stdoutSha256:hash(row.rawStreams.stdout.replaceAll(row.argv.at(-1),'/fresh/Negative.lean')),
   stderrSha256:hash(row.rawStreams.stderr)};
 }
 assert.deepEqual(joined64,{...joinedProduct,sourceBase:'74d93b337e776f0c165ac1f0ecc50608c838f167',otherParent:'84dc616ce89b8b9a089c5d693b736e510091b7ca',
  previousSha256:earlierProduct,u64ValuesSha256,models:joined64.models,positives,refusals});
 assert.deepEqual(Object.keys(joined64.models).sort(),Object.keys(joinedProduct.models).sort());
 const decisions=JSON.parse(readCapture('wasm32-decisions-loop-replay'));
 const beforeDecisions=hash(readCapture('combined-u64-loop-replay'));
 assert.equal(beforeDecisions,'d39177553dc6c8f0a2661d58387a0951e93631547a56c93eb7c1a1b8cfaff74e');
 assert.equal(hash(readCapture('wasm32-decisions-loop-replay')),'fda42f379cd8a16624a2c2b7e88d04092f61f8fece04f5853d9d973270884de8');
 assert.deepEqual(decisions,{...joined64,sourceBase:'fb50cb4f9718f713b86af5fa464106e4bc1bcb8b',
  previousSha256:beforeDecisions,models:decisions.models});
 assert.deepEqual(Object.keys(decisions.models).sort(),Object.keys(joined64.models).sort());
 const decimal=JSON.parse(readCapture('decimal-text-loop-replay'));
 const u64Link=hash(readCapture('combined-u64-loop-replay'));
 assert.equal(u64Link,'d39177553dc6c8f0a2661d58387a0951e93631547a56c93eb7c1a1b8cfaff74e');
 // Adding the decimal text op leaves both adapter refusals byte-identical to
 // the u64-values receipt (re-captured with capture_loop_result_refusals.mjs).
 const {otherParent:_u64Other,...u64Rest}=joined64;
 assert.deepEqual(decimal,{...u64Rest,sourceBase:'897244af25099201fd53517ba762d45065ce8c66',
  previousSha256:u64Link,models:decimal.models,decimalTextRefusalsMatch:'u64-values-loop-result-adapter-refusals'});
 assert.deepEqual(Object.keys(decimal.models).sort(),Object.keys(joined64.models).sort());
 for(const model of Object.keys(decimal.models))if(model!=='AeneasScalar')assert.deepEqual(decimal.models[model],joined64.models[model],model);
 assert.match(decimal.models.AeneasScalar.compiledSha256,/^[0-9a-f]{64}$/);
 // Replay the map decoder with the wasm32 source-target rules. The two
 // histories change different model sources, and neither changes the other.
 const combinedReplay=JSON.parse(readCapture('decisions-text-map-loop-replay'));
 assert.equal(hash(readCapture('decimal-text-loop-replay')),'fb8dfeb3ca3a1ca064fb43a4e997987cb75f4f81c62e82466bec027b9bc78d24');
 assert.equal(hash(readCapture('text-map-values-loop-result-adapter-refusals')),'710ae5b8581bca619e09d76f2f534109122c08e2d640a28f2da1a57f95dc8c77');
 assert.equal(hash(readCapture('decisions-text-map-loop-replay')),'66008cbf4c8ff8ac2bb276ae9910cacbac0991743cc72c4dca8720c230f80a56');
 const combinedRefusals={};
 for(const [kind,row] of Object.entries(textMapValues.cases)){
  assert.deepEqual(row.positive,combinedReplay.positive,kind);
  combinedRefusals[kind]={inputSha256:hash(row.mutatedSource),status:row.status,
   stdoutSha256:hash(row.rawStreams.stdout.replaceAll(row.argv.at(-1),'/fresh/Negative.lean')),
   stderrSha256:hash(row.rawStreams.stderr)};
 }
 assert.deepEqual(combinedReplay,{
  sourceBase:'74389d109d60b00fca9a3db91a00cd7f729b3867',otherParent:'6d09d2a0d1c3e5f5c29cc5ef32526a16e7369b91',
  previousSha256:hash(readCapture('wasm32-decisions-loop-replay')),mainSha256:hash(readCapture('decimal-text-loop-replay')),
  textMapValuesSha256:hash(readCapture('text-map-values-loop-result-adapter-refusals')),
  actualSourceSha256:joined64.actualSourceSha256,kernelFlags:textMapValues.kernelFlags,models:combinedReplay.models,
  positive:textMapValues.cases.result.positive,refusals:combinedRefusals,
 });
 assert.deepEqual(Object.keys(combinedReplay.models).sort(),Object.keys(joined64.models).sort());
 const format=JSON.parse(readCapture('format-text-loop-replay'));
 const decimalLink=hash(readCapture('decimal-text-loop-replay'));
 assert.equal(decimalLink,'fb8dfeb3ca3a1ca064fb43a4e997987cb75f4f81c62e82466bec027b9bc78d24');
 // Adding Tree.format and the displayed-text ops leaves both adapter refusals
 // byte-identical to the u64-values receipt again (re-captured).
 assert.deepEqual(format,{...decimal,sourceBase:'b35b960abf80ca99be204f0d0cc0a86b34f82118',
  previousSha256:decimalLink,models:format.models,formatTextRefusalsMatch:'u64-values-loop-result-adapter-refusals'});
 assert.deepEqual(Object.keys(format.models).sort(),Object.keys(decimal.models).sort());
 for(const model of Object.keys(format.models))if(!['AeneasScalar','AeneasEncoding'].includes(model))
  assert.deepEqual(format.models[model],decimal.models[model],model);
 for(const model of ['AeneasScalar','AeneasEncoding'])assert.match(format.models[model].compiledSha256,/^[0-9a-f]{64}$/);
 // The two parents agree on the original loop and the map decoder.
 // Only the wasm32 target and the two format models come from different branches.
 const formatReplay=JSON.parse(readCapture('decisions-format-loop-replay'));
 assert.equal(hash(readCapture('decisions-format-loop-replay')),'3f46874af0dc3032ed538e2def9f3797b3fdc8272da3812145d72f555a5b43f8');
 assert.deepEqual(formatReplay,{...combinedReplay,sourceBase:'914205f375c4a1052ade8810548a864b724e31d5',otherParent:'1756778593f820c9973ee340c89902e180f28e0b',
  previousSha256:hash(readCapture('decisions-text-map-loop-replay')),mainSha256:hash(readCapture('format-text-loop-replay')),
  models:formatReplay.models});
 assert.deepEqual(Object.keys(formatReplay.models).sort(),Object.keys(combinedReplay.models).sort());
 const parse=JSON.parse(readCapture('parse-text-loop-replay'));
 const formatLink=hash(readCapture('format-text-loop-replay'));
 assert.equal(formatLink,'e0ce10c8f15d52df1a961ba06c74da952a4132d9daabad3c36126b6c3097582c');
 // Adding Tree.parseOr leaves both adapter refusals byte-identical to the
 // u64-values receipt again (re-captured). AeneasUnsigned's source is
 // unchanged; its olean changes with AeneasScalar's.
 assert.deepEqual(parse,{...format,sourceBase:'0cfb19264e0db5c8b08970b3caee516c9515ba79',
  previousSha256:formatLink,models:parse.models,parseTextRefusalsMatch:'u64-values-loop-result-adapter-refusals'});
 assert.deepEqual(Object.keys(parse.models).sort(),Object.keys(format.models).sort());
 for(const model of Object.keys(parse.models))if(!['AeneasScalar','AeneasEncoding','AeneasUnsigned'].includes(model))
  assert.deepEqual(parse.models[model],format.models[model],model);
 assert.equal(parse.models.AeneasUnsigned.sourceSha256,format.models.AeneasUnsigned.sourceSha256);
 for(const model of ['AeneasScalar','AeneasEncoding','AeneasUnsigned'])assert.match(parse.models[model].compiledSha256,/^[0-9a-f]{64}$/);
 const parseReplay=JSON.parse(readCapture('decisions-parse-loop-replay'));
 assert.equal(hash(readCapture('decisions-parse-loop-replay')),'e8429eac628ed065b57179b72eeecabe9a7deade16ec073af0aa21a82a17f773');
 assert.deepEqual(parseReplay,{...formatReplay,sourceBase:'4b6dcf7fb213c64713495d2674802ef96daa98c9',otherParent:'1976f6e954a28781a3dc5a7a9d26b1bc43e1ca41',
  previousSha256:hash(readCapture('decisions-format-loop-replay')),mainSha256:hash(readCapture('parse-text-loop-replay')),
  models:parseReplay.models});
 assert.deepEqual(Object.keys(parseReplay.models).sort(),Object.keys(formatReplay.models).sort());
 const vec=JSON.parse(readCapture('vec-macro-loop-replay'));
 const parseLink=hash(readCapture('parse-text-loop-replay'));
 assert.equal(parseLink,'e406512235152d6cb052903054683912255817d3dc795a15d2430873ae9cc524');
 // Adding Tree.vectorList/vectorRepeat leaves both adapter refusals
 // byte-identical to the u64-values receipt again (re-captured).
 assert.deepEqual(vec,{...parse,sourceBase:'1415fa7f2635fe3954b91bba186d419a67ae5487',
  previousSha256:parseLink,models:vec.models,vecMacroRefusalsMatch:'u64-values-loop-result-adapter-refusals'});
 assert.deepEqual(Object.keys(vec.models).sort(),Object.keys(parse.models).sort());
 for(const model of Object.keys(vec.models))if(!['AeneasScalar','AeneasEncoding'].includes(model))
  assert.deepEqual(vec.models[model],parse.models[model],model);
 for(const model of ['AeneasScalar','AeneasEncoding'])assert.match(vec.models[model].compiledSha256,/^[0-9a-f]{64}$/);
 // The u64-shift replay checked both current adapters. The live result
 // decoder includes the text-map arm, so use its precise failure locations.
 const shifted=JSON.parse(readCapture('u64-shift-loop-replay'));
 const vecLink=hash(readCapture('vec-macro-loop-replay'));
 const textMapLink=hash(readCapture('text-map-values-loop-result-adapter-refusals'));
 assert.equal(vecLink,'56bcea72e4e3b96ff23ef6e1a38e587e2623a3123266cd3eee5c863c83c30f70');
 assert.equal(textMapLink,'710ae5b8581bca619e09d76f2f534109122c08e2d640a28f2da1a57f95dc8c77');
 const shiftRefusals={...vec.refusals};
 for(const [kind,row] of Object.entries(textMapValues.cases)){
  shiftRefusals[kind]={inputSha256:hash(row.mutatedSource),status:row.status,
   stdoutSha256:hash(row.rawStreams.stdout.replaceAll(row.argv.at(-1),'/fresh/Negative.lean')),
   stderrSha256:hash(row.rawStreams.stderr)};
 }
 assert.deepEqual(shifted,{
  sourceBase:'01248866a9eff8652f2a344a23981e32b2af0ae7',previousSha256:vecLink,textMapValuesSha256:textMapLink,
  kernelFlags:vec.kernelFlags,actualSourceSha256:vec.actualSourceSha256,models:shifted.models,
  positives:{...vec.positives,AeneasLoopResultTests:{...vec.positives.AeneasLoopResultTests,
   sourceSha256:textMapValues.positiveSourceSha256}},refusals:shiftRefusals,
 });
 assert.deepEqual(Object.keys(shifted.models).sort(),Object.keys(vec.models).sort());
 const vecReplay=JSON.parse(readCapture('decisions-vec-loop-replay'));
 assert.equal(hash(readCapture('decisions-vec-loop-replay')),'3c9a09dfe603a7cdedb0274e2f4b327452ee325bc85ace7d384a5c7de14c9623');
 assert.deepEqual(vecReplay,{...parseReplay,sourceBase:'4562758d2b6fd0eca489d91b9bb77a2b95574d44',otherParent:'b8caf482f1ea56a115bf38b5547b67f8e09ef129',
  previousSha256:hash(readCapture('decisions-parse-loop-replay')),mainSha256:hash(readCapture('vec-macro-loop-replay')),
  models:vecReplay.models});
 assert.deepEqual(Object.keys(vecReplay.models).sort(),Object.keys(parseReplay.models).sort());
 // Replay both adapters with the merged source-target and scalar models.
 const shiftLink=hash(readCapture('u64-shift-loop-replay'));
 assert.equal(shiftLink,'d9eca8374590b71477b6e1de7683fb00b32b2745467017e75ce97230a7efb66d');
 const mergedLoop=JSON.parse(readCapture('decisions-u64-shift-loop-replay'));
 assert.deepEqual(mergedLoop,{...shifted,
  sourceBase:'d063e3d2693b6c1571ff1d9c4d0ac4256f63dac3',otherParent:'8ace853f4b125c4fac2fa5a8c9941bd43520d747',
  previousSha256:shiftLink,mainSha256:hash(readCapture('decisions-vec-loop-replay')),models:mergedLoop.models});
 assert.deepEqual(Object.keys(mergedLoop.models).sort(),Object.keys(shifted.models).sort());
 // Replaying narrowLong preserves the source, adapter ledgers and four diagnostics.
 const mergedLink=hash(readCapture('decisions-u64-shift-loop-replay'));
 const narrowLink=hash(readCapture('narrow-long-loop-replay'));
 assert.equal(mergedLink,'f9623f771401765601ad775199f35ebb1659e71621bf82a89004cff8c4b47448');
 assert.equal(narrowLink,'28ece6c4877c46cc39491d756611626e6425ec53e02855169411a8c015d56479');
 const narrow=JSON.parse(readCapture('narrow-long-loop-replay'));
 assert.deepEqual(narrow,{...shifted,sourceBase:'e79b32926aa78b59633584d33df90b372b0e7e4d',
  previousSha256:shiftLink,models:narrow.models});
 assert.deepEqual(Object.keys(narrow.models).sort(),Object.keys(shifted.models).sort());
 const mergedNarrow=JSON.parse(readCapture('decisions-narrow-long-loop-replay'));
 assert.deepEqual(mergedNarrow,{...narrow,
  sourceBase:'944299c16bce237d9e95dd412a3ecc8b30b24644',otherParent:'fbba0ca934a6aca01c457d4a9730ed4d30671522',
  previousSha256:narrowLink,mainSha256:mergedLink,models:mergedNarrow.models});
 assert.deepEqual(Object.keys(mergedNarrow.models).sort(),Object.keys(narrow.models).sort());
 const mutString=JSON.parse(readCapture('mut-string-loop-replay'));
 assert.equal(hash(readCapture('decisions-vec-loop-replay')),'3c9a09dfe603a7cdedb0274e2f4b327452ee325bc85ace7d384a5c7de14c9623');
 // Adding Tree.stringEdit leaves both adapter refusals byte-identical to the
 // text-map-values receipt (re-captured with capture_loop_result_refusals.mjs).
 // Only AeneasScalar and AeneasEncoding change source. This link was captured in a
 // different build environment from decisions-vec, so its oleans' bytes differ
 // throughout; compare sources and check each olean hash is well formed.
 assert.deepEqual(mutString,{...vecReplay,sourceBase:'f33942c111fa130179b75574b9862feb48db2e0a',
  previousSha256:hash(readCapture('decisions-vec-loop-replay')),models:mutString.models,
  mutStringRefusalsMatch:'text-map-values-loop-result-adapter-refusals'});
 assert.deepEqual(Object.keys(mutString.models).sort(),Object.keys(vecReplay.models).sort());
 for(const [model,row] of Object.entries(mutString.models)){
  if(!['AeneasScalar','AeneasEncoding'].includes(model))assert.equal(row.sourceSha256,vecReplay.models[model].sourceSha256,model);
  assert.match(row.compiledSha256,/^[0-9a-f]{64}$/);
 }
 const charon=JSON.parse(readCapture('charon-343-loop-replay'));
 assert.deepEqual(charon,{kernelFlags:vecReplay.kernelFlags,actualSourceSha256:vecReplay.actualSourceSha256,
  sourceBase:'8ace853f4b125c4fac2fa5a8c9941bd43520d747',previousSha256:hash(readCapture('decisions-vec-loop-replay')),
  models:charon.models,charon343RefusalsMatch:'text-map-values-loop-result-adapter-refusals'});
 assert.deepEqual(Object.keys(charon.models).sort(),Object.keys(vecReplay.models).sort());
 const shared=JSON.parse(readCapture('shared-charon-343-loop-replay'));
 const sharedParents=['decisions-narrow-long','mut-string','charon-343'];
 assert.deepEqual(shared.parents,Object.fromEntries(sharedParents.map(name=>[name,hash(readCapture(name+'-loop-replay'))])));
 assert.deepEqual(shared.kernelFlags,textMapValues.kernelFlags);
 assert.equal(shared.positiveSourceSha256,textMapValues.positiveSourceSha256);
 assert.deepEqual(Object.keys(shared.models).sort(),Object.keys(charon.models).sort());
 assert.deepEqual(Object.keys(shared.cases),Object.keys(textMapValues.cases));
 for(const [name,row] of Object.entries(textMapValues.cases)){
  // Lean includes the random temporary source path in each diagnostic.
  assert.deepEqual(shared.cases[name],{
   status:row.status,signal:row.signal,error:row.error,positive:row.positive,
   mutationSha256:hash(row.mutatedSource),
   stdoutSha256:hash(row.rawStreams.stdout.replaceAll(row.argv.at(-1),'Negative.lean')),
   stderrSha256:row.stderrSha256,
  });
 }
 for(const [model,row] of Object.entries(replay.models)){
  const active=joined64.models[model].sourceSha256;
  const mapSource=combinedReplay.models[model].sourceSha256;
  const formatSource=format.models[model].sourceSha256;
  const latestSource=hash(readFileSync(new URL('../proof/'+model+'.lean',import.meta.url),'utf8'));
  const parseSource=parse.models[model].sourceSha256;
  const vecSource=vec.models[model].sourceSha256;
  const shiftedSource=shifted.models[model].sourceSha256;
  assert.match(shifted.models[model].compiledSha256,/^[0-9a-f]{64}$/);
  if(model==='AeneasScalar')assert.notEqual(shiftedSource,vecSource,model);
  else assert.equal(shiftedSource,vecSource,model);
  assert.match(vecReplay.models[model].compiledSha256,/^[0-9a-f]{64}$/);
  assert.equal(vecReplay.models[model].sourceSha256,model==='AeneasSourceTarget'?mapSource:vecSource,model);
  assert.equal(mergedLoop.models[model].sourceSha256,model==='AeneasSourceTarget'?mapSource:shiftedSource,model);
  assert.match(mergedLoop.models[model].compiledSha256,/^[0-9a-f]{64}$/);
  const narrowSource=narrow.models[model].sourceSha256;
  assert.match(narrow.models[model].compiledSha256,/^[0-9a-f]{64}$/);
  if(['AeneasScalar','AeneasEncoding'].includes(model))assert.notEqual(narrowSource,shiftedSource,model);
  else assert.equal(narrowSource,shiftedSource,model);
  assert.equal(mergedNarrow.models[model].sourceSha256,model==='AeneasSourceTarget'?mapSource:narrowSource,model);
  assert.match(mergedNarrow.models[model].compiledSha256,/^[0-9a-f]{64}$/);
  // The two replays share a parent. Only the toolchain changed SourceTarget,
  // and only the mutable string work changed Scalar and Encoding.
  const prior=vecReplay.models[model].sourceSha256;
  const pin=charon.models[model].sourceSha256;
  const edit=mutString.models[model].sourceSha256;
  assert.equal(latestSource,shared.models[model].sourceSha256,model);
  assert.match(shared.models[model].compiledSha256,/^[0-9a-f]{64}$/);
  if(!['AeneasEncoding','AeneasScalar'].includes(model))assert.equal(latestSource,pin,model);
  if(model==='AeneasSourceTarget')assert.notEqual(pin,prior,model);
  else assert.equal(pin,prior,model);
  if(['AeneasScalar','AeneasEncoding'].includes(model))assert.notEqual(edit,prior,model);
  else assert.equal(edit,prior,model);
  assert.match(charon.models[model].compiledSha256,/^[0-9a-f]{64}$/);
  if(['AeneasScalar','AeneasEncoding'].includes(model))assert.notEqual(vecSource,parseSource,model);
  else assert.equal(vecSource,parseSource,model);
  assert.match(parseReplay.models[model].compiledSha256,/^[0-9a-f]{64}$/);
  assert.equal(parseReplay.models[model].sourceSha256,model==='AeneasSourceTarget'?mapSource:parseSource,model);
  if(['AeneasScalar','AeneasEncoding'].includes(model))assert.notEqual(parseSource,formatSource,model);
  else assert.equal(parseSource,formatSource,model);
  assert.match(formatReplay.models[model].compiledSha256,/^[0-9a-f]{64}$/);
  assert.equal(formatReplay.models[model].sourceSha256,model==='AeneasSourceTarget'?mapSource:formatSource,model);
  assert.match(combinedReplay.models[model].compiledSha256,/^[0-9a-f]{64}$/);
  assert.match(decisions.models[model].compiledSha256,/^[0-9a-f]{64}$/);
  assert.equal(decisions.models[model].sourceSha256,model==='AeneasSourceTarget'?mapSource:active,model);
  assert.equal(decimal.models[model].sourceSha256,model==='AeneasSourceTarget'?active:mapSource,model);
  if(['AeneasSourceTarget','AeneasScalar'].includes(model))assert.notEqual(mapSource,active,model);
  else assert.equal(mapSource,active,model);
  if(model==='AeneasScalar'){
   assert.equal(decimal.models[model].sourceSha256,'fbf84ae0aea078e9fea476386661789a000872f3fdec9c6a189e624529b18db1');
   assert.equal(joined64.models[model].sourceSha256,'1a5452585ae91a1a515a606b316e3b15b723d829faa4c5d938b69b75ba0d3774');
   assert.notEqual(formatSource,decimal.models[model].sourceSha256);
   assert.notEqual(formatSource,joined64.models[model].sourceSha256);
  }else if(model==='AeneasEncoding'){
   assert.equal(decimal.models[model].sourceSha256,'07c0268fb25ce511bb3bf36a0c2d57cb7ca03337ad2c51e0ac5d41433a8a7f19');
   assert.equal(joined64.models[model].sourceSha256,decimal.models[model].sourceSha256);
   assert.notEqual(formatSource,decimal.models[model].sourceSha256);
  }else{
   assert.equal(decimal.models[model].sourceSha256,formatSource,model);
   assert.equal(joined64.models[model].sourceSha256,formatSource,model);
  }
  assert.match(joined64.models[model].compiledSha256,/^[0-9a-f]{64}$/);
  const prior64=(u64Values.models[model]??byteProduct.models[model]).sourceSha256;
  if(['AeneasScalar','AeneasEncoding'].includes(model)){
   assert.notEqual(prior64,byteProduct.models[model].sourceSha256,model);
   assert.notEqual(active,prior64,model);
   assert.notEqual(active,joinedProduct.models[model].sourceSha256,model);
  }else{
   assert.equal(prior64,byteProduct.models[model].sourceSha256,model);
   assert.equal(active,joinedProduct.models[model].sourceSha256,model);
  }
  assert.match(checkedMultiply.models[model].compiledSha256,/^[0-9a-f]{64}$/);
  if(!['AeneasScalar','AeneasEncoding'].includes(model))
   assert.equal(checkedMultiply.models[model].sourceSha256,combinedClosure.models[model].sourceSha256,model);
  assert.match(replaceReplay.models[model].compiledSha256,/^[0-9a-f]{64}$/);
  if(!['AeneasScalar','AeneasEncoding','AeneasBorrowedText'].includes(model))
   assert.equal(replaceReplay.models[model].sourceSha256,checkedMultiply.models[model].sourceSha256,model);
  assert.match(joinedProduct.models[model].compiledSha256,/^[0-9a-f]{64}$/);
  if(model!=='AeneasScalar')assert.equal(joinedProduct.models[model].sourceSha256,joinedByte.models[model].sourceSha256,model);
  assert.match(joinedByte.models[model].compiledSha256,/^[0-9a-f]{64}$/);
  if(!['AeneasScalar','AeneasEncoding'].includes(model))
   assert.equal(joinedByte.models[model].sourceSha256,replaceReplay.models[model].sourceSha256,model);
  assert.match(byteProduct.models[model].compiledSha256,/^[0-9a-f]{64}$/);
  if(model!=='AeneasScalar')assert.equal(byteProduct.models[model].sourceSha256,byteMath.models[model].sourceSha256,model);
  assert.match(byteMath.models[model].compiledSha256,/^[0-9a-f]{64}$/);
  if(!['AeneasScalar','AeneasEncoding'].includes(model))
   assert.equal(byteMath.models[model].sourceSha256,multiply.models[model].sourceSha256,model);
  assert.match(multiply.models[model].compiledSha256,/^[0-9a-f]{64}$/);
  if(!['AeneasScalar','AeneasEncoding'].includes(model))
   assert.equal(multiply.models[model].sourceSha256,closure.models[model].sourceSha256,model);
  assert.match(closure.models[model].compiledSha256,/^[0-9a-f]{64}$/);
  if(!['AeneasScalar','AeneasEncoding'].includes(model))
   assert.equal(closure.models[model].sourceSha256,shifts.models[model].sourceSha256,model);
  if(model!=='AeneasScalar')
   assert.equal(mergedWord.models[model].sourceSha256,negateWord.models[model].sourceSha256,model);
  if(model!=='AeneasScalar')assert.equal(shifts.models[model].sourceSha256,words.models[model].sourceSha256,model);
  if(!['AeneasScalar','AeneasEncoding'].includes(model))
   assert.equal(words.models[model].sourceSha256,sharedResults.models[model].sourceSha256,model);
  if(!['AeneasScalar','AeneasEncoding'].includes(model))
   assert.equal(signedOps.models[model].sourceSha256,mergedWord.models[model].sourceSha256,model);
  assert.match(signedOps.models[model].compiledSha256,/^[0-9a-f]{64}$/);
  if(model!=='AeneasScalar')assert.equal(wordCasts.models[model].sourceSha256,signedOps.models[model].sourceSha256,model);
  assert.match(wordCasts.models[model].compiledSha256,/^[0-9a-f]{64}$/);
  if(model!=='AeneasBorrowedText')assert.equal(finite.models[model].sourceSha256,wordCasts.models[model].sourceSha256,model);
  assert.match(finite.models[model].compiledSha256,/^[0-9a-f]{64}$/);
  assert.match(combinedClosure.models[model].compiledSha256,/^[0-9a-f]{64}$/);
  if(!['AeneasScalar','AeneasEncoding'].includes(model))
   assert.equal(combinedClosure.models[model].sourceSha256,finite.models[model].sourceSha256,model);
  if(!['AeneasScalar','AeneasEncoding'].includes(model))assert.equal(negateWord.models[model].sourceSha256,checkedWord.models[model].sourceSha256,model);
  if(!['AeneasScalar','AeneasEncoding'].includes(model))assert.equal(checkedWord.models[model].sourceSha256,arithmeticWord.models[model].sourceSha256,model);
  if(!['AeneasScalar','AeneasEncoding'].includes(model))assert.equal(arithmeticWord.models[model].sourceSha256,wrappingWord.models[model].sourceSha256,model);
  if(!['AeneasScalar','AeneasEncoding'].includes(model))assert.equal(wrappingWord.models[model].sourceSha256,directShift.models[model].sourceSha256,model);
  if(!['AeneasScalar','AeneasEncoding'].includes(model))assert.equal(directShift.models[model].sourceSha256,directWord.models[model].sourceSha256,model);
  if(!['AeneasScalar','AeneasEncoding'].includes(model))assert.equal(directWord.models[model].sourceSha256,nestedVectors.models[model].sourceSha256,model);
  if(model!=='AeneasScalar')assert.equal(nestedVectors.models[model].sourceSha256,returnedView.models[model].sourceSha256,model);
  if(model!=='AeneasBorrowedText')assert.equal(returnedView.models[model].sourceSha256,checkedRem.models[model].sourceSha256,model);
  if(!['AeneasScalar','AeneasEncoding'].includes(model))
   assert.equal(checkedRem.models[model].sourceSha256,guardedRem.models[model].sourceSha256,model);
  if(!['AeneasScalar','AeneasEncoding'].includes(model))
   assert.equal(guardedRem.models[model].sourceSha256,bounded.models[model].sourceSha256,model);
  if(model!=='AeneasSourceTarget'){
   assert.equal(boundedViews.models[model].sourceSha256,frontRemoval.models[model].sourceSha256,model);
   assert.equal(bounded.models[model].sourceSha256,sharedResults.models[model].sourceSha256,model);
  }else assert.equal(bounded.models[model].sourceSha256,boundedViews.models[model].sourceSha256,model);
  if(!['AeneasScalar','AeneasEncoding'].includes(model)){
   assert.equal(sharedResults.models[model].sourceSha256,frontRemoval.models[model].sourceSha256,model);
   assert.equal((scalarResults.models[model]??text.models[model]).sourceSha256,text.models[model].sourceSha256,model);
  }
  if(!['AeneasScalar','AeneasEncoding'].includes(model))
    assert.equal(frontRemoval.models[model].sourceSha256,realReads.models[model].sourceSha256,model);
  if(model!=='AeneasScalar')assert.equal(realReads.models[model].sourceSha256,signedResults.models[model].sourceSha256,model);
  if(model!=='AeneasScalar')assert.equal(signedResults.models[model].sourceSha256,resultInputs.models[model].sourceSha256,model);
  if(!['AeneasScalar','AeneasEncoding'].includes(model))
    assert.equal(resultInputs.models[model].sourceSha256,resultValues.models[model].sourceSha256,model);
  if(!['AeneasScalar','AeneasEncoding'].includes(model))
    assert.equal(resultValues.models[model].sourceSha256,updated.models[model].sourceSha256,model);
  if(model!=='AeneasEncoding')assert.equal(updated.models[model].sourceSha256,casts.models[model].sourceSha256,model);
  if(model!=='AeneasScalar'){
   assert.equal(casts.models[model].sourceSha256,vectors.models[model].sourceSha256,model);
   assert.equal(updated.models[model].sourceSha256,joined.models[model].sourceSha256,model);
  }
  if(model!=='AeneasEncoding'){
   assert.equal(joined.models[model].sourceSha256,vectors.models[model].sourceSha256,model);
   assert.equal(liveIndex.models[model].sourceSha256,text.models[model].sourceSha256,model);
  }
  if(model!=='AeneasScalar')assert.equal(vectors.models[model].sourceSha256,fixed.models[model].sourceSha256,model);
  if(!['AeneasScalar','AeneasEncoding'].includes(model))assert.equal(fixed.models[model].sourceSha256,text.models[model].sourceSha256,model);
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
 const live=readFileSync(new URL('../proof/AeneasLoopResultTests.lean',import.meta.url),'utf8');
 // Value.textMap adds one more impossible decoder arm (re-captured with
 // capture_loop_result_refusals.mjs); it shifts only the result error by a line.
 const mapArm='  | textMap _ => cases decoded\n';
 assert.equal(hash(live),textMapValues.positiveSourceSha256);
 assert.deepEqual(textMapValues.kernelFlags,u64Values.kernelFlags);
 // The mut-string link has since rewritten AeneasScalar and AeneasEncoding.
 const textMapModels={AeneasSourceTarget:vec.models.AeneasSourceTarget.sourceSha256,
  AeneasScalar:'fbf84ae0aea078e9fea476386661789a000872f3fdec9c6a189e624529b18db1',
  AeneasEncoding:'07c0268fb25ce511bb3bf36a0c2d57cb7ca03337ad2c51e0ac5d41433a8a7f19'};
 for(const [model,row] of Object.entries(textMapValues.models))
  assert.equal(row.sourceSha256,textMapModels[model]??decimal.models[model].sourceSha256,model);
 for(const [kind,row] of Object.entries(textMapValues.cases)){
  const prior=u64Values.cases[kind];
  assert.equal(row.mutatedSource.replace(mapArm,''),prior.mutatedSource);
  const diagnostic=prior.rawStreams.stdout.replaceAll(prior.argv.at(-1),row.argv.at(-1));
  assert.equal(row.rawStreams.stdout,kind==='result'?diagnostic.replace(':61:2: error:',':62:2: error:'):diagnostic);
  assert.equal(row.rawStreams.stderr,prior.rawStreams.stderr);
 }
 checkResultCapture(textMapValues);
 const withoutMap=live.replace(mapArm,'');
 const longArm='  | long _ => cases decoded\n';
 assert.equal(hash(withoutMap),u64Values.positiveSourceSha256);
 const merged=withoutMap.replace(longArm,'');
 for(const [kind,row] of Object.entries(u64Values.cases)){
  const prior=sharedResults.cases[kind];
  assert.equal(row.mutatedSource.replace(longArm,''),prior.mutatedSource);
  // The extra impossible arm shifts only the later result error by one line.
  const diagnostic=prior.rawStreams.stdout.replaceAll(prior.argv.at(-1),row.argv.at(-1));
  assert.equal(row.rawStreams.stdout,kind==='result'?diagnostic.replace(':60:2: error:',':61:2: error:'):diagnostic);
  assert.equal(row.rawStreams.stderr,prior.rawStreams.stderr);
 }
 checkResultCapture(u64Values);
 const scalarArms='  | resOk _ | resErr _ => cases decoded\n';
 const floating='  | floatBits _ => cases decoded\n';
 assert.equal(hash(merged),sharedResults.positiveSourceSha256);
 assert.equal(hash(merged.replace(floating,'')),scalarResults.positiveSourceSha256);
 assert.equal(hash(merged.replace(floating,'').replace(scalarArms,'')),signed.positiveSourceSha256);
 for(const [kind,row] of Object.entries(sharedResults.cases)){
  const prior=scalarResults.cases[kind];
  assert.equal(row.mutatedSource.replace(floating,''),prior.mutatedSource);
  const diagnostic=prior.rawStreams.stdout.replaceAll(prior.argv.at(-1),row.argv.at(-1));
  assert.equal(row.rawStreams.stdout,kind==='result'?diagnostic.replace(':59:2: error:',':60:2: error:'):diagnostic);
  assert.equal(row.rawStreams.stderr,prior.rawStreams.stderr);
  assert.deepEqual(row.positive,sharedResults.positives.AeneasLoopResultTests);
  assert.deepEqual(sharedResults.refusals[kind],{
    inputSha256:hash(row.mutatedSource),status:row.status,
    stdoutSha256:hash(row.rawStreams.stdout.replaceAll(row.argv.at(-1),'/fresh/Negative.lean')),
    stderrSha256:hash(row.rawStreams.stderr),
  });
 }
 checkResultCapture(scalarResults);
 checkResultCapture(sharedResults);
 const latest=merged.replace(scalarArms,'').replace('  | signed _ => cases decoded\n',
   '  | dataOk _ => cases decoded\n  | dataErr _ => cases decoded\n  | signed _ => cases decoded\n');
 assert.equal(hash(latest),realReads.positiveSourceSha256);
 const impossible='  | floatBits _ => cases decoded\n';
 const source=latest.replace(impossible,'');
 for(const [kind,row] of Object.entries(realReads.cases)){
  const previous=resultValues.cases[kind];
  assert.equal(row.mutatedSource.replace(impossible,''),previous.mutatedSource);
  const prior=previous.rawStreams.stdout;
  assert.equal(row.rawStreams.stdout,kind==='result'?prior.replace(':60:2: error:',':61:2: error:'):prior);
  assert.equal(row.rawStreams.stderr,previous.rawStreams.stderr);
  assert.deepEqual(row.positive,realReads.positives.AeneasLoopResultTests);
  assert.deepEqual(realReads.refusals[kind],{
   inputSha256:hash(row.mutatedSource),status:row.status,
   stdoutSha256:hash(row.rawStreams.stdout.replaceAll(row.argv.at(-1),'/fresh/Negative.lean')),
   stderrSha256:hash(row.rawStreams.stderr),
  });
 }
 checkResultCapture(realReads);
 const add='  | dataOk _ => cases decoded\n  | dataErr _ => cases decoded\n';
 assert.equal(hash(source),resultValues.positiveSourceSha256);
 const signedSource=source.replace(add,'');
 assert.equal(hash(signedSource),signed.positiveSourceSha256);
 for(const [kind,row] of Object.entries(resultValues.cases)){
  const older=signed.cases[kind];
  assert.equal(row.mutatedSource.replace(add,''),older.mutatedSource);
  const prior=older.rawStreams.stdout;
  assert.equal(row.rawStreams.stdout,kind==='result'?prior.replace(':58:2: error:',':60:2: error:'):prior);
  assert.equal(row.rawStreams.stderr,older.rawStreams.stderr);
  assert.deepEqual(row.positive,resultValues.positives.AeneasLoopResultTests);
  assert.deepEqual(resultValues.refusals[kind],{
    inputSha256:hash(row.mutatedSource),status:row.status,
    stdoutSha256:hash(row.rawStreams.stdout.replaceAll(row.argv.at(-1),'/fresh/Negative.lean')),
    stderrSha256:hash(row.rawStreams.stderr),
  });
 }
 checkResultCapture(resultValues);
 assert.equal(hash(signedSource.replace('  | signed _ => cases decoded\n','')),current.positiveSourceSha256);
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
