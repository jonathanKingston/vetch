// Only these source-bound adapter mutations may use their captured goal
// failures. This does not broaden the shared kernel false-claim matcher.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {requireLeanRejection} from './lean_rejection.mjs';
const receipt=JSON.parse(readFileSync(new URL('./fixtures/pr46-47-loop-adapter-refusals.json',import.meta.url)));
const byteVariant=JSON.parse(readFileSync(new URL('./fixtures/pr64-loop-result-adapter-refusals.json',import.meta.url)));
const current=JSON.parse(readFileSync(new URL('./fixtures/scanner-loop-result-adapter-refusals.json',import.meta.url)));
const vectorCurrent=JSON.parse(readFileSync(new URL('./fixtures/vector-loop-result-adapter-refusals.json',import.meta.url)));
const enumCurrent=JSON.parse(readFileSync(new URL('./fixtures/enum-loop-result-adapter-refusals.json',import.meta.url)));
const textCurrent=JSON.parse(readFileSync(new URL('./fixtures/text-loop-result-adapter-refusals.json',import.meta.url)));
const appendCurrent=JSON.parse(readFileSync(new URL('./fixtures/append-loop-result-adapter-refusals.json',import.meta.url)));
const optionalU32=JSON.parse(readFileSync(new URL('./fixtures/optional-u32-loop-result-adapter-refusals.json',import.meta.url)));
const actionResult=JSON.parse(readFileSync(new URL('./fixtures/action-result-loop-result-adapter-refusals.json',import.meta.url)));
const optionCurrent=JSON.parse(readFileSync(new URL('./fixtures/option-loop-result-adapter-refusals.json',import.meta.url)));
const combinedOption=JSON.parse(readFileSync(new URL('./fixtures/combined-option-loop-result-adapter-refusals.json',import.meta.url)));
const signed=JSON.parse(readFileSync(new URL('./fixtures/signed-fields-loop-replay.json',import.meta.url)));
const resultValues=JSON.parse(readFileSync(new URL('./fixtures/option-results-loop-replay.json',import.meta.url)));
const realReads=JSON.parse(readFileSync(new URL('./fixtures/f64-reads-loop-replay.json',import.meta.url)));
const scalarResults=JSON.parse(readFileSync(new URL('./fixtures/result-values-loop-result-adapter-refusals.json',import.meta.url)));
const sharedResults=JSON.parse(readFileSync(new URL('./fixtures/combined-value-loop-replay.json',import.meta.url)));
const u64Values=JSON.parse(readFileSync(new URL('./fixtures/u64-values-loop-result-adapter-refusals.json',import.meta.url)));
const textMapValues=JSON.parse(readFileSync(new URL('./fixtures/text-map-values-loop-result-adapter-refusals.json',import.meta.url)));
const hash=text=>createHash('sha256').update(text).digest('hex');
export function requireLoopAdapterRejection(result,kind,file,mutatedSource) {
 assert(Object.hasOwn(receipt.cases,kind),'unknown loop adapter mutation');
 const candidates=[receipt,byteVariant,current,vectorCurrent,enumCurrent,textCurrent,appendCurrent,optionalU32,optionCurrent,actionResult,combinedOption,signed,resultValues,realReads,scalarResults,sharedResults,u64Values,textMapValues]
  .flatMap(capture=>{
   const cases=capture.stateReplay?.cases??{};
   return [capture.cases[kind],cases[kind]].filter(row=>row?.mutatedSource===mutatedSource);
  });
 assert(candidates.length>0,'loop adapter source differs from every exact captured case');
 requireLeanRejection(result,'Loop adapter '+kind);
 assert(candidates.some(row=>{
  const originalFile=row.argv.at(-1);
  const input=row.inputHashes.find(input=>input.path===originalFile);
  return input?.sha256===hash(mutatedSource)
   && result.stdout===row.rawStreams.stdout.replaceAll(originalFile,file)
   && result.stderr===row.rawStreams.stderr;
 }),'wrong case-specific loop adapter diagnostic or identity');
}
