import assert from'node:assert/strict';import{test}from'node:test';
import{requireEnumCompletion,requireEnumRefusal}from'./aeneas_enum_checks.mjs';
// Synthetic accounting fixtures; these strings are not kernel proof evidence.
const doc={enums:[{name:'Source.Filter',discriminants:[1,9,42]}],functions:[{}]};
const names=['enum_observe0_0','enum_observe0_1','enum_observe0_2','callee_eq0','source_eq0'];
const cert=names.map(n=>'theorem '+n+' : True := by trivial\n#print axioms '+n+'\n').join('')+'theorem json_matches : True := by trivial\n#print axioms AeneasCallsArtifact.json_matches\n';
const stdout=names.map(n=>"'AeneasCallsArtifact."+n+"' depends on axioms: [propext]\n").join('')+"'AeneasCallsArtifact.json_matches' depends on axioms: [propext]\n";
const result={status:0,signal:null,stdout,stderr:''};
test('enum whole completion derives all expected facts from explicit tag layouts',()=>{requireEnumCompletion(result,cert,doc);});
test('missing extra duplicate and moved observation evidence fails closed',()=>{
 for(const changed of [cert.replace('theorem enum_observe0_1 : True := by trivial\n#print axioms enum_observe0_1\n',''),cert+'theorem enum_observe1_0 : True := by trivial\n#print axioms enum_observe1_0\n',cert.replace('#print axioms enum_observe0_0\n','set_option maxRecDepth 999\n#print axioms enum_observe0_0\n')])assert.throws(()=>requireEnumCompletion(result,changed,doc));
 for(const changed of [stdout.replace("'AeneasCallsArtifact.enum_observe0_1' depends on axioms: [propext]\n",''),stdout+"'AeneasCallsArtifact.enum_observe0_0' depends on axioms: [propext]\n"])assert.throws(()=>requireEnumCompletion({...result,stdout:changed},cert,doc));
});
test('tag corruption process errors quiet0 resource failures and sorry never count',()=>{
 for(const tags of [[],[1,1],[1,-1],[4294967296],[0.5]])assert.throws(()=>requireEnumCompletion(result,cert,{...doc,enums:[{name:'Source.Filter',discriminants:tags}]}));
 for(const patch of [{status:1},{signal:'SIGABRT'},{error:new Error('spawn')},{stdout:''},{stderr:'memory_exception: excessive memory'},{stdout:stdout+'sorryAx'}])assert.throws(()=>requireEnumCompletion({...result,...patch},cert,doc));
});
test('byte-only mode retains every constructor observation while excluding source claims explicitly',()=>{
 const source='theorem source_eq0 : True := by trivial\n#print axioms source_eq0\n',line="'AeneasCallsArtifact.source_eq0' depends on axioms: [propext]\n";
 requireEnumCompletion({...result,stdout:stdout.replace(line,'')},cert.replace(source,''),doc,'bytes','callee-only');
 assert.throws(()=>requireEnumCompletion({...result,stdout:stdout.replace(line,'')},cert.replace(source,''),doc));
});

import fs from 'node:fs';
import {createHash} from 'node:crypto';
import {requireAeneasExporterRejection,requireLeanRejection} from './lean_rejection.mjs';
const priorCapture=fs.readFileSync(new URL('./fixtures/aeneas-enum-refusals-private-decoders.json',import.meta.url));
const captured=JSON.parse(priorCapture);
const signed=JSON.parse(fs.readFileSync(new URL('./fixtures/signed-fields-enum-replay.json',import.meta.url)));
test('actual enum admission captures bind their exact fixture and exporter',()=>{
 const hash=p=>createHash('sha256').update(fs.readFileSync(p)).digest('hex');
 assert.equal(signed.previousSha256,'d45cd0ceaac7765a87e6daaac09ba694f240bb69ca7f7a19ec8cb57ea8075a76');
 assert.equal(createHash('sha256').update(priorCapture).digest('hex'),signed.previousSha256);
 const single=JSON.parse(fs.readFileSync(new URL('./fixtures/single-proof-enum-replay.json',import.meta.url)));
 assert.equal(single.previousSha256,'7b9a1b647d8a896c67dfeffdc1240ed73a8be618590f7d96cab787411ab85723');
 assert.equal(hash(new URL('./fixtures/signed-fields-enum-replay.json',import.meta.url)),single.previousSha256);
 // Two independently checked exporter revisions share the text-value fixture.
 // Keep the exact predecessor for live indexing and retain main's enum capture.
 const text=JSON.parse(fs.readFileSync(new URL('./fixtures/pre-enum-match-text-values-enum-replay.json',import.meta.url)));
 const fieldlessPath=new URL('./fixtures/fieldless-text-values-enum-replay.json',import.meta.url);
 assert.equal(hash(fieldlessPath),'b7bd20ccc8bfccc2a990110564cb790ad6091ff1df42c2c9949096cef9b5bf28');
 const fieldless=JSON.parse(fs.readFileSync(fieldlessPath));
 assert.deepEqual(fieldless,{...text,exporterSha256:'625b1bde1318f0113a48bf6b654bd1d4b696d3e60c420c42577dc3d43632350f'});
 assert.equal(text.previousSha256,'024e0f6f4488a3104e02feb40b05020c7c56eedf92c0cda97e73c0ad7f9bbac7');
 assert.equal(hash(new URL('./fixtures/single-proof-enum-replay.json',import.meta.url)),text.previousSha256);
 const live=JSON.parse(fs.readFileSync(new URL('./fixtures/live-index-enum-replay.json',import.meta.url)));
 assert.equal(live.previousSha256,'58acfdabe87e6435063fdbc1e235390a92d86c90f49c1d55fc7bef9744405136');
 assert.equal(hash(new URL('./fixtures/pre-enum-match-text-values-enum-replay.json',import.meta.url)),live.previousSha256);
 const literal=JSON.parse(fs.readFileSync(new URL('./fixtures/literal-index-enum-replay.json',import.meta.url)));
 assert.equal(literal.previousSha256,'d18ff6231bad7b9852a44bbbc351bf727cf56b25d2f9897580bd9a33a31f017e');
 assert.equal(hash(new URL('./fixtures/live-index-enum-replay.json',import.meta.url)),literal.previousSha256);
 const updates=JSON.parse(fs.readFileSync(new URL('./fixtures/update-vector-enum-replay.json',import.meta.url)));
 assert.equal(updates.previousSha256,'dd498c62815abd9d4c580359ae25d50c11f4f66881400211b9e588e845480964');
 assert.equal(hash(new URL('./fixtures/literal-index-enum-replay.json',import.meta.url)),updates.previousSha256);
 const fixed=JSON.parse(fs.readFileSync(new URL('./fixtures/fixed-array-enum-replay.json',import.meta.url)));
 assert.equal(fixed.previousSha256,'1899f5efee31de13d80394f29fa45017fdf9c4cf748cc4e4c28b5ec040b23c01');
 assert.equal(hash(new URL('./fixtures/update-vector-enum-replay.json',import.meta.url)),fixed.previousSha256);
 const vectors=JSON.parse(fs.readFileSync(new URL('./fixtures/signed-vector-enum-replay.json',import.meta.url)));
 assert.equal(vectors.previousSha256,'d73c633ba38af53b1e0aedab6ec981dd1f9c2505834deb6a978cf03e5c7235d7');
 assert.equal(hash(new URL('./fixtures/fixed-array-enum-replay.json',import.meta.url)),vectors.previousSha256);
 const casts=JSON.parse(fs.readFileSync(new URL('./fixtures/signed-cast-enum-replay.json',import.meta.url)));
 assert.equal(casts.previousSha256,'fcd03657f50cba734dfa96f8a22d5eb9eb2a5972a5cc6b35ccecbce874891637');
 assert.equal(hash(new URL('./fixtures/signed-vector-enum-replay.json',import.meta.url)),casts.previousSha256);
 const choices=JSON.parse(fs.readFileSync(new URL('./fixtures/option-values-enum-replay.json',import.meta.url)));
 assert.equal(choices.previousSha256,'8e8f36c89386477cbd29469a7375ae98cf5d2d8eedfb3ebeb1ef0097533eac9c');
 assert.equal(hash(new URL('./fixtures/signed-cast-enum-replay.json',import.meta.url)),choices.previousSha256);
 const stores=JSON.parse(fs.readFileSync(new URL('./fixtures/signed-store-enum-replay.json',import.meta.url)));
 assert.equal(stores.previousSha256,'56fc902bfb7c3db6c6b9e940b21d7156171650640fc0503e6ef62af4fdfb06ef');
 assert.equal(hash(new URL('./fixtures/option-values-enum-replay.json',import.meta.url)),stores.previousSha256);
 const textStore=JSON.parse(fs.readFileSync(new URL('./fixtures/text-store-enum-replay.json',import.meta.url)));
 assert.equal(textStore.previousSha256,'561fbbcdee54f39ecaf3e699a729bfa8a8f186d9d9703270d650ade3bd809cbd');
 assert.equal(hash(new URL('./fixtures/signed-store-enum-replay.json',import.meta.url)),textStore.previousSha256);
 const livePairs=JSON.parse(fs.readFileSync(new URL('./fixtures/live-pair-enum-replay.json',import.meta.url)));
 assert.equal(livePairs.previousSha256,'acb51a43f6b97258b25bf12fe9d1038bbcf595d4fa3bf98ca9c843e96d70c9a6');
 assert.equal(hash(new URL('./fixtures/text-store-enum-replay.json',import.meta.url)),livePairs.previousSha256);
 const newFieldsProof=JSON.parse(fs.readFileSync(new URL('./fixtures/option-field-enum-replay.json',import.meta.url)));
 assert.equal(newFieldsProof.previousSha256,'63ee74004bd575ca1b4396ebdd4fa428ef671358eb8e0e2d92d82e6417e7573a');
 assert.equal(hash(new URL('./fixtures/live-pair-enum-replay.json',import.meta.url)),newFieldsProof.previousSha256);
 const optionalVectorProof=JSON.parse(fs.readFileSync(new URL('./fixtures/optional-vector-enum-replay.json',import.meta.url)));
 assert.equal(optionalVectorProof.previousSha256,'853358719f956a0795745dcd372e77beeaf3e38db77dcb0f34d447998df9a18b');
 assert.equal(hash(new URL('./fixtures/option-field-enum-replay.json',import.meta.url)),optionalVectorProof.previousSha256);
 const resultProof=JSON.parse(fs.readFileSync(new URL('./fixtures/option-results-enum-replay.json',import.meta.url)));
 assert.equal(resultProof.previousSha256,'a63807b13610a17f23470ac78a55c0432c61f92a7ad927317f993eca60f20ffa');
 assert.equal(hash(new URL('./fixtures/optional-vector-enum-replay.json',import.meta.url)),resultProof.previousSha256);
 const inputProof=JSON.parse(fs.readFileSync(new URL('./fixtures/result-inputs-enum-replay.json',import.meta.url)));
 assert.equal(inputProof.previousSha256,'5c69cd9720e785aa8fb92f264d4e8aca7450415f20788bf3ad03eb3e3ee90911');
 assert.equal(hash(new URL('./fixtures/option-results-enum-replay.json',import.meta.url)),inputProof.previousSha256);
 const signedResultProof=JSON.parse(fs.readFileSync(new URL('./fixtures/signed-results-enum-replay.json',import.meta.url)));
 assert.equal(signedResultProof.previousSha256,'ca5429c779ce954e769f1e87ca62e366a9e4dbcba484923f6069418e2a199a33');
 assert.equal(hash(new URL('./fixtures/result-inputs-enum-replay.json',import.meta.url)),signedResultProof.previousSha256);
 const recordResultProof=JSON.parse(fs.readFileSync(new URL('./fixtures/result-records-enum-replay.json',import.meta.url)));
 assert.equal(recordResultProof.previousSha256,'9166d2a010bfdd1f7aead32236a77d11274a0c947e51a5715b573de2b5cf842b');
 assert.equal(hash(new URL('./fixtures/signed-results-enum-replay.json',import.meta.url)),recordResultProof.previousSha256);
 const textResultProof=JSON.parse(fs.readFileSync(new URL('./fixtures/text-results-enum-replay.json',import.meta.url)));
 assert.equal(textResultProof.previousSha256,'8ec1a09d06e5eb72e767d71ea128122abbd079eb7a661f2b166c9339a99284a5');
 assert.equal(hash(new URL('./fixtures/result-records-enum-replay.json',import.meta.url)),textResultProof.previousSha256);
 const realReadsProof=JSON.parse(fs.readFileSync(new URL('./fixtures/f64-reads-enum-replay.json',import.meta.url)));
 assert.equal(realReadsProof.previousSha256,'fcb13e9035dd5919c2317876bd0881b280964371ce58962311e8d72df1fb626c');
 assert.equal(hash(new URL('./fixtures/text-results-enum-replay.json',import.meta.url)),realReadsProof.previousSha256);
 const frontRemovalProof=JSON.parse(fs.readFileSync(new URL('./fixtures/front-removal-enum-replay.json',import.meta.url)));
 assert.equal(frontRemovalProof.previousSha256,'7e609a8116cd754606067fd1b3690c1e35dedfe75474b18ce0a544084b5d2a91');
 assert.equal(hash(new URL('./fixtures/f64-reads-enum-replay.json',import.meta.url)),frontRemovalProof.previousSha256);
 const mainCapture=new URL('./fixtures/comparison-main-enum-replay.json',import.meta.url);
 assert.equal(hash(mainCapture),'58779c6f7acf64c1cc48b41ae8e016dcd1e86c505875632858fa6cc4e462713f');
 assert.deepEqual(JSON.parse(fs.readFileSync(mainCapture)),{...fieldless,exporterSha256:'db3c0c06089fa0e2113bfdde9f6520e3c12ca8fe4b241ae97541030b86d0ca46'});
 const constItemsCapture=new URL('./fixtures/const-items-text-values-enum-replay.json',import.meta.url);
 assert.equal(hash(constItemsCapture),'b248aecf19edb0c020569fd19c29c6a368713fc690c1941de3f7029dded074a4');
 assert.deepEqual(JSON.parse(fs.readFileSync(constItemsCapture)),{...fieldless,exporterSha256:'27cd8fa27f5dc2aefafefa25738731822617c9a8618549525da4e930e8f27557'});
 const genericCapture=new URL('./fixtures/pre-word-ops-text-values-enum-replay.json',import.meta.url);
 assert.equal(hash(genericCapture),'3acf96b838674c14ae8c13d43656c406f3dad6bec48b42f126e78203bdb88e81');
 assert.deepEqual(JSON.parse(fs.readFileSync(genericCapture)),{...fieldless,exporterSha256:'698f6f337346b50106acf5333c278c48d5ebf3182bbeff19a036cb0960267274'});
 const prior=new URL('./fixtures/combined-match-enum-replay.json',import.meta.url);
 const combined=JSON.parse(fs.readFileSync(prior));
 const shared=JSON.parse(fs.readFileSync(new URL('./fixtures/combined-value-enum-replay.json',import.meta.url)));
 assert.equal(shared.previousSha256,'b6725d09313640f5eccafc4481e64184badf43147f0b1085be9b5d42057b3f93');
 assert.equal(hash(prior),shared.previousSha256);
 assert.equal(shared.generatedSourceSha256,combined.generatedSourceSha256);
 assert.deepEqual(shared.cases,combined.cases);
 assert.equal(combined.previousSha256,'d765dd864a9802ad86df73da95e469fe02cf3914a8d9b866e8fa1ccbe06cb027');
 assert.equal(hash(new URL('./fixtures/front-removal-enum-replay.json',import.meta.url)),combined.previousSha256);
 const constProof=JSON.parse(fs.readFileSync(new URL('./fixtures/combined-const-enum-replay.json',import.meta.url)));
 assert.equal(constProof.previousSha256,'5ae4043f492455b209b06cbaa17aa812fbe833110f3d69650324ea6cf83bcd41');
 assert.equal(hash(new URL('./fixtures/combined-value-enum-replay.json',import.meta.url)),constProof.previousSha256);
 assert.equal(constProof.generatedSourceSha256,shared.generatedSourceSha256);
 assert.deepEqual(constProof.cases,shared.cases);
 const genericsProof=JSON.parse(fs.readFileSync(new URL('./fixtures/combined-generics-enum-replay.json',import.meta.url)));
 assert.equal(genericsProof.previousSha256,'72a128ef9bb1dc760d784aff49d6cb42c60b6ca61a297144e96aba8d72d36355');
 assert.equal(hash(new URL('./fixtures/combined-const-enum-replay.json',import.meta.url)),genericsProof.previousSha256);
 assert.equal(genericsProof.generatedSourceSha256,constProof.generatedSourceSha256);
 assert.deepEqual(genericsProof.cases,constProof.cases);
 const linkedProof=JSON.parse(fs.readFileSync(new URL('./fixtures/linked-vector-check-enum-replay.json',import.meta.url)));
 assert.equal(linkedProof.previousSha256,'43e43ed9b91264287da0ab1708a3c433ff1bd8a5251a86099f73b419ca0f2fc3');
 assert.equal(hash(new URL('./fixtures/combined-generics-enum-replay.json',import.meta.url)),linkedProof.previousSha256);
 assert.equal(linkedProof.generatedSourceSha256,genericsProof.generatedSourceSha256);
 assert.deepEqual(linkedProof.cases,genericsProof.cases);
 const bounded=JSON.parse(fs.readFileSync(new URL('./fixtures/bounded-views-enum-replay.json',import.meta.url)));
 assert.equal(bounded.previousSha256,'b6725d09313640f5eccafc4481e64184badf43147f0b1085be9b5d42057b3f93');
 assert.equal(hash(new URL('./fixtures/combined-match-enum-replay.json',import.meta.url)),bounded.previousSha256);
 assert.equal(bounded.generatedSourceSha256,combined.generatedSourceSha256);
 assert.deepEqual(bounded.cases,combined.cases);
 assert.equal(hash(new URL('./fixtures/bounded-views-enum-replay.json',import.meta.url)),'2efa89c3103584fa346c304361dfce3a59f1a34f9ff8725964a7549246a4e942');
 const latest=JSON.parse(fs.readFileSync(new URL('./fixtures/combined-bounded-enum-replay.json',import.meta.url)));
 assert.equal(latest.previousSha256,'5ae4043f492455b209b06cbaa17aa812fbe833110f3d69650324ea6cf83bcd41');
 assert.equal(hash(new URL('./fixtures/combined-value-enum-replay.json',import.meta.url)),latest.previousSha256);
 assert.equal(latest.generatedSourceSha256,shared.generatedSourceSha256);
 assert.deepEqual(latest.cases,shared.cases);
 const subscript=JSON.parse(fs.readFileSync(new URL('./fixtures/literal-subscript-enum-replay.json',import.meta.url)));
 assert.equal(subscript.previousSha256,'afa06ae4047541345d76fd19a20963abbabb63871565424831438fd3492503b6');
 assert.equal(hash(new URL('./fixtures/combined-bounded-enum-replay.json',import.meta.url)),subscript.previousSha256);
 assert.equal(subscript.generatedSourceSha256,latest.generatedSourceSha256);
 assert.deepEqual(subscript.cases,latest.cases);
 const presenceProof=JSON.parse(fs.readFileSync(new URL('./fixtures/text-presence-enum-replay.json',import.meta.url)));
 assert.equal(presenceProof.previousSha256,'ecb2a4f0e27cf695f9ded963d9b8965b76cf67097216ecde491393fd01139dea');
 assert.equal(hash(new URL('./fixtures/literal-subscript-enum-replay.json',import.meta.url)),presenceProof.previousSha256);
 assert.equal(presenceProof.generatedSourceSha256,subscript.generatedSourceSha256);
 assert.deepEqual(presenceProof.cases,subscript.cases);
 const queryProof=JSON.parse(fs.readFileSync(new URL('./fixtures/optional-query-enum-replay.json',import.meta.url)));
 assert.equal(queryProof.previousSha256,'2c83ad2dcc1b1cf4d9d052fabc7d411d3e27c8a74a43267fd4d70a7005fd003e');
 assert.equal(hash(new URL('./fixtures/text-presence-enum-replay.json',import.meta.url)),queryProof.previousSha256);
 assert.equal(queryProof.generatedSourceSha256,presenceProof.generatedSourceSha256);
 assert.deepEqual(queryProof.cases,presenceProof.cases);
 const orderedProof=JSON.parse(fs.readFileSync(new URL('./fixtures/hosted-values-enum-replay.json',import.meta.url)));
 assert.equal(orderedProof.previousSha256,'c3dc901367c5e7ba8b91afc8158ad5d0f2ff85948639e65cb0439ab52c7a970b');
 assert.equal(hash(new URL('./fixtures/optional-query-enum-replay.json',import.meta.url)),orderedProof.previousSha256);
 assert.equal(orderedProof.generatedSourceSha256,queryProof.generatedSourceSha256);
 assert.deepEqual(orderedProof.cases,queryProof.cases);
 const staticTextProof=JSON.parse(fs.readFileSync(new URL('./fixtures/static-text-enum-replay.json',import.meta.url)));
 assert.equal(staticTextProof.previousSha256,'18dffb500596175aba05f0fb540248db38e6cdce64d5ef7762e5d810c7ac8367');
 assert.equal(hash(new URL('./fixtures/hosted-values-enum-replay.json',import.meta.url)),staticTextProof.previousSha256);
 assert.equal(staticTextProof.generatedSourceSha256,orderedProof.generatedSourceSha256);
 assert.deepEqual(staticTextProof.cases,orderedProof.cases);
 const freshRecordProof=JSON.parse(fs.readFileSync(new URL('./fixtures/fresh-record-enum-replay.json',import.meta.url)));
 assert.equal(freshRecordProof.previousSha256,'665d6684c14e1975b7a2f20d3b04f430ae757c7eda60840121ea6f6c358728d1');
 assert.equal(hash(new URL('./fixtures/static-text-enum-replay.json',import.meta.url)),freshRecordProof.previousSha256);
 assert.equal(freshRecordProof.generatedSourceSha256,staticTextProof.generatedSourceSha256);
 assert.deepEqual(freshRecordProof.cases,staticTextProof.cases);
 const guardedRemProof=JSON.parse(fs.readFileSync(new URL('./fixtures/guarded-rem-enum-replay.json',import.meta.url)));
 assert.equal(guardedRemProof.previousSha256,'876ea0d2400e913646bd75a43e88daaf46600aa0f5cb735bbd4d11c7183f3943');
 assert.equal(hash(new URL('./fixtures/fresh-record-enum-replay.json',import.meta.url)),guardedRemProof.previousSha256);
 assert.equal(guardedRemProof.generatedSourceSha256,freshRecordProof.generatedSourceSha256);
 assert.deepEqual(guardedRemProof.cases,freshRecordProof.cases);
 const checkedRemProof=JSON.parse(fs.readFileSync(new URL('./fixtures/checked-rem-enum-replay.json',import.meta.url)));
 assert.equal(checkedRemProof.previousSha256,'5213422fdec53ec89f1a32e8dd48462287a01467199ff054320f44526494faba');
 assert.equal(hash(new URL('./fixtures/guarded-rem-enum-replay.json',import.meta.url)),checkedRemProof.previousSha256);
 assert.equal(checkedRemProof.generatedSourceSha256,guardedRemProof.generatedSourceSha256);
 assert.deepEqual(checkedRemProof.cases,guardedRemProof.cases);
 const unitResultProof=JSON.parse(fs.readFileSync(new URL('./fixtures/unit-result-enum-replay.json',import.meta.url)));
 assert.equal(unitResultProof.previousSha256,'6dd02d82c1ce32ecbd2cfcb3d0513260f559aad46f27705896fc5bcb7c6c2ef4');
 assert.equal(hash(new URL('./fixtures/checked-rem-enum-replay.json',import.meta.url)),unitResultProof.previousSha256);
 assert.equal(unitResultProof.generatedSourceSha256,checkedRemProof.generatedSourceSha256);
 assert.deepEqual(unitResultProof.cases,checkedRemProof.cases);
 const returnedViewProof=JSON.parse(fs.readFileSync(new URL('./fixtures/returned-view-enum-replay.json',import.meta.url)));
 assert.equal(returnedViewProof.previousSha256,'3a87137484e72b45935179d2acf3fb90382b32ec3c38c42e2737dc0b20038039');
 assert.equal(hash(new URL('./fixtures/unit-result-enum-replay.json',import.meta.url)),returnedViewProof.previousSha256);
 assert.equal(returnedViewProof.generatedSourceSha256,unitResultProof.generatedSourceSha256);
 assert.deepEqual(returnedViewProof.cases,unitResultProof.cases);
 const liveReturn=JSON.parse(fs.readFileSync(new URL('./fixtures/live-return-enum-replay.json',import.meta.url)));
 assert.equal(liveReturn.previousSha256,'51edc98a1cc8f6c0f1765430901dad05c2b692453e92dc084f5d2afe320a2660');
 assert.equal(hash(new URL('./fixtures/returned-view-enum-replay.json',import.meta.url)),liveReturn.previousSha256);
 assert.equal(liveReturn.constSha256,'72a128ef9bb1dc760d784aff49d6cb42c60b6ca61a297144e96aba8d72d36355');
 assert.equal(hash(new URL('./fixtures/combined-const-enum-replay.json',import.meta.url)),liveReturn.constSha256);
 for(const prior of [constProof,returnedViewProof]){
  assert.equal(liveReturn.generatedSourceSha256,prior.generatedSourceSha256);
  assert.deepEqual(liveReturn.cases,prior.cases);
 }
 const utf8Replay=JSON.parse(fs.readFileSync(new URL('./fixtures/literal-utf8-enum-replay.json',import.meta.url)));
 assert.equal(utf8Replay.previousSha256,'e33d48d64d9f419b9acc9531a695726c4efaf8aa31dd0493a189bdc0a4400a95');
 assert.equal(hash(new URL('./fixtures/live-return-enum-replay.json',import.meta.url)),utf8Replay.previousSha256);
 assert.equal(utf8Replay.generatedSourceSha256,liveReturn.generatedSourceSha256);
 assert.equal(utf8Replay.constSha256,liveReturn.constSha256);
 assert.deepEqual(utf8Replay.cases,liveReturn.cases);
 const vectorRows=JSON.parse(fs.readFileSync(new URL('./fixtures/vector-rows-enum-replay.json',import.meta.url)));
 assert.equal(vectorRows.previousSha256,'ab8701206637925473f9e015bc20d6c97ad6cd224f26d4f2e5dbb0c94e789e98');
 assert.equal(hash(new URL('./fixtures/literal-utf8-enum-replay.json',import.meta.url)),vectorRows.previousSha256);
 assert.equal(vectorRows.generatedSourceSha256,utf8Replay.generatedSourceSha256);
 assert.equal(vectorRows.constSha256,utf8Replay.constSha256);
 assert.deepEqual(vectorRows.cases,utf8Replay.cases);
 const nestedVectors=JSON.parse(fs.readFileSync(new URL('./fixtures/vector-nested-enum-replay.json',import.meta.url)));
 assert.equal(nestedVectors.previousSha256,'27c62a72a3c576f9251761da66a6a71e11942edf40aae473fad2959255a9a5ce');
 assert.equal(hash(new URL('./fixtures/vector-rows-enum-replay.json',import.meta.url)),nestedVectors.previousSha256);
 assert.equal(nestedVectors.generatedSourceSha256,vectorRows.generatedSourceSha256);
 assert.equal(nestedVectors.constSha256,vectorRows.constSha256);
 assert.deepEqual(nestedVectors.cases,vectorRows.cases);
 const directWord=JSON.parse(fs.readFileSync(new URL('./fixtures/direct-word-enum-replay.json',import.meta.url)));
 assert.equal(directWord.previousSha256,'b176a773617437f0d5879516d13f4153bb78cb421f2f0610599afacbd3a3c2c0');
 assert.equal(hash(new URL('./fixtures/vector-nested-enum-replay.json',import.meta.url)),directWord.previousSha256);
 assert.equal(directWord.generatedSourceSha256,nestedVectors.generatedSourceSha256);
 assert.equal(directWord.constSha256,nestedVectors.constSha256);
 assert.deepEqual(directWord.cases,nestedVectors.cases);
 const directShift=JSON.parse(fs.readFileSync(new URL('./fixtures/direct-shift-enum-replay.json',import.meta.url)));
 assert.equal(directShift.previousSha256,'e7d9b78c78022ea642774dea6a34ee0063ef02f8dd8a314f264acdf0ba1f2d22');
 assert.equal(hash(new URL('./fixtures/direct-word-enum-replay.json',import.meta.url)),directShift.previousSha256);
 assert.equal(directShift.generatedSourceSha256,directWord.generatedSourceSha256);
 assert.equal(directShift.constSha256,directWord.constSha256);
 assert.deepEqual(directShift.cases,directWord.cases);
 const wrappingWord=JSON.parse(fs.readFileSync(new URL('./fixtures/direct-wrapping-enum-replay.json',import.meta.url)));
 assert.equal(wrappingWord.previousSha256,'129ab662f17c648a4b1cc130125c55a0bd04db14ced8042c17e1e400bf2ffad1');
 assert.equal(hash(new URL('./fixtures/direct-shift-enum-replay.json',import.meta.url)),wrappingWord.previousSha256);
 assert.equal(wrappingWord.generatedSourceSha256,directShift.generatedSourceSha256);
 assert.equal(wrappingWord.constSha256,directShift.constSha256);
 assert.deepEqual(wrappingWord.cases,directShift.cases);
 const arithmeticWord=JSON.parse(fs.readFileSync(new URL('./fixtures/direct-arithmetic-enum-replay.json',import.meta.url)));
 assert.equal(arithmeticWord.previousSha256,'4a560b14be0a7adfc2eac4b89de3e7e1d79b21d2507185c43f83359e983500de');
 assert.equal(hash(new URL('./fixtures/direct-wrapping-enum-replay.json',import.meta.url)),arithmeticWord.previousSha256);
 assert.equal(arithmeticWord.generatedSourceSha256,wrappingWord.generatedSourceSha256);
 assert.equal(arithmeticWord.constSha256,wrappingWord.constSha256);
 assert.deepEqual(arithmeticWord.cases,wrappingWord.cases);
 const checkedWord=JSON.parse(fs.readFileSync(new URL('./fixtures/checked-method-enum-replay.json',import.meta.url)));
 assert.equal(checkedWord.previousSha256,'858133c1c4c39412fb716de696027d413bbf3323853de5b6211c2c6421839004');
 assert.equal(hash(new URL('./fixtures/direct-arithmetic-enum-replay.json',import.meta.url)),checkedWord.previousSha256);
 assert.equal(checkedWord.generatedSourceSha256,arithmeticWord.generatedSourceSha256);
 assert.equal(checkedWord.constSha256,arithmeticWord.constSha256);
 assert.deepEqual(checkedWord.cases,arithmeticWord.cases);
 const checkedReturn=JSON.parse(fs.readFileSync(new URL('./fixtures/checked-return-enum-replay.json',import.meta.url)));
 assert.equal(checkedReturn.previousSha256,'3526161dcdc3cc7a6fdd5d1bdffd29e0b289e12c6ad7e841844dc872f9d68c98');
 assert.equal(hash(new URL('./fixtures/checked-method-enum-replay.json',import.meta.url)),checkedReturn.previousSha256);
 assert.equal(checkedReturn.generatedSourceSha256,checkedWord.generatedSourceSha256);
 assert.equal(checkedReturn.constSha256,checkedWord.constSha256);
 assert.deepEqual(checkedReturn.cases,checkedWord.cases);
 const negateWord=JSON.parse(fs.readFileSync(new URL('./fixtures/negation-word-enum-replay.json',import.meta.url)));
 assert.equal(negateWord.previousSha256,'46c4d00e6eb38b986b8c1b803ffd9e710d63c791ea36de193361e4cf417e76cc');
 assert.equal(hash(new URL('./fixtures/checked-return-enum-replay.json',import.meta.url)),negateWord.previousSha256);
 assert.equal(negateWord.generatedSourceSha256,checkedReturn.generatedSourceSha256);
 assert.equal(negateWord.constSha256,checkedReturn.constSha256);
 assert.deepEqual(negateWord.cases,checkedReturn.cases);
 const signedMatch=JSON.parse(fs.readFileSync(new URL('./fixtures/signed-match-enum-replay.json',import.meta.url)));
 assert.equal(signedMatch.previousSha256,'68d2a84d586dcc6233cbde6eb8543a15005fd220cdc00058b82bcff7cb8a684e');
 assert.equal(hash(new URL('./fixtures/negation-word-enum-replay.json',import.meta.url)),signedMatch.previousSha256);
 assert.equal(signedMatch.generatedSourceSha256,negateWord.generatedSourceSha256);
 assert.equal(signedMatch.constSha256,negateWord.constSha256);
 assert.deepEqual(signedMatch.cases,negateWord.cases);
 const linkedNeg=JSON.parse(fs.readFileSync(new URL('./fixtures/linked-negation-enum-replay.json',import.meta.url)));
 assert.equal(linkedNeg.previousSha256,'8bf9a80391218be1c70db7e9e0ebe81109ffc2bdfab9887a382fd9cfdd6e1518');
 assert.equal(hash(new URL('./fixtures/signed-match-enum-replay.json',import.meta.url)),linkedNeg.previousSha256);
 assert.equal(linkedNeg.generatedSourceSha256,signedMatch.generatedSourceSha256);
 assert.equal(linkedNeg.constSha256,signedMatch.constSha256);
 assert.deepEqual(linkedNeg.cases,signedMatch.cases);
 const mixedScalars=JSON.parse(fs.readFileSync(new URL('./fixtures/mixed-scalars-enum-replay.json',import.meta.url)));
 assert.equal(mixedScalars.previousSha256,'ea29d006bc62c6b9acf1a7d78a8cf46bfaf7f923f740169e690e5f628b64b282');
 assert.equal(hash(new URL('./fixtures/linked-negation-enum-replay.json',import.meta.url)),mixedScalars.previousSha256);
 assert.equal(mixedScalars.generatedSourceSha256,linkedNeg.generatedSourceSha256);
 assert.equal(mixedScalars.constSha256,linkedNeg.constSha256);
 assert.deepEqual(mixedScalars.cases,linkedNeg.cases);
 const reloadedFields=JSON.parse(fs.readFileSync(new URL('./fixtures/field-reloads-enum-replay.json',import.meta.url)));
 assert.equal(reloadedFields.previousSha256,'e8f4f1d30c1b95739ae49f408e0c2c5b7bfd010d5db7aa0bacd8e010d24ede3c');
 assert.equal(hash(new URL('./fixtures/mixed-scalars-enum-replay.json',import.meta.url)),reloadedFields.previousSha256);
 assert.equal(reloadedFields.generatedSourceSha256,mixedScalars.generatedSourceSha256);
 assert.equal(reloadedFields.constSha256,mixedScalars.constSha256);
 assert.deepEqual(reloadedFields.cases,mixedScalars.cases);
 const effectCompanions=JSON.parse(fs.readFileSync(new URL('./fixtures/effect-companions-enum-replay.json',import.meta.url)));
 assert.equal(effectCompanions.previousSha256,'c49337b2a760f6d83187c57c42372b63771c3ee53504af2363bea7f07f454af4');
 assert.equal(hash(new URL('./fixtures/field-reloads-enum-replay.json',import.meta.url)),effectCompanions.previousSha256);
 assert.equal(effectCompanions.generatedSourceSha256,reloadedFields.generatedSourceSha256);
 assert.equal(effectCompanions.constSha256,reloadedFields.constSha256);
 assert.deepEqual(effectCompanions.cases,reloadedFields.cases);
 const vectorGroups=JSON.parse(fs.readFileSync(new URL('./fixtures/vector-groups-enum-replay.json',import.meta.url)));
 assert.equal(vectorGroups.previousSha256,'5dd70c8a86039c137fddb9edf06a5a3b5901f14a6950b8cd428cf2213fdb393e');
 assert.equal(hash(new URL('./fixtures/effect-companions-enum-replay.json',import.meta.url)),vectorGroups.previousSha256);
 assert.equal(vectorGroups.generatedSourceSha256,effectCompanions.generatedSourceSha256);
 assert.equal(vectorGroups.constSha256,effectCompanions.constSha256);
 assert.deepEqual(vectorGroups.cases,effectCompanions.cases);
 const recordOptionsProof=JSON.parse(fs.readFileSync(new URL('./fixtures/record-options-enum-replay.json',import.meta.url)));
 assert.equal(recordOptionsProof.previousSha256,'377d19cd0b3f146cd8e9202abd7faf87a6b976aaa29cfe468ab7ed425c42130c');
 assert.equal(hash(new URL('./fixtures/vector-groups-enum-replay.json',import.meta.url)),recordOptionsProof.previousSha256);
 assert.equal(recordOptionsProof.generatedSourceSha256,vectorGroups.generatedSourceSha256);
 assert.equal(recordOptionsProof.constSha256,vectorGroups.constSha256);
 assert.deepEqual(recordOptionsProof.cases,vectorGroups.cases);
 const liveOptionInputs=JSON.parse(fs.readFileSync(new URL('./fixtures/live-option-input-enum-replay.json',import.meta.url)));
 assert.equal(liveOptionInputs.previousSha256,'59838ca6c82458ba1cb913c903b4b041269152b93870857e33f638ac3b455355');
 assert.equal(hash(new URL('./fixtures/record-options-enum-replay.json',import.meta.url)),liveOptionInputs.previousSha256);
 assert.equal(liveOptionInputs.generatedSourceSha256,recordOptionsProof.generatedSourceSha256);
 assert.equal(liveOptionInputs.constSha256,recordOptionsProof.constSha256);
 assert.deepEqual(liveOptionInputs.cases,recordOptionsProof.cases);
 const boundConversions=JSON.parse(fs.readFileSync(new URL('./fixtures/bound-enum-conversions-enum-replay.json',import.meta.url)));
 assert.equal(boundConversions.previousSha256,'59838ca6c82458ba1cb913c903b4b041269152b93870857e33f638ac3b455355');
 assert.equal(hash(new URL('./fixtures/record-options-enum-replay.json',import.meta.url)),boundConversions.previousSha256);
 assert.equal(boundConversions.generatedSourceSha256,recordOptionsProof.generatedSourceSha256);
 assert.equal(boundConversions.constSha256,recordOptionsProof.constSha256);
 assert.deepEqual(boundConversions.cases,recordOptionsProof.cases);
 const joinedChoices=JSON.parse(fs.readFileSync(new URL('./fixtures/joined-option-conversions-enum-replay.json',import.meta.url)));
 assert.equal(joinedChoices.previousSha256,'cc2218200fd3d869931648601e277a26101afdec7703b00c875a2aa8a8a61608');
 assert.equal(hash(new URL('./fixtures/bound-enum-conversions-enum-replay.json',import.meta.url)),joinedChoices.previousSha256);
 assert.equal(joinedChoices.generatedSourceSha256,boundConversions.generatedSourceSha256);
 assert.equal(joinedChoices.constSha256,boundConversions.constSha256);
 assert.deepEqual(joinedChoices.cases,boundConversions.cases);
 const scalarWordResiduals=JSON.parse(fs.readFileSync(new URL('./fixtures/scalar-word-residuals-enum-replay.json',import.meta.url)));
 assert.equal(scalarWordResiduals.previousSha256,'59838ca6c82458ba1cb913c903b4b041269152b93870857e33f638ac3b455355');
 assert.equal(hash(new URL('./fixtures/record-options-enum-replay.json',import.meta.url)),scalarWordResiduals.previousSha256);
 assert.equal(scalarWordResiduals.generatedSourceSha256,recordOptionsProof.generatedSourceSha256);
 assert.equal(scalarWordResiduals.constSha256,recordOptionsProof.constSha256);
 assert.deepEqual(scalarWordResiduals.cases,recordOptionsProof.cases);
 const combinedObservers=JSON.parse(fs.readFileSync(new URL('./fixtures/integrated-observers-enum-replay.json',import.meta.url)));
 assert.equal(combinedObservers.previousSha256,'6607bfcbe1e480b51195c8228d4f29827ae8960b18c38f660e4ec04e4f732543');
 assert.equal(hash(new URL('./fixtures/scalar-word-residuals-enum-replay.json',import.meta.url)),combinedObservers.previousSha256);
 assert.equal(combinedObservers.generatedSourceSha256,scalarWordResiduals.generatedSourceSha256);
 assert.equal(combinedObservers.constSha256,scalarWordResiduals.constSha256);
 assert.deepEqual(combinedObservers.cases,scalarWordResiduals.cases);
 const genericObservers=JSON.parse(fs.readFileSync(new URL('./fixtures/bound-generic-observers-enum-replay.json',import.meta.url)));
 assert.equal(genericObservers.previousSha256,'3ca7b4a37b6268d6c596c047e4632a4b120074e0a9682f6e922a837d959756d0');
 assert.equal(hash(new URL('./fixtures/integrated-observers-enum-replay.json',import.meta.url)),genericObservers.previousSha256);
 assert.equal(genericObservers.generatedSourceSha256,combinedObservers.generatedSourceSha256);
 assert.equal(genericObservers.constSha256,combinedObservers.constSha256);
 assert.deepEqual(genericObservers.cases,combinedObservers.cases);
 const linkedObservers=JSON.parse(fs.readFileSync(new URL('./fixtures/linked-observers-enum-replay.json',import.meta.url)));
 assert.equal(linkedObservers.previousSha256,'7cb52febf8763bce6c213582e0b5a5be0ee4e45b53bfc715c039f9836b147cc8');
 assert.equal(hash(new URL('./fixtures/bound-generic-observers-enum-replay.json',import.meta.url)),linkedObservers.previousSha256);
 assert.equal(linkedObservers.linkedSha256,'5c731207a41a6f2a8a00c6b83fe4ab71261bb915fc1d4d7f05a44f33ac1853d7');
 assert.equal(hash(new URL('./fixtures/linked-vector-check-enum-replay.json',import.meta.url)),linkedObservers.linkedSha256);
 for(const prior of [genericObservers,linkedProof]){
  assert.equal(linkedObservers.generatedSourceSha256,prior.generatedSourceSha256);
  assert.deepEqual(linkedObservers.cases,prior.cases);
 }
 const nestedResidual=JSON.parse(fs.readFileSync(new URL('./fixtures/nested-residual-enum-replay.json',import.meta.url)));
 assert.equal(nestedResidual.sourceBase,'4c221eede29afecdf68d029dcf3db0000d133c90');
 assert.equal(nestedResidual.previousSha256,'0d150790b3cdcdbb48be62172297a426004e7af996d6093910026daabd93cabf');
 assert.equal(hash(new URL('./fixtures/linked-observers-enum-replay.json',import.meta.url)),nestedResidual.previousSha256);
 assert.equal(nestedResidual.linkedSha256,linkedObservers.linkedSha256);
 assert.equal(nestedResidual.generatedSourceSha256,linkedObservers.generatedSourceSha256);
 assert.deepEqual(nestedResidual.cases,linkedObservers.cases);
 const convertedResidual=JSON.parse(fs.readFileSync(new URL('./fixtures/converted-residual-enum-replay.json',import.meta.url)));
 assert.equal(convertedResidual.sourceBase,'a3f79dc564aa6cd26bf26330a9996c225075c61c');
 assert.equal(convertedResidual.previousSha256,'926d75372575e6c9453a84c04bae05f7ae73b0e749c425584988690f8a539cd6');
 assert.equal(hash(new URL('./fixtures/nested-residual-enum-replay.json',import.meta.url)),convertedResidual.previousSha256);
 assert.equal(convertedResidual.linkedSha256,nestedResidual.linkedSha256);
 assert.equal(convertedResidual.generatedSourceSha256,nestedResidual.generatedSourceSha256);
 assert.deepEqual(convertedResidual.cases,nestedResidual.cases);
 const wordOutputs=JSON.parse(fs.readFileSync(new URL('./fixtures/word-output-enum-replay.json',import.meta.url)));
 assert.equal(wordOutputs.sourceBase,'f820ba114078cbfb7985174d85252720eceaa78e');
 assert.equal(wordOutputs.previousSha256,'05d9a45b9ce1cc0485e98837ce8c212d6517431df0d0c26310e862682a7f2aa7');
 assert.equal(hash(new URL('./fixtures/converted-residual-enum-replay.json',import.meta.url)),wordOutputs.previousSha256);
 assert.equal(wordOutputs.linkedSha256,convertedResidual.linkedSha256);
 assert.equal(wordOutputs.generatedSourceSha256,convertedResidual.generatedSourceSha256);
 assert.deepEqual(wordOutputs.cases,convertedResidual.cases);
 const tagged=JSON.parse(fs.readFileSync(new URL('./fixtures/tagged-read-enum-replay.json',import.meta.url)));
 assert.equal(tagged.sourceBase,'d0beeb413ec12250e990834ba69ef8f2e3ff6ad1');
 assert.equal(tagged.previousSha256,'0e996f00f808964b629ad0383e9ed2d24c638baf38988675e29221fc9188c599');
 assert.equal(hash(new URL('./fixtures/word-output-enum-replay.json',import.meta.url)),tagged.previousSha256);
 assert.equal(tagged.linkedSha256,wordOutputs.linkedSha256);
 assert.equal(tagged.generatedSourceSha256,wordOutputs.generatedSourceSha256);
 assert.deepEqual(tagged.cases,wordOutputs.cases);
 const optionSums=JSON.parse(fs.readFileSync(new URL('./fixtures/option-field-sums-enum-replay.json',import.meta.url)));
 assert.equal(optionSums.sourceBase,'959366292e8aaba277eaa7001e29ffbfec209fcc');
 assert.equal(optionSums.previousSha256,'5690421c278109c897db02ab0ec059fead141a915f0133a72e143ba63b7c1038');
 assert.equal(hash(new URL('./fixtures/tagged-read-enum-replay.json',import.meta.url)),optionSums.previousSha256);
 assert.equal(optionSums.linkedSha256,tagged.linkedSha256);
 assert.equal(optionSums.generatedSourceSha256,tagged.generatedSourceSha256);
 assert.deepEqual(optionSums.cases,tagged.cases);
 const wordMethods=JSON.parse(fs.readFileSync(new URL('./fixtures/word-methods-enum-replay.json',import.meta.url)));
 assert.equal(wordMethods.sourceBase,'1b2c3c89faf5ab47e8891452e0cc2c2ec5cef417');
 assert.equal(wordMethods.previousSha256,'ba284e9ce2532d500c42a54c383d78d357c94e7b878a61d03840ad1b77036f0c');
 assert.equal(hash(new URL('./fixtures/option-field-sums-enum-replay.json',import.meta.url)),wordMethods.previousSha256);
 assert.equal(wordMethods.linkedSha256,optionSums.linkedSha256);
 assert.equal(wordMethods.generatedSourceSha256,optionSums.generatedSourceSha256);
 assert.deepEqual(wordMethods.cases,optionSums.cases);
 const payloadMaps=JSON.parse(fs.readFileSync(new URL('./fixtures/payload-maps-enum-replay.json',import.meta.url)));
 assert.equal(payloadMaps.sourceBase,'76aad682552cf921449654f900b48e23d01d8c63');
 assert.equal(payloadMaps.previousSha256,'e1a53d334c189273d584267262974646912c5aeaf1f4ab863db547683e8d4541');
 assert.equal(hash(new URL('./fixtures/word-methods-enum-replay.json',import.meta.url)),payloadMaps.previousSha256);
 assert.equal(payloadMaps.linkedSha256,wordMethods.linkedSha256);
 assert.equal(payloadMaps.generatedSourceSha256,wordMethods.generatedSourceSha256);
 assert.deepEqual(payloadMaps.cases,wordMethods.cases);
 const payloadPairs=JSON.parse(fs.readFileSync(new URL('./fixtures/payload-pairs-enum-replay.json',import.meta.url)));
 assert.equal(payloadPairs.sourceBase,'1fb46510ab3aa59d822459c78b0baa18d9ab1daf');
 assert.equal(payloadPairs.previousSha256,'86b3045af6dd577baee17b6512490252900fa19781cf9a55de38757214f8ba7f');
 assert.equal(hash(new URL('./fixtures/payload-maps-enum-replay.json',import.meta.url)),payloadPairs.previousSha256);
 assert.equal(payloadPairs.linkedSha256,payloadMaps.linkedSha256);
 assert.equal(payloadPairs.generatedSourceSha256,payloadMaps.generatedSourceSha256);
 assert.deepEqual(payloadPairs.cases,payloadMaps.cases);
 const scalarHelpers=JSON.parse(fs.readFileSync(new URL('./fixtures/scalar-helpers-enum-replay.json',import.meta.url)));
 assert.equal(scalarHelpers.sourceBase,'256bd9ca1e781e237a490401ce1e3d56e73bf1de');
 assert.equal(scalarHelpers.previousSha256,'09f4745c2ba6db3f78c05cb7ddd1a2d1232db5f17596888f29e9aa7befcfad8c');
 assert.equal(hash(new URL('./fixtures/payload-pairs-enum-replay.json',import.meta.url)),scalarHelpers.previousSha256);
 assert.equal(scalarHelpers.linkedSha256,payloadPairs.linkedSha256);
 assert.equal(scalarHelpers.generatedSourceSha256,payloadPairs.generatedSourceSha256);
 assert.deepEqual(scalarHelpers.cases,payloadPairs.cases);
 const bitwise=new URL('./fixtures/pre-wrapping-shift-text-values-enum-replay.json',import.meta.url);
 assert.equal(hash(bitwise),'3da3392d4d3bd37e7d5548509c58f932ee5fb5d0a3e2ab33d65fb4492dd70532');
 assert.deepEqual(JSON.parse(fs.readFileSync(bitwise)),{...fieldless,exporterSha256:'1133e91144fad24831b4790f6014d39d9d2bf1da914d757ef89d1c7350e920fc'});
 const words=JSON.parse(fs.readFileSync(new URL('./fixtures/word-ops-enum-replay.json',import.meta.url)));
 assert.equal(words.previousSha256,'5c731207a41a6f2a8a00c6b83fe4ab71261bb915fc1d4d7f05a44f33ac1853d7');
 assert.equal(hash(new URL('./fixtures/linked-vector-check-enum-replay.json',import.meta.url)),words.previousSha256);
 assert.equal(words.mainSha256,hash(bitwise));
 for(const parent of [linkedProof,JSON.parse(fs.readFileSync(bitwise))]){
  assert.equal(words.generatedSourceSha256,parent.generatedSourceSha256);
  assert.deepEqual(words.cases,parent.cases);
 }
 const mergedWord=JSON.parse(fs.readFileSync(new URL('./fixtures/joined-word-enum-replay.json',import.meta.url)));
 assert.equal(mergedWord.previousSha256,'82b0bce8454df50053c358f10d56a0ae466c07ddf34bfcf7f482e7af34fb87a6');
 assert.equal(mergedWord.previousSha256,hash(new URL('./fixtures/scalar-helpers-enum-replay.json',import.meta.url)));
 assert.equal(mergedWord.wordOpsSha256,'04ef488a3f0436e1257afc6a7a8b239b590935b82df90f8bc331b06ddd272c7d');
 assert.equal(mergedWord.wordOpsSha256,hash(new URL('./fixtures/word-ops-enum-replay.json',import.meta.url)));
 for(const prior of [scalarHelpers,words]){
  assert.equal(mergedWord.generatedSourceSha256,prior.generatedSourceSha256);
  assert.deepEqual(mergedWord.cases,prior.cases);
 }
 const writes=JSON.parse(fs.readFileSync(new URL('./fixtures/borrowed-writes-enum-replay.json',import.meta.url)));
 assert.equal(writes.previousSha256,'c5763bf966871fccb13581119a7db2f0dbccfb6366e18ec586719d95cf779325');
 assert.equal(writes.previousSha256,hash(new URL('./fixtures/joined-word-enum-replay.json',import.meta.url)));
 assert.equal(writes.generatedSourceSha256,mergedWord.generatedSourceSha256);
 assert.deepEqual(writes.cases,mergedWord.cases);
 const products=JSON.parse(fs.readFileSync(new URL('./fixtures/payload-records-enum-replay.json',import.meta.url)));
 assert.equal(products.previousSha256,'a175541f8324c2613b8e3ab1702ff3d3af121c472f6648a22b680278ada94074');
 assert.equal(products.previousSha256,hash(new URL('./fixtures/borrowed-writes-enum-replay.json',import.meta.url)));
 assert.equal(products.generatedSourceSha256,writes.generatedSourceSha256);
 assert.deepEqual(products.cases,writes.cases);
 const observers=JSON.parse(fs.readFileSync(new URL('./fixtures/payload-observer-enum-replay.json',import.meta.url)));
 assert.equal(observers.previousSha256,'2f974f1bde8e9c0b571ed56702625740e6ddbdd529726dac3fd116ec31848f89');
 assert.equal(observers.previousSha256,hash(new URL('./fixtures/payload-records-enum-replay.json',import.meta.url)));
 assert.equal(observers.generatedSourceSha256,products.generatedSourceSha256);
 assert.deepEqual(observers.cases,products.cases);
 const copies=JSON.parse(fs.readFileSync(new URL('./fixtures/signed-copy-enum-replay.json',import.meta.url)));
 assert.equal(copies.previousSha256,'9b9d14eabb9b82061930cf362cacf0a24aeb9486e7bf8e543e5b82bfd46e30fa');
 assert.equal(copies.previousSha256,hash(new URL('./fixtures/payload-observer-enum-replay.json',import.meta.url)));
 assert.equal(copies.generatedSourceSha256,observers.generatedSourceSha256);
 assert.deepEqual(copies.cases,observers.cases);
 const shifts=JSON.parse(fs.readFileSync(new URL('./fixtures/wrapping-shift-enum-replay.json',import.meta.url)));
 const upstream=new URL('./fixtures/pre-try-text-values-enum-replay.json',import.meta.url);
 assert.equal(hash(upstream),'3f28bc6533f5698d93d07435cd1ad29274a1ed3319bcd77f2b5d131e0acb1f63');
 assert.deepEqual(JSON.parse(fs.readFileSync(upstream)),{...fieldless,exporterSha256:'d77fe7e914c74de3cf579ed2ca6316205d36f64ba7821467488729fa026fa793'});
 assert.equal(shifts.previousSha256,'04ef488a3f0436e1257afc6a7a8b239b590935b82df90f8bc331b06ddd272c7d');
 assert.equal(shifts.previousSha256,hash(new URL('./fixtures/word-ops-enum-replay.json',import.meta.url)));
 assert.equal(shifts.mainSha256,hash(upstream));
 for(const parent of [words,JSON.parse(fs.readFileSync(upstream))]){
  assert.equal(shifts.generatedSourceSha256,parent.generatedSourceSha256);
  assert.deepEqual(shifts.cases,parent.cases);
 }
 const joinedShift=JSON.parse(fs.readFileSync(new URL('./fixtures/combined-shift-enum-replay.json',import.meta.url)));
 assert.equal(joinedShift.previousSha256,'e3e2f0d468ab0f9dd63089f9f68cde8fde0b1a7a3e6a60c632daa50f85c22c6a');
 assert.equal(joinedShift.previousSha256,hash(new URL('./fixtures/signed-copy-enum-replay.json',import.meta.url)));
 assert.equal(joinedShift.shiftSha256,'ff7ba7f2bfa6478a2dea00a4d66a9c270e78663313e21ebc2530e174056f8941');
 assert.equal(joinedShift.shiftSha256,hash(new URL('./fixtures/wrapping-shift-enum-replay.json',import.meta.url)));
 for(const parent of [copies,shifts]){
  assert.equal(joinedShift.generatedSourceSha256,parent.generatedSourceSha256);
  assert.deepEqual(joinedShift.cases,parent.cases);
 }
 const classification=JSON.parse(fs.readFileSync(new URL('./fixtures/signed-classification-enum-replay.json',import.meta.url)));
 assert.equal(classification.previousSha256,'37ecccf47df018750aec99c4b472457738d8e31ab05568e04c996f2e7c3fcdf7');
 assert.equal(classification.previousSha256,hash(new URL('./fixtures/combined-shift-enum-replay.json',import.meta.url)));
 assert.equal(classification.generatedSourceSha256,joinedShift.generatedSourceSha256);
 assert.deepEqual(classification.cases,joinedShift.cases);
 const signedOps=JSON.parse(fs.readFileSync(new URL('./fixtures/signed-operations-enum-replay.json',import.meta.url)));
 assert.equal(signedOps.previousSha256,'d44fab16f5d54c0d536ae0af25939c5c76cbc4a122a8253a0620628412055c48');
 assert.equal(signedOps.previousSha256,hash(new URL('./fixtures/signed-classification-enum-replay.json',import.meta.url)));
 assert.equal(signedOps.generatedSourceSha256,classification.generatedSourceSha256);
 assert.deepEqual(signedOps.cases,classification.cases);
 const wordCasts=JSON.parse(fs.readFileSync(new URL('./fixtures/word-casts-enum-replay.json',import.meta.url)));
 assert.equal(wordCasts.previousSha256,'8cd371a230f8547519debe1d3560f717001f8e9fe481851c372f5d177985e05e');
 assert.equal(wordCasts.previousSha256,hash(new URL('./fixtures/signed-operations-enum-replay.json',import.meta.url)));
 assert.equal(wordCasts.generatedSourceSha256,signedOps.generatedSourceSha256);
 assert.deepEqual(wordCasts.cases,signedOps.cases);
 const residual=JSON.parse(fs.readFileSync(new URL('./fixtures/try-enum-replay.json',import.meta.url)));
 const current=new URL('./fixtures/pre-closure-text-values-enum-replay.json',import.meta.url);
 assert.equal(hash(current),'189d4c58fcce44cae3acd5b5dfa77a7d094f16f2bde40e973a7e5f06c61e554c');
 assert.deepEqual(JSON.parse(fs.readFileSync(current)),{...fieldless,exporterSha256:'7b8db5283e08687367cc4f4e1712cf023106a98fec7188ad3fe60ecf6a9781a8'});
 assert.equal(residual.previousSha256,'ff7ba7f2bfa6478a2dea00a4d66a9c270e78663313e21ebc2530e174056f8941');
 assert.equal(residual.previousSha256,hash(new URL('./fixtures/wrapping-shift-enum-replay.json',import.meta.url)));
 assert.equal(residual.mainSha256,hash(current));
 for(const parent of [shifts,JSON.parse(fs.readFileSync(current))]){
  assert.equal(residual.generatedSourceSha256,parent.generatedSourceSha256);
  assert.deepEqual(residual.cases,parent.cases);
 }
 const checkTry=JSON.parse(fs.readFileSync(new URL('./fixtures/combined-try-enum-replay.json',import.meta.url)));
 assert.equal(checkTry.previousSha256,'6d86b06a131fc5ea8ffbb9c4820e49b67d2af0e0549ec6dd70a375a7b5ddaab2');
 assert.equal(checkTry.previousSha256,hash(new URL('./fixtures/word-casts-enum-replay.json',import.meta.url)));
 assert.equal(checkTry.otherSha256,'21cb363d07090503fb0467e0086ea3b2e53b2f878ad4dae7f66a565fa780069f');
 assert.equal(checkTry.otherSha256,hash(new URL('./fixtures/try-enum-replay.json',import.meta.url)));
 for(const parent of [wordCasts,residual]){
  assert.equal(checkTry.generatedSourceSha256,parent.generatedSourceSha256);
  assert.deepEqual(checkTry.cases,parent.cases);
 }
 const nestedOutput=JSON.parse(fs.readFileSync(new URL('./fixtures/nested-output-enum-replay.json',import.meta.url)));
 assert.equal(nestedOutput.previousSha256,'ad4aa967c4345085cc4d8fcef430972c6aa3b2571131b6a9fea7fd9d98e7a26c');
 assert.equal(nestedOutput.previousSha256,hash(new URL('./fixtures/combined-try-enum-replay.json',import.meta.url)));
 assert.equal(nestedOutput.generatedSourceSha256,checkTry.generatedSourceSha256);
 assert.deepEqual(nestedOutput.cases,checkTry.cases);
 const nestedRead=JSON.parse(fs.readFileSync(new URL('./fixtures/nested-read-enum-replay.json',import.meta.url)));
 assert.equal(nestedRead.previousSha256,'5b1f57826c2fa7ffd3bf58fb25b5ff67b22e4f3371f5fab84df0bbf86c60d2fb');
 assert.equal(nestedRead.previousSha256,hash(new URL('./fixtures/nested-output-enum-replay.json',import.meta.url)));
 assert.equal(nestedRead.generatedSourceSha256,nestedOutput.generatedSourceSha256);
 assert.deepEqual(nestedRead.cases,nestedOutput.cases);
 const closureMainCapture=new URL('./fixtures/pre-multiply-text-values-enum-replay.json',import.meta.url);
 assert.equal(hash(closureMainCapture),'4d0fe5c4eb024ee5f62817c3a2f1a59d8ed530a2cdfd702130c9e56184b036c1');
 assert.deepEqual(JSON.parse(fs.readFileSync(closureMainCapture)),{...fieldless,exporterSha256:'17d7b7d83770d58ec3db85581afdfa099d4bf220ca468612db6c36006ab6a663'});
 const closure=JSON.parse(fs.readFileSync(new URL('./fixtures/closure-enum-replay.json',import.meta.url)));
 const closureParent=hash(new URL('./fixtures/try-enum-replay.json',import.meta.url));
 assert.equal(closureParent,'21cb363d07090503fb0467e0086ea3b2e53b2f878ad4dae7f66a565fa780069f');
 assert.deepEqual(closure,{
  ...residual,previousSha256:closureParent,mainSha256:hash(closureMainCapture),
  sourceBase:'4985eb23da7145830085f36c7fdb1a01bd59f743',otherParent:'ac84f0c6b338c248d9238416ecee176f923c77f1',
  exporterSha256:'0473462685b26196b37fd4ccb32a7b941494d70f3dd7be0053663d897b8f698f',
 });
 const multiplyMain=new URL('./fixtures/pre-order-text-values-enum-replay.json',import.meta.url);
 assert.equal(hash(multiplyMain),'6fd26bb7edb75037f4ae7c7459bc17156cd1d485e84e3da15f0a119893885926');
 assert.deepEqual(JSON.parse(fs.readFileSync(multiplyMain)),{...fieldless,exporterSha256:'ec15671f183f1d2c93db3bef1afc2c5e1cbeef636e82a6dfb3b2573af6ed4bc2'});
 const multiply=JSON.parse(fs.readFileSync(new URL('./fixtures/multiply-enum-replay.json',import.meta.url)));
 const previous=hash(new URL('./fixtures/closure-enum-replay.json',import.meta.url));
 assert.equal(previous,'d8747cdd73029ec9d662fd6296c21a1ee7180dfd514ca74200d1d185fb43e8f1');
 assert.deepEqual(multiply,{
  ...closure,previousSha256:previous,mainSha256:hash(multiplyMain),
  sourceBase:'9239ecb373a812b6333620977f58fcb2718a5dec',otherParent:'aed1371deb1b9799813df190363d8522496191b3',
  exporterSha256:'004c149cee0cc1939ffad34eb5328177b3bd61ca8c00f85fb9d1f5e719bb45b7',
 });
 const orderMain=new URL('./fixtures/pre-generic-structs-text-values-enum-replay.json',import.meta.url);
 assert.equal(hash(orderMain),'f8c38b8141e143cdbb74e3feee5a992d226570cc0e75f5fcabd8e4584e424d75');
 assert.deepEqual(JSON.parse(fs.readFileSync(orderMain)),{...fieldless,exporterSha256:'a8938dece461bdb25c20f4d7381f2c5f9718af4b92486919666327b4a32b3194'});
 const order=JSON.parse(fs.readFileSync(new URL('./fixtures/order-enum-replay.json',import.meta.url)));
 const orderParent=hash(new URL('./fixtures/multiply-enum-replay.json',import.meta.url));
 assert.equal(orderParent,'bd8ab91029778808ea5c02af7224e26f0acba6e32e6e648c25e32adc9f0daa53');
 assert.deepEqual(order,{
  ...multiply,previousSha256:orderParent,mainSha256:hash(orderMain),
  sourceBase:'cc4622d90356ceca01908b9b780ef4211ff0a372',otherParent:'5b516d2330316da9bcf0a1b4ab20077c15c8c01b',
  exporterSha256:'82f551ddd2aa00a3d98a286db686125c7e4c857d6673531ef82db9d0009e6420',
 });
 const combinedClosure=JSON.parse(fs.readFileSync(new URL('./fixtures/combined-closure-enum-replay.json',import.meta.url)));
 const enumBefore=hash(new URL('./fixtures/nested-read-enum-replay.json',import.meta.url));
 assert.equal(enumBefore,'1644a5f11cbc49c2d1f5d93d6d6584bd44bd970d9e3883dfa349253d595c7011');
 assert.deepEqual(combinedClosure,{
  ...nestedRead,sourceBase:'69dbcbdcd3e70157ddad36a362be5728e13bbcef',otherParent:'9239ecb373a812b6333620977f58fcb2718a5dec',
  previousSha256:enumBefore,mainSha256:hash(new URL('./fixtures/closure-enum-replay.json',import.meta.url)),
  exporterSha256:'b4a07a81dfa81d43543bbc981bb7ff2189644e04ea5585412bb71b2968b4b743',
 });
 const taggedPrevious=hash(new URL('./fixtures/combined-closure-enum-replay.json',import.meta.url));
 assert.equal(taggedPrevious,'7cd3ce37426f5e528ce992f23b555c9238555fcbbf70bdd0f1388edd8f79beb6');
 const taggedError=JSON.parse(fs.readFileSync(new URL('./fixtures/tagged-enum-replay.json',import.meta.url)));
 assert.deepEqual(taggedError,{
  sourceBase:'02c4df8587dd165e8bc5fa1a41fe0aa295a3035f',previousSha256:taggedPrevious,
  mainSha256:combinedClosure.mainSha256,generatedSourceSha256:combinedClosure.generatedSourceSha256,
  exporterSha256:'c9ab461127c3736418c3ddc19fd41c896cb2455a36881d4408cdf54969fc58f4',
  cases:combinedClosure.cases,
 });
 const combinedMultiply=JSON.parse(fs.readFileSync(new URL('./fixtures/combined-multiply-enum-replay.json',import.meta.url)));
 const beforeMultiply=hash(new URL('./fixtures/tagged-enum-replay.json',import.meta.url));
 const mainMultiply=hash(new URL('./fixtures/multiply-enum-replay.json',import.meta.url));
 assert.equal(beforeMultiply,'cd615f84002b3a6cd8231b1431bc5f843219407b36be657f2de83ff004d2d04c');
 assert.equal(mainMultiply,'bd8ab91029778808ea5c02af7224e26f0acba6e32e6e648c25e32adc9f0daa53');
 assert.deepEqual(combinedMultiply,{
  ...taggedError,previousSha256:beforeMultiply,mainSha256:mainMultiply,
  sourceBase:'fdc8cf027d99aa5580b376207d75af94e3e63040',otherParent:'cc4622d90356ceca01908b9b780ef4211ff0a372',
  exporterSha256:'47baedd3f287e7db539f9323fb161e7819a2376c458f545742f9b983a862a2dc',
 });
 const priorInstance=hash(new URL('./fixtures/combined-multiply-enum-replay.json',import.meta.url));
 assert.equal(priorInstance,'ba2988fedede13f9ee01516bc5404159050046b6c578473506296fe0009c89d8');
 const instanceReplay=JSON.parse(fs.readFileSync(new URL('./fixtures/instance-enum-replay.json',import.meta.url)));
 assert.deepEqual(instanceReplay,{
  sourceBase:'efef75144e6f69fce81e74e1782e17cbfddcc1dc',previousSha256:priorInstance,
  generatedSourceSha256:combinedMultiply.generatedSourceSha256,cases:combinedMultiply.cases,
  exporterSha256:'d3aa86aec8cef762e76d4354f64027621aea29b0c9c0c84d4feeffdbbb0d132e',
 });
 const priorGeneric=hash(new URL('./fixtures/instance-enum-replay.json',import.meta.url));
 assert.equal(priorGeneric,'06c35d8781803fbf1baf543a6a6d083327fbc86756aff7e21b09a4ba7c7dc785');
 const genericReplay=JSON.parse(fs.readFileSync(new URL('./fixtures/generic-module-enum-replay.json',import.meta.url)));
 assert.deepEqual(genericReplay,{
  sourceBase:'6568d77183f17e79c3da8f10ace0197d108a06a2',previousSha256:priorGeneric,
  generatedSourceSha256:instanceReplay.generatedSourceSha256,cases:instanceReplay.cases,
  exporterSha256:'29eeeb32d10431d4e6023f38cae7d813be71390f2fbc109dde848b8e28868e3d',
 });
 const combinedOrder=JSON.parse(fs.readFileSync(new URL('./fixtures/combined-order-enum-replay.json',import.meta.url)));
 assert.deepEqual(combinedOrder,{
  ...genericReplay,previousSha256:hash(new URL('./fixtures/generic-module-enum-replay.json',import.meta.url)),
  mainSha256:hash(new URL('./fixtures/order-enum-replay.json',import.meta.url)),
  sourceBase:'d2d7e8ddb02198d2fbc1ac4189d04e1acb97f7b8',otherParent:'85d816d55e0ae931e25cfbbd05489bedd825b8d7',
  exporterSha256:'322e82aeaedebb66756b57574de20f9efe8e46307ef25ae59098304965db589e',
 });
 const beforeReplace=hash(new URL('./fixtures/combined-order-enum-replay.json',import.meta.url));
 assert.equal(beforeReplace,'dfd0452c3c70242b46f59e668fbc63c915f81c68dfbff01d5d56a0a486995dca');
 const replaceReplay=JSON.parse(fs.readFileSync(new URL('./fixtures/replace-enum-replay.json',import.meta.url)));
 assert.deepEqual(replaceReplay,{
  sourceBase:'f2f38fa55038cb3c84cdea20d057c005a87dc293',previousSha256:beforeReplace,
  generatedSourceSha256:combinedOrder.generatedSourceSha256,cases:combinedOrder.cases,
  exporterSha256:'9a2abb021cbf8c6b746c11b1f56fea5ee64c3ac298ef6d15f5f365d19f532bfc',
 });
 const main=new URL('./fixtures/pre-byte-arithmetic-text-values-enum-replay.json',import.meta.url);
 assert.equal(hash(main),'cc486689dbaef127e9d50a14ca63d10d63d4e7964731877efe3bf04ef8c79ea6');
 assert.deepEqual(JSON.parse(fs.readFileSync(main)),{...fieldless,exporterSha256:'1c9d3b54c048f49be9737a8b18e9dd0d01a9c6f13141805558aaaa6fbbdf46a2'});
 const generics=JSON.parse(fs.readFileSync(new URL('./fixtures/generic-structs-enum-replay.json',import.meta.url)));
 const parentOrder=hash(new URL('./fixtures/order-enum-replay.json',import.meta.url));
 assert.equal(parentOrder,'3d7c086b62752773963a903f85ac324a0e0e1a89315177995f9375d0ec7645e1');
 assert.deepEqual(generics,{
  ...order,previousSha256:parentOrder,mainSha256:hash(main),
  sourceBase:'85d816d55e0ae931e25cfbbd05489bedd825b8d7',otherParent:'a7fcab7bed7e5dd8e3774ae2967677c66668f553',
  exporterSha256:'39d8734d944958d9ed99f98bf970665c76aa053e2854bd3b4e0c9bf8feefcbc8',
 });
 const joinedStructs=JSON.parse(fs.readFileSync(new URL('./fixtures/combined-structs-enum-replay.json',import.meta.url)));
 assert.deepEqual(joinedStructs,{
  ...replaceReplay,sourceBase:'256965025f80184a894d31ae81fb76c1e3b19a1d',otherParent:'6422c0ef41fe341ce62fb3ba68163748ae468d9c',
  previousSha256:hash(new URL('./fixtures/replace-enum-replay.json',import.meta.url)),
  mainSha256:hash(new URL('./fixtures/generic-structs-enum-replay.json',import.meta.url)),
  exporterSha256:'fbeb5a0fba3a2593760d0db05dc256f9641a5871e5cf492857c364b51e5d36a3',
 });
 const byteMain=new URL('./fixtures/pre-payload-checker-text-values-enum-replay.json',import.meta.url);
 assert.equal(hash(byteMain),'213d14f405b5846e56638c0417ae8827987b5f9bf3900efe15a845ca42872027');
 assert.deepEqual(JSON.parse(fs.readFileSync(byteMain)),{...fieldless,exporterSha256:'a7fa9279d7f0c39243af1235ee1ebad573c4f668e9d69aa7546021a531988e5f'});
 const byteMath=JSON.parse(fs.readFileSync(new URL('./fixtures/byte-arithmetic-enum-replay.json',import.meta.url)));
 const genericParent=hash(new URL('./fixtures/generic-structs-enum-replay.json',import.meta.url));
 assert.equal(genericParent,'40688740ff48fd9108ffe67c671e01848a12ff822cb038354ce26c9811db1ab8');
 assert.deepEqual(byteMath,{
  ...generics,previousSha256:genericParent,mainSha256:hash(byteMain),
  sourceBase:'39f44b5aa57e201e03b1b2e3222466713976b7fa',otherParent:'b66d31bd237c4afdee042a20332caf13fbef8ab3',
  exporterSha256:'a259d81e1d8efe860a2396243e8fa78620d8e379e5361e88b6c4068f19441568',
 });
 const structSha=hash(new URL('./fixtures/combined-structs-enum-replay.json',import.meta.url));
 const byteSha=hash(new URL('./fixtures/byte-arithmetic-enum-replay.json',import.meta.url));
 assert.equal(structSha,'6da038f98d3176301104bc4ae1d15cebd85b1277fb4efac255663b2590c8c1a1');
 assert.equal(byteSha,'a261b49aa798b067dbacf9bcd2ec86c885478461abbb63fd76fa9e37b4fa701f');
 const joinedByte=JSON.parse(fs.readFileSync(new URL('./fixtures/combined-byte-arithmetic-enum-replay.json',import.meta.url)));
 assert.deepEqual(joinedByte,{
  ...joinedStructs,sourceBase:'f61d96f8a06f5496b6673b5239737c4751201221',otherParent:'1cbc1de01b7ff2644ae337212466b8c390722489',
  previousSha256:structSha,mainSha256:byteSha,
  exporterSha256:'3b8932c6e05bd0e611c087c2a41af02a32f1cc70a485af91f83c396188a3fa0b',
 });
 const payloadMain=new URL('./fixtures/pre-discriminant-checker-text-values-enum-replay.json',import.meta.url);
 assert.equal(hash(payloadMain),'06cf81a458a497cf48bd52d7cdfbb28dc798410cc692b21abd8e20c898249908');
 assert.deepEqual(JSON.parse(fs.readFileSync(payloadMain)),{
  ...fieldless,exporterSha256:'c34c4cb2798f3fb60e4540ef23e0cefcb617587dde8c8771b763985ed0a7cb9a',
 });
 const bytesParent=hash(new URL('./fixtures/byte-arithmetic-enum-replay.json',import.meta.url));
 assert.equal(bytesParent,'a261b49aa798b067dbacf9bcd2ec86c885478461abbb63fd76fa9e37b4fa701f');
 const payloadChecker=JSON.parse(fs.readFileSync(new URL('./fixtures/payload-checker-enum-replay.json',import.meta.url)));
 assert.deepEqual(payloadChecker,{
  ...byteMath,previousSha256:bytesParent,mainSha256:hash(payloadMain),
  sourceBase:'1cbc1de01b7ff2644ae337212466b8c390722489',otherParent:'01dd7a90e9eab587d4e8a3e72460a88e1d15ad80',
  exporterSha256:'3d5816f5b8929836e775c45a628ceab3ef9005ff564c6bbcb436fc5c32dc811d',
 });
 const groupedEnum=hash(new URL('./fixtures/combined-byte-arithmetic-enum-replay.json',import.meta.url));
 const currentEnum=hash(new URL('./fixtures/payload-checker-enum-replay.json',import.meta.url));
 assert.equal(groupedEnum,'7c9417f42616be4bf3d8d745f03c83c62b793e1a74f086ffff72bfd132954a5d');
 assert.equal(currentEnum,'29210bb046fc720af9c86a196a1b5daa35ad821f1553f02a7cb68de39157438e');
 const combinedPayload=JSON.parse(fs.readFileSync(new URL('./fixtures/combined-payload-enum-replay.json',import.meta.url)));
 assert.deepEqual(combinedPayload,{
  ...joinedByte,sourceBase:'b8ecfe2a9db1126de4d39460cde0375de7dd12ad',otherParent:'d13da20f0cf85b9848e03781adca0436c0c67e9e',
  previousSha256:groupedEnum,mainSha256:currentEnum,
  exporterSha256:'e214393a744af7bc6bba7a97c895a52ace230aff2fad885b1e390fa372d2b66d',
 });
 const discriminantMain=new URL('./fixtures/pre-byte-product-text-values-enum-replay.json',import.meta.url);
 assert.equal(hash(discriminantMain),'877d79a414fd9117d84eb45b267c0fdd7ea1280c11ed06080df0b0c3a1f49255');
 assert.deepEqual(JSON.parse(fs.readFileSync(discriminantMain)),{
  ...fieldless,exporterSha256:'2b93fe56b03b981745328beea276e41827fbe19671aa0920f62a9c44e7531b20',
 });
 const payloadParent=hash(new URL('./fixtures/payload-checker-enum-replay.json',import.meta.url));
 assert.equal(payloadParent,'29210bb046fc720af9c86a196a1b5daa35ad821f1553f02a7cb68de39157438e');
 const extended=JSON.parse(fs.readFileSync(new URL('./fixtures/discriminant-checker-enum-replay.json',import.meta.url)));
 assert.deepEqual(extended,{
  ...payloadChecker,previousSha256:payloadParent,mainSha256:hash(discriminantMain),
  sourceBase:'d13da20f0cf85b9848e03781adca0436c0c67e9e',otherParent:'97c38ff617a0d930fd348026a594f1938a33b67b',
  exporterSha256:'b999394e47f24ea6a182017e07129225de6af35ace146b6a9641269d5403f013',
 });
 const byteProductMain=new URL('./fixtures/text-values-enum-replay.json',import.meta.url);
 assert.equal(hash(byteProductMain),'bc3d5290d36ba156735c6e0778cb6d869e840676b343b93d5cba1c272ab80c0b');
 assert.deepEqual(JSON.parse(fs.readFileSync(byteProductMain)),{
  ...fieldless,exporterSha256:'93336e8da5470a30231ece3e90d6f037752ae47d12dfc6cd42bff9dad6fe7e13',
 });
 const discriminantParent=hash(new URL('./fixtures/discriminant-checker-enum-replay.json',import.meta.url));
 assert.equal(discriminantParent,'50292b00c3aed81808bb325bc8a4c945be2bc9550581a6468862866abec686b6');
 const product=JSON.parse(fs.readFileSync(new URL('./fixtures/byte-product-enum-replay.json',import.meta.url)));
 assert.deepEqual(product,{
  ...extended,previousSha256:discriminantParent,mainSha256:hash(byteProductMain),
  sourceBase:'df77b3af3723d3133bf255f2ff50844850e9e143',otherParent:'0e886361e780122010a54afd86ccd5945f869ce6',
  exporterSha256:'6903c4f31306d8d5bc3851b14a9aba17df5d9b1ada6e687ad9025a812f73580b',
 });
 // u64 values changed the exporter again; the refusals are unchanged.
 const productParent=hash(new URL('./fixtures/byte-product-enum-replay.json',import.meta.url));
 assert.equal(productParent,'8802334547757946f781ccdfd06e383446c92d617ecd259f780883cc39f7b8ca');
 const {mainSha256:_,...productRest}=product;
 assert.deepEqual(JSON.parse(fs.readFileSync(new URL('./fixtures/pre-payload-input-u64-values-enum-replay.json',import.meta.url))),{
  ...productRest,previousSha256:productParent,
  sourceBase:'e4ca6973a44097746fdaac639ce47666c92a7c04',otherParent:'bc8a56a228c9278ca945cd0474cccab04e0d51a9',
  exporterSha256:'ece155d1efd1b966cb25312c7601308fb0a64f8f430411f7475dacd52304872a',
 });
 const groupedSource=hash(new URL('./fixtures/combined-payload-enum-replay.json',import.meta.url));
 const checkerSource=hash(new URL('./fixtures/discriminant-checker-enum-replay.json',import.meta.url));
 assert.equal(groupedSource,'03ae2105f4b4a467fa9f6bf9f19705d3a78f482da69d315eb0f419e113772a1b');
 assert.equal(checkerSource,'50292b00c3aed81808bb325bc8a4c945be2bc9550581a6468862866abec686b6');
 const joinedDiscriminant=JSON.parse(fs.readFileSync(new URL('./fixtures/combined-discriminant-enum-replay.json',import.meta.url)));
 assert.deepEqual(joinedDiscriminant,{
  ...combinedPayload,sourceBase:'4df96985c3060cdeec9c5efbc10845f843135b0b',otherParent:'df77b3af3723d3133bf255f2ff50844850e9e143',previousSha256:groupedSource,mainSha256:checkerSource,
  exporterSha256:'5531f7de0a767fa16f2cf24c82202e6836757a0aacb19fa3b60fdef4081ad211',
 });
 const discriminantsHash=hash(new URL('./fixtures/combined-discriminant-enum-replay.json',import.meta.url));
 const productHash=hash(new URL('./fixtures/byte-product-enum-replay.json',import.meta.url));
 assert.equal(discriminantsHash,'a7c1e15f4c8570daeb63a438c47c9ac26bc5d716ca416b86cbaa0eee5ece147d');
 assert.equal(productHash,'8802334547757946f781ccdfd06e383446c92d617ecd259f780883cc39f7b8ca');
 const latestProduct=JSON.parse(fs.readFileSync(new URL('./fixtures/combined-byte-product-enum-replay.json',import.meta.url)));
 assert.deepEqual(latestProduct,{
  ...joinedDiscriminant,sourceBase:'0364697556003245926cd4a46538114f6d2dcde7',otherParent:'ed1f71eb33630292ce7ae97f593bfd13c1e6c14d',
  previousSha256:discriminantsHash,mainSha256:productHash,
  exporterSha256:'58f313565b852b3cf2bc48a7984925a438a5d7583b84dfb4bc9eef20e3c54210',
 });
 const priorProduct=hash(new URL('./fixtures/combined-byte-product-enum-replay.json',import.meta.url));
 const u64Parent=hash(new URL('./fixtures/pre-payload-input-u64-values-enum-replay.json',import.meta.url));
 assert.equal(priorProduct,'c5b49f18453d5518a258e6e384afc991b186bd521b03582f4f0410b2af6d1ad7');
 assert.equal(u64Parent,'9db46d8a305d1b43d6b85a8e8513a11e6bf246acc0c927fa4627610c592c2b6b');
 const combinedU64=new URL('./fixtures/combined-u64-enum-replay.json',import.meta.url);
 const u64Capture=JSON.parse(fs.readFileSync(combinedU64));
 assert.deepEqual(u64Capture,{
  ...latestProduct,sourceBase:'74d93b337e776f0c165ac1f0ecc50608c838f167',otherParent:'84dc616ce89b8b9a089c5d693b736e510091b7ca',
  previousSha256:priorProduct,mainSha256:u64Parent,
  exporterSha256:'8aea3d0770bbe01b9ff22f076e2f80d7fb3c42291666df94345ab73e817896b6',
 });
 // Direct payload inputs leave both constructor refusals unchanged.
 const payloadInputs=new URL('./fixtures/u64-values-enum-replay.json',import.meta.url);
 assert.deepEqual(JSON.parse(fs.readFileSync(payloadInputs)),{
  ...JSON.parse(fs.readFileSync(new URL('./fixtures/pre-payload-input-u64-values-enum-replay.json',import.meta.url))),
  exporterSha256:'3893432c0a28acf82a8e1128cba73f50a1397ea5507c03161d447f0164c1a589',
 });
 assert.equal(hash(payloadInputs),'5c19931813a2b3fbe3e6e23b8f7daedda86782f36f758262b0750d1989390489');
 assert.equal(hash(combinedU64),'e1ffd08dfc561650ee5254342fa9965a6be578a682ad3df5c8bb3bf8c47156c8');
 assert.deepEqual(JSON.parse(fs.readFileSync(new URL('./fixtures/combined-payload-input-enum-replay.json',import.meta.url))),{
  ...u64Capture,sourceBase:'075673d96a188720294d13b199742bd4a6595126',otherParent:'5fb0bf9fd59bb9c0a2b0a192b34b51158e4b2ce1',
  previousSha256:hash(combinedU64),mainSha256:hash(payloadInputs),
  exporterSha256:'8d9bc5cd31595dc8b1d933ac94cb4ac589aed7aa1b5322dbc26b0e784b2bd8cc',
 });
 const decisionsPath=new URL('./fixtures/wasm32-decisions-enum-replay.json',import.meta.url);
 assert.equal(hash(decisionsPath),'b4d058654987fddb54c82a9e13aae8209d0546f6b26578ef674799761d8f6c66');
 assert.deepEqual(JSON.parse(fs.readFileSync(decisionsPath)),{
  ...u64Capture,sourceBase:'fb50cb4f9718f713b86af5fa464106e4bc1bcb8b',previousSha256:hash(combinedU64),
  exporterSha256:'a75fb0bf60ce23590b5f5f2121c5efdadf847d88cca1aaf971eafca2ad32f77e',
 });
 const inputsPath=new URL('./fixtures/combined-payload-input-enum-replay.json',import.meta.url);
 assert.equal(hash(inputsPath),'c9f3f6b6fbfcc20df6e1c757048ca28be8c352feee231e0f4c5cec096ab30dc6');
 assert.deepEqual(JSON.parse(fs.readFileSync(new URL('./fixtures/decisions-payload-input-enum-replay.json',import.meta.url))),{
  ...u64Capture,sourceBase:'76586456ac52c914546b8e5707c128640feb08b9',otherParent:'5cebbefb1ee6dc454360a139b1224e91bc5e89c5',
  previousSha256:hash(decisionsPath),mainSha256:hash(inputsPath),
  exporterSha256:'a17c127cdf01d02f60776422dfc550c6d8a6bdf38c268527edc60995dc0eb3d7',
 });
 const beforeBytes=new URL('./fixtures/decisions-payload-input-enum-replay.json',import.meta.url);
 assert.equal(hash(beforeBytes),'4ec03c54960e7dac6e3b4080fcdc325e3e0aa0f9285d4f6847e2e53778d6b142');
 assert.deepEqual(JSON.parse(fs.readFileSync(new URL('./fixtures/byte-controls-enum-replay.json',import.meta.url))),{
  sourceBase:'7e6fa53865159ab77871d07356c592f0daca9faa',previousSha256:hash(beforeBytes),
  cases:u64Capture.cases,generatedSourceSha256:u64Capture.generatedSourceSha256,
  exporterSha256:'acaef7d197d4ea9b36ea80415bf15d6cb3309a5892e6af08f8ab4045234c896f',
 });
 // Reading the linked u32/i32 to_string model leaves both refusals unchanged.
 const payloadLink=new URL('./fixtures/combined-payload-input-enum-replay.json',import.meta.url);
 assert.equal(hash(payloadLink),'c9f3f6b6fbfcc20df6e1c757048ca28be8c352feee231e0f4c5cec096ab30dc6');
 const {otherParent:_payloadOther,mainSha256:_payloadMain,...payloadRest}=JSON.parse(fs.readFileSync(payloadLink));
 assert.deepEqual(JSON.parse(fs.readFileSync(new URL('./fixtures/decimal-text-enum-replay.json',import.meta.url))),{
  ...payloadRest,sourceBase:'897244af25099201fd53517ba762d45065ce8c66',previousSha256:hash(payloadLink),
  exporterSha256:'f7d476e1e0b92fa63800c0e4e8d269ea409743fec9edb1853c5b1f6a55f7ed6f',
 });
 const controlsPin=new URL('./fixtures/byte-controls-enum-replay.json',import.meta.url);
 const decimalPin=new URL('./fixtures/decimal-text-enum-replay.json',import.meta.url);
 assert.equal(hash(controlsPin),'2b2e4f1110aeb60e40918830da67ba7dfe65992dbb4fc8262e243ff7f29719bb');
 assert.equal(hash(decimalPin),'27e3f95ace5a3dfc8b34dd7420c83ec58e84d049925a01a58e37bc3bc9d71874');
 assert.deepEqual(JSON.parse(fs.readFileSync(new URL('./fixtures/decisions-text-map-enum-replay.json',import.meta.url))),{
  ...JSON.parse(fs.readFileSync(controlsPin)),sourceBase:'74389d109d60b00fca9a3db91a00cd7f729b3867',otherParent:'6d09d2a0d1c3e5f5c29cc5ef32526a16e7369b91',
  previousSha256:hash(controlsPin),mainSha256:hash(decimalPin),
  exporterSha256:'97a2efd222b3d3971644f5d81e1d34871ecd9290e9e8361afdee3a84b9d31b74',
 });
 // Reading format! (Tree.format and the displayed-text ops) leaves both refusals unchanged.
 assert.deepEqual(JSON.parse(fs.readFileSync(new URL('./fixtures/format-text-enum-replay.json',import.meta.url))),{
  ...JSON.parse(fs.readFileSync(decimalPin)),sourceBase:'b35b960abf80ca99be204f0d0cc0a86b34f82118',previousSha256:hash(decimalPin),
  exporterSha256:'68ad486e703294d32a9d069d3d40607b9000c6bddc1a00d98c1abeba029921bf',
 });
 const decisionsMap=new URL('./fixtures/decisions-text-map-enum-replay.json',import.meta.url);
 const formatPin=new URL('./fixtures/format-text-enum-replay.json',import.meta.url);
 assert.equal(hash(decisionsMap),'bd6708fc35eb4d3fafade5a75fb7e2228f20c1b89638106560aa94c68ab9cddb');
 assert.equal(hash(formatPin),'2f57604be23baf8707d0d74ca8b4772f6e2dbe85ae8727cfb74ae3191492ceb2');
 assert.deepEqual(JSON.parse(fs.readFileSync(new URL('./fixtures/decisions-format-enum-replay.json',import.meta.url))),{
  ...JSON.parse(fs.readFileSync(decisionsMap)),sourceBase:'914205f375c4a1052ade8810548a864b724e31d5',otherParent:'1756778593f820c9973ee340c89902e180f28e0b',
  previousSha256:hash(decisionsMap),mainSha256:hash(formatPin),
  exporterSha256:'9e4eeaa0bbbe442ded334f193ae299ae4c1b5488dd7001f1f7ecdc430aecf2b9',
 });
 assert.deepEqual(JSON.parse(fs.readFileSync(new URL('./fixtures/parse-text-enum-replay.json',import.meta.url))),{
  ...JSON.parse(fs.readFileSync(formatPin)),sourceBase:'0cfb19264e0db5c8b08970b3caee516c9515ba79',previousSha256:hash(formatPin),
  exporterSha256:'e8ba6b849db8e3a7f744f17d67e765c433edc08b5c7927112a2827544dcbb58c',
 });
 const decisionsFormat=new URL('./fixtures/decisions-format-enum-replay.json',import.meta.url);
 const parsePin=new URL('./fixtures/parse-text-enum-replay.json',import.meta.url);
 assert.equal(hash(decisionsFormat),'bb8a088fae1a7707b7db1c662cc6bef07f764054fdc26b1df747ae3af32c450e');
 assert.equal(hash(parsePin),'6119949d7429bd0cd29c6653d3ce5e3d2e12afd3a06182bd00e3adfd18af5bdf');
 assert.deepEqual(JSON.parse(fs.readFileSync(new URL('./fixtures/decisions-parse-enum-replay.json',import.meta.url))),{
  ...JSON.parse(fs.readFileSync(decisionsFormat)),sourceBase:'4b6dcf7fb213c64713495d2674802ef96daa98c9',otherParent:'1976f6e954a28781a3dc5a7a9d26b1bc43e1ca41',
  previousSha256:hash(decisionsFormat),mainSha256:hash(parsePin),
  exporterSha256:'96e4fa0303154b3bd57c535e3ab35bac8ff0f024273f5cfb9a88627e100ce295',
 });
 assert.deepEqual(JSON.parse(fs.readFileSync(new URL('./fixtures/vec-macro-enum-replay.json',import.meta.url))),{
  ...JSON.parse(fs.readFileSync(parsePin)),sourceBase:'1415fa7f2635fe3954b91bba186d419a67ae5487',previousSha256:hash(parsePin),
  exporterSha256:'c94609263e1de3d154ac495e755716d88be532d6d44a6cd7e83aa6719ab6b189',
 });
 const decisionsParse=new URL('./fixtures/decisions-parse-enum-replay.json',import.meta.url);
 const vecPin=new URL('./fixtures/vec-macro-enum-replay.json',import.meta.url);
 assert.equal(hash(decisionsParse),'4986d48fde031c927001de36a5b011839fade5814dc47a0a92debe46a1e06f32');
 assert.equal(hash(vecPin),'50cce82bfe2492883355a515643e9cff4c2e73b8a60ebdb66cc9fae2591f16e7');
 const decisionsVec=new URL('./fixtures/decisions-vec-enum-replay.json',import.meta.url);
 assert.equal(hash(decisionsVec),'4af5dae3cf5e6089592b3b2bcf143918d58c1e35a06a62770f3f8f2ff39458d5');
 assert.deepEqual(JSON.parse(fs.readFileSync(decisionsVec)),{
  ...JSON.parse(fs.readFileSync(decisionsParse)),sourceBase:'4562758d2b6fd0eca489d91b9bb77a2b95574d44',otherParent:'b8caf482f1ea56a115bf38b5547b67f8e09ef129',
  previousSha256:hash(decisionsParse),mainSha256:hash(vecPin),
  exporterSha256:'3e23e5003c31dde4672ef12065bffd3d3cbfa62f7dc9d24090ee133a1072598c',
 });
 const scalarSyntax=new URL('./fixtures/scalar-syntax-enum-replay.json',import.meta.url);
 assert.equal(hash(scalarSyntax),'84e5b8656fd124d03121c04173a105b8998e49c84986a681616af32219cb7e80');
 assert.deepEqual(JSON.parse(fs.readFileSync(scalarSyntax)),{
  ...JSON.parse(fs.readFileSync(vecPin)),sourceBase:'01248866a9eff8652f2a344a23981e32b2af0ae7',previousSha256:hash(vecPin),
  exporterSha256:'f020ef551db5ee5adc633a6de03bd704e7b380c875c9122be37f4f5e95b5210f',
 });
 // Both enum refusals were replayed with the combined exporter.
 const mergedEnum=new URL('./fixtures/decisions-scalar-syntax-enum-replay.json',import.meta.url);
 assert.equal(hash(mergedEnum),'c37914a928193ba498246c5c367a2b664b2a470bfa91c5ed186b902e558f3e04');
 assert.deepEqual(JSON.parse(fs.readFileSync(mergedEnum)),{
  ...JSON.parse(fs.readFileSync(scalarSyntax)),sourceBase:'d063e3d2693b6c1571ff1d9c4d0ac4256f63dac3',otherParent:'8ace853f4b125c4fac2fa5a8c9941bd43520d747',
  previousSha256:hash(scalarSyntax),mainSha256:hash(decisionsVec),
  exporterSha256:'72c0894bdef29e5dfb7296dfc8f9d7c3865a3510f605d2a13f9b812e0f2bfd35',
 });
 // The narrowLong exporter retains both exact enum refusals across the merge.
 const narrowEnum=new URL('./fixtures/narrow-long-enum-replay.json',import.meta.url);
 assert.equal(hash(narrowEnum),'10463de0f6195ee29aaa79e1c4af59d88f2195d20a137f4f0ccea6c2efed4ac8');
 assert.deepEqual(JSON.parse(fs.readFileSync(narrowEnum)),{
  ...JSON.parse(fs.readFileSync(scalarSyntax)),sourceBase:'e79b32926aa78b59633584d33df90b372b0e7e4d',previousSha256:hash(scalarSyntax),
  exporterSha256:'4f6abf36a17c1b7b479077b66b27dfa3267eba9f02e5b6972375ce98d99c04b5',
 });
 assert.deepEqual(JSON.parse(fs.readFileSync(new URL('./fixtures/decisions-narrow-long-enum-replay.json',import.meta.url))),{
  ...JSON.parse(fs.readFileSync(narrowEnum)),sourceBase:'944299c16bce237d9e95dd412a3ecc8b30b24644',otherParent:'fbba0ca934a6aca01c457d4a9730ed4d30671522',
  previousSha256:hash(narrowEnum),mainSha256:hash(mergedEnum),
  exporterSha256:'1696f23e0d6e1186b36e008482b27f94f5f62f734a2212308947675cb4e67ab8',
 });
 // Reading String edits (Tree.stringEdit, the `--mut-string` policy) leaves both refusals unchanged.
 assert.deepEqual(JSON.parse(fs.readFileSync(new URL('./fixtures/mut-string-enum-replay.json',import.meta.url))),{
  ...JSON.parse(fs.readFileSync(decisionsVec)),sourceBase:'f33942c111fa130179b75574b9862feb48db2e0a',previousSha256:hash(decisionsVec),
  exporterSha256:'2527e05bfcda31a781929ea42833eb277ff2a06c752a10273a5d17a5c71e885a',
 });
 assert.deepEqual(latestProduct.cases,product.cases);
 assert.equal(latestProduct.generatedSourceSha256,product.generatedSourceSha256);
 assert.deepEqual(combinedMultiply.cases,multiply.cases);
 assert.equal(combinedMultiply.generatedSourceSha256,multiply.generatedSourceSha256);
 assert.deepEqual(combinedClosure.cases,closure.cases);
 assert.equal(combinedClosure.generatedSourceSha256,closure.generatedSourceSha256);
 assert.equal(combined.generatedSourceSha256,frontRemovalProof.generatedSourceSha256);
 assert.deepEqual(combined.cases,frontRemovalProof.cases);
 assert.equal(frontRemovalProof.generatedSourceSha256,realReadsProof.generatedSourceSha256);
 assert.deepEqual(frontRemovalProof.cases,realReadsProof.cases);
 assert.equal(realReadsProof.generatedSourceSha256,textResultProof.generatedSourceSha256);
 assert.deepEqual(realReadsProof.cases,textResultProof.cases);
 assert.equal(textResultProof.generatedSourceSha256,recordResultProof.generatedSourceSha256);
 assert.deepEqual(textResultProof.cases,recordResultProof.cases);
 assert.equal(recordResultProof.generatedSourceSha256,signedResultProof.generatedSourceSha256);
 assert.deepEqual(recordResultProof.cases,signedResultProof.cases);
 assert.equal(signedResultProof.generatedSourceSha256,inputProof.generatedSourceSha256);
 assert.deepEqual(signedResultProof.cases,inputProof.cases);
 assert.equal(inputProof.generatedSourceSha256,resultProof.generatedSourceSha256);
 assert.deepEqual(inputProof.cases,resultProof.cases);
 assert.equal(resultProof.generatedSourceSha256,optionalVectorProof.generatedSourceSha256);
 assert.deepEqual(resultProof.cases,optionalVectorProof.cases);
 assert.equal(optionalVectorProof.generatedSourceSha256,newFieldsProof.generatedSourceSha256);
 assert.deepEqual(optionalVectorProof.cases,newFieldsProof.cases);
 assert.equal(newFieldsProof.generatedSourceSha256,livePairs.generatedSourceSha256);
 assert.deepEqual(newFieldsProof.cases,livePairs.cases);
 assert.equal(livePairs.generatedSourceSha256,textStore.generatedSourceSha256);
 assert.deepEqual(livePairs.cases,textStore.cases);
 assert.equal(textStore.generatedSourceSha256,stores.generatedSourceSha256);
 assert.deepEqual(textStore.cases,stores.cases);
 assert.equal(stores.generatedSourceSha256,choices.generatedSourceSha256);
 assert.deepEqual(stores.cases,choices.cases);
 assert.equal(choices.generatedSourceSha256,casts.generatedSourceSha256);
 assert.deepEqual(choices.cases,casts.cases);
 assert.equal(casts.generatedSourceSha256,vectors.generatedSourceSha256);
 assert.deepEqual(casts.cases,vectors.cases);
 assert.equal(vectors.generatedSourceSha256,fixed.generatedSourceSha256);
 assert.deepEqual(vectors.cases,fixed.cases);
 assert.equal(fixed.generatedSourceSha256,updates.generatedSourceSha256);
 assert.deepEqual(fixed.cases,updates.cases);
 assert.equal(updates.generatedSourceSha256,literal.generatedSourceSha256);
 assert.deepEqual(updates.cases,literal.cases);
 assert.equal(literal.generatedSourceSha256,live.generatedSourceSha256);
 assert.deepEqual(literal.cases,live.cases);
 assert.equal(live.generatedSourceSha256,text.generatedSourceSha256);
 assert.deepEqual(live.cases,text.cases);
 assert.equal(text.generatedSourceSha256,single.generatedSourceSha256);
 assert.deepEqual(text.cases,single.cases);
 assert.equal(single.generatedSourceSha256,signed.generatedSourceSha256);
 assert.deepEqual(single.cases,signed.cases);
 assert.equal(signed.generatedSourceSha256,captured.loadedReplay.generatedSourceSha256);
 assert.deepEqual(signed.cases,captured.loadedReplay.cases);
 assert.equal(hash(new URL('./fixtures/aeneas-enum-constructor.rs',import.meta.url)),captured.fixtureSha256);
 const original=JSON.parse(fs.readFileSync(new URL('./fixtures/aeneas-enum-refusals.json',import.meta.url)));
 const sharedReplay=JSON.parse(fs.readFileSync(new URL('./fixtures/shared-charon-343-enum-replay.json',import.meta.url)));
 assert.deepEqual(sharedReplay,{
  parents:Object.fromEntries(['decisions-narrow-long','mut-string'].map(name=>[
   name,hash(new URL('./fixtures/'+name+'-enum-replay.json',import.meta.url))])),
  fixtureSha256:captured.fixtureSha256,
  exporterSha256:hash(new URL('../proof/ExportAeneasScalar.lean',import.meta.url)),
  generatedSourceSha256:original.generatedSourceSha256,
  cases:original.cases,
 });
 assert.equal(captured.loadedReplay.generatedSourceSha256,original.generatedSourceSha256);
 assert.deepEqual(Object.keys(captured.loadedReplay.cases),Object.keys(captured.cases));
 for(const [label,row]of Object.entries(captured.cases)){
  requireAeneasExporterRejection(row,label,row.reason);
  const loaded=captured.loadedReplay.cases[label];
  const diagnostic=requireLeanRejection(loaded,label);
  assert.equal(loaded.stderr,'');
  assert.equal(diagnostic,loaded.driver+':4:0: error: '+row.stderr.replace(/^uncaught exception: /,''));
 }
});
test('enum refusal class excludes other diagnostics, process faults and unknown policies',()=>{
 for(const [label,row]of Object.entries(captured.cases)){
  for(const patch of[{status:0},{status:2},{status:137},{signal:'SIGABRT'},{error:new Error('spawn')},{stderr:'uncaught exception: other failure\n'},{stderr:row.stderr+'error: proof failed\n'},{stdout:'sorryAx'},{stdout:'memory_exception'},{stdout:'internal Lean error'},{stderr:row.stderr+'maximum recursion depth reached\n'}])assert.throws(()=>requireAeneasExporterRejection({...row,...patch},label,row.reason));
  for(const reason of[{kind:'functional-enum',reason:'unknown'},{...row.reason,extra:1}])assert.throws(()=>requireAeneasExporterRejection(row,label,reason));
 }
});

import os from 'node:os';
import path from 'node:path';
test('enum operational refusals require fresh paired outputs before and after',()=>{
 const dir=fs.mkdtempSync(path.join(os.tmpdir(),'enum-refusal-'));try{
  const files=[dir+'/unit.json',dir+'/Artifact.lean'],row=captured.cases.record_parameter;
  requireEnumRefusal('record_parameter','parameters',files,()=>row);
  fs.writeFileSync(files[0],'stale');assert.throws(()=>requireEnumRefusal('record_parameter','parameters',files,()=>row));fs.unlinkSync(files[0]);
  assert.throws(()=>requireEnumRefusal('record_parameter','parameters',files,()=>{fs.writeFileSync(files[1],'unexpected');return row;}));
 }finally{fs.rmSync(dir,{recursive:true,force:true});}
});
