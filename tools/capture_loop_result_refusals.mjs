// Re-capture the loop-result adapter refusals after a Value/model change.
// Usage (inside `lake env`, after tools/aeneas_loop_state.mjs has extracted
// LoopProofSource into target/aeneas-loop-proof):
//   node tools/capture_loop_result_refusals.mjs STAGE ROOT OUTPUT.json SCOPE
// The result is a receipt, not a proof: tools/aeneas_loop_rejections.mjs
// compares fresh checking failures against it byte for byte.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {mkdirSync,mkdtempSync,readFileSync,writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
const [stage,root,output,scope]=process.argv.slice(2);
assert(stage&&root&&output&&scope,'usage: capture_loop_result_refusals.mjs STAGE ROOT OUTPUT.json SCOPE');
const hash=data=>createHash('sha256').update(data).digest('hex');
const flags=['-j1','-M4096','-DElab.async=false','-DwarningAsError=true'];
const env={...process.env,LEAN_PATH:join(root,'target/aeneas-loop-proof')+':'+stage+':'+process.env.LEAN_PATH};
const models=['AeneasSourceTarget','AeneasBorrowedText','AeneasScalar','AeneasEncoding','AeneasUnsigned','AeneasLoopState','AeneasLoopResult'];
const capture={scope,kernelFlags:flags,models:Object.fromEntries(models.map(model=>[model,{
 sourceSha256:hash(readFileSync(join(root,'proof',model+'.lean'))),
 compiledSha256:hash(readFileSync(join(stage,model+'.olean')))}]))};
const source=readFileSync(join(root,'proof/AeneasLoopResultTests.lean'),'utf8');
capture.positiveSourceSha256=hash(source);
const base=mkdtempSync(join(tmpdir(),'aeneas-current-loop-adapter.'));
const check=(directory,text)=>{
 mkdirSync(directory,{recursive:true});
 const file=join(directory,'Negative.lean'),olean=join(directory,'Negative.olean');
 writeFileSync(file,text);
 const argv=['lean',...flags,'--root='+directory,'-o',olean,file];
 const result=spawnSync(argv[0],argv.slice(1),{cwd:root,env,encoding:'utf8'});
 return {argv,file,olean,result};
};
const positiveRun=check(join(base,'positive'),source);
assert.equal(positiveRun.result.status,0,'positive loop-result adapter must check');
const ledgers=positiveRun.result.stdout.split('\n').filter(line=>/^'AeneasLoopResultTests\.[^']+' (depends on axioms|does not depend)/.test(line));
assert.equal(ledgers.length,4,'positive adapter must print four ledgers');
const positive={sourceSha256:capture.positiveSourceSha256,stdoutSha256:hash(positiveRun.result.stdout),
 compiledSha256:hash(readFileSync(positiveRun.olean)),requiredLedgers:4};
capture.cases={};
for(const [kind,from,to] of [['result','.done (.uint a)','.done (.uint b)'],['decoder','| .uint value => some value','| .uint value => some 0#u32']]){
 assert.equal(source.split(from).length,2,kind+': mutation target must be unique');
 const mutatedSource=source.replace(from,to);
 const {argv,file,result}=check(join(base,kind),mutatedSource);
 assert.equal(result.status,1,kind+': mutated adapter must be rejected');
 capture.cases[kind]={argv,status:result.status,signal:result.signal,error:result.error?.message??null,mutatedSource,
  inputHashes:[{path:file,sha256:hash(mutatedSource)}],rawStreams:{stdout:result.stdout,stderr:result.stderr},
  stdoutSha256:hash(result.stdout),stderrSha256:hash(result.stderr),positive};
}
writeFileSync(output,JSON.stringify(capture,null,2)+'\n');
console.log('captured loop-result adapter refusals in '+output);
