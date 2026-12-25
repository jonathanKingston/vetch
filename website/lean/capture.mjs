import {readFileSync,writeFileSync} from 'node:fs';
import {spawnSync} from 'node:child_process';
import assert from 'node:assert/strict';
import {fileURLToPath} from 'node:url';
process.chdir(fileURLToPath(new URL('.',import.meta.url)));
const lean=process.argv[2]??'lean';
const run=(args)=>spawnSync(lean,args,{encoding:'utf8',maxBuffer:1024*1024});
const version=run(['--version']);
assert.equal(version.status,0,version.error??version.stderr);
assert.match(version.stdout,/version 4\.36\.0(?:\D|$)/);
const meta={
 sets:{name:'Set intersection',subtitle:'Membership in A ∩ B implies membership in B ∩ A.',steps:[
  ['start','The goal on the right swaps A and B. The local hypothesis still says x lies in A ∩ B.'],
  ['split','Unpack the membership hypothesis. Inside A and inside B are now separate facts.'],
  ['goal','To build membership in the swapped intersection, Lean creates two goals: B first, then A.'],
  ['half','The B proof is done. The remaining goal asks for A.'],
  ['done','Both membership goals are proved.']
 ]},
 induction:{name:'Induction',subtitle:'Prove 0 + n = n by handling zero and then the successor.',steps:[
  ['start','Pick an arbitrary natural number n. The proof must work for every n.'],
  ['base','The base case is zero. Both sides reduce to the same number.'],
  ['step','The successor goal can use the induction hypothesis for the preceding row.'],
  ['done','Rewrite addition at the successor, then use the induction hypothesis. No goals remain.']
 ]},
 divides:{name:'Divisibility',subtitle:'Find a concrete witness that shows 3 divides 6n.',steps:[
  ['start','Divisibility asks for some multiple of 3 equal to 6n.'],
  ['witness','Choose 2n as the quotient. Lean now asks us to establish the resulting equality.'],
  ['done','The arithmetic equality closes. The witness proves divisibility.']
 ]}
};
const examples=Object.entries(meta).map(([id,info])=>{
 const file=id+'.lean', source=readFileSync(file,'utf8');
 const result=run(['--json',file]);
 assert.equal(result.status,0,result.stdout+'\n'+result.stderr);
 const messages=result.stdout.trim().split('\n').filter(Boolean).map(line=>JSON.parse(line));
 assert(!messages.some(m=>m.severity==='error'));
 const traces=messages.filter(m=>m.severity==="information"&&m.kind==="trace"&&(m.data===""||/⊢/.test(m.data)||m.data.trim()==='no goals'));
 const marked=source.split('\n').flatMap((line,i)=>line.trim()==='trace_state'?[i+1]:[]);
 assert.equal(traces.length,info.steps.length);assert.equal(traces.length,marked.length);
 const steps=traces.map((m,i)=>{
  assert.equal(m.pos.line,marked[i]);
  return {line:m.pos.line,state:m.data.trimEnd(),diagram:info.steps[i][0],note:info.steps[i][1]};
 });
 return {id,name:info.name,subtitle:info.subtitle,file,source,steps};
});
writeFileSync('proofs.json',JSON.stringify({lean:version.stdout.trim(),examples},null,2)+'\n');
console.log(examples.map(e=>e.name+': '+e.steps.length+' checked states').join('; '));
