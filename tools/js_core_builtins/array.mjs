import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
const condition=`export function entry(x) {
  if (!(typeof x === "object" && x !== null && !Array.isArray(x))) { throw new TypeError("invalid"); } else {}
  return true;
}
function $s1_checkedResult(x) { return entry(x); }
`;
const positives=[
 ['function entry() { return Array.isArray([]); }',true],
 ['function entry() { return Array.isArray([0, "x"]); }',true],
 ['function entry() { return Array.isArray({length: 1}); }',false],
 ['function entry(x) { return Array.isArray(x); }',false,{t:'bytes',v:[1,2]}],
 ['function entry() { return Array.isArray(new TypeError("x")); }',false],
 ['function entry() { return Array.isArray(null); }',false],
 ['function entry() { return Array.isArray(undefined); }',false],
 ['function entry() { return Array.isArray("[]"); }',false],
 ['function entry() { return Array.isArray(0); }',false],
 ['function entry() { return Array.isArray(false); }',false],
];
const cases=positives.map(([text,expected,arg])=>['export '+text,{value:{t:'bool',v:expected}},arg?[arg]:[]]);
for(const [a,expected] of [[{t:'null'},'throw'],[{t:'undef'},'throw'],[{t:'str',v:'x'},'throw'],[{t:'record',v:[]},'accept']])
 cases.push([condition,expected==='throw'?{throw:true}:{value:{t:'bool',v:true}},[a]]);
cases.push([condition+'export function probe() { return $s1_checkedResult([]); }',{throw:true},[],'probe']);
for(const text of [
 'export function entry(Array) { return Array.isArray([]); }',
 'export function entry() { let Array = {}; return Array.isArray([]); }',
 'function Array(x) { return x; } export function entry() { return Array.isArray([]); }',
 'import { fn as Array } from "./x"; export function entry() { return Array.isArray([]); }',
 'export function entry() { Array.isArray = f; return true; }',
 'export function entry() { globalThis.Array.isArray = f; return true; }',
 'export function entry() { return Array["isArray"]([]); }',
 'export function entry() { return Array.from([]); }',
 'export function entry() { return Array.isArray(); }',
 'export function entry() { return Array.isArray([], []); }',
]) cases.push([text,{reject:true},[]]);
const input=cases.map(([text,,args,exp])=>JSON.stringify({modules:[['test',text]],entry:'test',export:exp??'entry',args,fuel:96})).join('\n')+'\n';
const lean=spawnSync('lean',['-j1','-DwarningAsError=true','--run','proof/JsCoreRun.lean'],{input,encoding:'utf8'});
assert.equal(lean.status,0,lean.stderr+lean.stdout);
const actual=lean.stdout.trim().split('\n').map(JSON.parse);
assert.equal(actual.length,cases.length);
const val=x=>x.t==='bytes'?new Uint8Array(x.v):x.t==='null'?null:x.t==='undef'?undefined:x.t==='record'?Object.fromEntries(x.v.map(([k,v])=>[k,val(v)])):x.v;
let compared=0;
for(const [i,[text,expected,args,exp]] of cases.entries()){
 assert.deepEqual(actual[i],expected,'Lean case '+i);
 if(expected.reject)continue;
 const mod=await import('data:text/javascript,'+encodeURIComponent(text));
 const call=()=>mod[exp??'entry'](...args.map(val));
 if(expected.throw)assert.throws(call,TypeError);
 else assert.equal(call(),expected.value.v);
 compared++;
}
console.log(cases.length+' cases passed; '+compared+' Node-vs-Lean comparisons; lexical and direct mutation refusals passed.');
