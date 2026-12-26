import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {spawnSync} from 'node:child_process';
const path = process.argv[2];
const raw = path ? readFileSync(path, "utf8") : null;
const match = raw?.match(/(function (\$[\w]+_checkedResult)\(\$[\w]+\) \{[\s\S]*?\n[^\n]*= Object\.keys\([^\n]+\);)([\s\S]*?\n[^\n]*\[["']length["']\][\s\S]*?\} else \{\})/);
if (raw) assert(match, "expected emitted checkedResult prefix and length check");
const binding = match?.[2] ?? "checkedResult";
const prefix = match?.[1] ?? `function checkedResult(x) {
  if (!(typeof x === "object" && x !== null && !Array.isArray(x))) { throw new TypeError("invalid"); } else {}
  const keys = Object.keys(x);`;
const name = /const (\S+) = Object\.keys/.exec(prefix)[1];
const finish = `\n}\nexport { ${binding} as entry };\n`;
const lengthCheck = match?.[3] ?? `\n  if (!(${name}["length"] === 1)) { throw new TypeError("invalid"); } else {}`;
const circuit=prefix+`\nreturn ${name};`+finish;
const lengthCircuit=prefix+lengthCheck+`\nreturn ${name}[0];`+finish;
const resArray=xs=>({value:{t:'array',v:xs.map(v=>({t:'str',v}))}});
const record=xs=>({t:'record',v:xs.map(k=>[k,{t:'num',v:1}])});
let cases=[];
const keys='export function entry(x) { return Object.keys(x); }';
for (const [k,expected] of [
  [[],[]],[['three','two','zero'],['three','two','zero']],
  [['z','10','1','00','2','4294967294','4294967295','a','01'],['1','2','10','4294967294','z','00','4294967295','a','01']],
  [['-0','0','a','4294967296','00','+1','😀','é'],['0','-0','a','4294967296','00','+1','😀','é']],
]) cases.push([keys,[record(k)],resArray(expected)]);
cases.push(['export function entry() { const o = {b: 1}; o[10] = 2; o[2] = 3; o.a = 4; o.b = 5; return Object.keys(o); }',[],resArray(['2','10','b','a'])]);
cases.push([circuit,[record(['err'])],resArray(['err'])]);
cases.push([circuit,[record(['10','ok','1'])],resArray(['1','10','ok'])]);
cases.push([circuit,[{t:'null'}],{throw:true}]);
cases.push([circuit+`export function run() { return ${binding}([]); }`,[],{throw:true},'run']);
for (const input of [{t:'null'},{t:'undef'}]) cases.push([keys,[input],{throw:true}]);
for (const input of [record(['b','b']),record(['__proto__']),{t:'str',v:'abc'},{t:'bytes',v:[1]},{t:'num',v:2}])
 cases.push([keys,[input],{fault:'stuck'}]);
cases.push(['export function entry() { return Object.keys([]); }',[],{fault:'stuck'}]);
cases.push([lengthCircuit,[record(['ok'])],{value:{t:'str',v:'ok'}}]);
cases.push([lengthCircuit,[record(['err'])],{value:{t:'str',v:'err'}}]);
cases.push([lengthCircuit,[record([])],{throw:true}]);
cases.push([lengthCircuit,[record(['ok','err'])],{throw:true}]);
cases.push(['export function entry() { return [].length; }',[],{value:{t:'num',v:0}}]);
cases.push(['export function entry() { return [9, 8].length; }',[],{value:{t:'num',v:2}}]);
cases.push(['export function entry() { return [][0]; }',[],{fault:'stuck'}]);
cases.push(['export function entry() { let xs = []; xs.length = 2; return xs.length; }',[],{fault:'stuck'}]);
cases.push(['export function entry() { let xs = []; xs[0] = 1; return xs.length; }',[],{fault:'stuck'}]);
for (const text of [
 'export function entry(Object) { return Object.keys({}); }',
 'export function entry() { let Object = {}; return Object.keys({}); }',
 'function Object(x) { return x; } export function entry() { return Object.keys({}); }',
 'import { fn as Object } from "./x"; export function entry() { return Object.keys({}); }',
 'export function entry() { Object.keys = f; return true; }',
 'export function entry() { globalThis.Object.keys = f; return true; }',
 'export function entry() { return Object["keys"]({}); }',
 'export function entry() { return Object.values({}); }',
 'export function entry() { return Object.keys(); }',
 'export function entry() { return Object.keys({}, {}); }',
]) cases.push([text,[],{reject:true}]);
if (raw) cases.push([raw,[],{reject:true}]);
const input=cases.map(([text,args,,exp])=>JSON.stringify({modules:[['test',text]],entry:'test',export:exp??'entry',args,fuel:128})).join('\n')+'\n';
const lean=spawnSync('lean',['-j1','-DwarningAsError=true','--run','proof/JsCoreRun.lean'],{input,encoding:'utf8'});
assert.equal(lean.status,0,lean.stderr+lean.stdout);
const actual=lean.stdout.trim().split('\n').map(JSON.parse);
assert.equal(actual.length,cases.length);
const val=x=>x.t==='bytes'?new Uint8Array(x.v):x.t==='null'?null:x.t==='undef'?undefined:x.t==='record'?Object.fromEntries(x.v.map(([k,v])=>[k,val(v)])):x.v;
let compared=0;
for(const [i,[text,args,expected,exp]] of cases.entries()){
 assert.deepEqual(actual[i],expected,'Lean case '+i);
 if(expected.reject||expected.fault)continue;
 const mod=await import('data:text/javascript,'+encodeURIComponent(text));
 const call=()=>mod[exp??'entry'](...args.map(val));
 if(expected.throw)assert.throws(call,TypeError);
 else assert.deepEqual(call(),expected.value.t==='array'?expected.value.v.map(val):expected.value.v);
 compared++;
}
const gap=await import('data:text/javascript,'+encodeURIComponent(lengthCircuit));
assert.equal(gap.entry({ok:1}),'ok');
const special={visible:1,[Symbol('s')]:2};Object.defineProperty(special,'hidden',{value:3});
assert.deepEqual(Object.keys(special),['visible']);
const held=Object.keys;try{Object.keys=()=>['forged'];assert.deepEqual(Object.keys({ok:1}),['forged'])}finally{Object.keys=held}
console.log(cases.length+' cases passed; '+compared+' Node-vs-Lean comparisons. The Result guard prefix checks the generated keys array length and reads index zero. Symbols, non-enumerables and external monkey patch are outside the model.');
