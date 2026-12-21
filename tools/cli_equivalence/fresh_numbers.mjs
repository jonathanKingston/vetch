// A fresh array must contain the exact parameter copies in activation order.
import { llbcDecls } from '../llbc.mjs';
import assert from 'node:assert/strict';
import {observe} from './push_observer.mjs';
import {spawnSync} from 'node:child_process';
import {mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {requireKernelFalseClaim} from '../lean_rejection.mjs';
import {absent,artifacts,Contracts,hash,load,matchPair,moduleAt,pair,read,refusal,root,run,save,success}
  from '../cli_parity/checks.mjs';

const [bundle,work,build,out,checker]=process.argv.slice(2).map(p=>resolve(p));
mkdirSync(out);
const file=name=>join(out,name);
const oracle=join(work,'target-reference/debug/llbc-emit-js');
const bin=name=>join(build,'package/llbc-emit-js-'+name);
const shared=bin('shared'),app=bin('reviewed');
const pkg=load(join(build,'package/package.json'));
assert.equal(hash(shared),pkg.sha256);
assert.equal(hash(app),pkg.reviewed);
const source='tools/cli_equivalence/fresh_numbers.rs';
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native build');
const raw=success(run(file('native'),[]),'native run').trim().split('\n');
const rows={
  signed:raw.slice(0,25).map(JSON.parse),
  floating:raw.slice(25).map(line=>{
    const [a,b,...v]=line.trim().split(' ').map(h=>Buffer.from(h,'hex').readDoubleBE(0));
    assert.equal(v.length,3);
    return [a,b,v];
  }),
};
assert.equal(rows.floating.length,64);
const encode=n=>Object.is(n,-0)?'-0':!Number.isFinite(n)?String(n):n;
const names=Object.keys(rows),types=new Contracts(out);
const report={source:hash(source),oracle:hash(oracle),candidate:hash(app),pairs:{},
  native:0,invalid:0,core:0,refused:[]};
function check(before,after,name){
  for(const [x,y,list] of rows[name]){
    for(const fn of [before,after]){
      const a=fn(x,y),b=fn(x,y);
      assert.deepEqual(a,list);
      assert.notEqual(a,b);
      a[0]='changed';
      assert.deepEqual(b,list);
    }
    report.native++;
  }
  const signed=name==='signed';
  const args=signed?[-1,42]:[-0,NaN], expected=[args[1],args[0],args[1]];
  for(const mode of ['normal','skip','replace','reenter']){
    assert.deepEqual(observe(after,args,expected,mode),observe(before,args,expected,mode));
  }
  for(let cut=0;cut<6;cut++){
    assert.deepEqual(observe(after,args,expected,'replace',cut),observe(before,args,expected,'replace',cut));
  }
  const bad=[undefined,true,null,1n,'1',{},...(signed?[-0,-2147483649,2147483648,NaN,0.5,Infinity]:[])];
  for(const x of bad)for(const args of [[x,0],[0,x]]){
    for(const fn of [before,after])assert.throws(()=>fn(...args),signed?
      {name:'RangeError',message:'Expected a Rust i32'}:{name:'TypeError',message:'Expected a Rust f64'});
    report.invalid++;
  }
}
function reject(id,input,config,error){
  const js=file(id+'.mjs');
  absent(pair(js));
  refusal(run(shared,[input,js,config],{PATH:''}),id,'LLBC emission failed: '+error,pair(js));
  report.refused.push(id);
}
for(const width of ['host','wasm32']){
  const input=file(width+'.llbc');
  success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',
    '--dest-file='+input,'--','--crate-type=lib','--out-dir='+out,...options,
    ...(width==='host'?[]:['--target=wasm32-unknown-unknown']),source]),width);
  const digest=hash(input);
  for(const selection of ['all','reverse',...names]){
    const roots=selection==='all'?names:selection==='reverse'?[...names].reverse():[selection];
    const id=width+'-'+selection,path=side=>file(id+'-'+side+'.mjs');
    // export_only filters in declaration order. Unit roots are ordered.
    const ordered=names.filter(n=>roots.includes(n));
    const spec=save(file(id+'-unit.json'),{roots:ordered,exports:ordered.map((name,i)=>({name,function:i})),
      boundary:'checked_rust_scalars'});
    const config=save(file(id+'.json'),{owned_collections:true,...(selection==='all'?{}:{export_only:roots})});
    for(const [side,compiler] of [['old',oracle],['shared',shared],['app',app],['repeat',app],
        ['unit',join(build,'strict/scalar-unit-emit')]]){
      const js=path(side);
      absent(pair(js));
      const r=run(compiler,side==='unit'?['llbc',input,spec,js]:[input,js,config],{PATH:''});
      assert.equal(success(r,id+' '+side),'');
      assert.equal(r.stderr,'');
    }
    for(const side of ['shared','repeat','unit'])matchPair(path('app'),path(side));
    if(selection==='reverse')for(const side of ['old','shared','app','repeat','unit'])
      matchPair(file(width+'-all-'+side+'.mjs'),path(side));
    types.compare(await types.surface(path('old'),roots),await types.surface(path('app'),roots),
      Object.fromEntries(roots.map(n=>[n,n])));
    const before=await moduleAt(path('old')),after=await moduleAt(path('app'));
    for(const name of roots)check(before[name],after[name],name);
    if(selection==='all'){
      const lines=names.flatMap((n,i)=>rows[n].map(([x,y])=>[i,encode(x),encode(y)].join(' ')));
      const r=spawnSync(checker,['llbc',input,spec],{encoding:'utf8',timeout:60000,input:lines.join('\n')+'\n'});
      assert.deepEqual(success(r,'Core numbers').trim().split('\n').map(JSON.parse),
        names.flatMap(n=>rows[n].map(([,,list])=>list.map(encode))));
      report.core+=lines.length;
    }
    report.pairs[id]={input:digest,old:artifacts(path('old')),app:artifacts(path('app'))};
  }
  for(const name of names){
    const p=width+'-'+name;
    reject(p+'-bare',input,save(file(p+'-bare.json'),{export_only:[name]}),'unsupported shared public signature');
    const bad='expected a private fresh Vec with ordered scalar appends';
    for(const [label,error,edit] of [
      ['copy',bad,(s,c,other)=>{c[1]=other[1];}],
      ['operand',bad,(s,c,other)=>{c[0].ty=other[0].ty;}],
      ['destination',bad,(s,c,other)=>{s[8].Assign[0].ty=other[0].ty;}],
      ['push-type','Vec::push call instantiation mismatch',(s,c,other)=>{s[9].Call.call.args[1].Move.ty=other[0].ty;}],
      ['old-loan',bad,s=>{s[27].Call.call.args[0]=s[9].Call.call.args[0];}],
      ['release','fresh Vec needs its own exact release and resume',s=>{s[18].Call.on_unwind.statements.shift();}],
      ['move',bad,s=>{s[31].Assign[1].Use[0].Move.kind.Local=2;}],
    ]){
      const doc=load(input);
      const steps=n=>llbcDecls(doc.translated.fun_decls).find(f=>f?.item_meta.name.Untagged.elem.Ident?.[0]===n)
        .body.Structured.body.statements.map(t=>t.kind);
      const s=steps(name),other=steps(names.find(n=>n!==name));
      edit(s,s[8].Assign[1].Use[0].Copy,other[8].Assign[1].Use[0].Copy);
      assert.notDeepEqual(doc,load(input));
      const id=p+'-'+label;
      reject(id,save(file(id+'.llbc'),doc),file(p+'.json'),error);
    }
  }
  assert.equal(hash(input),digest);
}
types.check();
assert.equal(Object.keys(report.pairs).length,8);
assert.equal(report.native,534);
assert.equal(report.core,178);
assert.equal(report.invalid,216);
assert.equal(report.refused.length,32);
const model=read(join(root,'proof/CoreVectorAppend.lean'));
const target='some [0x8000000000000000, 0, 0x8000000000000000] := by rfl';
assert.equal(model.split(target).length,2);
const wrong=save(file('LostSign.lean'),model.replace(target,'some [0, 0, 0x8000000000000000] := by rfl'));
const res=run('lean',['-j1','-M2048','-DElab.async=false','-DwarningAsError=true','--root='+out,wrong]);
const log=requireKernelFalseClaim(res,'fresh vector zero sign');
save(file('LostSign.log'),log);
const errors=[...log.matchAll(/LostSign\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
assert.equal(errors.length,1);
const prefix=read(wrong).split('\n').slice(0,Number(errors[0][1])).join('\n');
assert.equal([...prefix.matchAll(/^theorem (\w+)/gm)].at(-1)[1],'copied_zero_sign');
assert.match(errors[0][2],/Tactic .rfl. failed/);
save(file('report.json'),report);
console.log('Fresh numeric vectors',report.native,'native comparisons,',report.core,'Core rows,',
  report.invalid,'invalid and',report.refused.length,'refusals');
