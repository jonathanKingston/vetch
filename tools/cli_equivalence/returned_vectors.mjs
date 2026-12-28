// Positive programs outside the historical command inventory. All calls use
// the real unhosted package with only the ordinary collection setting.
import { llbcDecls } from '../llbc.mjs';
import assert from 'node:assert/strict';
import {observe} from './push_observer.mjs';
import {spawnSync} from 'node:child_process';
import {mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {absent,artifacts,Contracts,hash,load,matchPair,moduleAt,pair,refusal,run,save,success}
  from '../cli_parity/checks.mjs';

const [bundle,work,build,dir,checker] = process.argv.slice(2).map(p=>resolve(p));
const file = name=>join(dir,name);
const old = join(work,'target-reference/debug/llbc-emit-js');
const fresh = join(build,'package/llbc-emit-js-shared');
const source = 'tools/cli_equivalence/returned_vectors.rs';
assert.equal(hash(fresh),load(join(build,'package/package.json')).sha256);
mkdirSync(dir);
const options = ['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native build');
const oracle = success(run(file('native'),[]),'native').trim().split('\n').map(JSON.parse);
const flags=oracle.splice(0,4);
assert.deepEqual(flags.map(([a,b])=>[a,b]),[[false,false],[false,true],[true,false],[true,true]]);
assert.equal(oracle.length,25);
function extract(name,...args) {
  const llbc = file(name+'.llbc');
  success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default',
    '--no-dedup-serialized-ast','--dest-file='+llbc,'--','--crate-type=lib','--out-dir='+dir,
    ...options,...args,source]),name);
  return llbc;
}
const names = ['words','rows','ordered','pairs','one_flag','flags'];
const contracts = new Contracts(dir);
const report = {oracle:hash(old),candidate:hash(fresh),pairs:{},mixed:{},refused:[]};
function exercise(api) {
  for (const [a,b,words,rows,ordered,pairs] of oracle) {
    if (api.words) assert.deepEqual(api.words(a),words);
    if (api.rows) assert.deepEqual(api.rows(a),rows.map(id=>({id})));
    if (api.ordered) assert.deepEqual(api.ordered(a,b),ordered);
    if (api.pairs) assert.deepEqual(api.pairs(a,b),pairs.map(([left,right])=>({left,right})));
  }
  for (const [a,b,one,many] of flags) {
    for(const [name,expected] of [['one_flag',one],['flags',many]]) {
      if(!api[name]) continue;
      const first=api[name](a,b);
      assert.deepEqual(first,expected);
      first.push(true);
      first[0]=!first[0];
      assert.deepEqual(api[name](a,b),expected);
    }
  }
  for (const [name,fn] of Object.entries(api)) {
    if (name==='flags'||name==='one_flag') {
      for(const bad of [null,undefined,0,1,-0,NaN,0n,[],{},'false',new Boolean(false)]) {
        assert.throws(()=>fn(bad,true),{name:'TypeError',message:'Expected a Rust bool'});
        if(name==='flags') assert.throws(()=>fn(true,bad),{name:'TypeError',message:'Expected a Rust bool'});
      }
      continue;
    }
    assert.throws(()=>fn(-1,0),RangeError);
    assert.throws(()=>fn(2**32,1),RangeError);
  }
  if (api.pairs) {
    const saved=api.pairs(4,4);
    saved[0].left=7;
    saved.push(saved[0]);
    assert.equal(saved[1].left,4);
    assert.deepEqual(api.pairs(4,4),[{left:4,right:4},{left:4,right:4}]);
    assert(Object.is(api.pairs(-0,0)[0].left,-0));
  }
}
function emit(bin,args,js) {
  absent(pair(js));
  const result=run(bin,args,{PATH:''});
  assert.equal(success(result,js),'');
  assert.equal(result.stderr,'');
  return artifacts(js);
}
function reject(label,input,config,error) {
  const js=file(label+'.mjs');
  absent(pair(js));
  refusal(run(fresh,[input,js,config],{PATH:''}),label,'LLBC emission failed: '+error,pair(js));
  report.refused.push(label);
}
for (const width of ['host','wasm32']) {
  const input=extract(width,...(width==='host' ? [] : ['--target=wasm32-unknown-unknown']));
  const digest=hash(input);
  for(const selection of ['all','word_roots',...names]) {
    const all=selection==='all', roots=all?names:selection==='word_roots'?names.slice(0,4):[selection];
    const id=width+'-'+selection, path=side=>file(id+'-'+side+'.mjs');
    const config=save(file(id+'.json'),{owned_collections:true,...(all?{}:{export_only:roots})});
    const spec=save(file(id+'-unit.json'),{roots,exports:roots.map((name,i)=>({name,function:i})),
      boundary:'checked_rust_scalars'});
    const legacy=emit(old,[input,path('old'),config],path('old'));
    const shared=emit(fresh,[input,path('shared'),config],path('shared'));
    emit(fresh,[input,path('repeat'),config],path('repeat'));
    emit(join(build,'strict/scalar-unit-emit'),['llbc',input,spec,path('unit')],path('unit'));
    matchPair(path('shared'),path('unit'));
    matchPair(path('shared'),path('repeat'));
    contracts.compare(await contracts.surface(path('old'),roots),await contracts.surface(path('shared'),roots),
      Object.fromEntries(roots.map(n=>[n,n])));
    for (const side of ['old','shared']) exercise(await moduleAt(path(side)));
    if (all) {
      const lines=flags.flatMap(([a,b])=>[
        [roots.indexOf('one_flag'),a],[roots.indexOf('flags'),a,b],
      ]).map(parts=>parts.join(' '));
      const proc=spawnSync(checker,['llbc',input,spec],{encoding:'utf8',timeout:60000,
        input:lines.join('\n')+'\n'});
      assert.deepEqual(success(proc,'Core flags').trim().split('\n').map(JSON.parse),
        flags.flatMap(([,,one,many])=>[one,many]));
    }
    report.pairs[id]={digest,legacy,shared};
  }
  const rowSource = 'tools/fixtures/aeneas-vector-append.rs';
  const rowInput = file(width+'-mixed-row.llbc');
  success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default',
    '--no-dedup-serialized-ast','--dest-file='+rowInput,'--','--crate-type=lib','--out-dir='+dir,
    ...options,...(width==='host'?[]:['--target=wasm32-unknown-unknown']),rowSource]),width+' mixed row');
  const selected = ['append_record'];
  const config = save(file(width+'-mixed.json'),{owned_collections:true,export_only:selected});
  const path = side => file(width+'-mixed-'+side+'.mjs');
  for (const [key,compiler] of [['original',old],['shared',fresh],['repeat',fresh]]) {
    emit(compiler,[rowInput,path(key),config],path(key));
  }
  matchPair(path('shared'),path('repeat'));
  contracts.compare(await contracts.surface(path('original'),selected),await contracts.surface(path('shared'),selected),
    {append_record:'append_record'});
  const before = (await moduleAt(path('original'))).append_record;
  const after = (await moduleAt(path('shared'))).append_record;
  for(const [x,active] of [[0,false],[-0,true],[0xffffffff,true]]) {
    const a=before(x,active),b=after(x,active);
    assert.deepEqual(a,b);
    b[0].active=!active;
    assert.deepEqual(after(x,active),a);
    for(const mode of ['normal','skip','replace','reenter'])
      assert.deepEqual(observe(after,[x,active],a,mode),observe(before,[x,active],a,mode));
    for(const i of [0,1])assert.deepEqual(observe(after,[x,active],a,'replace',i),observe(before,[x,active],a,'replace',i));
  }
  for(const fn of [before,after]) {
    assert.throws(()=>fn(-1,true),RangeError);
    assert.throws(()=>fn(1,0),TypeError);
  }
  report.mixed[width]={input:hash(rowInput),legacy:artifacts(path('original')),shared:artifacts(path('shared'))};
  const bad='expected a private fresh Vec with ordered scalar appends';
  const cleanup='fresh Vec needs its own exact release and resume';
  reject(width+'-no-collections',input,save(file(width+'-bare.json'),{export_only:['pairs']}),
    'unsupported shared public signature');
  for (const [label,reason,change] of [
    ['wrong-copy',bad,({copy})=>{copy[1].Untagged.kind.TraitImpl.id=999;}],
    ['owner-copy',bad,({copy})=>{copy[0].kind.Local=3;}],
    ['twice',bad,({aggregate})=>{aggregate[1][1]=aggregate[1][0];}],
    ['argument-order',bad,({s})=>{s.at(-2).StorageDead=2;}],
    ['new-unwind',cleanup,({s})=>{s[2].Call.on_unwind.statements[0].kind.StorageDead=1;}],
    ['drop-unwind',cleanup,({s})=>{s.at(-5).Drop.on_unwind.statements[0].kind.StorageDead=1;}],
    ['missing-release',cleanup,({s})=>{s[15].Call.on_unwind.statements.shift();}],
    ['final-move',bad,({s})=>{s.at(-6).Assign[1].Use[0].Move.kind.Local=2;}],
    ['wrong-cleanup',cleanup,({s})=>{s[30].Call.on_unwind.statements[1].kind.StorageDead=3;}],
    ['nominal',bad,({aggregate})=>{aggregate[0].Adt[0].id=6;}],
    ['stale-push',bad,({s})=>{s[30].Call.call.args[1]=s[15].Call.call.args[1];}],
  ]) {
    const doc=load(input);
    const decl=llbcDecls(doc.translated.fun_decls).find(f=>f?.item_meta.name.Untagged.elem.Ident?.[0]==='pairs');
    const s=decl.body.Structured.body.statements.map(step=>step.kind);
    assert.equal(s.length,40);
    const copy=s.find(k=>k.Assign?.[1].Use?.[0].Copy).Assign[1].Use[0].Copy;
    change({s,copy,aggregate:s[12].Assign[1].Aggregate});
    const id=width+'-'+label;
    reject(id,save(file(id+'.llbc'),doc),file(width+'-pairs.json'),reason);
  }
  reject(width+'-bare-flags',input,save(file(width+'-bare-flags.json'),{export_only:['flags']}),
    'unsupported shared public signature');
  for(const [label,reason,mutate] of [
    ['wrong-proof',bad,({copy,word})=>{copy[1]=word[1];}],
    ['wrong-type',bad,({copy,word})=>{copy[0].ty=word[0].ty;}],
    ['other-owner',bad,({copy})=>{copy[0].kind.Local=3;}],
    ['missing-argument',bad,({s})=>{s.at(-2).StorageDead=2;}],
    ['wrong-retire',cleanup,({s})=>{s[9].Call.on_unwind.statements[1].kind.StorageDead=3;}],
    ['missing-release',cleanup,({s})=>{s[18].Call.on_unwind.statements.shift();}],
    ['stale-argument',bad,({s})=>{s[27].Call.call.args[1]=s[9].Call.call.args[1];}],
    ['stale-receiver',bad,({s})=>{s[27].Call.call.args[0]=s[9].Call.call.args[0];}],
    ['other-move',bad,({s})=>{s[31].Assign[1].Use[0].Move.kind.Local=2;}],
  ]) {
    const doc=load(input);
    const steps=name=>llbcDecls(doc.translated.fun_decls).find(d=>d?.item_meta.name.Untagged.elem.Ident?.[0]===name)
      .body.Structured.body.statements.map(t=>t.kind);
    const s=steps('flags');
    const copy=s[8].Assign[1].Use[0].Copy;
    const word=steps('words')[8].Assign[1].Use[0].Copy;
    assert.notDeepEqual(copy[1],word[1]);
    mutate({s,copy,word});
    const id=width+'-flag-'+label;
    reject(id,save(file(id+'.llbc'),doc),file(width+'-flags.json'),reason);
  }
  assert.equal(hash(input),digest);
}
reject('user-drop',extract('drop','--cfg','custom_drop'),file('host-rows.json'),
  'fresh Vec requires a scalar row with no destructor');
assert.equal(Object.keys(report.pairs).length,16);
assert.equal(report.refused.length,45);
contracts.check();
save(file('report.json'),report);
console.log('Returned vectors',Object.keys(report.pairs).length,'pairs,',oracle.length,'word and',flags.length,'Boolean native rows,',
  report.refused.length,'exact refusals');
