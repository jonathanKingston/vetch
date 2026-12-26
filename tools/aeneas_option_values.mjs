import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {replaceUnique} from './record_rejection_checks.mjs';
import {absent,artifacts,hash,load,matchPair,moduleAt,pair,read,refusal,root,run,save,success} from './cli_parity/checks.mjs';
import {checkChoices} from './aeneas_option_value_checks.mjs';

const [bundle,bin,out] = process.argv.slice(2).map(s=>resolve(s));
mkdirSync(out);
const file = name=>join(out,name);
const rust = {RUSTUP_TOOLCHAIN:read(join(root,'rust-toolchain.toml')).match(/channel = "([^"]+)"/)[1],
  LD_LIBRARY_PATH:undefined, DYLD_LIBRARY_PATH:undefined, DYLD_FALLBACK_LIBRARY_PATH:undefined};
const env = {LEAN_PATH:out+':'+process.env.LEAN_PATH};
const kernel=['-j1','-M4096','-DElab.async=false','-DwarningAsError=true'];
const source='tools/aeneas_option_values_fixture.rs', opts=['--edition=2024','-C','overflow-checks=on'];
const llbc=file('Choice.llbc'), extracted=file('Choice.lean');
success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',
  '--dest-file='+llbc,'--','--crate-name=option_choices','--crate-type=lib',...opts,source],rust),'Option Charon');
success(run(join(bundle,'aeneas'),['-backend','lean',llbc,'-dest',out,'-namespace','ChoiceSource'],rust),'Option Aeneas');
success(run('lean',[...kernel,'--root='+out,'-o',file('Choice.olean'),extracted],env),'Option module');
const groups = [
  ['signed',['to_i','always'],'checked_rust_options','i32'],
  ['text',['present','reversed'],'checked_rust_text','string']
];
const request=(key,names,flags=['--option-values'])=>['Choice',names.map(n=>'ChoiceSource.'+n).join(','),
  file(key+'.json'),file(key+'.lean'),key+'.json','--closed-calls',...flags];
const requests=[...groups.map(([key,names])=>request(key,names)),
  request('ordinary',['present'],[]),request('mixed',['present','to_i'])];
const outcomes=file('outcomes.json');
success(run('lean',['-j1','-DwarningAsError=true','--run','proof/RunAeneasScalar.lean','--batch','Choice',
  save(file('batch.json'),requests),outcomes],env),'Option exports');
const shape='expected a direct or conditional scalar Option result';
assert.deepEqual(load(outcomes),[{exit_code:0,error:''},{exit_code:0,error:''},
  {exit_code:1,error:'unsupported option payload type'},{exit_code:1,error:shape}]);
for(const r of requests.slice(2))absent(r.slice(2,4));
const report={revision:success(run('git',['rev-parse','HEAD']),'revision').trim(),
  rust:hash(source),text:hash('tools/cli_equivalence/optional_text.rs'),llbc:hash(llbc),lean:hash(extracted),groups:{}};
const old={},shared={};
for(const [key,names,boundary,ty] of groups){
  const doc=file(key+'.json'),cert=file(key+'.lean'),text=read(doc),code=read(cert);
  const proof=p=>run('lean',[...kernel,p],env);
  const roots=names.map(n=>'ChoiceSource.'+n);
  requireClosedCompletion(proof(cert),code,key,names.length);
  const unit=load(doc);
  assert.deepEqual(unit.functions.map(f=>f.name),roots);
  assert.deepEqual(unit.functions[0].body,['branch',['param',1],['ret',['some',['param',0]]],['ret',['none',ty]]]);
  const dir=file(key+'-changed');
  mkdirSync(dir);
  const before='["param",0]',after='["param",1]';
  const bad=mutateProgramCertificate(code,0,'.param 0','.param 1',before,after);
  const fn=JSON.stringify(unit.functions[0]);
  save(join(dir,key+'.json'),replaceUnique(text,fn,replaceUnique(fn,before,after,'payload'),'first choice'));
  const coherent=withoutSourceProofs(bad);
  requireClosedCompletion(proof(save(join(dir,'Bytes.lean'),coherent)),coherent,key+' changed payload',names.length,'callee-only');
  for(const [name,claim,obligation] of [['Source',bad,'source_eq0'],['Stale',code,'json_matches']]){
    const path=save(join(dir,name+'.lean'),claim);
    falseClaim(proof(path),key+' '+name,path,obligation);
  }
  const spec={roots,exports:names.map((name,i)=>({name,function:i})),boundary};
  const manifest=save(file(key+'-manifest.json'),spec);
  const bindings=save(file(key+'-bindings.json'),{owned_collections:true,export_only:names});
  const legacy=file(key+'-old.mjs'),js=file(key+'.mjs'),again=file(key+'-repeat.mjs');
  success(run(legacyReference(bin),[llbc,legacy,bindings],{PATH:''}),key+' reference');
  const emit=(input,selection,result)=>run(join(bin,'scalar-unit-emit'),
    ['aeneas',input,selection,result,'--option-values'],{PATH:''});
  for(const path of [js,again]){
    absent(pair(path));success(emit(doc,manifest,path),key);
  }
  matchPair(js,again);
  for (const [tag,change] of [
    ['payload',f=>f.body[2][1][1][1]=1],['guard',f=>f.body[1][1]=0],
    ['duplicated',f=>f.body[2]=f.body[3]],['wrong-none',f=>f.body[3][1][1]='bool'],
    ['width',f=>f.result.option='u32'],['borrow',f=>f.parameters[0]='str'],
  ]){
    const copy=load(doc);change(copy.functions[0]);assert.notDeepEqual(copy,unit);
    const path=file(key+'-'+tag+'.mjs');
    absent(pair(path));
    refusal(emit(save(file(key+'-'+tag+'.json'),copy),manifest,path),tag,'scalar unit refused: '+shape,pair(path));
  }
  const wrong=file(key+'-boundary.mjs');
  const swapped=save(file(key+'-boundary.json'),{...spec,boundary:groups.find(g=>g[0]!==key)[2]});
  refusal(emit(doc,swapped,wrong),'Option boundary','scalar unit refused: '+shape,pair(wrong));
  old[key]=await moduleAt(legacy);shared[key]=await moduleAt(js);
  const native=file(key+'-oracle');
  success(run('rustc',[...opts,'--cfg',key==='signed'?'signed_oracle':'native_oracle',source,'-o',native],rust),key+' native');
  const rows=success(run(native,[]),key+' native rows').trim().split('\n').map(s=>JSON.parse(s));
  const decoder=new TextDecoder('utf-8',{ignoreBOM:true,fatal:true});
  const decode=s=>decoder.decode(Buffer.from(s,'hex'));
  const some=value=>value===null?null:{value};
  assert.equal(rows.length,key==='signed'?10:24);
  for(const api of [old[key],shared[key]])for(const [x,b,yes,no] of rows){
    if(key==='signed'){
      assert.deepEqual(api.to_i(x,b),some(yes));assert.deepEqual(api.always(x),some(no));
    }else{
      assert.deepEqual(api.present(decode(x),b),some(yes===null?null:decode(yes)));
      assert.deepEqual(api.reversed(b,decode(x)),some(no===null?null:decode(no)));
    }
  }
  report.groups[key]={roots,document:hash(doc),certificate:hash(cert),legacy:artifacts(legacy),shared:artifacts(js),native:rows.length*2};
}
report.checks=checkChoices(shared.signed,shared.text);
assert.deepEqual(report.checks,checkChoices(old.signed,old.text));
const types=save(file('types.mts'),`import * as ints from './signed.mjs';
import * as oldInts from './signed-old.mjs';
import * as text from './text.mjs';
import * as oldText from './text-old.mjs';
const a:typeof ints=oldInts,b:typeof oldInts=ints,c:typeof text=oldText,d:typeof oldText=text;
const n:number|undefined=a.to_i(-1,true)?.value;
const s:string|undefined=c.reversed(false,'')?.value;
// @ts-expect-error Invalid signed payload
b.always(true);
// @ts-expect-error The flag is required
d.present('');
`);
success(run('node',[join(root,'node_modules/typescript/bin/tsc'),'--strict','--noEmit','--module','NodeNext',types]),'Option declarations');
save(file('report.json'),report);
console.log('Aeneas scalar Option results passed 68 native comparisons, source, callee, byte, refusal and strict TypeScript checks.',report.checks);
