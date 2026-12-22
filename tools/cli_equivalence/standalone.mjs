// Reuse the *verified outputs* from the CLI matrix and the independent
// live-value tests, never any flags from their shared invocations.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {absent,artifacts,hash,load,matchPair,pair,refusal,root,run,save,success}
  from '../cli_parity/checks.mjs';

const [work,build,joined,plain,fields,indexed,writes,consumed,out]=process.argv.slice(2).map(p=>resolve(p));
const app=join(build,'package/llbc-emit-js-standalone');
assert.equal(hash(app),load(join(build,'package/package.json')).standalone);
const commands=load(join(joined,'report.json'));
assert.equal(commands.package.sha256,load(join(build,'package/package.json')).sha256);
mkdirSync(out);
const file=name=>join(out,name);
const usage='usage: llbc-emit-js-standalone INPUT.llbc OUTPUT.mjs BINDINGS.json';
const denied='explicit external host authority required';
const noImports='standalone input cannot carry host authority';
const refusals={
  host:noImports, closure:noImports, original:denied, revised:denied,
  'invalid-default':usage,'wrong-dom-signature':denied,
  try_from_error:'TryFrom requires u32, an explicit numeric enum and unit error',
  result_unwrap:'payload function 21: unsupported opaque call in payload unit',
};
for(const id of ['state-absent','state-scalar','state-missing','wrong-timer','missing-import','wrong-type',
  'typed_host-true','typed_host-false','host_callbacks-true','host_callbacks-false']) refusals[id]=denied;
for(let i=4;i<=7;i++) {
  refusals['todo-'+i]='add-only requires a complete unhosted module';
  refusals['todo_json_fixture-'+i]='expected crate-level public root';
}
const report={candidate:hash(app),paired:[],deniedHosts:[],refused:[],diagnostics:{},additional:{},controls:[]};
function check(id,src,config,expected,reason,args=[]) {
  const output=file(id+'.mjs');
  absent(pair(output));
  const proc=run(app,[src,output,config,...args],{PATH:''});
  if(reason) {
    refusal(proc,id,'LLBC emission failed: '+reason,pair(output));
    return;
  }
  assert.equal(args.length,0);
  assert.equal(success(proc,id),'');
  assert.equal(proc.stderr,'');
  matchPair(output,expected);
  return {input:hash(src),config:hash(config),artifacts:artifacts(output)};
}
function expand(p) {
  assert.match(p,/^(repo|run)\//);
  return resolve(p.startsWith('repo/')?root:work,p.slice(p.indexOf('/')+1));
}
for(const [id,row] of Object.entries(commands.cases)) {
  const [src,,config,...args]=row.reference.argv;
  assert.equal(hash(expand(src)),row.input);
  assert.equal(hash(expand(config)),row.bindings);
  const reason=refusals[id]??row.shared.refused;
  // The production project map previously selected snapshot conversion
  // explicitly. The ordinary call needs the tested live version.
  const expected=id==='payload_enum'?join(plain,'payload_enum-module-live.mjs'):expand(row.shared.argv[1]);
  check(id,expand(src),expand(config),expected,reason,args);
  if(!reason) report.paired.push(id);
  else if(row.shared.refused||commands.sharedOnly.includes(id)) {
    report.refused.push(id);
    report.diagnostics[id]=reason;
  }
  else report.deniedHosts.push(id);
}
assert.equal(report.paired.length,95);
assert.equal(report.refused.length,47);
assert.deepEqual(report.deniedHosts.sort(),['host','host_callbacks-false','host_callbacks-true',
  'original','revised','typed_host-false','typed_host-true']);
for(const width of ['host','wasm32']) {
  for(const [name,dir,source,choices] of [
    ['consumed',consumed,width,['all','consume','retain_task_drop']],
    ['writes',writes,width,['all','single']],
    ['indexed',indexed,width,['module','remove','toggle','clear_completed']],
    ['field',fields,'owned_text-'+width,['module','single']],
  ]) {
    for(const choice of choices) {
      const prefix=(name==='field'?'field-':'')+width+'-'+choice;
      const id=name+'-'+prefix;
      report.additional[id]=check(id,join(dir,source+'.llbc'),join(dir,prefix+'.json'),join(dir,prefix+'-shared.mjs'));
    }
  }
}
for(const [name,selection] of [['tuple','tuple'],['try_from_enum','classify'],
  ['try_from_enum','remapped'],['payload_enum','tagged_size']]) {
  const id=name+'-'+selection;
  const src=name==='tuple'?join(plain,'tuple.llbc'):join(work,'inputs',name+'.llbc');
  report.additional[id]=check(id,src,join(plain,id+'-explicit.json'),join(plain,id+'-live.mjs'));
}
assert.equal(Object.keys(report.additional).length,26);
const ordinary=join(consumed,'host-all.json');
for(const [label,src,cfg,diagnostic,args] of [
  ['drop',join(consumed,'host-drop.llbc'),ordinary,'wire release lacks a closed scalar element and no-custom-drop witness'],
  ['identity',join(consumed,'host-copy.llbc'),ordinary,'consumption requires an exact record projection and generated release'],
  ['ownership',join(fields,'user-drop.llbc'),join(fields,'field-host-module.json'),
    'wire release lacks a closed scalar element and no-custom-drop witness'],
  ['foreign',join(consumed,'host.llbc'),save(file('foreign.json'),{owned_collections:true,
    imports:{f:['./foo.mjs','f']}}),noImports],
  ['hosted',join(work,'inputs/host.llbc'),ordinary,noImports],
  ['policy',join(consumed,'host.llbc'),ordinary,usage,['--host-bindings',join(consumed,'empty.json')]],
  ['mode',join(consumed,'host.llbc'),ordinary,usage,['--owned-payloads']],
]) {
  check('control-'+label,src,cfg,null,diagnostic,args);
  report.controls.push(label);
}
save(file('report.json'),report);
console.log('Standalone original invocations',report.paired.length,'artifact matches,',
  report.refused.length,'refusals,',report.deniedHosts.length,'host separations,',
  Object.keys(report.additional).length,'additional pairs and',report.controls.length,'controls');
