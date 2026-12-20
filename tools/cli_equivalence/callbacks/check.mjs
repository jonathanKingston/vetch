// Focused companion to the joined audit. Keep its global pins untouched.
import assert from 'node:assert/strict';
import {copyFileSync,mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import ts from 'typescript-legacy-parser';
import {callbacks} from '../../cli_parity/cases.mjs';
import {absent,artifacts,Contracts,hash,load,matchPair,moduleAt,pair,read,root,run,save,success} from '../../cli_parity/checks.mjs';
import {trace,other} from './trace.mjs';
import {controls} from './controls.mjs';

const args=process.argv.slice(2).map(p=>resolve(p));
assert.equal(args.length,3,'expected RUN BUILD NEW_AUDIT');
const [work,build,dir]=args;
mkdirSync(dir);
const input=name=>join(work,'inputs',name+'.llbc');
const reference=join(work,'reference-target/debug/llbc-emit-js');
const shared=join(build,'package/llbc-emit-js-shared');
const policy=join(root,'emitter/NAMED-CALLBACK-HOSTS.json');
const flags=['--host-bindings',policy,'--named-callbacks'];
const types=new Contracts(dir);
const report={reference:'3769bd9cf01e5d05ab036a0cef144ded7c1ea92b',legacy:hash(reference),
  package:hash(shared),policy:hash(policy),programs:{}};
assert.equal(report.package,load(join(build,'package/package.json')).sha256);
const {owned_collections,...authority}=callbacks;
assert(owned_collections);
assert.deepEqual(load(policy),authority);

const manifest=(roots)=>({roots,exports:roots.map((name,i)=>({name,function:i})),boundary:'checked_rust_scalars'});
const unit=save(join(dir,'manifest.json'),manifest(['mount','handle']));
const otherUnit=save(join(dir,'other.json'),manifest(['mount','key']));
const native=success(run(join(work,'native'),[]),'native Rust').trim().split('\n');
assert.equal(native.length,64);
const original=read(join(work,'runtime/original.mjs'));
const platform='host-callbacks-platform.mjs';
const invoke=(bin,argv,js)=>{
  absent(pair(js));
  const result=run(bin,argv,{PATH:''});
  assert.equal(success(result,js),'');
  assert.equal(result.stderr,'');
  return artifacts(js);
};
function imports(file) {
  const ast=ts.createSourceFile(file,read(file),ts.ScriptTarget.ES2024);
  assert.deepEqual(ast.parseDiagnostics,[]);
  const bindings=[];
  for(const stmt of ast.statements.filter(ts.isImportDeclaration)) {
    const spec=stmt.moduleSpecifier.text;
    if (spec==='./scalar.mjs') {bindings.push(spec);continue;}
    for(const item of stmt.importClause.namedBindings.elements) {
      bindings.push([spec,(item.propertyName??item.name).text]);
    }
  }
  return bindings;
}

for(const fixture of ['host_callbacks-host','host_callbacks-wasm32','other']) {
  const source=input(fixture);
  const second=fixture==='other';
  const names=['mount',second?'key':'handle'];
  for(const compact of [false,true]) {
    const id=fixture+'-'+compact;
    const folder=join(dir,id);
    mkdirSync(folder);
    const request=save(join(folder,'bindings.json'),{...callbacks,readable_locals:compact,compact_locals:compact});
    const api=second?otherUnit:unit;
    const emitter=join(build,compact?'control':'strict','scalar-unit-emit');
    const entry=report.programs[id]={input:hash(source),request:hash(request)};
    const outputs={};
    const views={};
    const traces={};
    for (const side of ['reference','direct','shared']) {
      const path=join(folder,side);
      mkdirSync(path);
      const js=outputs[side]=join(path,'host-callbacks.mjs');
      if(side==='reference') {
        copyFileSync(join(work,'runtime/scalar.mjs'),join(path,'scalar.mjs'));
        entry.reference=invoke(reference,[source,js,request],js);
      } else if(side==='shared') {
        entry.shared=invoke(shared,[source,js,request,...flags],js);
      } else {
        entry.direct=invoke(emitter,['llbc',source,api,js,...flags],js);
      }
      const order=Object.values(callbacks.imports);
      if(second) order.reverse(); // The second application registers the timer first.
      assert.deepEqual(imports(js),[...order,...(side==='reference'?['./scalar.mjs']:[])]);
      // Run the pinned verifier in its own process against untouched files.
      copyFileSync(join(work,'legacy-verifier',platform),join(path,platform));
      if (!second) {
        success(run(process.execPath,['--input-type=module','-e',original,js]),id+' '+side+' reference checks');
      }
      const probe=join(path,'probe');
      mkdirSync(probe);
      const scoped=join(probe,'module.mjs');
      copyFileSync(js,scoped);
      if(side==='reference') copyFileSync(join(path,'scalar.mjs'),join(probe,'scalar.mjs'));
      copyFileSync(new URL('./'+platform,import.meta.url),join(probe,platform));
      const module=await moduleAt(scoped),host=await moduleAt(join(probe,platform));
      if(second) other(module,host);
      else traces[side]=trace(module,host,native,side!=='reference');
      views[side]=await types.surface(js,names);
    }
    matchPair(outputs.shared,outputs.direct);
    for(const side of ['direct','shared']) {
      types.compare(views.reference,views[side],Object.fromEntries(names.map(n=>[n,n])));
      assert.deepEqual(traces[side],traces.reference);
    }
    if(!second) entry.trace=hash(save(join(folder,'trace.json'),traces.reference));
    assert.equal(hash(source),entry.input);
    assert.equal(hash(request),entry.request);
  }
  assert.notEqual(report.programs[fixture+'-true'].shared[0].sha256,report.programs[fixture+'-false'].shared[0].sha256);
}
types.check();
report.native=hash(save(join(dir,'native.txt'),native.join('\n')+'\n'));
report.controls=controls({dir,build,shared,policy,flags,unit,input});
assert.equal(hash(policy),report.policy);
save(join(dir,'report.json'),report);
console.log('Named callbacks',Object.keys(report.programs),native.length,'native steps',Object.keys(report.controls).length,'controls');
