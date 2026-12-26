// Shared staging for the two closed vector-read suites. Every selection
// must survive independent packaged emission, repeat emission and strict TS.
import { llbcDecls } from '../llbc.mjs';
import assert from 'node:assert/strict';
import {copyFileSync,mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {absent,artifacts,Contracts,hash,load,matchPair,moduleAt,pair,refusal,run,save,success}
  from '../cli_parity/checks.mjs';

export const flow='word vector move, borrow or result mismatch';
export const receiver='expected a closed word vector receiver';
export const cleanup='word vector release or unwind mismatch';
export const call='word vector call or instantiation mismatch';

export async function verifyReads({source,names,stable,history,mutations,modes,nativeRows,extra}) {
  const [bundle,work,build,out]=process.argv.slice(2).map(x=>resolve(x));
  const old=join(work,'target-reference/debug/llbc-emit-js');
  const app=join(build,'package/llbc-emit-js-reviewed');
  const direct=join(build,'package/llbc-emit-js-standalone');
  const profile=load(join(build,'package/package.json'));
  assert.equal(hash(app),profile.reviewed);
  assert.equal(hash(direct),profile.standalone);
  const file=name=>join(out,name);
  const options=['--edition=2024','-C','overflow-checks=on'];
  const report={source:hash(source),old:hash(old),candidate:hash(app),pairs:{},native:0,histories:0,cuts:0,refused:[]};
  const contracts=new Contracts(out);
  mkdirSync(out);
  copyFileSync(join(work,'inputs/scalar.mjs'),file('scalar.mjs'));
  success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native build');
  const rows=success(run(file('native'),[]),'native').trim().split('\n').map(JSON.parse);
  assert.equal(rows.length,nativeRows);
  for(const width of ['host','wasm32']) {
    const input=file(width+'.llbc');
    success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',
      '--dest-file='+input,'--','--crate-type=lib','--out-dir='+out,...options,
      ...(width==='host'?[]:['--target=wasm32-unknown-unknown']),source]),width);
    const digest=hash(input);
    for(const selection of ['all',...names]) {
      const selected=selection==='all'?names:[selection],id=width+'-'+selection;
      const config=save(file(id+'.json'),{owned_collections:true,...(selection==='all'?{}:{export_only:selected})});
      const js=s=>file(id+'-'+s+'.mjs');
      for(const [label,exe] of [['old',old],['shared',app],['standalone',direct],['repeat',app]]) {
        const dest=js(label);
        absent(pair(dest));
        const p=run(exe,[input,dest,config],{PATH:''});
        assert.equal(success(p,id+' '+label),'');
        assert.equal(p.stderr,'');
      }
      matchPair(js('repeat'),js('shared'));
      matchPair(js('standalone'),js('shared'));
      const before=await moduleAt(js('old')),after=await moduleAt(js('shared'));
      contracts.compare(await contracts.surface(js('old'),selected),await contracts.surface(js('shared'),selected),
        Object.fromEntries(selected.map(n=>[n,n])));
      for(const name of selected) {
        const count=stable(before,name,rows);
        assert.equal(stable(after,name,rows),count);
        report.native+=count;
        for(const mode of modes) {
          const ref=history(before,name,mode);
          assert.deepEqual(history(after,name,mode),ref);
          report.histories++;
          for(let cut=1;cut<=ref.trace.length;cut++) {
            assert.deepEqual(history(after,name,mode,cut),history(before,name,mode,cut));
            report.cuts++;
          }
        }
        if(extra)extra(name,width,before,after);
      }
      report.pairs[id]={input:digest,legacy:artifacts(js('old')),shared:artifacts(js('shared'))};
    }
    for(const [name,label,reason,change] of mutations) {
      const doc=load(input);
      const decl=llbcDecls(doc.translated.fun_decls).find(d=>d?.item_meta.is_local&&d.item_meta.name.Untagged.elem.Ident?.[0]===name);
      const initial=JSON.stringify(doc);
      change(decl,decl.body.Structured.body.statements.map(step=>step.kind));
      assert.notEqual(JSON.stringify(doc),initial,label);
      const id=width+'-bad-'+name+'-'+label;
      const js=file(id+'.mjs'),src=save(file(id+'.llbc'),doc);
      absent(pair(js));
      refusal(run(app,[src,js,file(width+'-'+name+'.json')],{PATH:''}),id,'LLBC emission failed: '+reason,pair(js));
      report.refused.push(id);
    }
    assert.equal(hash(input),digest);
  }
  contracts.check();
  return {report,file,out};
}
