// Keep parser admission independent from the direct, explicit-unit oracle.
import { llbcDecls, llbcPath } from '../llbc.mjs';
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join} from 'node:path';
import {absent,artifacts,load,matchPair,moduleAt,pair,refusal,root,run,save,success} from '../cli_parity/checks.mjs';

export async function publicRoots({shared,dir,work,inputs,files}) {
  const folder=join(dir,'public-roots');
  mkdirSync(folder);
  const input=join(work,'extra/public_roots.llbc'), policy=join(root,'bindings.json');
  const js=join(folder,'functions.mjs');
  const compile=(src,dest,config=policy,flags=[])=>run(shared,[src,dest,config,...flags],{PATH:''});
  assert.equal(success(compile(input,js),'inline public paths'),'');
  const api=await moduleAt(js);
  assert.deepEqual(Object.keys(api),['bump','twice']);
  for (const n of [0,1,2147483647,2147483648,4294967294,4294967295]) {
    for (const [f,expected] of [[api.bump,n+1],[api.twice,n+n]]) {
      if (expected>4294967295) assert.throws(()=>f(n),/^Error: Rust panic$/);
      else assert.equal(f(n),expected);
    }
  }
  const rejected=[];
  function reject(label,source,mutate,config,flags,diagnostic='missing public module or same-name re-export evidence') {
    const changed=structuredClone(source);
    mutate(changed.translated);
    assert.notDeepEqual(changed,source,label);
    const f=save(join(folder,label+'.llbc'),JSON.stringify(changed));
    const out=join(folder,label+'.mjs');
    absent(pair(out));
    refusal(compile(f,out,config,flags),label,'LLBC emission failed: '+diagnostic,pair(out));
    rejected.push(label);
  }
  for (const [name,reachable] of [['hidden',false],['renamed',true]]) {
    const source=join(work,'extra/roots_'+name+'.llbc');
    const [target]=llbcDecls(load(source).translated.fun_decls).filter(d=>
      d?.item_meta.name.Untagged.elem.Ident?.[0]==='twice');
    assert.equal(target.item_meta.attr_info.public,true);
    assert.equal(target.item_meta.attr_info.exported,reachable);
    const dest=join(folder,'source-'+name+'.mjs');
    refusal(compile(source,dest),name,
      'LLBC emission failed: missing public module or same-name re-export evidence',pair(dest));
    rejected.push('source-'+name);
  }
  const inline=load(input);
  const twice=t=>llbcDecls(t.fun_decls).find(d=>d?.item_meta.name.Untagged.elem.Ident?.[0]==='twice');
  const edit=(t,from,to)=>{ t.files[0].contents=t.files[0].contents.replace(from,to); };
  // This use follows both definitions, so changing its path preserves their spans.
  for (const [label,path] of [['self','self::operations::twice'],['crate','crate::operations::{twice}']]) {
    const changed=structuredClone(inline);
    edit(changed.translated,'pub use operations::twice;',`pub use ${path};`);
    assert.notDeepEqual(changed,inline,label);
    const f=save(join(folder,label+'.llbc'),JSON.stringify(changed));
    const out=join(folder,label+'.mjs');
    assert.equal(success(compile(f,out),label),'');
    matchPair(out,js);
  }
  for (const [label,mutate] of [
    ['hidden',t=>edit(t,'pub use operations::twice;','')],
    ['renamed',t=>edit(t,'pub use operations::twice;','pub use operations::twice as other;')],
    ['self-renamed',t=>edit(t,'pub use operations::twice;','pub use self::operations::twice as other;')],
    ['crate-glob',t=>edit(t,'pub use operations::twice;','pub use crate::operations::*;')],
    ['crate-conditional',t=>edit(t,'pub use operations::','#[cfg(any())] pub use crate::operations::')],
    ['double-prefix',t=>edit(t,'pub use operations::','pub use self::crate::operations::')],
    ['conditional',t=>edit(t,'pub use','#[cfg(any())] pub use')],
    ['comment',t=>edit(t,'pub use','// pub use')],
    ['not-exported',t=>{ twice(t).item_meta.attr_info.exported=false; }],
    ['missing-exported',t=>{ delete twice(t).item_meta.attr_info.exported; }],
    ['wrong-crate',t=>{ t.files[0].crate_name='foreign'; }],
    ['no-source',t=>{ t.files[0].contents=null; }],
    ['wrong-span',t=>{ twice(t).item_meta.span.Untagged.data.beg.col++; }],
    ['generated',t=>{ twice(t).item_meta.span.Untagged.generated_from_span={}; }],
    ['body-mismatch',t=>edit(t,'x + x','x + 1')],
    ['wrong-index',t=>{ t.short_names.find(r=>r.key.Fun===twice(t).def_id).value.Untagged.elem.Ident[0]='foreign'; }],
    ['duplicate-index',t=>t.short_names.push(t.short_names.find(r=>r.key.Fun===twice(t).def_id))],
    ['duplicate-file',t=>t.files.push(t.files[0])],
  ]) reject(label,inline,mutate,policy,[]);

  reject('ambiguous',inline,t=>{ llbcPath(twice(t).item_meta.name)[2].Ident[0]='bump'; },
    policy,[],'ambiguous public root');
  reject('disambiguator',inline,t=>{ llbcPath(twice(t).item_meta.name)[1].Ident[1]=1; },
    policy,[],'expected crate-level public root');
  const fixture=load(join(inputs,'todo_json_fixture.llbc'));
  const flags=['--host-bindings',join(dir,'requests/no-hosts.json'),'--wire-views','--external-views'];
  for (const [label,mutate] of [
    ['hidden-module',t=>edit(t,'pub mod todo;','mod todo;')],
    ['stale-path',t=>edit(t,'../src/todo.rs','../src/other.rs')],
    ['incomplete-group',t=>edit(t,'{decode, encode}','{decode}')],
    ['alias-group',t=>edit(t,'{decode, encode}','{decode, encode as renamed}')],
  ]) reject(label,fixture,mutate,join(root,'todo-bindings.json'),flags);

  const json={};
  for (const [name,{before,after}] of Object.entries(files)) {
    if (!/^todo_json_fixture(?:-[0-3])?$/.test(name)) continue;
    for (const module of [before,after]) {
      const test=join(work,'reference/tools/todo_json.mjs');
      success(run(process.execPath,[test,module]),'production JSON '+name);
    }
    json[name]=artifacts(after);
  }
  assert.equal(Object.keys(json).length,5);
  return {inline:artifacts(js),rejected,json};
}
