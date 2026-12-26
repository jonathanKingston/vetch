import { llbcDecls, llbcPath } from '../llbc.mjs';
import assert from 'node:assert/strict';
import {absent, load, pair, read, refusal, run, save} from './checks.mjs';
import {roots, usage} from './cases.mjs';

export const unitUsage = 'usage: scalar-unit-emit llbc|aeneas INPUT MANIFEST.json OUTPUT.mjs [--host-bindings BINDINGS.json [--wire-views [--external-views]]] or scalar-unit-emit aeneas INPUT MANIFEST.json OUTPUT.mjs --host-bindings BINDINGS.json --host-optional-text|--hosted-values|--static-text-host or scalar-unit-emit llbc INPUT MANIFEST.json OUTPUT.mjs --owned-payloads or scalar-unit-emit aeneas INPUT MANIFEST.json OUTPUT.mjs --live-products|--mixed-products|--fresh-vectors|--fresh-records|--word-methods|--signed-remainder|--text-values|--vector-module|--record-module|--live-vector-reads|--mixed-vector-reads|--mixed-result-reads|--mixed-text-reads|--live-f64-reads|--live-front-removal|--live-vector-updates|--mixed-vector-updates|--mixed-borrowed-writes|--signed-casts|--generic-module|--signed-copy-records|--word-bits|--fixed-decisions32|--byte-controls32|--byte-controls64|--checked-words|--enum-results|--option-values|--option-inputs|--owned-projections|--live-scalar-dispatch|--live-boolean-map|--live-copy|--live-indexed-edits|--live-record-updates|--live-pair-updates|--record-options|--option-results|--result-inputs|--scalar-results|--tagged-results|--result-module|--payload-outputs|--nested-payload-outputs|--nested-payload-reads|--payload-module|--payload-records|--payload-reads|--payload-maps|--payload-pairs|--text-results or scalar-unit-emit aeneas INPUT MANIFEST.json OUTPUT.mjs --bounded-byte-slices32|--bounded-byte-slices64 [--reuse-byte-guards]';

export async function checkInvalid({counter,host,combined,projected,policy,prod,reference,unit,config,old,direct,bridge,
  invoke,path,types,unknown,unused,report}) {
  const invalid = path('bridge/invalid.mjs');
  invoke('invalid-default',reference,[counter,invalid,projected,'--wire-views'],[invalid],
    'usage: llbc-emit-js INPUT.llbc OUTPUT.mjs BINDINGS.json');
  bridge('no-external',counter,projected,usage,['--external-views']);
  direct('misordered',host,roots.host,{flags:['--external-views','--wire-views'],reason:unitUsage});
  for (const [id,flags] of [
    ['mixed-owned-host',['--owned-payloads','--host-bindings',policy]],
    ['mixed-host-owned',['--host-bindings',policy,'--wire-views','--external-views','--owned-payloads']],
    ['repeated-owned',['--owned-payloads','--owned-payloads']],
  ]) direct(id,host,roots.host,{flags,reason:unitUsage});
  const owned = path('direct/owned-wrong-frontend.mjs');
  invoke('direct/owned-wrong-frontend',unit,['aeneas',host,policy,owned,'--owned-payloads'],[owned],unitUsage);
  for (const width of [32,64]) {
    direct('bounded-byte-slices-llbc-'+width,host,roots.host,{flags:['--bounded-byte-slices'+width],reason:unitUsage});
  }
  for (const mode of ['host-optional-text','hosted-values','static-text-host']) {
    const flag='--'+mode;
    direct(mode+'-llbc',host,roots.host,{flags:['--host-bindings',policy,flag],reason:unitUsage});
    for (const [label,flags] of [['alone',[flag]],['repeated',['--host-bindings',policy,flag,flag]]]) {
      const id=mode+'-'+label,output=path('direct/'+id+'.mjs');
      invoke('direct/'+id,unit,['aeneas',host,policy,output,...flags],[output],unitUsage);
    }
  }
  for (const mode of ['generic-module','word-methods','fixed-decisions32','byte-controls32','byte-controls64','owned-projections','live-scalar-dispatch','live-boolean-map','live-copy','live-indexed-edits','vector-module','tagged-results','result-module','payload-outputs','nested-payload-outputs','nested-payload-reads','payload-module','payload-reads','payload-maps','payload-pairs','mixed-result-reads','mixed-text-reads']) {
    const flag='--'+mode;
    direct(mode+'-llbc',host,roots.host,{flags:[flag],reason:unitUsage});
    for (const [label,flags] of [['repeated',[flag,flag]],['mixed',[flag,'--option-inputs']],
      ['host',['--host-bindings',policy,flag]]]) {
      const id=mode+'-'+label,output=path('direct/'+id+'.mjs');
      invoke('direct/'+id,unit,['aeneas',host,policy,output,...flags],[output],unitUsage);
    }
  }
  direct('option-inputs-llbc',host,roots.host,{flags:['--option-inputs'],reason:unitUsage});
  direct('enum-results-llbc',host,roots.host,{flags:['--enum-results'],reason:unitUsage});
  direct('scalar-results-llbc',host,roots.host,{flags:['--scalar-results'],reason:unitUsage});
  direct('mixed-products-llbc',host,roots.host,{flags:['--mixed-products'],reason:unitUsage});
  direct('checked-words-llbc',host,roots.host,{flags:['--checked-words'],reason:unitUsage});
  direct('text-values-llbc',host,roots.host,{flags:['--text-values'],reason:unitUsage});
  direct('signed-remainder-llbc',host,roots.host,{flags:['--signed-remainder'],reason:unitUsage});
  direct('fresh-records-llbc',host,roots.host,{flags:['--fresh-records'],reason:unitUsage});
  direct('fresh-wrong-frontend',host,roots.host,{flags:['--fresh-vectors'],reason:unitUsage});
  direct('live-wrong-frontend',host,roots.host,{flags:['--live-products'],reason:unitUsage});
  for (const [id,flags] of [
    ['option-inputs-mixed',['--option-inputs','--checked-words']],
    ['option-inputs-host',['--host-bindings',policy,'--option-inputs']],
    ['option-inputs-repeated',['--option-inputs','--option-inputs']],
    ['enum-results-mixed',['--enum-results','--checked-words']],
    ['enum-results-host',['--host-bindings',policy,'--enum-results']],
    ['enum-results-repeated',['--enum-results','--enum-results']],
    ['scalar-results-mixed',['--scalar-results','--checked-words']],
    ['scalar-results-host',['--host-bindings',policy,'--scalar-results']],
    ['scalar-results-repeated',['--scalar-results','--scalar-results']],
    ['mixed-repeated',['--mixed-products','--mixed-products']],
    ['mixed-product-host',['--mixed-products','--host-bindings',policy]],
    ['mixed-product-edit',['--mixed-products','--live-record-updates']],
    ['checked-words-mixed',['--checked-words','--word-bits']],
    ['checked-words-host',['--checked-words','--host-bindings',policy]],
    ['text-values-host',['--text-values','--host-bindings',policy]],
    ['host-text-values',['--host-bindings',policy,'--text-values']],
    ['text-values-fresh',['--text-values','--fresh-vectors']],
    ['text-values-live',['--live-products','--text-values']],
    ['text-values-twice',['--text-values','--text-values']],
    ['fresh-host',['--fresh-vectors','--host-bindings',policy]],
    ['host-fresh',['--host-bindings',policy,'--fresh-vectors']],
    ['fresh-live',['--fresh-vectors','--live-products']],
    ['repeated-fresh',['--fresh-vectors','--fresh-vectors']],
    ['live-host',['--live-products','--host-bindings',policy]],
    ['host-live',['--host-bindings',policy,'--live-products']],
    ['live-owned',['--live-products','--owned-payloads']],
    ['repeated-live',['--live-products','--live-products']],
  ]) {
    const output = path('direct/'+id+'.mjs');
    invoke('direct/'+id,unit,['aeneas',host,policy,output,...flags],[output],unitUsage);
  }
  bridge('no-implicit-owned',counter,projected,usage,['--owned-payloads']);
  direct('no-authority',host,roots.host,{reason:'scalar Core refuses generic calls'});
  direct('untyped',host,roots.host,{flags:['--host-bindings',combined],reason:'missing authorized host signatures'});
  direct('wire',host,roots.host,{flags:['--host-bindings',policy,'--wire-views'],
    reason:'static-text imports require primitive LLBC lowering'});

  // Pin differences rather than laundering a partial legacy module into the
  // expected interface. A valid root cannot mask an unresolved second root.
  const partial = config('partial',{export_only:['update_count','missing']});
  await types.surface(old('partial',counter,partial),['update_count']);
  bridge('partial',counter,partial,'missing public selection');
  direct('partial',counter,['update_count','missing'],{reason:'LLBC root must resolve uniquely'});
  report.gaps.push('legacy silently drops unknown selections');
  const invalidName = 'invalid or duplicate JS export';
  const selection = 'empty or duplicate export_only selection';
  for (const [id,value,reason] of [
    ['array',[],'expected bindings object'],
    ['empty',{export_only:[]},selection],
    ['repeated',{export_only:['update_count','update_count']},selection],
    ['unknown',{exports:{not_here:'update'}},unused],
    ['excluded',{export_only:['update_count'],exports:{update_mut:'rename'}},unused],
    ['duplicate',{exports:{update_count:'update_mut'}},invalidName],
    ['invalid',{exports:{update_count:'x-y'}},invalidName],
    ['duplicate-key','{"exports":{"update_count":"a","update_count":"b"}}',
      'shared bindings JSON: duplicate binding symbol at line 1 column 50'],
    ['null-selection','{"export_only":null}','shared bindings JSON: invalid type: null, expected a sequence at line 1 column 19'],
    ['mistyped','{"compact_locals":"true"}','shared bindings JSON: invalid type: string "true", expected a boolean at line 1 column 24'],
    ['typo','{"compact_local":true}',unknown('compact_local',1,16)],
    ['broken','{','shared bindings JSON: EOF while parsing an object at line 1 column 1'],
  ]) bridge(id,counter,config(id,value),reason);
  old('duplicate',counter,path('manifests/duplicate.json'),'duplicate JS export "update_mut"');
  old('invalid',counter,path('manifests/invalid.json'),'unsupported identifier: "x-y"');
  old('empty',counter,path('manifests/empty.json'),'module has no supported public functions');
  old('broken',counter,path('manifests/broken.json'),'bindings JSON: EOF while parsing an object at line 1 column 1');
  direct('duplicate',counter,roots.counter,{rename:{update_count:'update_mut'},reason:'DuplicateExport("update_mut")'});
  direct('invalid',counter,roots.counter,{rename:{update_count:'x-y'},reason:'Construction(InvalidName("x-y"))'});
  direct('repeated',counter,['update_count','update_count'],{reason:'duplicate/empty selected root'});
  invoke('wrong-index',unit,['llbc',counter,config('outside',{roots:['update_count'],exports:[{name:'update',function:1}],
    boundary:'checked_rust_scalars'}),invalid],[invalid],'export must refer to a selected root');
  const malformed = save(path('malformed.llbc'),'{');
  const badSource = 'LLBC JSON: EOF while parsing an object at line 1 column 1';
  old('malformed',malformed,projected,badSource);
  bridge('malformed',malformed,projected,badSource);
  direct('malformed',malformed,roots.counter,{reason:badSource});
  for (const [id,change,reason] of [
    ['wrong-version',d=>d.charon_version='other','unexpected Charon format'],
    ['errored',d=>d.has_errors=true,'unexpected Charon format'],
    ['target-absent',d=>d.translated.target_information=[],'shared LLBC requires exactly one explicit target'],
    ['target-duplicate',d=>d.translated.target_information.push(d.translated.target_information[0]),
      'shared LLBC requires exactly one explicit target'],
    ['target-size',d=>d.translated.target_information[0].value.target_pointer_size=2,
      'shared LLBC supports only 4/8-byte target pointers'],
  ]) {
    const doc = load(counter);
    change(doc);
    const source = save(path(id+'.llbc'),doc);
    bridge(id,source,projected,reason);
    direct(id,source,roots.counter,{reason});
    if (id==='wrong-version') old(id,source,projected,'expected Charon 0.1.343 with the Aeneas LLBC preset');
  }
  for (const [id,change,reason] of [
    ['renamed-private',d=>d.item_meta.attr_info.public=false,unused],
    ['identity',d=>d.def_id++,'inconsistent LLBC function identity'],
    ['owner',d=>llbcPath(d.item_meta.name)[0].Ident[0]='other','invalid public root identity'],
    ['ambiguous',d=>llbcPath(d.item_meta.name)[1].Ident[0]='update_mut','ambiguous public root'],
  ]) {
    const doc = load(counter);
    change(llbcDecls(doc.translated.fun_decls).find(d=>d?.item_meta.name.Untagged.elem.Ident?.[0]==='update_count'));
    bridge(id,save(path(id+'.llbc'),doc),projected,reason);
  }

  const second = path('bridge/second.mjs');
  function batch(id, reason, bindings=combined, authority=policy, source=host) {
    const flags = authority ? ['--host-bindings',authority] : [];
    invoke(id,prod,['--shared',counter,invalid,bindings,'--with',source,second,...flags],[invalid,second],reason);
  }
  const mismatch = 'production imports disagree with static-text authority';
  const unapproved = 'unapproved static-text import table or source crate';
  batch('missing-authority','explicit checked host authority required',combined,null);
  batch('unsigned-authority',mismatch,combined,combined);
  bridge('unused-capabilities',host,config('unused-capabilities',{
    imports:load(combined).imports,export_only:['panic_if_requested'],
  }),unused,['--host-bindings',policy]);
  bridge('unused-policy',counter,projected,unused,['--host-bindings',policy]);
  bridge('unused-imports',counter,combined,unused);
  for (const [id,change] of [
    ['module',b=>b.imports.format_count[0]='./other.mjs'],
    ['alias',b=>b.imports.format_count[1]='setElementText'],
    ['missing',b=>delete b.imports.format_count],
    ['extra',b=>b.imports.extra=['./other.mjs','extra']],
  ]) {
    const bindings = load(combined);
    change(bindings);
    batch('import-'+id,mismatch,config('import-'+id,bindings));
  }
  const signature = load(policy);
  signature.host_signatures.format_count[0]=['bool'];
  batch('wrong-signature',unapproved,combined,config('wrong-signature',signature));
  batch('duplicate-policy',unapproved,combined,config('duplicate-policy',read(policy).replace('{','{"imports":{},')));
  for (const [id,change,reason] of [
    ['symbol',d=>d.body.Extern.symbol='other','static-text host declaration identity mismatch'],
    ['unsafe',d=>d.signature.is_unsafe=true,'host requires safe nonvariadic Rust signature'],
    ['borrow',d=>d.signature.output.Untagged.Ref[0]={Body:0},"static text requires an immutable builtin &'static str result"],
  ]) {
    const doc = load(host);
    change(llbcDecls(doc.translated.fun_decls).find(d=>d?.body?.Extern?.symbol==='format_count'));
    batch(id,reason,combined,policy,save(path(id+'.llbc'),doc));
  }

  // Force a late write conflict after the first module was created. This is
  // a filesystem control only and never counts as a compiler rejection.
  const collision = save(path('preexisting.mjs'),'preserve');
  const remaining = [...pair(invalid),pair(collision)[1]];
  absent(remaining);
  const result = run(prod,['--shared',counter,invalid,combined,'--with',host,collision,'--host-bindings',policy]);
  refusal(result,'output collision','LLBC emission failed: '+collision+': File exists (os error 17)',remaining);
  assert.equal(read(collision),'preserve');
}
