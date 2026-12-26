import assert from 'node:assert/strict';
import {test} from 'node:test';
import {omitUnreferencedCallbacks} from './aeneas_private_callbacks.mjs';

const roots = ['start','action'];
function source() {
  const path = (name,parent=null)=>({Untagged:{parent,elem:{Ident:[name,0]}}});
  const f = (id,name,callback=false)=>({
    def_id:id, src:'Normal',
    item_meta:{is_local:true, name:path(name,path('library')),
      attr_info:{public:id===0,exported:false,rename:null}},
    signature:{inputs:callback?[{Untagged:{FnPtr:{regions:[{index:0}]}}}]:[]},
    body:{Structured:{statements:[]}},
  });
  const functions=[f(0,'start'),f(1,'action'),null,f(3,'deferred',true),f(4,'opaque',true)];
  functions[0].body.Structured.statements.push({Call:{Regular:{kind:{Fun:1}}}});
  functions[3].body.Structured.statements.push({Call:{Regular:{kind:{Fun:4}}}});
  functions[4].body={Extern:{}};
  const present=functions.filter(Boolean);
  const names=present.map(d=>({key:{Fun:d.def_id},value:path(d.item_meta.name.Untagged.elem.Ident[0])}));
  return {charon_version:'0.1.343',has_errors:false,translated:{
    crate_name:'library',preset:'Aeneas',entry_point:null,fun_decls:functions.map(d=>d ? {Ok:d} : {Err:{reason:'NotUsed',name:path('unused')}}),
    short_names:names,
    ordered_decls:[4,3,1,0].map(NonRec=>({Fun:{NonRec}})),
  }};
}

test('only disconnected private higher-ranked signatures leave the ordered view',()=>{
  const a=source(), b=structuredClone(a);
  assert.deepEqual(omitUnreferencedCallbacks(a,b,roots),[3,4]);
  assert.deepEqual(a,source());
  const expected=source();
  expected.translated.ordered_decls.splice(0,2);
  assert.deepEqual(b,expected);
  assert.throws(()=>omitUnreferencedCallbacks(a,b,roots),/missing private callback/);
});

test('proof selection requires exact names, no alias to the original and distinct retained roots',()=>{
  const a=source();
  assert.throws(()=>omitUnreferencedCallbacks(a,a,roots),/independent projection/);
  for(const [names,why] of [[['start','start'],/duplicate root/],[['deferred'],/selected private/],
      [['absent'],/missing selected/]]) {
    assert.throws(()=>omitUnreferencedCallbacks(a,structuredClone(a),names),why);
  }
  const b=structuredClone(a);
  [b.translated.fun_decls[0].Ok.item_meta.name,b.translated.fun_decls[1].Ok.item_meta.name]=
    [b.translated.fun_decls[1].Ok.item_meta.name,b.translated.fun_decls[0].Ok.item_meta.name];
  assert.throws(()=>omitUnreferencedCallbacks(a,b,roots),/changed selected root slots/);
});

test('a retained edge in either document prevents omission before any edit',()=>{
  for(const which of [0,1]) for(const edge of [
    {Regular:{kind:{Fun:3}}}, {unknown:'4'}, {'3':true}, {id:4,statements:[],span:{}},
    {col:12,line:3}, {callee:[{FnDef:4}]},
  ]){
    const docs=[source(),source()];
    docs[which].translated.fun_decls[1].Ok.body.Structured.statements.push(edge);
    const expected=structuredClone(docs);
    assert.throws(()=>omitUnreferencedCallbacks(...docs,roots),/possible reference/);
    assert.deepEqual(docs,expected);
  }
});

test('non-function tables, missing or duplicate slots and order, stale bodies and foreign declarations fail closed',()=>{
  for(const change of [
    d=>d.globals=[{Fun:3}], d=>d.entry_point=4,
    d=>d.fun_decls[1].Ok.def_id=3,
    d=>d.ordered_decls.shift(),d=>d.ordered_decls.push(d.ordered_decls[0]),
    d=>d.ordered_decls.pop(),d=>d.ordered_decls[0]={Fun:{Rec:[4]}},
    d=>d.short_names.push(d.short_names.at(-1)),d=>d.short_names.pop(),
    d=>d.fun_decls[4].Ok.body={External:{}},d=>d.fun_decls[4].Ok.item_meta.name.Untagged.elem.Ident[1]++,
  ]){
    const a=source(), b=source();
    change(b.translated);
    const before=structuredClone(b);
    assert.throws(()=>omitUnreferencedCallbacks(a,b,roots),assert.AssertionError);
    assert.deepEqual(b,before);
  }
  for(const change of [
    f=>f.item_meta.attr_info.public=true, f=>f.item_meta.attr_info.exported=true,
    f=>f.item_meta.attr_info.rename='renamed', f=>f.item_meta.is_local=false,
    f=>f.signature.inputs[0].Untagged.FnPtr.regions=[], f=>f.src='Trait',
  ]) {
    const a=source();
    change(a.translated.fun_decls[4].Ok);
    const b=structuredClone(a);
    assert.deepEqual(omitUnreferencedCallbacks(a,b,roots),[3]);
    assert.deepEqual(b.translated.ordered_decls.map(g=>g.Fun.NonRec),[4,1,0]);
  }
});

test('wrong input provenance or an error-bearing extraction cannot authorize a projection',()=>{
  for(const change of [d=>d.charon_version='0', d=>d.has_errors=true,
    d=>d.translated.preset='other', d=>d.translated.crate_name='other']) {
    const b=source();
    change(b);
    assert.throws(()=>omitUnreferencedCallbacks(source(),b,roots),assert.AssertionError);
  }
});
