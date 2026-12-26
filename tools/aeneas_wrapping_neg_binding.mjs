// The pinned Aeneas release emits wrapping_neg and checked_neg as an opaque stdlib item.
// Link only its exact declaration with an independent Charon identity and
// signature. User call sites, module names and all other items stay intact.
import { llbcDecls, llbcPath } from './llbc.mjs';
import assert from 'node:assert/strict';

const empty = {regions:[], types:[], const_generics:[], trait_clauses:[],
  outlives:[], trait_type_constraints:[]};

function optionI32(decls,ty) {
  const options = decls.filter(q => q?.item_meta.lang_item === 'Option');
  assert.equal(options.length,1);
  const [q] = options;
  const meta = q.item_meta;
  assert(Number.isSafeInteger(q.def_id) && decls[q.def_id] === q);
  assert.deepEqual(llbcPath(meta.name),[{Ident:['core',0]},{Ident:['option',0]},{Ident:['Option',0]}]);
  assert.deepEqual([q.src,meta.is_local,meta.is_extern,meta.has_errors,meta.opacity,meta.diagnostic_item],
    ['Normal',false,false,false,'Foreign','Option']);
  assert.deepEqual(q.generics,{...empty,types:[{index:0,name:'T',variance:'Covariant'}]});
  const variants=q.kind.Enum.map(({id,name,discriminant,fields}) => ({
    id,name,discriminant,fields:fields.map(({name,is_positional,ty})=>[name,is_positional,ty])
  }));
  assert.deepEqual(variants,[
    {id:0,name:'None',discriminant:{Signed:['Isize','0']},fields:[]},
    {id:1,name:'Some',discriminant:{Signed:['Isize','1']},fields:[['_0',true,{Untagged:{TypeVar:{Free:0}}}]]}
  ]);
  return {Untagged:{Adt:{id:q.def_id,builtin:null,
    generics:{regions:[],types:[ty],const_generics:[],trait_refs:[]}}}};
}

function authority(llbc, signed, operation) {
  assert.equal(llbc.charon_version, '0.1.343');
  assert.equal(llbc.has_errors, false);
  assert.equal(llbc.translated.preset, 'Aeneas');
  const decls = llbcDecls(llbc.translated.fun_decls);
  const key = signed ? 'Signed' : 'Unsigned';
  const ty = {Untagged:{Scalar:{Integer:{[key]:signed ? 'I32' : 'U32'}}}};
  const declarations = decls.filter(d => d && llbcPath(d.item_meta.name)[0]?.Ident?.[0] === 'core'
    && d.item_meta.name.Untagged.elem?.Ident?.[0] === operation
    && llbcPath(d.item_meta.name)[2]?.Impl?.Ty?.skip_binder?.Untagged?.Scalar?.Integer?.[key] === (signed ? 'I32' : 'U32'));
  assert.equal(declarations.length,1,'expected one primitive negation declaration');
  const [d] = declarations;
  assert(Number.isSafeInteger(d.def_id) && decls[d.def_id] === d);
  const meta = d.item_meta;
  assert.deepEqual(llbcPath(meta.name),[{Ident:['core',0]},{Ident:['num',0]},
    {Impl:{Ty:{params:empty,skip_binder:ty,kind:'InherentImplBlock'}}},{Ident:[operation,0]}]);
  assert.deepEqual([meta.is_local,meta.is_extern,meta.has_errors,meta.opacity,meta.attr_info.public,
    meta.attr_info.rename,meta.lang_item,meta.diagnostic_item],[false,false,false,'Foreign',true,null,null,null]);
  assert.equal(d.body,'Opaque');
  assert.deepEqual(d.src,{InherentImpl:{self_ty:ty}});
  assert.deepEqual(d.generics,empty);
  const output = operation === 'checked_neg' ? optionI32(llbcDecls(llbc.translated.type_decls),ty) : ty;
  assert.deepEqual(d.signature,{is_unsafe:false,abi:'Rust',is_variadic:false,inputs:[ty],output});
}

export function bindWrappingNeg(text, llbc) {
  return link(text,llbc,'wrapping_neg','AeneasWrappingNeg',[['I32','signedWord'],['U32','unsignedWord']]);
}

export function bindCheckedNeg(text, llbc) {
  return link(text,llbc,'checked_neg','AeneasCheckedNeg',[['I32','checkedWord']]);
}

// Link both modeled families from one untouched extraction. The second
// pass accepts the exact header produced by the first, never a user alias.
export function bindWordNegations(text,llbc) {
  const wrapped = bindWrappingNeg(text,llbc);
  return link(wrapped,llbc,'checked_neg','AeneasCheckedNeg',[['I32','checkedWord']],
    'public import AeneasWrappingNeg\n');
}

function link(text,llbc,op,provider,models,prior = '') {
  const header = '\npublic import Aeneas\n' + prior + '@[expose] public section\n';
  assert.equal(text.split(header).length,2);
  let linked = text, count = 0;
  for (const [width,model] of models) {
    const path = 'core.num.' + width + '.' + op;
    const attr = '@[rust_fun "core::num::{' + width.toLowerCase() + '}::' + op + '"]';
    if (!text.includes(attr) && !text.includes('axiom ' + path)) continue;
    authority(llbc,width === 'I32',op);
    const signature = path + ' : Std.' + width + ' → Result ' +
      (op === 'checked_neg' ? '(Option Std.I32)' : 'Std.' + width);
    const source = '\n' + attr + '\naxiom ' + signature + '\n';
    for (const token of [source,attr,'axiom ' + path]) assert.equal(text.split(token).length,2);
    linked = linked.replace(source,'\n' + attr + '\ndef ' + signature + ' := _root_.' + provider + '.' + model + '\n');
    count++;
  }
  assert(count > 0,'no canonical ' + op + ' declaration');
  return linked.replace(header,header.replace('@[expose]','public import ' + provider + '\n@[expose]'));
}
