// Aeneas cannot translate Pattern::Searcher<'a>. Monomorphize only the
// already-authorized &str instances. Keep the pattern's own lifetime, even
// though the method result may borrow only the receiver.
import { llbcDecls, llbcPath } from './llbc.mjs';
import assert from 'node:assert/strict';
import { isDeepStrictEqual } from 'node:util';

function walk(node, visit) {
  if (!node || typeof node !== 'object') return;
  visit(node);
  for (const value of Object.values(node)) walk(value, visit);
}

const tables = { Fun:'fun_decls', Type:'type_decls', TraitDecl:'trait_decls',
  TraitImpl:'trait_impls', Global:'global_decls' };
function entry(doc, group) {
  const [[tag,{NonRec:id}]] = Object.entries(group);
  assert(Number.isSafeInteger(id) && Object.keys(group).length === 1,'expected nonrecursive declarations');
  const decl = doc[tables[tag]][id].Ok;
  assert.equal(decl.def_id,id);
  return {tag,id,decl};
}
function retainLive(doc) {
  // Only foreign pattern machinery can leave the *ordered* view. Preserve
  // all tables, IDs, program definitions, host declarations and other traits.
  const removed = Object.fromEntries(Object.keys(tables).map(tag=>[tag,new Set()]));
  const live = doc.ordered_decls.filter(group=>{
    const {tag,id,decl} = entry(doc,group);
    const parts = llbcPath(decl.item_meta.name).slice(0,3);
    if (!isDeepStrictEqual(parts,['core','str','pattern'].map(s=>({Ident:[s,0]})))) return true;
    assert.equal(decl.item_meta.is_local,false);
    assert.equal(decl.item_meta.opacity,'Foreign');
    assert.notEqual(tag,'Global');
    if (tag === 'Fun') assert.equal(decl.body,'Opaque');
    removed[tag].add(id);
    return false;
  });
  for (const group of live) {
    const {decl} = entry(doc,group);
    walk(decl, node=>{
      assert(!removed.Fun.has(node.Fun) && !removed.Type.has(node.Adt?.id) &&
        !removed.TraitDecl.has(node.trait_decl_ref?.id) &&
        !removed.TraitDecl.has(node.impl_trait?.id) &&
        !removed.TraitImpl.has(node.TraitImpl?.id),'retained reference to pattern machinery');
    });
  }
  doc.ordered_decls = live;
}

export function specializePatterns(doc, authority) {
  const methods = new Map();
  for (const id of Object.values(authority.roles)) {
    const decl = doc.fun_decls[id].Ok;
    assert.equal(decl.def_id,id);
    assert.equal(decl.body,'Opaque');
    const params = decl.generics;
    const index = params.regions.length;
    const args = decl.signature.inputs;
    assert.deepEqual(args[1],{Untagged:{TypeVar:{Free:0}}});
    const view = structuredClone(args[0]);
    const ref = view.Untagged.Ref;
    assert.equal(ref[1].Untagged.Adt.builtin,'Str');
    assert.equal(ref[2],'Shared');
    ref[0].Var.Free = index;
    args[1] = view;
    params.regions.push({...params.regions[0],index,variance:'Covariant'});
    params.types = [];
    params.trait_clauses = [];
    methods.set(id,index);
  }
  const pending = [...authority.sites];
  const counts = {};
  for (const group of doc.ordered_decls) {
    const {tag,id:owner,decl} = entry(doc,group);
    if (tag !== 'Fun') continue;
    walk(decl.body,node=>{
      const call = node.Call?.call?.func?.Regular;
      const id = call?.kind?.Fun;
      if (!methods.has(id)) return;
      const i = pending.findIndex(site=>site.owner===owner && isDeepStrictEqual(site.call,call));
      assert(i>=0,'unwitnessed pattern instance');
      pending.splice(i,1);
      const args = call.generics;
      assert.equal(args.regions.length,methods.get(id));
      assert.equal(args.types.length,1);
      args.regions.push(args.types[0].Untagged.Ref[0]);
      args.types = [];
      args.trait_refs = [];
      counts[id] = (counts[id]??0) + 1;
    });
  }
  assert.equal(pending.length,0,'missing checked pattern call');
  assert.equal(Object.keys(counts).length,methods.size);
  retainLive(doc);
  return counts;
}

// Look up the promoted text rather than interpreting unescaped printer output
// as Lean syntax. The isolated printer already handles the two markup globals.
export function repairLiterals(raw, original) {
  const values = new Set(llbcDecls(original.translated.global_decls).map(g=>g?.value?.Untagged?.kind?.Str));
  const literals = new Map();
  for (const value of values) {
    if (!value || value.includes('\n') && value.length > 1) continue;
    const literal = JSON.stringify(value);
    if (value.includes('"')) literals.set(literal.replaceAll('\\"','"'),literal);
    if (value.length===1 && value.charCodeAt(0)<32) {
      const code = value.charCodeAt(0);
      const printed = [8,9,10,13].includes(code) ? literal : '"\\'+String(code).padStart(3,'0')+'"';
      literals.set(printed,'"\\x'+code.toString(16).padStart(2,'0')+'"');
    }
  }
  const used = new Set();
  const result = raw.replace(/(\btoStr\s+)("[^\n]*?")(?=\))/g, (match,head,printed)=>{
    if (!literals.has(printed)) return match;
    used.add(printed);
    return head+literals.get(printed);
  });
  assert.deepEqual(used,new Set(literals.keys()),'unmatched promoted escape');
  return result;
}
