import { llbcPath } from './llbc.mjs';
// Read the pinned Aeneas factory forms. The reader alone is insufficient.
// Reconstruct each term independently and require the Lean kernel to check
// its equation and the functional document before considering it evidence.
import assert from 'node:assert/strict';

function one(values) {
  assert.equal(values.length, 1, 'ambiguous factory source');
  return values[0];
}
const ident = s => {
  assert.match(s, /^[a-zA-Z_][a-zA-Z0-9_]*$/);
  return s;
};
function word(n) {
  assert(Number.isSafeInteger(n) && n >= 0 && n <= 0xffffffff);
  return n;
}
const qualified = s => 'Named.' + ident(s);

export function readSource(text, original, sites, roots) {
  assert.doesNotMatch(text, /\bsorry(?:Ax)?\b|\badmit\b/);
  const [constructor,accessor] = roots.map(ident);
  const local = id => {
    const f = original.translated.fun_decls[word(id)].Ok;
    assert.equal(f.def_id,id);
    assert.equal(llbcPath(f.item_meta.name).length,2);
    return ident(llbcPath(f.item_meta.name)[1].Ident[0]);
  };
  const blocks = text.split('\n\n').map(s => s.slice(s.indexOf(' -/\n')+4).replace(/\s+/g,' ').trim());
  const body = name => one(blocks.filter(s => s.startsWith('def '+ident(name)+' ')));
  const struct = name => one(blocks.filter(s => s.startsWith('structure '+ident(name)+' where ')));
  const init = body(constructor);
  const state = ident(init.match(/^def \w+ : Result (\w+) := do /)?.[1]);
  const schema = struct(state);
  const [,handles,token] = schema.match(/ (\w+) : alloc\.vec\.Vec (\w+)$/);
  const raw = ident(struct(token).match(/ where (\w+) : Std\.U32$/)?.[1]);
  const words = [...schema.matchAll(/ (\w+) : Std\.U32\b/g)].map(([,name]) => {
    const value = one([...init.matchAll(new RegExp('\\b'+ident(name)+' := (\\d+)#u32','g'))]);
    return [name,word(Number(value[1]))];
  });
  function slot(field) {
    const index = words.findIndex(([key]) => key === field);
    assert(index >= 0,'unknown callback state field');
    return index;
  }
  const roles = [];
  // A single checked forwarding call may precede the direct registrations.
  const helper = init.match(/:= do let \w+ ← (\w+) \{/)?.[1];
  const steps = sites.map(([target,factory],occurrence) => {
    const handler = local(target), host = local(factory);
    const signature = 'axiom '+host+' : Std.U32 → Result '+token;
    one(blocks.filter(s => s === signature));
    const s = body(handler);
    const [,receiver,arg,notice] = s.match(/^def \w+ \((\w+) : \w+\)(?: \((\w+) : (\w+)\))? : Result \w+ := do /);
    const [,sum,owner,field,n] = s.match(/let (\w+) ← (\w+)\.(\w+) \+ (\d+)#u32 /);
    assert.equal(receiver,owner);
    assert(s.includes(field+' := '+sum));
    let event = null;
    if (notice) {
      const [,dest,from,key] = s.match(/(\w+) := (\w+)\.(\w+)\b/);
      assert.equal(arg,from);
      assert.notEqual(field,dest);
      event = [ident(key),slot(dest)];
    }
    roles.push(notice ? ident(notice) : null);
    const label = helper && occurrence === 0 ? '}' : host;
    assert(init.includes(label+' '+occurrence+'#u32'),'missing factory occurrence');
    return {occurrence,target,handler:qualified(handler),host:qualified(host),
      action:[slot(field),word(Number(n)),event]};
  });
  return {program:{constructor:qualified(constructor),accessor:qualified(accessor),
    words,handles:ident(handles),raw,steps}, state,token,roles,helper:helper && qualified(helper)};
}

export function certificate(model, header) {
  const {program:p,state,token,roles,helper} = model;
  const {words,handles,steps} = p;
  const constants = new Map(), claims = [];
  const u32 = (name,value) => {
    assert(!constants.has(name));
    constants.set(name, word(value));
    return '(U32.ofNatCore '+name+' (by decide))';
  };
  const claim = (name, theorem) => claims.push('theorem '+name+' '+theorem+' := by rfl\n#print axioms '+name);
  function field(slot) {
    assert(slot >= 0 && slot < words.length);
    return ident(words[slot][0]);
  }
  const initial = words.map(([key,n],i) => ident(key)+' := '+u32('initial'+i,n));
  const make = v => '{ '+[...initial, handles+' := '+v].join(', ')+' }';
  let vector = '(alloc.vec.Vec.new '+qualified(token)+')';
  const program = [];
  for (const [i,step] of steps.entries()) {
    const {handler,host,action:[counter,n,event]} = step;
    const amount = u32('delta'+i,n);
    const params = '(x : '+qualified(state)+')'+(event ? ' (e : '+qualified(roles[i])+')' : '');
    const update = [field(counter)+' := value'];
    if (event) update.push(field(event[1])+' := e.'+ident(event[0]));
    claim('callee_eq'+i,params+' : '+handler+' x'+(event?' e':'')+' = (do\n'+
      '  let value ← x.'+field(counter)+' + '+amount+'\n'+
      '  ok { x with '+update.join(', ')+' })');
    const occurrence = u32('occurrence'+i,step.occurrence);
    if (helper && i === 0) {
      claim('forward_eq','(x : '+qualified(state)+') (t : U32) : '+helper+' x t = (do\n'+
        '  let h ← '+host+' t\n'+
        '  let v ← alloc.vec.Vec.push x.'+handles+' h\n'+
        '  ok { x with '+handles+' := v })');
      program.push('let s ← '+helper+' '+make(vector)+' '+occurrence);
      vector='s.'+handles;
    } else {
      program.push('let h'+i+' ← '+host+' '+occurrence,
        'let v'+i+' ← alloc.vec.Vec.push '+vector+' h'+i);
      vector='v'+i;
    }
  }
  program.push('ok '+(helper ? '{ s with '+handles+' := '+vector+' }' : make(vector)));
  claim('source_eq0',': '+p.constructor+' = (do\n  '+program.join('\n  ')+')');
  claim('source_eq1','(x : '+qualified(token)+') : '+p.accessor+' x = ok x.'+p.raw);

  // The same checked Nat definitions occur in the term equations and in
  // the exact byte claim. String fields are restricted to identifiers.
  const data = {version:1,source_target:header,program:p};
  const labels = structuredClone(data);
  labels.program.words.forEach((v,i) => v[1] = '@initial'+i);
  labels.program.steps.forEach((s,i) => {
    s.action[1] = '@delta'+i;
    s.occurrence = '@occurrence'+i;
  });
  const bytes = JSON.stringify(labels).split(/"@((?:initial|delta|occurrence)\d+)"/).map((part,i) => {
    if (i%2 === 0) return JSON.stringify(part);
    assert(constants.has(part));
    return '(toString '+part+')';
  }).join(' ++ ');
  const decls = [...constants].map(([key,n]) => 'def '+key+' : Nat := '+n);
  const rewrites = [...constants].map(([key,n]) => 'show toString '+key+' = "'+n+'" from rfl');
  const unit = 'theorem json_matches : '+bytes+' = include_str "unit.json" := by\n'+
    '  byte_string_prepare\n  (conv_lhs => rw ['+rewrites.join(', ')+'])\n'+
    '  byte_string_finish\n#print axioms json_matches';
  return {data, claims, proof:['import Named','import AeneasEncoding','set_option maxRecDepth 32768',
    'set_option maxHeartbeats 4000000','open Aeneas Aeneas.Std Aeneas.Std.Result',
    'namespace FactoryWitness','noncomputable section',...decls,...claims,unit,'end','end FactoryWitness',''].join('\n')};
}
