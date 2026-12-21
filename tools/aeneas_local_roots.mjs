// For full, pinned Charon output with an explicit selection. Aeneas
// prepasses inspect bodies even outside ordered_decls. Keep the original
// tables and IDs. Only unreachable local bodies may become opaque.
import { llbcDecls, llbcPath } from './llbc.mjs';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';

const hash = bytes => createHash('sha256').update(bytes).digest('hex');
const empty = {regions:[], types:[], const_generics:[], trait_refs:[]};
const plain = {regions:[], types:[], const_generics:[], trait_clauses:[], outlives:[], trait_type_constraints:[]};
// Fail closed on additional reference forms. The allowed code has local,
// direct first-order calls, scalar variables and plain record construction.
const forms = new Set(('Add Adt Aggregate Assign BinaryOp Bool Borrowck Break Call Cast Const Continue Copy ' +
  'Div FakeRead Field Fun Integer Local Loop Move Mul Neg Projection Regular Rem Scalar Signed StorageDead ' +
  'StorageLive Structured Sub Switch TraitImpl UnaryOp Unsigned Untagged Use Value').split(' '));

export function selectLocalRoots(bytes, names) {
  const input = JSON.parse(bytes);
  assert(Buffer.isBuffer(bytes) && bytes.equals(Buffer.from(JSON.stringify(input))),
    'expected lossless compact Charon bytes');
  assert.equal(input.has_errors, false);
  assert.equal(input.charon_version, '0.1.343');
  const table = input.translated;
  assert.equal(table.preset, 'Aeneas');
  assert(Array.isArray(names) && names.length && new Set(names).size === names.length,
    'expected distinct nonempty roots');
  const fns = new Map(), types = new Map(), byName = new Map();
  for (const [order, group] of table.ordered_decls.entries()) {
    const [[tag, def]] = Object.entries(group);
    const id = def.NonRec;
    assert((tag === 'Fun' || tag === 'Type') && Number.isSafeInteger(id) && id >= 0,
      'expected nonrecursive functions and records');
    assert.deepEqual(group, {[tag]:{NonRec:id}});
    const entries = tag === 'Fun' ? fns : types;
    assert(!entries.has(id), 'duplicate declaration');
    const decl = (tag === 'Fun' ? llbcDecls(table.fun_decls) : llbcDecls(table.type_decls))[id];
    assert.equal(decl?.def_id, id, 'wrong declaration slot');
    const meta = decl.item_meta;
    assert.equal(meta.has_errors, false);
    entries.set(id, {decl, order});
    if (tag !== 'Fun') continue;
    const name = llbcPath(meta.name)[1]?.Ident?.[0];
    assert.deepEqual(llbcPath(meta.name), [{Ident:[table.crate_name,0]}, {Ident:[name,0]}]);
    assert(typeof name === 'string' && !byName.has(name), 'ambiguous function name');
    assert(meta.is_local && !meta.is_extern && meta.opacity === 'Transparent' &&
      decl.src === 'Normal' && decl.body?.Structured, 'expected a local transparent definition');
    byName.set(name, id);
  }
  const roots = names.map(name => {
    const id = byName.get(name);
    const attrs = fns.get(id)?.decl.item_meta.attr_info;
    assert(attrs?.public && attrs.exported && attrs.rename === null, 'expected public root');
    return id;
  });
  const live = new Set(), records = new Set();
  function useType(ref, before) {
    const entry = types.get(ref.id);
    assert(entry && entry.order < before, 'missing or late type');
    assert.deepEqual(ref.generics, empty);
    if (ref.builtin === 'Tuple') {
      assert.deepEqual(llbcPath(entry.decl.item_meta.name), [{Builtin:[{Tuple:0},0]}]);
    } else {
      assert(ref.builtin === null && entry.decl.item_meta.is_local, 'expected local record');
      assert.deepEqual(entry.decl.generics, plain);
      const fields = entry.decl.kind.Struct;
      assert(Array.isArray(fields) && fields.every(f => f.ty?.Untagged?.Scalar), 'expected scalar fields');
    }
    records.add(ref.id);
  }
  function visit(id, before) {
    const entry = fns.get(id);
    assert(entry && entry.order < before, 'missing or late direct callee');
    if (live.has(id)) return;
    live.add(id);
    const {decl, order} = entry;
    assert.deepEqual(decl.generics, plain);
    assert(!decl.signature.is_unsafe && !decl.signature.is_variadic && decl.signature.abi === 'Rust');
    function scan(value) {
      if (!value || typeof value !== 'object') return;
      for (const [key, child] of Object.entries(value)) {
        if (/^[A-Z]/.test(key)) assert(forms.has(key), 'unsupported selected form ' + key);
        if (key === 'Adt') useType(Array.isArray(child) ? child[0] : child, order);
        if (key === 'Call') {
          const target = child.call.func.Regular;
          assert(Number.isSafeInteger(target?.kind?.Fun), 'expected a direct call');
          assert.deepEqual(target, {kind:{Fun:target.kind.Fun},generics:empty});
          visit(target.kind.Fun, order);
        }
        if (key === 'Fun') assert(live.has(child), 'unresolved function reference');
        scan(child);
      }
    }
    scan(decl.signature);
    scan(decl.body);
  }
  for (const id of roots) visit(id, Infinity);
  const hidden = [];
  for (const [id, decl] of llbcDecls(table.fun_decls).entries()) {
    if (decl?.item_meta.is_local && !live.has(id)) {
      assert(fns.has(id), 'local body outside declaration order');
      hidden.push(id);
      decl.body = 'Opaque';
    }
  }
  table.ordered_decls = table.ordered_decls.filter(group =>
    group.Fun ? live.has(group.Fun.NonRec) : records.has(group.Type.NonRec));
  const selected = Buffer.from(JSON.stringify(input));
  const witness = {input:hash(bytes), selected:hash(selected), names:[...names], roots,
    functions:[...live], types:[...records], hidden};
  return {selected, witness};
}

// Reconstruct from the original authority. Never use an untrusted receipt
// to decide which dependencies, public functions or definitions to retain.
export function checkLocalRoots(bytes, names, selected, witness) {
  const expected = selectLocalRoots(bytes, names);
  assert.deepEqual(witness, expected.witness, 'selection witness mismatch');
  assert(expected.selected.equals(selected), 'selected LLBC mismatch');
}
