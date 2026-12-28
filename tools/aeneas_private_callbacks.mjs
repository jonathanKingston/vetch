// Aeneas extracts every ordered signature, including private helpers that
// no retained declaration references. Limit this projection to dormant
// higher-ranked callback signatures. No body, ID or table slot is rewritten.
import assert from 'node:assert/strict';
import {llbcPath} from './llbc.mjs';

function candidate(decl) {
  if (!decl || decl.src !== 'Normal' || !decl.item_meta.is_local) return false;
  const attrs = decl.item_meta.attr_info;
  if (attrs.public !== false || attrs.exported !== false || attrs.rename !== null) return false;
  return decl.signature.inputs.some(t => t.Untagged?.FnPtr?.regions?.length > 0);
}

// Function IDs in this Charon format are integers. Fail closed even on
// unrecognized reference fields. Coordinates and statement / block labels
// are separate namespaces. Ignore them only in their exact wire shapes.
function checkUse(value, hidden, at = null) {
  if (value === null || typeof value !== 'object') {
    assert(!hidden.has(value) && !(typeof value === 'string' && /^\d+$/.test(value) && hidden.has(Number(value))),
      'possible reference to private callback');
    return;
  }
  const names = Object.keys(value);
  const shape = (...keys) => !Array.isArray(value) && names.length === keys.length &&
    keys.every(k => Object.hasOwn(value,k));
  const sourcePoint = (at === 'beg' || at === 'end') && shape('col','line') &&
    Number.isSafeInteger(value.col) && Number.isSafeInteger(value.line);
  const statement = at === 'statements' && shape('comments_before','id','kind','span') &&
    Array.isArray(value.comments_before) && value.kind !== null;
  const block = shape('id','span','statements') && Array.isArray(value.statements) &&
    value.span?.Untagged?.data?.file_id !== undefined;
  for (const [key, child] of Object.entries(value)) {
    if (sourcePoint && key === 'line') continue;
    if (key === 'id' && (statement || block) && Number.isSafeInteger(child)) continue;
    if (!Array.isArray(value)) assert(!/^\d+$/.test(key) || !hidden.has(Number(key)),
      'possible reference to private callback in object key');
    checkUse(child, hidden, Array.isArray(value) ? at : key);
  }
}

function checkReferences(doc, hidden, roots) {
  const targets = new Map();
  const found = new Set();
  assert.equal(doc.entry_point, null);
  assert(Array.isArray(doc.fun_decls) && Array.isArray(doc.ordered_decls));
  for (const [i, slot] of doc.fun_decls.entries()) {
    if (!Object.hasOwn(slot, 'Ok')) {
      assert(['NotUsed', 'Excluded', 'Removed'].includes(slot.Err?.reason), 'invalid callback slot');
      checkUse(slot, hidden);
      continue;
    }
    const decl = slot.Ok;
    assert.deepEqual(slot, {Ok:decl});
    assert.equal(decl.def_id, i, 'wrong function slot');
    if (hidden.has(i)) continue;
    const path = llbcPath(decl.item_meta.name);
    const name = path.at(-1)?.Ident?.[0];
    if (roots.includes(name) && path.length === 2 && path[0].Ident?.[0] === doc.crate_name) {
      assert.deepEqual(path, [{Ident:[doc.crate_name,0]}, {Ident:[name,0]}]);
      assert(decl.src === 'Normal' && decl.item_meta.is_local && decl.body?.Structured,
        'expected a defined local root');
      assert(!targets.has(name),'ambiguous selected root');
      targets.set(name,i);
    }
    checkUse(decl, hidden);
  }
  const seen = new Set();
  for (const row of doc.short_names) {
    const id = row.key?.Fun;
    if (!hidden.has(id)) {
      checkUse(row, hidden);
      continue;
    }
    assert(!seen.has(id), 'duplicate callback name');
    seen.add(id);
    const {elem} = doc.fun_decls[id].Ok.item_meta.name.Untagged;
    assert.deepEqual(row, {key:{Fun:id},value:{Untagged:{parent:null,elem}}});
  }
  assert.deepEqual(seen, hidden);
  const remaining = doc.ordered_decls.filter(group => {
    const id = group.Fun?.NonRec;
    if (!hidden.has(id)) {
      checkUse(group, hidden);
      return true;
    }
    assert.deepEqual(group, {Fun:{NonRec:id}});
    assert(!found.has(id), 'duplicate callback order');
    found.add(id);
    return false;
  });
  assert.deepEqual(found, hidden, 'missing private callback declaration');
  for (const [key, value] of Object.entries(doc)) {
    if (!['short_names','fun_decls','ordered_decls'].includes(key)) checkUse(value, hidden);
  }
  for (const name of roots) {
    assert(targets.has(name),'missing selected root');
    const id = targets.get(name);
    assert.equal(remaining.filter(g => g.Fun?.NonRec === id).length,1,'invalid root order');
  }
  return {remaining, selected:roots.map(name => targets.get(name))};
}

export function omitUnreferencedCallbacks(original, projection, roots) {
  const a = original.translated, b = projection.translated;
  assert.equal(original.charon_version, '0.1.343');
  assert.equal(original.has_errors, false);
  assert.equal(a.preset, 'Aeneas');
  assert.equal(projection.charon_version, original.charon_version);
  assert.equal(projection.has_errors, false);
  assert.equal(a.preset, b.preset);
  assert.equal(a.crate_name, b.crate_name);
  assert(Array.isArray(roots) && roots.length > 0 && roots.every(name=>typeof name==='string' && name.length));
  assert.equal(new Set(roots).size,roots.length,'duplicate root');
  assert.equal(a.fun_decls.length, b.fun_decls.length);
  assert.notEqual(a,b,'expected an independent projection');
  const hidden = new Set();
  for (const [i, {Ok:decl}] of b.fun_decls.entries()) {
    if (!candidate(decl)) continue;
    assert.deepEqual(decl, a.fun_decls[i].Ok, 'callback projection changed a hidden declaration');
    const name = decl.item_meta.name.Untagged.elem.Ident?.[0];
    assert(typeof name === 'string' && name.length > 0);
    assert.deepEqual(llbcPath(decl.item_meta.name), [{Ident:[a.crate_name,0]}, {Ident:[name,0]}]);
    assert(!roots.includes(name), 'selected private callback');
    hidden.add(i);
  }
  // Check unedited input too. A projection cannot erase the only reference.
  assert(hidden.size, 'expected private higher-ranked callback declarations');
  const before = checkReferences(a, hidden, roots);
  const after = checkReferences(b, hidden, roots);
  assert.deepEqual(before.selected,after.selected,'changed selected root slots');
  b.ordered_decls = after.remaining;
  return [...hidden];
}
