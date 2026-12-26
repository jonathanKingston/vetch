// Only the typed Rust resolver supplies patches. Keep Charon's original key
// order (its OCaml reader requires this) and refuse lossy numeric decoding.
import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';

export function parseChecked(bytes) {
  return JSON.parse(bytes, (_, value) => {
    if (typeof value === 'number') assert(Number.isSafeInteger(value), 'imprecise Charon integer');
    return value;
  });
}
export function project(original, edits) {
  const projected = structuredClone(original);
  const inverse = [];
  for (const [pointer, [before, after]] of Object.entries(edits)) {
    const path = pointer.split('/').slice(1);
    assert.deepEqual(path.slice(0,2), ['translated','fun_decls']);
    const key = path.pop();
    let parent = projected;
    for (const part of path) {
      assert(Object.hasOwn(parent,part), 'invalid callback projection path');
      parent = parent[part];
    }
    assert(Object.hasOwn(parent,key));
    assert.deepEqual(parent[key],before,'stale callback projection');
    inverse.push([parent,key,parent[key]]);
    parent[key] = after;
  }
  const encoded = JSON.stringify(projected);
  assert.deepEqual(parseChecked(encoded),projected);
  for (const [parent,key,old] of inverse.reverse()) parent[key] = old;
  assert.deepEqual(projected,original);
  return encoded;
}

// Pinned Aeneas prints embedded quotes verbatim, captures ControlFlow.done
// inside namespace view, and infers Prop for the Boolean toggle comparison.
// All corrections must match a unique original expression or promoted global.
export function repair(raw, original) {
  let text = raw;
  let markup = 0;
  for (const global of llbcDecls(original.translated.global_decls)) {
    const value = global?.value?.Untagged?.kind?.Str;
    if (!value?.includes('"') || !value.includes('\n')) continue;
    const literal = JSON.stringify(value);
    const printed = literal.replaceAll('\\"','"');
    const lines = text.split('\n').filter(s => s.trim() === printed+')');
    if (!lines.length) continue;
    assert.equal(lines.length,1,'ambiguous promoted markup');
    assert(text.includes(' (toStr\n'+lines[0]+'\n'));
    text = text.replace('\n'+lines[0]+'\n', () => '\n'+lines[0].replace(printed,()=>literal)+'\n');
    markup++;
  }
  assert.equal(markup,2,'both original markup globals must be preserved');
  let qualifications = 0;
  const view = text.indexOf('def view.done\n');
  assert(view > 0);
  text = text.slice(0,view) + text.slice(view).replace(/^((?: +)(?:\| none => |else )?ok \()done (?=(?:\(\)|none|candidate|o)\)$)/gm,
    (_,prefix) => { qualifications++; return prefix+'ControlFlow.done '; });
  assert.equal(qualifications,5,'view loop exit layout changed');
  const comparison = 'else ok (page.active = 0#u32)\n  js_dom.Element.set_checked';
  assert.equal(text.split(comparison).length,2,'toggle Bool source changed');
  return text.replace(comparison,'else ok (decide (page.active = 0#u32))\n  js_dom.Element.set_checked');
}
