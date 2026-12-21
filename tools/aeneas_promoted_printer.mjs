// Correct the pinned printer's UTF-8 operands in two checked forms.
// Neither the unescaped text nor arbitrary Lean is parsed as code.
import { llbcDecls, llbcPath, llbcTables } from './llbc.mjs';
import assert from 'node:assert/strict';

function printed(text) {
  const escapes = new Map([[8, '\\b'], [9, '\\t'], [10, '\\n'], [13, '\\r'], [92, '\\\\']]);
  return '"' + Array.from(Buffer.from(text), b => escapes.get(b) ??
    (b >= 32 && b <= 126 ? String.fromCharCode(b) : '\\' + String(b).padStart(3, '0'))).join('') + '"';
}
function quoted(text) {
  return '"' + text.replace(/[\x00-\x1f"\\\x7f]/g, c =>
    '\\x' + c.charCodeAt(0).toString(16).padStart(2, '0')) + '"';
}

export function literal(ref, globals) {
  assert.equal(ref.kind, 'Shared');
  const {id} = ref.place.kind.Global;
  const global = globals[id];
  assert.equal(global.def_id, id);
  assert.equal(global.item_meta.name.Untagged.elem.Builtin[0], 'PromotedConst');
  const {kind, ty} = global.value.Untagged;
  assert.equal(ty.Untagged.Adt.builtin, 'Str');
  assert.equal(typeof kind.Str, 'string');
  assert.equal(Buffer.from(kind.Str).toString(), kind.Str, 'invalid Unicode scalar');
  assert.deepEqual(ref.ptr_metadata.Const.Untagged.kind.Integer.Unsigned,
    ['Usize', String(Buffer.byteLength(kind.Str))], 'incorrect UTF-8 length');
  return kind.Str;
}

export function promotedChoice(source, doc) {
  assert.equal(doc.charon_version, '0.1.343');
  assert.equal(doc.has_errors, false);
  const {preset, fun_decls: functions, global_decls: globals} = llbcTables(doc.translated);
  assert.equal(preset, 'Aeneas');
  const choices = functions.flatMap(fn => fn?.body?.Structured?.body?.statements ?? [])
    .map(s => s.kind.Switch).filter(Boolean);
  assert.equal(choices.length, 1, 'expected one promoted string selection');
  const [{data, branches}] = choices;
  assert.equal(branches.length, 2);
  assert.equal(data.scrutinee.Value.Move.ty.Untagged.Scalar, 'Bool');
  assert.equal(data.fallback, 0);
  assert.deepEqual(data.branches, [[{Untagged: {kind: {Bool: false}, ty: {Untagged: {Scalar: 'Bool'}}}}, 1]]);
  const ids = new Set();
  const values = branches.map(({statements}) => {
    const refs = statements.map(s => s.kind.Assign?.[1]?.Ref).filter(r => r?.place.kind.Global);
    assert.equal(refs.length, 1, 'expected one promoted global per branch');
    const [ref] = refs;
    ids.add(ref.place.kind.Global.id);
    return literal(ref, globals);
  });
  assert.equal(ids.size, 2, 'duplicate promoted global');
  assert.equal(globals.filter(Boolean).length, ids.size, 'unmatched promoted global');
  const heads = ['then', 'else'];
  const lines = source.split('\n');
  const positions = lines.flatMap((line, i) => line.includes('toStr') ? [i] : []);
  assert.equal(positions.length, 2, 'unmatched source literal');
  assert.equal(positions[1], positions[0] + 1);
  for (const [i, pos] of positions.entries()) {
    const prefix = '    ' + heads[i] + ' ok (toStr ';
    assert.equal(lines[pos], prefix + printed(values[i]) + ')', 'promoted literal or branch mismatch');
    lines[pos] = prefix + quoted(values[i]) + ')';
  }
  return {source: lines.join('\n'), bytes: values.map(value => [...Buffer.from(value)])};
}

// The single-operand form is broken across two lines by the same printer.
// Bind only the exact declared conversion, leaving its argument for the
// source and encoding proofs. No new external is introduced here.
export function ownedLiteral(source, doc) {
  assert.equal(doc.charon_version, '0.1.343');
  assert.equal(doc.has_errors, false);
  assert.equal(doc.translated.preset, 'Aeneas');
  const entries = llbcDecls(doc.translated.global_decls).filter(Boolean);
  assert.equal(entries.length, 1);
  const calls = llbcDecls(doc.translated.fun_decls).flatMap(fn => fn?.body?.Structured?.body?.statements ?? []);
  const refs = calls.map(s => s.kind.Assign?.[1]?.Ref).filter(r => r?.place.kind.Global);
  assert.equal(refs.length, 1);
  const [ref] = refs;
  const text = literal(ref, llbcDecls(doc.translated.global_decls));
  const prefix = '  alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr\n    ';
  const lines = source.split('\n');
  const locations = lines.flatMap((s, i) => s.includes('toStr') ? [i] : []);
  assert.equal(locations.length, 1, 'unmatched source literal');
  const [pos] = locations;
  assert.equal(lines.slice(pos, pos+2).join('\n'), prefix + printed(text) + ')', 'promoted String spelling');
  lines[pos+1] = '    ' + quoted(text) + ')';
  return {source: lines.join('\n'), bytes: [...Buffer.from(text)]};
}

// Multiple promoted strings in one straight-line, nullary constructor.
// Recover only the two String::from line layouts emitted by the pinned
// printer. Each shared borrow must feed the very next conversion.
export function ownedSequence(source, doc) {
  assert.equal(doc.charon_version, '0.1.343');
  assert.equal(doc.has_errors, false);
  const {preset, crate_name, fun_decls, global_decls, type_decls, trait_decls} = llbcTables(doc.translated);
  assert.equal(preset, 'Aeneas');
  const entries = global_decls.filter(Boolean);
  assert(entries.length > 1);
  const owner = llbcPath(entries[0].item_meta.name).slice(0, -1);
  const ident = name => ({Ident: [name, 0]});
  const functionName = owner.at(-1).Ident[0];
  assert.match(functionName, /^[a-zA-Z_][a-zA-Z_0-9]*$/);
  assert.deepEqual(owner, [ident(crate_name), ident(functionName)]);
  const local = fun_decls.filter(fn => llbcPath(fn?.item_meta.name)[1]?.Ident?.[0] === functionName);
  assert.equal(local.length, 1);
  const [fn] = local;
  assert.deepEqual(llbcPath(fn.item_meta.name), owner);
  assert.deepEqual(fn.signature.inputs, []);
  const steps = fn.body.Structured.body.statements;
  const texts = [];
  for (const [i, step] of steps.entries()) {
    const assign = step.kind.Assign;
    const ref = assign?.[1]?.Ref;
    if (!ref?.place.kind.Global) continue;
    const ordinal = texts.length;
    const id = ref.place.kind.Global.id;
    assert.equal(id, entries[ordinal]?.def_id, 'promoted declaration order');
    assert.deepEqual(llbcPath(global_decls[id].item_meta.name),
      [...owner, {Builtin: ['PromotedConst', ordinal]}], 'promoted declaration owner');
    assert(Number.isSafeInteger(assign[0].kind.Local));
    const call = steps[i + 1]?.kind.Call?.call;
    assert.deepEqual(call?.args, [{Move: assign[0]}], 'expected immediate owned conversion');
    const callee = fun_decls[call.func.Regular.kind.Fun];
    assert.equal(callee.body, 'Opaque');
    const path = llbcPath(callee.item_meta.name);
    assert.deepEqual(path, [ident('alloc'), ident('string'), path[2], ident('from')]);
    const trait = path[2].Impl.Trait;
    assert.equal(trait.is_negative, false);
    const impl = trait.impl_trait.Untagged.skip_binder;
    assert.deepEqual(llbcPath(trait_decls[impl.id].item_meta.name), ['core','convert','From'].map(ident));
    const {inputs, output, is_unsafe, is_variadic} = callee.signature;
    assert(!is_unsafe && !is_variadic && inputs.length === 1);
    assert.deepEqual(llbcPath(type_decls[output.Untagged.Adt.id].item_meta.name), ['alloc','string','String'].map(ident));
    const [receiver, arg] = impl.generics.types;
    assert.equal(impl.generics.types.length, 2);
    assert.deepEqual(receiver, output);
    for (const input of [inputs[0], arg]) {
      const [, pointee, borrow] = input.Untagged.Ref;
      assert.equal(borrow, 'Shared');
      assert.deepEqual(pointee, global_decls[id].value.Untagged.ty);
    }
    assert.deepEqual(global_decls[id].ptr_metadata.Untagged, ref.ptr_metadata.Const.Untagged,
      'promoted length metadata mismatch');
    texts.push(literal(ref, global_decls));
  }
  assert.equal(texts.length, entries.length, 'unused promoted string');
  const lines = source.split('\n');
  const positions = lines.flatMap((line, i) => line.includes('toStr') ? [i] : []);
  assert.equal(positions.length, texts.length, 'unmatched source literal');
  const call = '    alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr';
  for (const [i, pos] of positions.entries()) {
    const def = lines.slice(0, pos).findLast(line => /^def /.test(line));
    assert(def?.startsWith('def ' + functionName + ' : Result '), 'wrong literal owner');
    if (lines[pos] === call + ' ' + printed(texts[i]) + ')') {
      lines[pos] = call + ' ' + quoted(texts[i]) + ')';
      continue;
    }
    assert.equal(lines[pos], call, 'owned conversion spelling');
    assert.equal(lines[pos + 1], '      ' + printed(texts[i]) + ')', 'promoted String spelling');
    lines[pos + 1] = '      ' + quoted(texts[i]) + ')';
  }
  return {source: lines.join('\n'), bytes: texts.map(t => [...Buffer.from(t)])};
}

// Charon materializes the replacement before the pattern. Reconstruct the
// two quoted operands only on the exact witnessed direct-call line.
export function replacementLiterals(source, doc, plan) {
  assert.equal(doc.charon_version, '0.1.343');
  assert.equal(doc.has_errors, false);
  const {preset, fun_decls: functions, global_decls: globals} = llbcTables(doc.translated);
  assert.equal(preset, 'Aeneas');
  const lines = source.split('\n');
  const owners = new Set();
  for (const {owner, call} of plan.sites) {
    assert(!owners.has(owner));
    owners.add(owner);
    const fn = functions[owner];
    assert.equal(fn.def_id, owner);
    assert.equal(fn.item_meta.is_local, true);
    const [name, index] = fn.item_meta.name.Untagged.elem.Ident;
    assert.match(name, /^[a-zA-Z_][a-zA-Z_0-9]*$/);
    assert.equal(index, 0);
    const steps = fn.body.Structured.body.statements.map(s => s.kind);
    assert.equal(steps.length, 16);
    assert.deepEqual(steps[9].Call.call.func.Regular, call);
    assert.equal(call.kind.Fun, plan.roles.replace);
    const pattern = literal(steps[8].Assign[1].Ref, globals);
    const replacement = literal(steps[5].Assign[1].Ref, globals);
    const starts = lines.flatMap((line, i) => line.startsWith('def ' + name + ' ') ? [i] : []);
    assert.equal(starts.length, 1);
    const line = starts[0];
    const receiver = /^def \w+ \((\w+) : Str\) : Result String := do$/.exec(lines[line]);
    assert(receiver, 'expected one borrowed parameter');
    const body = quote => '  alloc.str.Str.replace ' + receiver[1] +
      ' (toStr ' + quote(pattern) + ') (toStr ' + quote(replacement) + ')';
    assert.equal(lines[line + 1], body(printed), 'unrecognized literal replacement');
    lines[line + 1] = body(quoted);
  }
  assert(owners.size > 0);
  assert.equal(lines.filter(s => s.includes('  alloc.str.Str.replace ')).length, owners.size);
  return lines.join('\n');
}
