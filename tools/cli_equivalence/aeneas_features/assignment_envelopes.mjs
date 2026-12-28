import { llbcDecls } from '../../llbc.mjs';
// The readable-order regression has kind-only assignments. Only complete
// absence of an envelope is recoverable. Never overwrite partial metadata,
// change a statement, or infer an ID referenced by a function or local.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {join} from 'node:path';
import {hash, load, save} from '../../cli_parity/checks.mjs';

const word = {Untagged:{Scalar:{Integer:{Unsigned:'U32'}}}};
function checkAssignment(row, locals) {
  assert.deepEqual(Object.keys(row), ['kind']);
  assert.deepEqual(Object.keys(row.kind), ['Assign']);
  const [to, use] = row.kind.Assign;
  const local = p => {
    const index = p.kind.Local;
    assert(Number.isSafeInteger(index) && index >= 0 && locals[index]?.index === index);
    assert.deepEqual(locals[index].ty, word);
    assert.deepEqual(p, {kind:{Local:index}, ty:word});
  };
  local(to);
  const operand = use.Use[0];
  if (Object.hasOwn(operand, 'Move')) {
    local(operand.Move);
    assert.deepEqual(operand, {Move:operand.Move});
  } else {
    const value = operand.Const.Untagged.kind.Integer.Unsigned[1];
    assert(typeof value === 'string' && /^(0|[1-9]\d{0,9})$/.test(value) && Number(value) <= 0xffffffff);
    assert.deepEqual(operand, {Const:{Untagged:{kind:{Integer:{Unsigned:['U32',value]}},ty:word}}});
  }
  assert.deepEqual(row.kind.Assign, [to, {Use:[operand, 'Yes']}]);
}

export function envelope(input) {
  const text = input.toString('utf8');
  assert(input.equals(Buffer.from(text)), 'invalid UTF-8');
  const source = JSON.parse(text);
  // Preserve every value, rejecting repeats and imprecise numeric conversion.
  const compact = text.replace(/"(?:[^"\\]|\\.)*"|\s+/g, token =>
    token.startsWith('"') ? JSON.stringify(JSON.parse(token)) : '');
  assert.equal(compact === JSON.stringify(source), true, 'lossy statement input');
  const original = structuredClone(source);
  const owners = llbcDecls(source.translated.fun_decls).filter(f => f?.item_meta.is_local);
  assert.equal(owners.length, 1);
  const fn = owners[0], {body, locals} = fn.body.Structured;
  let high = 0, missing = 0;
  function reserve(node) {
    if (!node || typeof node !== 'object') return;
    if (Array.isArray(node.statements)) {
      for (const stmt of node.statements) {
        const keys = Object.keys(stmt).sort();
        if (keys.length === 1 && keys[0] === 'kind') missing++;
        else {
          assert.deepEqual(keys, ['comments_before','id','kind','span'], 'partial statement envelope');
          assert(stmt.span && Array.isArray(stmt.comments_before));
        }
      }
    }
    if (Object.hasOwn(node,'comments_before') || Array.isArray(node.statements)) {
      assert(Number.isSafeInteger(node.id) && node.id >= 0);
      high = Math.max(high, node.id);
    }
    for (const child of Object.values(node)) reserve(child);
  }
  reserve(body);
  const entries = [];
  for (const [block, parent] of body.statements.entries()) {
    const list = parent.kind.Loop?.statements;
    if (!list) continue;
    assert(parent.span && parent.comments_before && Number.isSafeInteger(parent.id));
    for (const [at, row] of list.entries()) {
      if (Object.hasOwn(row, 'id')) continue;
      checkAssignment(row, locals.locals);
      assert(high < 0xffffffff, 'exhausted statement IDs');
      const id = ++high;
      list[at] = {span:parent.span, id, kind:row.kind, comments_before:[]};
      entries.push({owner:fn.def_id, block, at, id});
    }
  }
  assert(entries.length > 0, 'no missing assignment envelopes');
  assert.equal(entries.length, missing, 'missing envelope outside a top-level loop');
  const projected = JSON.stringify(source);
  const restored = JSON.parse(projected);
  for (const {owner,block,at,id} of entries) {
    const list = restored.translated.fun_decls[owner].Ok.body.Structured.body.statements[block].kind.Loop.statements;
    assert.equal(list[at].id, id);
    list[at] = {kind:list[at].kind};
  }
  assert.deepEqual(restored, original);
  return {entries, projected};
}

export function verifyEnvelope(dir, input) {
  const {entries, projected} = envelope(input);
  const projection = join(dir, 'metadata/Probe.llbc'), receipt = join(dir, 'envelopes.json');
  assert.deepEqual(load(receipt), entries);
  assert(readFileSync(projection).equals(Buffer.from(projected)), 'wrong statement projection');
  return {entries: hash(receipt), projected: hash(projection)};
}

export function writeEnvelope(dir, input) {
  const {entries, projected} = envelope(input);
  save(join(dir, 'envelopes.json'), entries);
  return save(join(dir, 'metadata/Probe.llbc'), projected);
}

// Exercise every side of the metadata boundary on the actual regression
// input before trusting the receipts. The proof still uses original bytes.
export function challengeEnvelope(input) {
  const {entries} = envelope(input);
  const {owner, block, at} = entries[0];
  for (const tamper of [
    row => { row.id = 0; },
    row => { row.span = {}; },
    row => { row.comments_before = []; },
    row => { row.kind = 'Return'; },
    row => { row.kind = {Break:0}; },
    row => { row.kind.Assign[0].kind.Local = 0xffffffff; },
    row => { row.kind.Assign[1].Use[0].Const.Untagged.kind.Integer.Unsigned[1] = '4294967296'; },
  ]) {
    const changed = JSON.parse(input);
    tamper(changed.translated.fun_decls[owner].Ok.body.Structured.body.statements[block].kind.Loop.statements[at]);
    assert.throws(() => envelope(Buffer.from(JSON.stringify(changed))), {code:'ERR_ASSERTION'});
  }
  const duplicate = input.toString('utf8').replace('{', '{"charon_version":"0.1.343",');
  assert.throws(() => envelope(Buffer.from(duplicate)), /lossy statement input/);
}
