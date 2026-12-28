// Each invocation owns its objects. Reads after the guard cannot be served
// from the value observed while validating either public argument.
import { llbcDecls } from '../llbc.mjs';
import assert from "node:assert/strict";
import { probe } from "./payload.mjs";
import { graph } from "./payload_graph.mjs";

export function anchors(legacy, owned, live) {
  function history(api) {
    const events = [];
    let n = 0;
    const changing = { $tag: "Circle", get _0() { events.push(++n); return n; } };
    const first = { $tag: "Circle", _0: 7 };
    const second = { $tag: "Circle", get _0() {
      events.push("write");
      first._0 = 10;
      return 2;
    } };
    const radius = api.perimeter(changing);
    const pair = api.pair(first, second);
    return { radius, pair, events, written: first._0 };
  }
  const reference = history(legacy), snapshot = history(owned), actual = history(live);
  assert.deepEqual(reference, {
    radius: 8, pair: 12, events: [1, 2, 3, 4, "write", "write", "write", "write"], written: 10,
  });
  assert.deepEqual(snapshot, { radius: 2, pair: 9, events: [1, "write"], written: 10 });
  assert.deepEqual(actual, reference, "live payload observations");
  return { reference, snapshot, actual };
}

function refusals(legacy, live) {
  const invalid = { name: "TypeError", message: "Invalid Rust value" };
  const calls = [];
  const trap = {
    [Symbol.toPrimitive]() { calls.push("convert"); throw "converted"; },
  };
  let count = 0;
  for (const when of [1, 2, 3, 4]) {
    for (const bad of [trap, null, "1", -1, 2 ** 32, 1n, 0.5, NaN, Infinity]) {
      let reads = 0;
      const input = { $tag: "Circle", get _0() { return ++reads === when ? bad : 4; } };
      assert.throws(() => live.perimeter(input), invalid);
      assert.equal(reads, when);
      count++;
    }
  }
  for (const field of ["$tag", "_0", "_1"]) {
    let reads = 0;
    const event = { $tag: "Draw", _0: { $tag: "Circle", _0: 5 }, _1: true };
    const value = event[field];
    Object.defineProperty(event, field, { get() { return ++reads === 1 ? value : trap; } });
    assert.throws(() => live.score(event), invalid);
    assert.equal(reads, 2);
    count++;
  }
  // A guard or field failure must prevent observations of a later argument.
  const later = { get $tag() { assert.fail("read second argument"); } };
  for (const input of [null, [], { $tag: "Circle", _0: trap }, { $tag: "Empty", x: 1 },
    Object.create({ $tag: "Empty" }), { $tag: "Unknown" }]) {
    assert.throws(() => live.pair(input, later), invalid);
    count++;
  }
  assert.deepEqual(calls, []);
  // Contrast the actual coercion site with the checked second observation.
  let reads = 0;
  const input = { $tag: "Circle", get _0() { return ++reads === 2 ? trap : 1; } };
  assert.throws(() => legacy.perimeter(input), e => e === "converted");
  assert.deepEqual(calls, ["convert"]);
  return count;
}

export function livePayload(legacy, owned, live) {
  const examples = anchors(legacy, owned, live);
  const matched = [];
  for (const name of ["stable", "first-throw", "second-throw", "keys-throw", "reenter", "change",
    "late-throw", "alias", "cross", "retag", "nested"]) {
    const before = probe(legacy, name);
    assert.deepEqual(probe(live, name), before, name);
    matched.push({ name, ...before });
  }
  const histories = graph(legacy, live);
  const cuts = histories.reduce((n, h) => n + h.trace.length, 0);
  const invalid = refusals(legacy, live);
  const summary = { pinned: matched.length, histories: histories.length, cuts, invalid };
  return { summary, examples, matched, histories };
}

// Swap two well-typed source projections without changing the arithmetic.
// The later field getter sees the earlier write only in the changed order.
export function reverseReads(source) {
  const changed = structuredClone(source);
  const body = statements(changed, "size");
  const arms = body.find(s => s.kind.Switch).kind.Switch.branches;
  const refs = arms.flatMap(b => b.statements)
    .map(s => s.kind.Assign?.[1].Ref).filter(Boolean);
  assert.deepEqual(refs.map(r => r.place.kind.Projection[1]), [{ Field: [1, 0] }, { Field: [1, 1] }]);
  [refs[0].place, refs[1].place] = [refs[1].place, refs[0].place];
  return changed;
}

function statements(source, name) {
  const f = llbcDecls(source.translated.fun_decls).filter(d =>
    d?.item_meta.is_local && d.item_meta.name.Untagged.elem.Ident?.[0] === name);
  assert.equal(f.length, 1);
  return f[0].body.Structured.body.statements;
}

export function projectionOrder(api) {
  let seen = false, reads = 0;
  const trace = [];
  const result = api.perimeter({
    $tag: "Rect",
    get w() { trace.push("w"); return seen ? 17 : 1; },
    get h() { trace.push("h"); if (++reads === 4) seen = true; return 2; },
  });
  return { result, trace: trace.join("") };
}

// A direct move of the source argument is legal for the owned codec.
// The live adapter must not make a borrowed caller object into an output.
export function escapingIdentity(source) {
  const changed = structuredClone(source);
  const body = statements(changed, "reshape");
  const input = body.find(s => s.kind.Switch).kind.Switch.data.scrutinee.Discriminant;
  const output = body.find(s => s.kind.Assign?.[0].kind.Local === 0);
  assert.deepEqual(output.kind.Assign[0].ty, input.ty);
  output.kind.Assign[1] = { Use: [{ Move: input }, "Yes"] };
  body.splice(1, body.length - 3, output);
  return changed;
}
