// Run the printed DOM boundary guards in Node and the Lean guard model on the
// same values, and fail on any disagreement.
//
// BrowserGuardsSound.lean proves the Lean model of each guard against
// `decode`; this checks the remaining link, that the printed JavaScript does
// what the model says, for curated edge cases and random values.
//
// Usage: node tools/browser_guards_diff.mjs <guards.mjs> [count] [seed]
// where <guards.mjs> is `lean --run proof/BrowserBoundary.lean guards`.
// Runs `lean --run proof/BrowserBoundary.lean check-guards` with the caller's
// LEAN_PATH.
import { spawnSync } from "node:child_process";
import { pathToFileURL } from "node:url";
import { resolve } from "node:path";

const [modulePath, countArg = "400", seedArg = "1", mode] = process.argv.slice(2);
if (!modulePath) {
  console.error("usage: node tools/browser_guards_diff.mjs <guards.mjs> [count] [seed]");
  process.exit(2);
}
const guards = await import(pathToFileURL(resolve(modulePath)).href);

let state = Number(seedArg) >>> 0;
function random() {
  state = (state + 0x6d2b79f5) >>> 0;
  let t = state;
  t = Math.imul(t ^ (t >>> 15), t | 1);
  t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
  return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
}
const pick = items => items[Math.floor(random() * items.length)];

const numbers = [0, 1, -1, 7, 2 ** 31 - 1, 2 ** 31, -(2 ** 31), -(2 ** 31) - 1, 2 ** 32 - 1,
  2 ** 32, 2 ** 53, -(2 ** 53), 1e300, 1.5, -0.5, -0, NaN, Infinity, -Infinity];
const strings = ["", "a", "value", "ok", "\uD800", "x\uDC00y", "\u{1F600}", "Click"];
const keys = ["value", "raw", "ok", "err", "name", "version", "next_id", "tasks", "id",
  "completed", "title", "x"];

function define(object, key, value, enumerable) {
  Object.defineProperty(object, key, { value, enumerable, writable: true, configurable: true });
}

// A plain object from [key, value] pairs, a few of them non-enumerable.
function record(pairs) {
  const object = {};
  for (const [key, value] of pairs) define(object, key, value, random() > 0.1);
  return object;
}

function task() {
  return record([["id", pick([1, 2 ** 32 - 1, -0, 2 ** 32, "1"])],
    ["completed", pick([true, false, 0])], ["title", pick(strings)]]
    .filter(() => random() > 0.08));
}

function snapshot() {
  const tasks = Array.from({ length: Math.floor(random() * 3) }, task);
  const pairs = [["version", pick([1, 0, -0, 2 ** 32, 1.5])], ["next_id", pick([3, -1, 2 ** 32 - 1])],
    ["tasks", random() > 0.1 ? tasks : pick([{}, null, "tasks"])]].filter(() => random() > 0.08);
  if (random() > 0.8) pairs.push(["x", value(1)]);
  return record(pairs);
}

function value(depth) {
  const roll = random();
  if (depth <= 0 || roll < 0.45) {
    return pick([undefined, null, true, false, pick(numbers), Math.floor(random() * 2 ** 34) - 2 ** 33,
      pick(strings), Symbol("s"), 1n, () => {}]);
  }
  if (roll < 0.55) return Array.from({ length: Math.floor(random() * 3) }, () => value(depth - 1));
  if (roll < 0.7) return snapshot();
  if (roll < 0.8) return record([[pick(["ok", "err", "value", "raw", "name"]), value(depth - 1)]]);
  if (roll < 0.85) return record([["err", record([["name", pick(strings)]])]]);
  const size = Math.floor(random() * 3);
  return record(Array.from({ length: size }, () => [pick(keys), value(depth - 1)]));
}

const curated = [undefined, null, true, false, ...numbers, ...strings, Symbol("s"), 1n, () => {},
  [], [1], {}, { value: "x" }, { value: "\uD800" }, { value: 1 }, { raw: 3 }, { raw: -0 },
  { ok: 1 }, { ok: undefined }, { err: { name: "NotFoundError" } }, { err: { name: 1 } },
  { ok: 1, err: { name: "x" } }, { value: "x", x: 1 },
  { version: 1, next_id: 2, tasks: [{ id: 1, completed: true, title: "t" }] },
  { value: { version: 1, next_id: 2, tasks: [] } }, { value: { version: 1 } },
  // Arrays are objects too: a record guard must not take one for a record.
  Object.assign([], { id: 1, completed: true, title: "t" }),
  Object.assign([], { version: 1, next_id: 2, tasks: [] })];
{
  const hidden = { x: 1 };
  define(hidden, "value", "secret", false);
  curated.push(hidden);
  const hiddenExtra = { value: "x" };
  define(hiddenExtra, "y", 1, false);
  curated.push(hiddenExtra);
}

function describe(v) {
  if (v === undefined) return { t: "undef" };
  if (v === null) return { t: "null" };
  if (typeof v === "boolean") return { t: "bool", v };
  if (typeof v === "number") {
    if (Object.is(v, -0)) return { t: "negZero" };
    if (Number.isInteger(v)) return { t: "int", v: BigInt(v).toString() };
    return { t: "frac" };
  }
  if (typeof v === "string") return v.isWellFormed() ? { t: "str", v } : { t: "lone" };
  if (typeof v === "function") return { t: "fn" };
  if (typeof v !== "object") return { t: "other" };
  if (Array.isArray(v)) return { t: "arr", v: v.map(describe) };
  return { t: "obj", v: Object.getOwnPropertyNames(v).map(key =>
    [key, Object.getOwnPropertyDescriptor(v, key).enumerable, describe(v[key])]) };
}

function guardFor(shape) {
  const match = /^result\((\w+)\)$/.exec(shape);
  return match ? guards.result(guards[match[1]]) : guards[shape];
}

function runJs(shape, v) {
  try {
    return JSON.stringify({ accept: describe(guardFor(shape)(v)) });
  } catch (error) {
    if (error instanceof TypeError) return JSON.stringify({ reject: true });
    throw error;
  }
}

const values = [...curated, ...Array.from({ length: Number(countArg) }, () => value(3))];
const cases = [];
for (const shape of guards.shapes) {
  for (const v of values) cases.push({ shape, v, input: JSON.stringify({ shape, value: describe(v) }) });
}

const lean = spawnSync("lean", ["--run", "proof/BrowserBoundary.lean", "check-guards"], {
  input: cases.map(c => c.input).join("\n") + "\n", encoding: "utf8", maxBuffer: 1 << 28,
});
if (lean.error || lean.signal || lean.status !== 0 || lean.stderr) {
  console.error(lean.stdout, lean.stderr);
  throw lean.error ?? new Error(`lean check-guards exited with ${lean.signal ?? lean.status}`);
}
const answers = lean.stdout.trim().split("\n");
if (answers.length !== cases.length) {
  throw new Error(`expected ${cases.length} answers from Lean, got ${answers.length}`);
}

const tally = new Map(guards.shapes.map(shape => [shape, { accept: 0, reject: 0 }]));
const failures = [];
cases.forEach((c, i) => {
  const model = answers[i];
  const outcome = JSON.parse(model);
  if (Object.keys(outcome).length !== 1 || !(outcome.reject === true || Object.hasOwn(outcome, "accept"))) {
    throw new Error(`invalid Lean guard outcome for ${c.input}: ${model}`);
  }
  const js = runJs(c.shape, c.v);
  // Compare as parsed JSON: Lean and Node print object keys in different orders.
  const same = JSON.stringify(normalize(outcome)) === JSON.stringify(normalize(JSON.parse(js)));
  if (!same) failures.push(`${c.shape} on ${c.input}\n  model: ${model}\n  js:    ${js}`);
  else tally.get(c.shape)[JSON.parse(js).reject ? "reject" : "accept"]++;
});

function normalize(json) {
  if (Array.isArray(json)) return json.map(normalize);
  if (json && typeof json === "object") {
    return Object.fromEntries(Object.keys(json).sort().map(key => [key, normalize(json[key])]));
  }
  return json;
}

if (failures.length && mode === "--mutant") {
  // Reserved for completed comparisons. A broken runner or a stuck model
  // must never satisfy the negative test in test_browser_guards_mutants.py.
  console.log("GUARD_MODEL_MISMATCH");
  process.exitCode = 3;
} else if (failures.length) {
  console.error(`${failures.length} of ${cases.length} guard cases disagree with the Lean model:`);
  console.error(failures.slice(0, 20).join("\n"));
  process.exit(1);
} else {
  for (const [shape, { accept, reject }] of tally) {
    if (accept === 0 || (reject === 0 && shape !== "optionalSnapshot")) {
      console.error(`${shape}: the generator never produced an ${accept === 0 ? "accepted" : "rejected"} value`);
      process.exit(1);
    }
  }
  console.log(`Printed guards agree with the Lean model on ${cases.length} cases ` +
    `(${values.length} values x ${guards.shapes.length} shapes).`);
}
