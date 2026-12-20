// Check the Lean JSON model in BrowserJson.lean against V8's JSON.stringify and
// JSON.parse.
//
// BrowserStorage.lean proves that a snapshot printed by `print` parses back by
// `parse` to the same snapshot; this checks the remaining link, that the two
// Lean functions agree with V8 wherever they claim an answer. `print` must
// produce exactly JSON.stringify's text; `parse` must give the same value as
// JSON.parse, or a syntax error exactly when JSON.parse throws one. Cases the
// model marks unmodelled are counted, not compared.
//
// Usage: node tools/browser_storage_diff.mjs [count] [seed]
// Runs `lean --run proof/BrowserBoundary.lean check-guards` with the caller's
// LEAN_PATH.
import { spawnSync } from "node:child_process";

const [countArg = "600", seedArg = "1"] = process.argv.slice(2);
let state = Number(seedArg) >>> 0;
function random() {
  state = (state + 0x6d2b79f5) >>> 0;
  let t = state;
  t = Math.imul(t ^ (t >>> 15), t | 1);
  t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
  return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
}
const pick = items => items[Math.floor(random() * items.length)];

const numbers = [0, 1, -1, 42, 2 ** 32 - 1, 2 ** 53, -(2 ** 53), 2 ** 53 + 2, 1e21, -0, 0.5, NaN,
  Infinity];
const strings = ["", "a", "title", "\"", "\\", "/", "\b\f\n\r\t", "\u0000\u0001\u001f", "\u007f",
  "\u2028", "é", "\u{1F600}", "\uD800", "a\uDC00", "key"];

function str() {
  if (random() < 0.5) return pick(strings);
  return Array.from({ length: Math.floor(random() * 4) }, () => pick(strings)).join("");
}

function value(depth) {
  const roll = random();
  if (depth <= 0 || roll < 0.5) {
    return pick([null, true, false, pick(numbers), Math.floor(random() * 2 ** 40) - 2 ** 39, str(),
      undefined, () => {}]);
  }
  if (roll < 0.7) return Array.from({ length: Math.floor(random() * 4) }, () => value(depth - 1));
  const object = {};
  for (let i = Math.floor(random() * 4); i > 0; i--) {
    Object.defineProperty(object, pick(["id", "title", "a", "b", "__proto__", "0", "é", str()]),
      { value: value(depth - 1), enumerable: random() > 0.1, writable: true, configurable: true });
  }
  return object;
}

class Unrepresentable extends Error {}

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
  // The model's keys are Lean strings, so a key with a lone surrogate has no description.
  if (!Object.getOwnPropertyNames(v).every(key => key.isWellFormed())) throw new Unrepresentable();
  return { t: "obj", v: Object.getOwnPropertyNames(v).map(key =>
    [key, Object.getOwnPropertyDescriptor(v, key).enumerable, describe(v[key])]) };
}

// Property order is not part of what the model claims for parsed objects
// (V8 puts integer-like keys first), so compare objects by sorted key.
function normalize(d) {
  if (d.t === "arr") return { t: "arr", v: d.v.map(normalize) };
  if (d.t === "obj") {
    return { t: "obj", v: d.v.map(([k, e, x]) => [k, e, normalize(x)]).sort(([a], [b]) => (a < b ? -1 : a > b ? 1 : 0)) };
  }
  return d;
}

function mutate(text) {
  const alphabet = ['"', "\\", "{", "}", "[", "]", ",", ":", "0", "1", "-", ".", "e", "u", " ", "\n", "t", "n", "\u00a0", "\t"];
  const chars = [...text];
  for (let i = 1 + Math.floor(random() * 2); i > 0; i--) {
    const at = Math.floor(random() * (chars.length + 1));
    if (random() < 0.5 && chars.length) chars.splice(at, 1);
    else chars.splice(at, 0, pick(alphabet));
  }
  return chars.join("");
}

const curatedText = ["0", "-0", "01", "-", "1.", ".5", "1e5", "1.0", "-01", "9007199254740993",
  "\"\\u0041\"", "\"\\ud800\"", "\"\\ud83d\\ude00\"", "\"\\x41\"", "\"a\tb\"", " [1 , 2 ] ",
  "{\"a\":1,\"a\":2}", "{\"__proto__\":1}", "tru", "nul", "[1,]", "{,}", "[", "\u00a0null", "null x",
  "\"\\/\"", "{\"a\" : [true,false,null] }", "\"", "\"\\u00e9\"", "[[[[]]]]", "{\"\":\"\"}"];

const count = Number(countArg);
const representable = v => {
  try {
    describe(v);
    return true;
  } catch (error) {
    if (error instanceof Unrepresentable) return false;
    throw error;
  }
};
const printCases = Array.from({ length: count }, () => value(3)).filter(representable);
const parseCases = [...curatedText];
for (let i = 0; i < count; i++) {
  const text = JSON.stringify(value(3)) ?? "undefined";
  parseCases.push(text, mutate(text));
}

const inputs = [
  ...printCases.map(v => JSON.stringify({ print: describe(v) })),
  ...parseCases.map(text => JSON.stringify({ parse: text })),
];
const lean = spawnSync("lean", ["--run", "proof/BrowserBoundary.lean", "check-guards"], {
  input: inputs.join("\n") + "\n", encoding: "utf8", maxBuffer: 1 << 28,
});
if (lean.status !== 0) {
  console.error(lean.stderr);
  throw new Error(`lean check-guards exited with ${lean.status}`);
}
const answers = lean.stdout.trim().split("\n").map(line => JSON.parse(line));
if (answers.length !== inputs.length) throw new Error(`expected ${inputs.length} answers, got ${answers.length}`);

const failures = [];
const tally = { printed: 0, unprinted: 0, parsed: 0, syntax: 0, unmodelled: 0 };
printCases.forEach((v, i) => {
  const answer = answers[i];
  if (answer.error) failures.push(`print ${inputs[i]}: ${answer.error}`);
  else if (answer.none) tally.unprinted++;
  else if (answer.text !== JSON.stringify(v)) {
    failures.push(`print ${inputs[i]}\n  model: ${JSON.stringify(answer.text)}\n  v8:    ${JSON.stringify(JSON.stringify(v))}`);
  } else tally.printed++;
});
parseCases.forEach((text, j) => {
  const answer = answers[printCases.length + j];
  let v8;
  try {
    v8 = { value: normalize(describe(JSON.parse(text))) };
  } catch (error) {
    if (error instanceof Unrepresentable) v8 = { unrepresentable: true };
    else if (error instanceof SyntaxError) v8 = { syntax: true };
    else throw error;
  }
  if (answer.error) failures.push(`parse ${JSON.stringify(text)}: ${answer.error}`);
  else if (answer.unmodelled || v8.unrepresentable) tally.unmodelled++;
  else {
    const model = answer.syntax ? { syntax: true } : { value: normalize(answer.value) };
    if (JSON.stringify(model) !== JSON.stringify(v8)) {
      failures.push(`parse ${JSON.stringify(text)}\n  model: ${JSON.stringify(model)}\n  v8:    ${JSON.stringify(v8)}`);
    } else tally[answer.syntax ? "syntax" : "parsed"]++;
  }
});

if (failures.length) {
  console.error(`${failures.length} JSON cases disagree with V8:`);
  console.error(failures.slice(0, 20).join("\n"));
  process.exit(1);
}
for (const [kind, n] of Object.entries(tally)) {
  if (n === 0) {
    console.error(`no ${kind} cases: the generator needs widening`);
    process.exit(1);
  }
}
console.log(`Lean JSON model agrees with V8: ${tally.printed} printed (${tally.unprinted} outside the model), ` +
  `${tally.parsed} parsed, ${tally.syntax} syntax errors (${tally.unmodelled} unmodelled).`);
