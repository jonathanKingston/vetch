#!/usr/bin/env node
// Differential check of the JsCore specification (proof/JsCore.lean) against Node.
//
// Usage:
//   node tools/js_core_fuzz.mjs [--cases N] [--seed S] --scalar path/to/scalar.mjs
//       [--counter path/to/counter.mjs] [--scanner path/to/scanner.mjs --scalar-add path]
//       [--max-stuck 0.02] [--show-stuck 1]
//       -- <command that runs proof/JsCoreRun.lean>
//
// It generates random programs in the JsCore subset, runs each one in Node and
// in the Lean specification, and fails on any disagreement:
//   * the spec returns a value and Node returns a different one or throws,
//   * the spec throws and Node returns,
//   * the spec accepts a module that Node refuses to load.
// The spec may also be stuck (outside its model) or run out of fuel; those
// cases are counted, not compared. The spec must reject every program in
// REJECTED below, and it must accept every generated program.
//
// When given the shipped counter and scanner modules, it also runs them on
// random valid and invalid inputs.
import { spawnSync } from 'node:child_process';
import { mkdtempSync, mkdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';
import assert from 'node:assert/strict';
import { checkLean, checkAnswer } from './js_core_mutant_evidence.mjs';

const argv = process.argv.slice(2);
const split = argv.indexOf('--');
if (split < 0) throw new Error('missing -- <JsCoreRun command>');
const runner = argv.slice(split + 1);
const options = {};
for (let i = 0; i < split; i += 2) options[argv[i].replace(/^--/, '')] = argv[i + 1];
const report = options['mutation-report'] === '1';
const cases = Number(options.cases ?? 2000);
let seed = Number(options.seed ?? 1);
if (!options.scalar) throw new Error('--scalar is required');
const scalarText = readFileSync(options.scalar, 'utf8');

// mulberry32
function random() {
  seed = (seed + 0x6d2b79f5) | 0;
  let t = seed;
  t = Math.imul(t ^ (t >>> 15), t | 1);
  t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
  return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
}
const int = n => Math.floor(random() * n);
const pick = xs => xs[int(xs.length)];
const chance = p => random() < p;

// ---------------------------------------------------------------- values

const BOUNDARY = [0, 1, 2, 9, 10, 35, 255, 256, 65535, 2147483647, 2147483648, 4294967294, 4294967295];
const STRINGS = ['', 'a', 'number', 'boolean', 'object', 'string', 'undefined', 'x y'];

function randomNum() {
  if (chance(0.4)) return pick(BOUNDARY);
  if (chance(0.1)) return -int(1000);
  return int(1000);
}
function randomValue(type) {
  switch (type) {
    case 'num': return { t: 'num', v: randomNum() };
    case 'bool': return { t: 'bool', v: chance(0.5) };
    case 'str': return { t: 'str', v: pick(STRINGS) };
    case 'rec': return { t: 'record', v: [['count', randomValue('num')], ['flag', randomValue('bool')]] };
    case 'bytes': return { t: 'bytes', v: Array.from({ length: int(12) }, () => pick([10, 32, 35, 0, 255, int(256)])) };
    default: return pick([{ t: 'undef' }, { t: 'null' }, randomValue('num')]);
  }
}
function toJs(v) {
  switch (v.t) {
    case 'num': case 'bool': case 'str': return v.v;
    case 'undef': return undefined;
    case 'null': return null;
    case 'bytes': return new Uint8Array(v.v);
    case 'record': return Object.fromEntries(v.v.map(([k, x]) => [k, toJs(x)]));
  }
  throw new Error(`bad value ${JSON.stringify(v)}`);
}
function encode(v, depth = 8) {
  if (depth === 0) return { t: 'deep' };
  if (v === undefined) return { t: 'undef' };
  if (v === null) return { t: 'null' };
  if (typeof v === 'number') {
    return Number.isInteger(v) && !Object.is(v, -0) ? { t: 'num', v } : { t: 'non-integer', v: String(v) };
  }
  if (typeof v === 'boolean') return { t: 'bool', v };
  if (typeof v === 'string') return { t: 'str', v };
  if (v instanceof Uint8Array) return { t: 'bytes', v: [...v] };
  if (Array.isArray(v)) return { t: 'array', v: v.map(x => encode(x, depth - 1)) };
  if (v instanceof Error) return { t: 'error' };
  if (typeof v === 'object' && Object.getPrototypeOf(v) === Object.prototype) {
    return { t: 'record', v: Object.keys(v).map(k => [k, encode(v[k], depth - 1)]) };
  }
  return { t: 'other', v: String(v) };
}

// ---------------------------------------------------------------- generator

const GUARDS = `function $bool(value) {
  if (typeof value !== "boolean") throw new TypeError("Expected a Rust bool");
}

function $u32(value) {
  if (!Number.isInteger(value) || value < 0 || value > 0xffffffff) {
    throw new RangeError("Expected a Rust u32");
  }
}

function $bytes(value) {
  if (!(value instanceof Uint8Array) || value.length > 0xffffffff) {
    throw new TypeError("Expected a Rust byte slice");
  }
}
`;
const TYPES = ['num', 'bool', 'str', 'rec'];

class Program {
  constructor() {
    this.functions = [];
    this.fresh = 0;
    this.labels = 0;
  }
  name(prefix) { return `${prefix}${this.fresh++}`; }
}

// A scope is a list of { name, type, mutable }.
function vars(scope, type, mutableOnly = false) {
  return scope.filter(v => v.type === type && (!mutableOnly || v.mutable));
}

function numLiteral() {
  const n = randomNum();
  if (n < 0) return `(0 - ${-n})`;
  return chance(0.1) ? `0x${n.toString(16)}` : String(n);
}

// ECMAScript precedence levels, loosest first. A generated expression carries
// its level so operands are parenthesized exactly when the grammar needs it
// (and occasionally when it does not).
const OR = 0, AND = 1, EQ = 2, REL = 3, ADD = 4, UNARY = 5, ATOM = 6;
const E = (s, p) => ({ s, p });
const at = (e, p) => (e.p >= p && !chance(0.1) ? e.s : `(${e.s})`);
const binary = (l, op, r, p) => E(`${at(l, p)} ${op} ${at(r, p + 1)}`, p);

function expr(cx, type, depth) { return gen(cx, type, depth).s; }

function textHash(text) {
  let h = 0x811c9dc5;
  for (let i = 0; i < text.length; i++) h = Math.imul(h ^ text.charCodeAt(i), 0x01000193) >>> 0;
  return h;
}

function gen(cx, type, depth) {
  const leaf = depth <= 0 || chance(0.3);
  const vs = vars(cx.scope, type);
  if (type === 'any') {
    if (chance(0.2)) return E(pick(['null', 'undefined']), ATOM);
    return gen(cx, pick(TYPES), depth);
  }
  if (leaf) {
    if (vs.length && chance(0.7)) return E(pick(vs).name, ATOM);
    switch (type) {
      case 'num': { const n = numLiteral(); return E(n, n.startsWith('(') ? ATOM : ATOM); }
      case 'bool': return E(pick(['true', 'false']), ATOM);
      case 'str': return E(JSON.stringify(pick(STRINGS)), ATOM);
      case 'rec': return E(`{ count: ${numLiteral()}, flag: ${pick(['true', 'false'])} }`, ATOM);
    }
  }
  const d = depth - 1;
  const g = t => gen(cx, t, d);
  const bytes = vars(cx.scope, 'bytes');
  const calls = callable(cx).filter(f => f.ret === type);
  const index = () => (chance(0.6) ? String(pick([0, 1, 2, 3, 5, 11, 12, 40])) : g('num').s);
  switch (type) {
    case 'num': {
      const options = [
        () => binary(g('num'), '+', g('num'), ADD),
        () => binary(g('num'), '-', g('num'), ADD),
        () => E(`$add(${g('num').s}, ${g('num').s})`, ATOM),
        () => E(`$sub(${g('num').s}, ${g('num').s})`, ATOM),
        () => E(`${at(g('rec'), ATOM)}.count`, ATOM),
      ];
      if (bytes.length) {
        options.push(() => E(`${pick(bytes).name}.length`, ATOM));
      }
      if (calls.length) options.push(() => E(call(cx, pick(calls), d), ATOM));
      // Wrap some numbers in Number(...), chosen by a hash of the text so the
      // random stream (and so every other generated program) is unchanged.
      const e = pick(options)();
      return textHash(e.s) % 8 === 0 ? E(`Number(${e.s})`, ATOM) : e;
    }
    case 'bool': {
      const any = () => g('any');
      const options = [
        () => E(`!${at(g('bool'), UNARY)}`, UNARY),
        () => binary(g('bool'), '&&', g('bool'), AND),
        () => binary(g('bool'), '||', g('bool'), OR),
        () => binary(g('num'), pick(['<', '>', '<=', '>=']), g('num'), REL),
        () => {
          // Equal operands separate strict from non-strict comparisons.
          const x = chance(0.5) && vars(cx.scope, 'num').length ? pick(vars(cx.scope, 'num')).name : String(pick(BOUNDARY));
          return E(`${x} ${pick(['<', '>', '<=', '>=', '===', '!=='])} ${x}`, REL);
        },
        () => binary(any(), pick(['===', '!==']), any(), EQ),
        () => binary(E(`typeof ${at(any(), UNARY)}`, UNARY), pick(['===', '!==']),
          E(JSON.stringify(pick(STRINGS)), ATOM), EQ),
        () => E(`Number.isInteger(${any().s})`, ATOM),
        () => {
          // Parameters may be missing at a call, and then read as undefined.
          const params = cx.scope.filter(v => v.name.startsWith('p'));
          return params.length ? E(`${pick(params).name} === undefined`, EQ) : E('true', ATOM);
        },
        () => E(`${at(any(), REL)} instanceof Uint8Array`, REL),
        () => E(`${pick(['$lt', '$gt'])}(${g('num').s}, ${g('num').s})`, ATOM),
        () => E(`${at(g('rec'), ATOM)}.flag`, ATOM),
        // A record parameter may be missing, so its field read throws.
        () => E(`typeof ${at(g('rec'), ATOM)}.${pick(['count', 'flag'])} === "boolean"`, EQ),
      ];
      if (bytes.length) {
        const b = () => pick(bytes).name;
        options.push(() => E(`${b()}[${index()}] === ${pick([10, 32, 35, 0])}`, EQ));
        options.push(() => E(`typeof ${b()}[${index()}] === "undefined"`, EQ));
        options.push(() => E(`${b()}[${index()}] === undefined`, EQ));
      }
      if (calls.length) options.push(() => E(call(cx, pick(calls), d), ATOM));
      return pick(options)();
    }
    case 'str': {
      const options = [() => E(`typeof ${at(g('any'), UNARY)}`, UNARY)];
      if (calls.length) options.push(() => E(call(cx, pick(calls), d), ATOM));
      return pick(options)();
    }
    case 'rec': {
      const options = [() => E(`{ count: ${g('num').s}, flag: ${g('bool').s} }`, ATOM)];
      if (vs.length) options.push(() => E(pick(vs).name, ATOM));
      if (calls.length) options.push(() => E(call(cx, pick(calls), d), ATOM));
      return pick(options)();
    }
  }
  throw new Error(`no generator for ${type}`);
}

// Functions that take a byte slice are called only where one is in scope.
function callable(cx) {
  const bytes = vars(cx.scope, 'bytes').length > 0;
  return cx.program.functions.filter(f => bytes || f.params.every(p => p.type !== 'bytes'));
}

function call(cx, f, depth) {
  const args = f.params.map(p => (p.type === 'bytes' ? (vars(cx.scope, 'bytes')[0]?.name ?? 'undefined') : expr(cx, p.type, depth)));
  // JavaScript pads missing arguments with undefined and ignores extras.
  if (chance(0.1) && args.length) args.pop();
  if (chance(0.05)) args.push(expr(cx, 'num', 0));
  return `${f.name}(${args.join(', ')})`;
}

function indent(lines, n = 1) { return lines.map(l => '  '.repeat(n) + l); }

function block(cx, depth, budget) {
  const saved = cx.scope.length;
  const lines = [];
  const count = 1 + int(budget);
  for (let i = 0; i < count; i++) lines.push(...stmt(cx, depth));
  cx.scope.length = saved;
  return lines;
}

function stmt(cx, depth) {
  const options = [
    () => {
      const type = pick(TYPES);
      const name = cx.program.name('l');
      const constant = chance(0.3);
      const init = expr(cx, type, 2);
      cx.scope.push({ name, type, mutable: !constant });
      return [`${constant ? 'const' : 'let'} ${name} = ${init};`];
    },
    () => {
      const type = pick(TYPES);
      const targets = vars(cx.scope, type, true);
      if (!targets.length) return [];
      return [`${pick(targets).name} = ${expr(cx, type, 2)};`];
    },
    () => {
      const targets = vars(cx.scope, 'num', true);
      if (!targets.length) return [];
      return [`${pick(targets).name} ${pick(['+=', '-='])} ${expr(cx, 'num', 1)};`];
    },
    () => {
      const recs = vars(cx.scope, 'rec');
      if (!recs.length) return [];
      const r = pick(recs).name;
      return pick([
        () => [`${r}.count = ${expr(cx, 'num', 1)};`],
        () => [`${r}.count += ${expr(cx, 'num', 1)};`],
        () => [`${r}.flag = ${expr(cx, 'bool', 1)};`],
      ])();
    },
    () => {
      // Assigning a constant throws a TypeError.
      const consts = cx.scope.filter(v => !v.mutable && chance(0.2));
      if (!consts.length) return [];
      const v = pick(consts);
      return [`${v.name} = ${expr(cx, v.type, 0)};`];
    },
    () => {
      const [guard, type] = pick([['$u32', 'num'], ['$bool', 'bool'], ['$bytes', 'bytes']]);
      const arg = chance(0.8) && vars(cx.scope, type).length ? pick(vars(cx.scope, type)).name : expr(cx, 'any', 1);
      return [`${guard}(${arg});`];
    },
    // The trace records which statements ran, and how often.
    () => [`${cx.trace} = ${cx.trace} + ${1 + int(999)};`],
    () => [`${cx.trace} += ${1 + int(999)};`],
    () => {
      const fs = callable(cx);
      if (!fs.length) return [];
      return [`${call(cx, pick(fs), 1)};`];
    },
    () => (chance(0.3) ? [`throw new ${pick(['Error', 'TypeError', 'RangeError'])}("stop");`] : []),
    () => (chance(0.5) ? [returnStmt(cx)] : []),
  ];
  if (depth > 0) {
    options.push(
      () => {
        const c = expr(cx, 'bool', 2);
        const yes = block(cx, depth - 1, 3);
        if (chance(0.2)) {
          // A single-statement body without braces.
          const saved = cx.scope.length;
          const single = stmt(cx, 0);
          cx.scope.length = saved;
          if (single.length === 1 && !/^(let|const) /.test(single[0])) return [`if (${c}) ${single[0]}`];
        }
        if (chance(0.5)) return [`if (${c}) {`, ...indent(yes), '}'];
        const no = block(cx, depth - 1, 3);
        if (chance(0.3)) {
          const c2 = expr(cx, 'bool', 1);
          return [`if (${c}) {`, ...indent(yes), `} else if (${c2}) {`, ...indent(no), '}'];
        }
        return [`if (${c}) {`, ...indent(yes), '} else {', ...indent(no), '}'];
      },
      () => {
        // Bounded loop: the counter is incremented first and never assigned elsewhere.
        const counter = cx.program.name('i');
        const label = chance(0.7) ? `$loop${cx.program.labels++}` : null;
        const limit = 1 + int(5);
        cx.loops.push(label);
        const body = block(cx, depth - 1, 3);
        cx.loops.pop();
        const head = `${label ? `${label}: ` : ''}while (${counter} < ${limit}) {`;
        // Trace lines before and after the body show which iterations ran and
        // how far each got, so a jump to the wrong place is observable.
        return [`let ${counter} = 0;`, head, `  ${counter} += 1;`,
          `  ${cx.trace} = ${cx.trace} + ${1 + int(99)};`, ...indent(body),
          `  ${cx.trace} = ${cx.trace} + ${100 + int(900)};`, '}',
          `${cx.trace} = ${cx.trace} - ${1 + int(9)};`];
      },
      () => {
        const subject = chance(0.5) ? expr(cx, 'num', 1) : expr(cx, pick(TYPES), 1);
        const labels = [...new Set(Array.from({ length: 1 + int(4) }, () => pick([0, 1, 2, 10, 32, 35, '"a"', '"number"'])))];
        const clauses = labels.map(l => ({ head: `case ${l}:` }));
        if (chance(0.6)) clauses.splice(int(clauses.length + 1), 0, { head: 'default:' });
        cx.switches += 1;
        const lines = [`switch (${subject}) {`];
        for (const c of clauses) {
          lines.push(`  ${c.head}`);
          const body = block(cx, depth - 1, 2);
          if (chance(0.7)) body.push('break;');
          // Clause statements share the switch's scope, so declarations get braces.
          if (chance(0.7) || body.some(l => /^(let|const) /.test(l))) lines.push('  {', ...indent(body, 2), '  }');
          else lines.push(...indent(body, 2));
        }
        lines.push('}');
        cx.switches -= 1;
        return lines;
      },
    );
  }
  // Nested loops make labelled jumps that skip the innermost loop.
  if (depth > 0 && cx.loops.length === 1) {
    const loop = options[options.length - 2];
    options.push(loop, loop);
  }
  if (cx.loops.length) {
    const labels = cx.loops.filter(Boolean);
    options.push(() => [pick(['break;', 'continue;'])]);
    if (labels.length) {
      // Prefer the outermost label, which differs from the innermost loop.
      const target = () => (chance(0.6) ? labels[0] : pick(labels));
      options.push(() => [`${pick(['break', 'continue'])} ${target()};`]);
      options.push(() => [`if (${expr(cx, 'bool', 1)}) ${pick(['break', 'continue'])} ${target()};`]);
    }
  }
  return pick(options)();
}

// The exported function usually returns its trace with the result.
function returnStmt(cx) {
  if (cx.exported && chance(0.8)) return `return { count: ${cx.trace}, flag: ${expr(cx, 'bool', 2)} };`;
  return `return ${expr(cx, cx.ret, 2)};`;
}

function generateFunction(program, exported) {
  const params = Array.from({ length: int(4) }, () => ({
    name: program.name('p'), type: pick([...TYPES, 'bytes']),
  }));
  const ret = pick(TYPES);
  const name = program.name('$f');
  const trace = program.name('t');
  const cx = { program, scope: params.map(p => ({ ...p, mutable: true })), ret, loops: [], switches: 0, trace, exported };
  const lines = [`let ${trace} = 0;`];
  if (exported || chance(0.3)) {
    for (const p of params) {
      if (p.type === 'num' && chance(0.8)) lines.push(`$u32(${p.name});`);
      if (p.type === 'bool' && chance(0.8)) lines.push(`$bool(${p.name});`);
      if (p.type === 'bytes' && chance(0.8)) lines.push(`$bytes(${p.name});`);
    }
  }
  lines.push(...block(cx, 3, 5));
  if (chance(0.9)) lines.push(returnStmt(cx));
  const f = { name, params, ret };
  const text = [`function ${name}(${params.map(p => p.name).join(', ')}) {`, ...indent(lines), '}'].join('\n');
  program.functions.push(f);
  return text;
}

function generateCase() {
  const program = new Program();
  const parts = [
    '// Generated by tools/js_core_fuzz.mjs.',
    'import { addU32 as $add, subU32 as $sub, ltU32 as $lt, gtU32 as $gt } from "./scalar.mjs";',
    '',
    GUARDS,
  ];
  const n = 1 + int(3);
  for (let i = 0; i < n; i++) parts.push(generateFunction(program, i === n - 1), '');
  const entry = program.functions[n - 1];
  parts.push(`export { ${entry.name} as entry };`);
  const args = entry.params.map(p => (chance(0.1) ? randomValue(pick([...TYPES, 'bytes', 'any'])) : randomValue(p.type)));
  return {
    modules: [['main.mjs', parts.join('\n') + '\n'], ['./scalar.mjs', scalarText]],
    entry: 'main.mjs', export: 'entry', args, fuel: Number(options.fuel ?? 20000),
  };
}

// ---------------------------------------------------------------- programs the spec must reject

const wrap = body => `function $f(a) {\n${body}\n}\nexport { $f as entry };\n`;
const REJECTED = [
  ['return followed by a line break', wrap('  return\n  1;')],
  ['throw followed by a line break', wrap('  throw\n  new Error("x");')],
  ['missing semicolon', wrap('  let x = 1\n  return x;')],
  ['loose equality', wrap('  return a == 1;')],
  ['loose inequality', wrap('  return a != 1;')],
  ['fraction', wrap('  return 1.5;')],
  ['exponent', wrap('  return 1e3;')],
  ['legacy octal', wrap('  return 010;')],
  ['BigInt', wrap('  return 1n;')],
  ['inexact numeral', wrap('  return 9007199254740993;')],
  ['empty hex', wrap('  return 0x;')],
  ['string escape', wrap('  return "a\\n";')],
  ['single quotes', wrap("  return 'a';")],
  ['unary minus', wrap('  return -1;')],
  ['increment', wrap('  let x = 1;\n  x++;\n  return x;')],
  ['var', wrap('  var x = 1;\n  return x;')],
  ['block comment', wrap('  /* c */ return 1;')],
  ['carriage return', wrap('  return 1;\r')],
  ['non-ASCII identifier', wrap('  let é = 1;\n  return é;')],
  ['arrow function', wrap('  return x => 1;')],
  ['method call', wrap('  return a.b();')],
  ['computed call', wrap('  return a[0](1);')],
  ['duplicate let', wrap('  let x = 1;\n  let x = 2;\n  return x;')],
  ['let shadows a parameter', wrap('  let a = 1;\n  return a;')],
  ['declaration as an if body', wrap('  if (true) let x = 1;\n  return 1;')],
  ['const without initializer', wrap('  const x;\n  return 1;')],
  ['break outside a loop', wrap('  break;')],
  ['continue in a switch', wrap('  switch (a) {\n    case 1:\n      continue;\n  }')],
  ['unknown label', wrap('  while (true) {\n    continue $x;\n  }')],
  ['duplicate nested label', wrap('  $l: while (true) {\n    $l: while (true) {\n      break $l;\n    }\n  }')],
  ['two defaults', wrap('  switch (a) {\n    default:\n      break;\n    default:\n      break;\n  }')],
  ['duplicate parameter', 'function $f(a, a) {\n  return 1;\n}\nexport { $f as entry };\n'],
  ['duplicate function', 'function $f() {\n}\nfunction $f() {\n}\nexport { $f as entry };\n'],
  ['export of an unknown name', 'function $f() {\n}\nexport { $g as entry };\n'],
  ['duplicate export', 'function $f() {\n}\nexport { $f as entry, $f as entry };\n'],
  ['import of an unknown export', 'import { nope as $n } from "./scalar.mjs";\nfunction $f() {\n}\nexport { $f as entry };\n'],
  ['__proto__ key', wrap('  return { __proto__: 1 };')],
  ['duplicate key', wrap('  return { a: 1, a: 2 };')],
  ['duplicate computed key', wrap('  return { a: 1, ["a"]: 2 };')],
  ['computed __proto__ key', wrap('  return { ["__proto__"]: 1 };')],
  ['dynamic key', wrap('  return { [a]: 1 };')],
  ['array hole', wrap('  return [1,,2];')],
  ['array trailing comma', wrap('  return [1,];')],
  ['negative subscript', wrap('  return a[-1];')],
  ['dynamic store', wrap('  const b = [1]; b[a] = 2; return b;')],
  ['effectful void', wrap('  return void f();')],
  ['void precedence', wrap('  return void 0[f()];')],
  ['reserved binding', wrap('  let undefined = 1;\n  return 1;')],
  ['top-level statement', 'let x = 1;\nfunction $f() {\n}\nexport { $f as entry };\n'],
  ['trailing comma', wrap('  return { a: 1, };')],
  ['bare expression statement', wrap('  a;\n  return 1;')],
  ['continue to a block label', wrap('  $b: {\n    while (true) {\n      continue $b;\n    }\n  }')],
  ['duplicate block label', wrap('  $b: {\n    $b: {\n      break $b;\n    }\n  }')],
  ['block label reused by a loop', wrap('  $b: {\n    $b: while (true) {\n      break $b;\n    }\n  }')],
  ['break to a closed block label', wrap('  $b: {\n  }\n  while (true) {\n    break $b;\n  }')],
  ['labelled return', wrap('  $b: return 1;')],
  ['remainder assignment', wrap('  let x = 7;\n  x %= 2;\n  return x;')],
  ['multiplication', wrap('  return a.length * 2;')],
];

// ---------------------------------------------------------------- running

function runSpec(batch) {
  const input = batch.map(c => JSON.stringify(c)).join('\n') + '\n';
  const result = spawnSync(runner[0], runner.slice(1), { input, encoding: 'utf8', maxBuffer: 1 << 28 });
  checkLean(result, 'JsCore runner');
  const lines = result.stdout.trim().split('\n').map(l => JSON.parse(l));
  assert.equal(lines.length, batch.length, 'spec runner answered every case');
  lines.forEach(checkAnswer);
  return lines;
}

const root = mkdtempSync(join(tmpdir(), 'js-core-fuzz-'));
let caseIndex = 0;
async function runNode(c) {
  const dir = join(root, String(caseIndex++));
  mkdirSync(dir);
  for (const [path, text] of c.modules) writeFileSync(join(dir, path.replace(/^\.\//, '')), text);
  let module;
  try {
    module = await import(pathToFileURL(join(dir, c.entry.replace(/^\.\//, ''))).href);
  } catch (error) {
    return { load: String(error) };
  }
  const args = c.args.map(toJs);
  let output;
  try {
    output = module[c.export](...args);
  } catch (error) {
    if (error?.code || /maximum call stack|out of memory|allocation failed/i.test(String(error))) throw error;
    return { throw: true };
  }
  return { value: encode(output) };
}

function compare(c, spec, node) {
  if (spec.reject) return node.load ? 'agree-reject' : 'reject';
  if (node.load) return 'spec-accepts-invalid';
  if (spec.fault) return spec.fault;
  if (spec.throw) return node.throw ? 'agree-throw' : 'mismatch';
  if (node.throw) return 'mismatch';
  return JSON.stringify(spec.value) === JSON.stringify(node.value) ? 'agree-value' : 'mismatch';
}

const failures = [];
const tally = {};
let rejected = 0;
let first = null;

// 1. The spec rejects every program outside its syntax.
{
  const batch = REJECTED.map(([, text]) => ({
    modules: [['main.mjs', text], ['./scalar.mjs', scalarText]], entry: 'main.mjs', export: 'entry', args: [], fuel: 1000,
  }));
  const answers = runSpec(batch);
  REJECTED.forEach(([label], i) => {
    if (!answers[i].reject) failures.push(`spec accepted rejected program: ${label}`);
  });
  rejected = REJECTED.length - failures.length;
  if (!report) console.log(`rejected programs: ${rejected}/${REJECTED.length}`);
}

// The dense subset has no allowance for stuck executions. Check identities
// through writes, the order of element evaluation, and literal byte indexing.
const dense = [
  'const b = [a[0], a[1]]; const c = b; c[1] = 4; return b;',
  'const b = [1]; const c = [b[0]]; c[0] = 8; return [b, c, b === c];',
  'const b = [1, 2]; const c = [b, b]; c[0][1] = 7; return c[1][1];',
  'const b = [2]; return [b[0], put(b), b[0]];',
  'let b = [3]; const r = { count: 4 }; const c = b; b[0] = r; b = r; c[0].count = 5; return b.count;',
  'const b = { ["count"]: [9] }; return [b.count[0], void 0, typeof void 0];',
  'return [a[0x1], a[2], a.length];',
  'const b = { ["value"]: a["length"] }; b["value"] = b["value"] + 1; return [b.value, b["value"]];',
  'const b = null; const c = { ["value"]: 3 }; return [b === null, c !== null, c === null, b !== null];',
  'let r = 0; $b: { if (a[0] === 5) { r = 1; break $b; } r = 2; } return r;',
  'let r = 0; $b: { if (a[0] === 6) { r = 1; break $b; } r = 2; } return r;',
  'let r = 0; $o: { while (true) { $b: { r = r + 1; if (r === 3) { break $o; } break $b; } } } return r;',
  'let r = 0; $l: while (r < 3) { $b: { r = r + 1; continue $l; } } return r;',
  'let r = 0; while (r < 4) { $b: { r = r + 1; if (r === 2) { break; } } } return r;',
  '$b: { const x = 1; break $b; } const x = 2; return x;',
  'let r = 0; $b: { $c: { r = 1; break $b; } r = 2; } return r;',
  'return [a[0] % 4, a[1] % 6, 7 % 7, 0 % 3, 4294967295 % 256, 1 + 9 % 4, 9 % 4 + 1, 17 % 9 % 5];',
  'return [a.length % 2 === 0, a[0] % 256 === a[0]];',
].map(body => ({
  modules: [['main.mjs', 'function put(b) { b[0] = 3; return void 0; }\n' + wrap(body)]],
  entry: 'main.mjs', export: 'entry', args: [{ t: 'bytes', v: [5, 6] }], fuel: 1000,
}));

// 2. Shipped modules on random inputs.
const shipped = [];
if (options.counter) {
  const counter = readFileSync(options.counter, 'utf8');
  for (let i = 0; i < 200; i++) {
    shipped.push({
      modules: [['counter.mjs', counter], ['./scalar.mjs', scalarText]], entry: 'counter.mjs',
      export: pick(['update', 'update_mut']),
      args: [chance(0.9) ? randomValue('num') : randomValue('any'), chance(0.9) ? randomValue('bool') : randomValue('num')],
      fuel: 100000,
    });
  }
}
if (options.scanner) {
  const scanner = readFileSync(options.scanner, 'utf8');
  const scalarAdd = readFileSync(options['scalar-add'], 'utf8');
  for (let i = 0; i < 200; i++) {
    const bytes = { t: 'bytes', v: Array.from({ length: int(40) }, () => pick([10, 32, 35, 35, 97])) };
    shipped.push({
      modules: [['scanner.mjs', scanner], ['./scalar-add.mjs', scalarAdd]], entry: 'scanner.mjs', export: 'scan',
      args: [chance(0.95) ? bytes : randomValue('rec'), { t: 'num', v: pick([0, 1, 2, 3, 4294967295]) },
        { t: 'num', v: chance(0.9) ? int(100) : pick([4294967294, 4294967295, 4294967296]) }],
      fuel: 100000,
    });
  }
}

// 3. Random programs.
const generated = Array.from({ length: cases }, generateCase);

for (const [label, batch] of [['dense', dense], ['shipped', shipped], ['generated', generated]]) {
  if (!batch.length) continue;
  const answers = runSpec(batch);
  const counts = {};
  for (let i = 0; i < batch.length; i++) {
    const node = await runNode(batch[i]);
    const verdict = compare(batch[i], answers[i], node);
    counts[verdict] = (counts[verdict] ?? 0) + 1;
    if (verdict === 'mismatch') first ??= { batch: label, index: i, spec: answers[i], node };
    if (['mismatch', 'spec-accepts-invalid', 'reject', ...(options['show-stuck'] ? ['stuck'] : [])].includes(verdict) ||
        (label === 'dense' && verdict !== 'agree-value') ||
        (label === 'shipped' && !verdict.startsWith('agree'))) {
      if (failures.length < 5) {
        failures.push(`${label} ${verdict}: spec ${JSON.stringify(answers[i])} node ${JSON.stringify(node)}\n` +
          `args ${JSON.stringify(batch[i].args)}\n${batch[i].modules[0][1]}`);
      } else failures.push(`${label} ${verdict}`);
    }
  }
  tally[label] = counts;
  if (!report) console.log(`${label}: ${JSON.stringify(counts)}`);
}

rmSync(root, { recursive: true, force: true });
// The generator stays inside the model, so a spec change that makes ordinary
// programs stuck is a regression even though stuck cases are never compared.
const stuck = (tally.generated?.stuck ?? 0) + (tally.generated?.fuel ?? 0);
const maxStuck = Math.max(5, Math.ceil(cases * Number(options['max-stuck'] ?? 0.02)));
if (stuck > maxStuck) failures.push(`${stuck} of ${cases} generated programs were stuck or out of fuel (limit ${maxStuck})`);
if (report) {
  console.log(JSON.stringify({ seed: Number(options.seed), rejected, tally, first }));
  process.exitCode = failures.length ? 1 : 0;
} else if (failures.length) {
  console.error(`${failures.length} failure(s):\n` + failures.slice(0, 5).join('\n\n'));
  process.exitCode = 1;
} else {
  console.log('JsCore agrees with Node on every compared case.');
}
