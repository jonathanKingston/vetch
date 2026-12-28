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
    // Integers past 2^53 compare by their exact value (as the runner prints them).
    if (Number.isInteger(v) && !Number.isSafeInteger(v)) return { t: 'num', v: 'big:' + BigInt(v) };
    return Number.isInteger(v) && !Object.is(v, -0) ? { t: 'num', v } : { t: 'non-integer', v: String(v) };
  }
  if (typeof v === 'bigint') return { t: 'bigint', v: String(v) };
  if (typeof v === 'boolean') return { t: 'bool', v };
  if (typeof v === 'string') return { t: 'str', v };
  if (v instanceof Uint8Array) return { t: 'bytes', v: [...v] };
  if (Array.isArray(v)) return { t: 'array', v: v.map(x => encode(x, depth - 1)) };
  if (v instanceof Error) return { t: 'error' };
  if (v instanceof Map) return { t: 'map', v: [...v].map(([k, x]) => [encode(k, depth - 1), encode(x, depth - 1)]) };
  if (v instanceof WeakMap) return { t: 'weakmap' };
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

const BITWISE_CONSTANTS = ['0', '1', '31', '32', '255', '0xffff', '2147483647', '2147483648', '4294967295',
  '4294967296', '9007199254740991'];
const CONDITIONAL_CONSTANTS = ['0', '1', '31', '255', '65535', '2147483648', '4294967295'];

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
      const h = textHash(e.s);
      if (h % 8 === 0) return E(`Number(${e.s})`, ATOM);
      // Likewise combine some numbers with a constant by a bitwise operator.
      if (h % 8 === 1) {
        // Parenthesize by hand: at() would draw from the random stream.
        const op = ['&', '|', '^', '>>>'][(h >>> 3) % 4];
        const k = BITWISE_CONSTANTS[(h >>> 5) % BITWISE_CONSTANTS.length];
        const operand = e.p > ADD ? e.s : `(${e.s})`;
        // Keep the level of `e` so that enclosing at() calls draw as before.
        return E((h >>> 9) % 2 ? `(${operand} ${op} ${k})` : `(${k} ${op} ${operand})`, e.p);
      }
      // Likewise choose between some numbers and a constant with a conditional
      // (nested on the right in half of them). Parenthesize by hand, and keep
      // the level of `e`: at() would draw from the random stream.
      if (h % 16 === 2) {
        const operand = e.p > ADD ? e.s : `(${e.s})`;
        const k = CONDITIONAL_CONSTANTS[(h >>> 5) % CONDITIONAL_CONSTANTS.length];
        const test = [`${operand} < ${k}`, `${k} <= ${operand}`, `${operand} === ${k}`, `${operand} > 1`][(h >>> 9) % 4];
        return E((h >>> 11) % 2 ? `(${test} ? ${operand} : ${k})` : `(${test} ? ${k} : ${operand} < 2 ? 1 : 2)`, e.p);
      }
      return e;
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
        // Keep loop progress independent of the assignment operator under test.
        // An incorrect += can otherwise stick at two for 20,000 iterations.
        // The generated bodies and a separate dense case exercise +=.
        const counter = cx.program.name('i');
        const label = chance(0.7) ? `$loop${cx.program.labels++}` : null;
        const limit = 1 + int(5);
        cx.loops.push(label);
        const body = block(cx, depth - 1, 3);
        cx.loops.pop();
        const head = `${label ? `${label}: ` : ''}while (${counter} < ${limit}) {`;
        // Trace lines before and after the body show which iterations ran and
        // how far each got, so a jump to the wrong place is observable.
        return [`let ${counter} = 0;`, head, `  ${counter} = ${counter} + 1;`,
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
  ['unmodeled method', wrap('return a.toWellFormed();')],
  ['well-formedness with argument', wrap('return a.isWellFormed(1);')],
  ['return followed by a line break', wrap('  return\n  1;')],
  ['throw followed by a line break', wrap('  throw\n  new Error("x");')],
  ['missing semicolon', wrap('  let x = 1\n  return x;')],
  ['loose equality', wrap('  return a == 1;')],
  ['loose inequality', wrap('  return a != 1;')],
  ['fraction', wrap('  return 1.5;')],
  ['negative exponent', wrap('  return 1e-3;')],
  ['signed exponent', wrap('  return 1e+3;')],
  ['fractional exponent', wrap('  return 1.5e3;')],
  ['exponent past 2^53', wrap('  return 1e16;')],
  ['legacy octal', wrap('  return 010;')],
  ['hex BigInt', wrap('  return 0x1n;')],
  ['BigInt with a leading zero', wrap('  return 01n;')],
  ['BigInt fraction', wrap('  return 1.5n;')],
  ['nested parameter shadowing', wrap('  { return a; let a = 0; }')],
  ['nested local shadowing', wrap('  const x = 3; { return x; const x = 2; }')],
  ['shadowing across switch cases', wrap('  switch (a[0]) { case 5: return a; case 7: let a = 0; }')],
  ['line comment ending with CR', wrap('  return 1 // end\r + 3\n;')],
  ['line comment ending with LS', wrap('  return 1 // end\u2028 + 3\n;')],
  ['line comment ending with PS', wrap('  return 1 // end\u2029 + 3\n;')],
  ['different dividend', wrap('  const q = (a - b % y) / y | 0; return q;')],
  ['different divisor', wrap('  const q = (a - a % b) / y | 0; return q;')],
  ['unexpected quotient precedence', wrap('  const q = (a - a % y) / y | 0 + 1; return q;')],
  ['quotient payload with a changed dividend', wrap('  return { value: (a - x % y) / y | 0 };')],
  ['quotient payload with a changed divisor', wrap('  return { value: (a - a % y) / z | 0 };')],
  ['quotient payload with changed precedence', wrap('  return { value: (a - a % y) / y | 0 + 1 };')],
  ['quotient payload using a call', wrap('  return { value: (a() - a() % y) / y | 0 };')],
  ['quotient payload with no normalization', wrap('  return { value: (a - a % y) / y };')],
  ['unsigned quotient with changed zero test', wrap('  return { value: y === 0 ? a : (a - a % y) / y };')],
  ['unsigned quotient with changed zero value', wrap('  return { value: a === 0 ? y : (a - a % y) / y };')],
  ['unsigned quotient with suffix', wrap('  return { value: a === 0 ? a : (a - a % y) / y + 1 };')],
  ['shadowed BigInt', wrap('  const BigInt = a; return BigInt(1);')],
  ['BigInt with two arguments', wrap('  return BigInt(1, 2);')],
  ['bare BigInt', wrap('  return BigInt;')],
  ['inexact numeral', wrap('  return 9007199254740993;')],
  ['empty hex', wrap('  return 0x;')],
  ['string escape', wrap('  return "a\\n";')],
  ['single quotes', wrap("  return 'a';")],
  ['negative zero', wrap('  return -0;')],
  ['unary minus on a name', wrap('  return -a;')],
  ['unary minus on a parenthesis', wrap('  return -(1);')],
  ['Object.is with positive zero', wrap('  return Object.is(a, 0);')],
  ['Object.is of an expression', wrap('  return Object.is(a.length, -0);')],
  ['string plus a fraction', wrap('  return "" + 1.5;')],
  ['increment', wrap('  let x = 1;\n  x++;\n  return x;')],
  ['optional chaining', wrap('  return a?.b;')],
  ['nullish coalescing', wrap('  return a ?? 1;')],
  ['conditional without else', wrap('  return a ? 1;')],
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
  ['shadowed Array', wrap('  const Array = 1; return Array.isArray(a);')],
  ['shadowed Object', wrap('  const Object = 1; return Object.hasOwn(a, "x");')],
  ['array guard with extra argument', wrap('  return Array.isArray(a, a);')],
  ['computed own check', wrap('  return Object["hasOwn"](a, "x");')],
  ['nonliteral own key', wrap('  return Object.hasOwn(a, a);')],
  ['missing own key', wrap('  return Object.hasOwn(a);')],
  ['own check with extra argument', wrap('  return Object.hasOwn(a, "x", 0);')],
  ['numeric record key', wrap('  return { ["0"]: true, length: 1 };')],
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
  ['division outside Math.floor', wrap('  return a.length / 2;')],
  ['Math.floor of a non-quotient', wrap('  return Math.floor(a.length);')],
  ['multiplication assignment', wrap('  let x = 7;\n  x *= 2;\n  return x;')],
  ['signed right shift assignment', wrap('  let x = 7;\n  x >>= 2;\n  return x;')],
  ['left shift assignment', wrap('  let x = 7;\n  x <<= 2;\n  return x;')],
  ['bitwise not', wrap('  return ~a.length;')],
  ['bitwise and assignment', wrap('  let x = 7;\n  x &= 2;\n  return x;')],
  ['unsigned shift assignment', wrap('  let x = 7;\n  x >>>= 2;\n  return x;')],
];

// ---------------------------------------------------------------- running

function runSpec(batch) {
  const input = batch.map(c => JSON.stringify(c)).join('\n') + '\n';
  const result = spawnSync(runner[0], runner.slice(1), { input, encoding: 'utf8', maxBuffer: 1 << 28 });
  checkLean(result, 'JsCore runner');
  // Keep the runner's exact digits for integers past 2^53, so rounding is compared exactly.
  const exactNumbers = (k, v, context) =>
    typeof v === 'number' && Number.isInteger(v) && !Number.isSafeInteger(v) ? 'big:' + context.source : v;
  const lines = result.stdout.trim().split('\n').map(l => JSON.parse(l, exactNumbers));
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

// 1. Distinguish syntax refusal from valid syntax outside the evaluator's model.
{
  const batch = REJECTED.map(([, text]) => ({
    modules: [['main.mjs', text], ['./scalar.mjs', scalarText]], entry: 'main.mjs', export: 'entry', args: [], fuel: 1000,
  }));
  // BigInt >> only models nonnegative operands with a count below 64.
  // The Number shift probes are mandatory comparisons in the dense suite.
  const unmodeled = [
    ['(0n - 1n) >> 1n', -1n], ['8n >> (0n - 1n)', 16n],
    ['1n >> 64n', 0n], ['1n << 64n', 18446744073709551616n],
    ['Number(9007199254740993n)', 9007199254740992],
    ['Number(18446744073709551615n)', 18446744073709551616],
    ['(0n - 1n) ^ 5n', -6n],
    // Negative integers and 2^32 - 1 are ordinary property names. A
    // computed dense read only models canonical array indices.
    ['[3][a[0] - a[1]]', undefined],
    ['[3][4294967295 + 0]', undefined],
    // Keep bare negative zero, a different outer operator and a zero divisor out.
    ['-6 * 0', -0], ['0 * -6 - 0', -0], ['-6 * 0 + 0 * 2', 0], ['-6 * 0 + 1', 1],
    ['-6 % 3', -0], ['-6 % 3 | 1', 1], ['-6 % 3 | 0 ^ 1', 1], ['1 % 0 | 0', 0],
  ];
  for (const [expr] of unmodeled) {
    batch.push({modules: [['main.mjs', wrap(`return ${expr};`)]], entry: 'main.mjs',
      export: 'entry', args: [{ t: 'bytes', v: [5, 6] }], fuel: 1000});
  }
  const answers = runSpec(batch);
  REJECTED.forEach(([label], i) => {
    if (!answers[i].reject) failures.push(`spec accepted rejected program: ${label}`);
  });
  rejected = REJECTED.length - failures.length;
  if (!report) console.log(`rejected programs: ${rejected}/${REJECTED.length}`);
  for (const [i, [expr, value]] of unmodeled.entries()) {
    const index = REJECTED.length + i;
    assert.deepEqual(await runNode(batch[index]), { value: encode(value) }, expr);
    assert.equal(answers[index].fault, 'stuck', `expected stuck: ${expr}`);
  }
}

// Every operand pair under & | ^ << >> and >>>, plus the emitter's u32
// conversions. Exercise ToInt32 / ToUint32, sign bits and counts at and past 32.
function bitwiseGrid() {
  const values = ['0', '1', '5', '31', '32', '33', '255', '65535', '2147483647', '2147483648', '4294967295',
    '4294967296', '4294967297', '9007199254740991', '9007199254740992', '(0 - 1)', '(0 - 2147483648)',
    '(0 - 4294967297)', '(0 - 9007199254740992)'];
  const bodies = [];
  for (const x of values) {
    const row = [];
    for (const y of values) {
      for (const op of ['&', '|', '^', '>>>', '>>', '<<']) row.push(`${x} ${op} ${y}`);
      row.push(`(${x} & ${y}) >>> 0`, `(${x} | ${y}) >>> 0`, `(${x} ^ ${y}) >>> 0`, `(${x} << ${y}) >>> 0`);
    }
    bodies.push(`return [${row.join(', ')}];`);
  }
  return bodies;
}

// Compare exact BigInt results without converting to Number. In particular,
// a left shift can exceed 64 bits before the emitter applies any masking.
function bigIntShifts() {
  return [0n, 1n, 1n << 32n, 1n << 63n, (1n << 64n) - 1n].map(x => {
    const row = [];
    for (const y of [0n, 1n, 31n, 32n, 63n]) {
      row.push(`(${x}n >> ${y}n) === ${x >> y}n`, `(${x}n << ${y}n) === ${x << y}n`);
    }
    return `return [${row.join(', ')}];`;
  });
}

// The dense subset has no allowance for stuck executions. Check identities
// through writes, the order of element evaluation, and literal byte indexing.
const dense = [
  'const r = { ["x"]: void 0, ["y"]: false }; return [Object.hasOwn(r, "x"), Object.hasOwn(r, "y"), Object.hasOwn(r, "z"), Object.hasOwn(r, "toString")];',
  'const r = { ["x"]: true, length: 1 }; return [Array.isArray(r), Array.isArray(a), Array.isArray([a]), Array.isArray(null), Array.isArray(1)];',
  'const b = [void 0, false]; return [Object.hasOwn(b, "0"), Object.hasOwn(b, "01"), Object.hasOwn(b, "1"), Object.hasOwn(b, "2"), Object.hasOwn(b, "length")];',
  'return [Object.hasOwn(a, "0"), Object.hasOwn(a, "1"), Object.hasOwn(a, "2"), Object.hasOwn(a, "-0"), Object.hasOwn(a, "00"), Object.hasOwn(a, "length")];',
  'return [Object.hasOwn(0n, "valueOf"), Object.hasOwn(18446744073709551615n, "0"), Array.isArray(1n)];',
  'return [Object.hasOwn(1, "valueOf"), Object.hasOwn(false, "x"), Array.isArray(void 0), Array.isArray("text")];',
  'const b = [1]; return [b[0], Array.isArray(put(b)), b[0]];',
  'const b = [null]; return [Object.hasOwn(b, "0"), b[0] !== null && Object.hasOwn(b[0], "x")];',
  'const b = [a[0], a[1]]; const c = b; c[1] = 4; return b;',
  'const b = [1]; const c = [b[0]]; c[0] = 8; return [b, c, b === c];',
  'const b = [1, 2]; const c = [b, b]; c[0][1] = 7; return c[1][1];',
  'const b = [2]; return [b[0], put(b), b[0]];',
  'const b = [void 0, false, null]; return [[].length, b.length, b["length"]];',
  // Dense arrays have no inherited index properties in the model. Require
  // exact agreement with Node at the end and at the last legal array index.
  'return [[3, 7][a.length], [3][4294967294 + 0]];',
  'const b = [3, 7]; const alias = b; const i = a[0] % 2; alias[1] = 9; return b[i];',
  // A checked byte-table read at the last slot. Distinct values expose
  // truncated indices and returning the subscript instead of the element.
  `const table = [${Array.from({ length: 256 }, (_, i) => i ^ 42).join(', ')}];
   const i = a[0] + 250;
   if (i >= table.length) { throw new Error("Rust panic"); } else {}
   return table[i];`,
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
  'const x = -7; const y = -3; return [a.length % 2 === 0, a[0] % 256 === a[0], ' +
    'x % 3 | 0, 7 % y | 0, x % y | 0, -6 % y | 0, -2147483648 % -1 | 0, 4294967295 % 4294967296 | 0];',
  'return [0 * -1 + 0, -1 * 0 + 0, -2147483648 * -1 + 0, -715827883 * 3 + 0, -46341 * 46341 + 0];',
  'return [2147483647 * 2147483647 + 0, -2147483647 * 2147483647 + 0, (2147483647 * 2147483647 + 0) > 2147483647];',
  'const b = [2]; return [(put(b) === void 0 ? b[0] : 99) * b[0] + 0, b[0]];',
  'return [a[0] * 3, a[1] * a[0], 7 * 0, 2 * 3 + 1, 1 + 2 * 3, 4294967295 * 2097152];',
  'return [4294967295 * 4294967295, 9007199254740991 * 9007199254740991, 4294967295 * 2097153, 3 * 3002399751580331, 9007199254740992 * 3];',
  'return [4294967295 * 4294967295 > 4294967295, 65536 * 65536 > 4294967295, 65535 * 65537 > 4294967295, (0 - 3) * 5, (0 - 2) * 4503599627370496];',
  ...[[-7, 3], [7, -3], [-2, -3], [-2147483648, -1], [0, -1]].map(([x, y]) =>
    `const x = ${x}; const y = ${y}; const p = { ["value"]: (x - x % y) / y | 0 }; return p.value;`),
  ...[[0, 7], [2, 3], [17, 5], [4294967295, 1], [4294967295, 2147483648]].map(([x, y]) =>
    `const x = ${x}; const y = ${y}; const p = { ["value"]: x === 0 ? x : (x - x % y) / y }; return p.value;`),
  'return [Math.floor(a[0] / 2), Math.floor(a[1] / a[0]), Math.floor(7 / 7), Math.floor(0 / 3), Math.floor(4294967295 / 4294967295)];',
  'return [a[0] & 4, a[1] | 9, a[0] ^ a[1], 1 & 2 | 4 ^ 6, 7 ^ 2 & 3, (6 | 1) === 7, (5 & 1) === 1];',
  'return [(1 | 2) === 3, 1 + 2 >>> 1, 8 >>> 1 + 1, 3 < 8 >>> 1, 6 >>> 1 >>> 1, (a[0] & 255) === a[0]];',
  'return [1 << 2 + 1, 1 + 2 << 1, 3 < 1 << 2, 1 << 2 >>> 1, 8 >>> 1 << 2, 1 << 1 << 1, a[0] << a[1], a.length >> 1, -8 >> 1, -3 >> 1, 2147483648 >> -1];',
  'return [8n >> 1n + 1n === 2n, 1n << 63n >> 62n === 2n, 1n < 5n >> 1n];',
  ...bigIntShifts(),
  'let x = 7; x += 3; x += 1; return x;',
  'return [BigInt(0), BigInt(255), BigInt(4294967295), BigInt(a[0]), BigInt(9007199254740992)];',
  'return [Number(0n), Number(4294967295n), Number(9007199254740992n), Number(0n - 1n)];',
  'const x = 18446744073709551615n; return [Number(x % 256n), Number(x % 4294967296n), x ^ 4294967295n];',
  'const x = BigInt(4294967295); return [x * x % 18446744073709551616n, (x * x >> 32n) ^ 0n];',
  // Negative number literals and the i32 guard's Object.is(v, -0).
  'return [-1, 2 - -1, -2147483648, -5 * 3, (-5) * 3, -4294967295 + 1, -1 < 0, a[0] - -1, -0x80000000, -9007199254740991];',
  'const x = a[0]; const y = 0 - 1; const z = -2147483648; return [Object.is(x, -0), Object.is(y, -0), Object.is(z, -0), Object.is(a, -0)];',
  // String concatenation with strings and safe integers (Number::toString).
  'return ["" + 5, "" + -3, "a" + "b", -7 + "", "x" + a[0], a[1] + "y", "" + 9007199254740992, "" + -9007199254740992, "" + 0, "" + (0 - 0)];',
  'return ["" + 2147483647, "" + -2147483648, "" + 4294967295, ("" + a[0]) + a[1], "" + a[0] + a[1], a[0] + a[1] + ""];',
  // String length and charCodeAt count UTF-16 code units (str::parse).
  'const s = "a" + "😀" + "b"; return [s.length, "".length, "x".length, s.charCodeAt(0), s.charCodeAt(1), s.charCodeAt(2), s.charCodeAt(3), "+12".charCodeAt(a[0] - 4) - 48];',
  // Booleans in string concatenation (format! of a bool), and a format! chain.
  'return ["" + true, "" + false, "x" + (a[0] < a[1]), (a[0] > a[1]) + "y", "" + "s" + " {" + -3 + "} × " + 7 + ": " + true + "!"];',
  // This declaration truncates toward zero and applies ToInt32. The Rust
  // overflow guard is a separate part of the public division proof.
  ...[[7, 2], [-7, 2], [7, -2], [-7, -2], [0, -1], [1, -2147483648],
      [-2147483648, -1], [-2147483648, 1], [2147483647, -3], [-2147483648, 3]]
    .map(([x, y]) => `const x = ${x}; const y = ${y}; const q = (x - x % y) / y | 0; return q;`),
  '{ const x = 1; } { const x = 2; return x; }',
  ...bitwiseGrid(),
].map(body => ({
  modules: [['main.mjs', 'function put(b) { b[0] = 3; return void 0; }\n' + wrap(body)]],
  entry: 'main.mjs', export: 'entry', args: [{ t: 'bytes', v: [5, 6] }], fuel: 1000,
}));

// JsCore strings are Unicode scalar sequences. Run other input types through
// the same short-circuit check. Calling the method on them would get stuck.
for (const args of [[], ...['', 'A\0b', 'e\u0301', '中', '🙂'].map(v => [{t: 'str', v}]),
  [{t: 'bool', v: true}], [{t: 'num', v: 1}], [{t: 'null'}], [{t: 'bytes', v: [65]}]]) {
  dense.push({modules: [['main.mjs', wrap('return typeof a === "string" && a.isWellFormed();')]],
    entry: 'main.mjs', export: 'entry', args, fuel: 1000});
}

const shipped = [];
// Map and WeakMap methods, `size`, and module-level constants shared by calls.
const MAP_MODULE = `const $store = { all: new WeakMap() };
const $first = new Map();
function $make() {
  const token = {};
  $store.all.set(token, new Map());
  return token;
}
function $f(a) {
  const t = $make();
  const m = $store.all.get(t);
  const old = m.get(a);
  m.set(a, 1);
  m.set("k", 2);
  m.set(a, 3);
  $first.set(0, a);
  const w = new WeakMap();
  return [old === undefined, m.get(a), m.has("k"), m.has(t), m.size, $store.all.has(t), $store.all.has({}),
    $store.all.get(5) === undefined, w.has(a), $store.all.has(a), $first.get(0), $first.size, m];
}
function $g(a) {
  $store.all.set(a, 1);
  return 0;
}
function $h(a) {
  return a.get(1);
}
export { $f as entry, $g as weak, $h as method };
`;
for (const args of [[{t: 'str', v: 'x'}], [{t: 'str', v: 'k'}], [{t: 'num', v: 7}], [{t: 'bool', v: true}],
  [{t: 'null'}], [{t: 'record', v: []}]]) {
  dense.push({modules: [['main.mjs', MAP_MODULE]], entry: 'main.mjs', export: 'entry', args, fuel: 1000});
}
// A primitive WeakMap key throws; a method of undefined throws.
for (const [name, args] of [['weak', [{t: 'num', v: 1}]], ['weak', [{t: 'str', v: 'a'}]], ['method', [{t: 'undef'}]]]) {
  shipped.push({modules: [['main.mjs', MAP_MODULE]], entry: 'main.mjs', export: name, args, fuel: 1000});
}

// 2. Shipped modules on random inputs.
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
