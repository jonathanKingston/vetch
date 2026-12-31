#!/usr/bin/env node
// Differential test of the whole Rust -> JS pipeline against native Rust.
//
// The Lean proofs show that emitted JavaScript matches the Lean/Aeneas models.
// They cannot show that those models (Charon's LLBC, Aeneas' reading of Rust,
// our Lean JS semantics) say what rustc actually does. This test checks the end
// result instead: it generates random crates in the supported Rust subset, runs
// every exported function natively (rustc, overflow checks on) and as emitted
// JavaScript in Node, and fails on any disagreement in value, type or panic.
//
// Usage:
//   node tools/rust_js_differential.mjs --aeneas AENEAS_BUNDLE --emitter LLBC_EMIT_JS
//       [--programs 20] [--seed 1] [--exports 8] [--inputs 24]
//       [--shared | --shared-ci] [--keep DIR] [--mutants] [--depth 3] [--types LIST] [--without LIST]
//       [--probes 6]
//   node tools/rust_js_differential.mjs --crate FILE.rs (same tool options) to
//       compare one hand-written crate on random inputs.
//
// --emitter is a built llbc-emit-js. Each module must run in isolation.
// --shared also compiles every crate with
// `llbc-emit-js --shared` and requires at least one comparison. --shared-ci
// runs the fixed profile with required comparisons and exact refusals by seed.
// --keep DIR keeps every crate; failing crates are always kept in a temporary
// directory that the report names.
//
// The default emitter must accept every generated crate: the generator only
// uses constructs docs/rust-support.md lists as supported, so a refusal is a
// regression (or a generator bug) and fails the run.
//
// Keep random `usize` inputs portable across target widths. The mixed_records
// regression separately exercises high bits on the checked 64-bit profile.
import { spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync, existsSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { checkSharedProfile, sharedProfile } from './rust_js_shared_profile.mjs';
import { scalarExports } from './rust_js_exports.mjs';

// ---------------------------------------------------------------- options

const options = {};
{
  const argv = process.argv.slice(2);
  for (let i = 0; i < argv.length; i++) {
    const key = argv[i].replace(/^--/, '');
    if (['shared', 'shared-ci', 'verbose', 'mutants', 'reduce-refusals'].includes(key)) options[key] = true;
    else options[key] = argv[++i];
  }
}
if (options['shared-ci']) {
  for (const key of ['crate', 'only-generate', ...Object.keys(sharedProfile)]) {
    if (key in options) throw new Error(`--shared-ci fixes the corpus, cannot use --${key}`);
  }
  Object.assign(options, sharedProfile, { shared: true });
}
const programs = Number(options.programs ?? 20);
const exportsPerProgram = Number(options.exports ?? 8);
const inputsPerExport = Number(options.inputs ?? 24);
const firstSeed = Number(options.seed ?? 1);
const exportDepth = Number(options.depth ?? 3);
const probesPerProgram = Number(options.probes ?? 6);
const TOOLCHAIN = readFileSync(new URL('../rust-toolchain.toml', import.meta.url), 'utf8')
  .match(/^channel = "(.*)"/m)[1];

// ---------------------------------------------------------------- random

let state = 1;
function random() { // mulberry32
  state = (state + 0x6d2b79f5) | 0;
  let t = state;
  t = Math.imul(t ^ (t >>> 15), t | 1);
  t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
  return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
}
const int = n => Math.floor(random() * n);
const pick = xs => xs[int(xs.length)];
const chance = p => random() < p;
function weighted(entries) {
  const live = entries.filter(([w]) => w > 0);
  let roll = random() * live.reduce((s, [w]) => s + w, 0);
  for (const [w, f] of live) if ((roll -= w) < 0) return f();
  return live[live.length - 1][1]();
}

// ---------------------------------------------------------------- the subset
//
// What the default emitter accepts per type (probed against llbc-emit-js,
// see docs/rust-support.md). Keep this table honest: anything listed here must
// compile, so a refusal fails the run.

// --types and --without narrow the generator, e.g. for the explicit
// binding policy: --types u32,bool --without generic,closure.
const TYPES = new Set((options.types ?? 'u8,u32,i32,u64,f64,bool').split(','));
for (const t of ['u32', 'bool']) if (!TYPES.has(t)) throw new Error(`--types must include ${t}`);
const allowed = list => list.filter(t => t === 'usize' ? on('usize') : TYPES.has(t));
const WITHOUT = new Set((options.without ?? '').split(',').filter(Boolean));
const on = feature => !WITHOUT.has(feature);
const INTS = ['u8', 'u32', 'i32', 'u64'].filter(t => TYPES.has(t));
const VALUE_TYPES = [...INTS, 'f64', 'bool'].filter(t => TYPES.has(t));
const BITS = { u8: 8, u32: 32, i32: 32, u64: 64 };
const SUPPORT = {
  u8: { arith: ['+', '-', '*', '/', '%'], bit: [], shift: false, methods: [], match: true, not: false },
  u32: {
    arith: ['+', '-', '*', '/', '%'], bit: ['&', '|', '^'], shift: true, match: true, not: true,
    methods: ['wrapping_add', 'wrapping_sub', 'wrapping_mul'],
    checked: ['checked_add', 'checked_sub', 'checked_mul', 'checked_div', 'checked_rem'],
  },
  i32: {
    arith: ['+', '-', '*', '/', '%'], bit: ['&', '|', '^'], shift: true, match: true, not: true, neg: true,
    methods: ['wrapping_add', 'wrapping_sub', 'wrapping_mul'],
    checked: ['checked_add', 'checked_sub', 'checked_mul', 'checked_div', 'checked_rem'],
  },
  u64: { arith: ['+', '-'], bit: [], shift: false, methods: [], match: false, not: false },
  f64: { arith: ['+', '-', '*', '/', '%'], bit: [], shift: false, methods: [], match: false, not: false, neg: true },
};
// Casts `from as to` the emitter accepts.
const ALL_CASTS = {
  u8: ['u32', 'i32', 'f64'],
  // Prefer u8 and small literals for platform-independent usize conversions.
  u32: ['u8', 'i32', 'f64'],
  i32: ['u8', 'u32', 'f64'],
  // Float-to-int `as` saturates and maps NaN to 0 in Rust.
  f64: ['i32', 'u32'],
  usize: ['u32', 'u8', 'i32'],
  u64: [],
};
const CASTS = Object.fromEntries(Object.entries(ALL_CASTS).map(([from, to]) => [from, allowed(to)]));
// Exported parameter and return types.
const EXPORT_TYPES = ['u8', 'u32', 'i32', 'u64', 'f64', 'bool'].filter(t => TYPES.has(t));

// ---------------------------------------------------------------- literals

const SPECIAL = {
  u8: [0n, 1n, 2n, 3n, 7n, 16n, 127n, 128n, 200n, 254n, 255n],
  u32: [0n, 1n, 2n, 3n, 5n, 7n, 8n, 31n, 32n, 33n, 255n, 256n, 65535n, 65536n, 0x7fffffffn,
    0x80000000n, 0xfffffffen, 0xffffffffn],
  i32: [0n, 1n, -1n, 2n, -2n, 3n, 7n, -7n, 31n, 32n, -32n, 46341n, -46341n, 0x7fffffffn,
    0x7ffffffen, -0x80000000n, -0x7fffffffn],
  u64: [0n, 1n, 2n, 3n, 0xffffffffn, 0x100000000n, 0x1fffffffffffffn, 0x20000000000000n,
    0x20000000000001n, 0x8000000000000000n, 0xfffffffffffffffen, 0xffffffffffffffffn],
};
const RANGE = {
  u8: [0n, 255n], u32: [0n, 0xffffffffn], i32: [-0x80000000n, 0x7fffffffn],
  u64: [0n, 0xffffffffffffffffn],
};
const F64_SPECIAL = [0, -0, 0.5, -0.5, 1, -1, 0.1, 2.5, -2.5, 3.99, -3.99, 255.5, 256, -1e-300, 1e300,
  2147483647, 2147483647.9, 2147483648, -2147483648, -2147483648.9, -2147483649, 4294967295,
  4294967295.5, 4294967296, 2 ** 53, 2 ** 53 + 2, Number.MIN_VALUE, Number.MAX_VALUE, Infinity, -Infinity, NaN];
const F64_CODE = ['0.0', '0.5', '1.0', '2.5', '3.0', '10.0', '0.1', '100.25', '1e10', '4294967296.0'];
function randomValue(ty, small = false) {
  if (ty === 'bool') return chance(0.5);
  if (ty === 'f64') {
    if (small || chance(0.3)) return (int(41) - 20) / pick([1, 2, 4, 10]);
    if (chance(0.7)) return pick(F64_SPECIAL);
    return (random() - 0.5) * 10 ** int(20);
  }
  if (ty === 'usize') return BigInt(int(40));
  if (small || chance(0.45)) {
    const base = ty === 'i32' ? BigInt(int(41) - 20) : BigInt(int(21));
    return clamp(ty, base);
  }
  if (chance(0.6)) return pick(SPECIAL[ty]);
  const [lo, hi] = RANGE[ty];
  const width = hi - lo + 1n;
  let r = 0n;
  for (let i = 0; i < 3; i++) r = (r << 32n) | BigInt(int(2 ** 32));
  return lo + (r % width);
}
function clamp(ty, v) {
  const [lo, hi] = RANGE[ty] ?? [0n, 0xffffffffn];
  return v < lo ? lo : v > hi ? hi : v;
}
function f64Bits(x) {
  const view = new DataView(new ArrayBuffer(8));
  view.setFloat64(0, x);
  return view.getBigUint64(0).toString(16).padStart(16, '0');
}
// A literal for native.rs (exact, any value) ...
function lit(ty, value) {
  if (ty === 'bool') return String(value);
  if (ty === 'f64') return `f64::from_bits(0x${f64Bits(value)})`;
  if (value < 0n) return `(${value}${ty})`;
  return `${value}${ty}`;
}
// Literals inside code: mostly small, sometimes an edge value.
// ... and one for the compiled crate (decimal floats only).
const codeLiteral = ty => ty === 'f64' ? `${chance(0.3) ? '-' : ''}${pick(F64_CODE)}f64`.replace(/^-(.*)$/, '(-$1)')
  : lit(ty, randomValue(ty, chance(0.88)));

// ---------------------------------------------------------------- reduction markers
//
// Generated text carries invisible markers around every expression (E, with
// its type), statement (S) and generated item (I). `strip` removes them; the
// reducer replaces a marked span with a literal of the same type or a nested
// span of the same type, or deletes a statement or item.

const OPEN = '\u0001', CLOSE = '\u0002';
let markId = 0;
function mark(kind, ty, text) {
  const id = markId++;
  return `${OPEN}${kind}${id}:${ty}${CLOSE}${text}${OPEN}/${id}${CLOSE}`;
}
const strip = text => text.replace(/\u0001[^\u0002]*\u0002/g, '');
function spans(text) {
  const out = [];
  const re = /\u0001([ESI])(\d+):([^\u0002]*)\u0002/g;
  for (let m; (m = re.exec(text));) {
    const closeTag = `${OPEN}/${m[2]}${CLOSE}`;
    const end = text.indexOf(closeTag, re.lastIndex);
    out.push({ kind: m[1], id: m[2], ty: m[3], start: m.index, inner: re.lastIndex, innerEnd: end, end: end + closeTag.length });
  }
  return out;
}

// ---------------------------------------------------------------- program generator

class Program {
  constructor() {
    this.items = [];      // top-level items (helpers, types, impls)
    this.helpers = [];    // { name, params: [ty], ret }
    this.resultHelpers = []; // { name, params: [ty], ok }
    this.exports = [];    // { name, params: [ty], ret }
    this.fresh = 0;
    this.features = new Set();
    // One record, one payload enum and one error enum per program.
    this.recordTy = pick(allowed(['u32', 'i32']));
    // Payload enums: only u32 fields compile today (u8/i32/bool payloads are
    // refused with "only local fieldless #[repr(u32)] enums").
    this.enumTys = ['u32', 'u32'];
    if (on('record')) {
      this.items.push(`struct Acc {\n    total: ${this.recordTy},\n    flag: bool,\n}\n\n` +
        `impl Acc {\n    fn bump(&mut self, n: ${this.recordTy}) {\n` +
        `        self.total = self.total.wrapping_add(n);\n` +
        `        if n > ${lit(this.recordTy, BigInt(int(6)))} {\n            self.flag = !self.flag;\n        }\n    }\n}`);
    }
    if (on('enum')) this.items.push(`enum Shape {\n    Empty,\n    One(${this.enumTys[0]}),\n    Two(${this.enumTys[0]}, ${this.enumTys[1]}),\n}`);
    if (on('result')) this.items.push(`enum Bad {\n    Small,\n    Big(u32),\n}`);
    if (on('generic')) this.items.push(`fn pick<T: Copy>(c: bool, a: T, b: T) -> T {\n    if c { a } else { b }\n}`);
    if (on('generic-closure')) this.items.push(`fn twice<F: Fn(u32) -> u32>(f: F, x: u32) -> u32 {\n    f(f(x))\n}`);
  }
  name(prefix) { return `${prefix}${this.fresh++}`; }
}

// A closure scope hides outer variables from assignment (a closure that
// writes them would clash with later borrows) and does not capture `u64`
// (a closure capturing a u64 is refused: "unsupported rvalue: Ref").
class Scope {
  constructor(parent = null, closure = false) { this.parent = parent; this.vars = []; this.closure = closure; }
  // A call argument can contain a loop and write to outer locals. A
  // closure constructed before that argument already borrows its captures.
  // Generated names are unique, so reserve only the locals the body reads.
  whileBorrowed(body) {
    const args = new Scope(this);
    args.borrowed = new Set(body.match(/\b[a-z]\d+\b/g));
    return args;
  }
  // Variables with flags for whether a closure boundary lies between.
  visible(crossed = false) {
    const own = this.vars.map(v => ({ ...v, crossed }));
    if (!this.parent) return own;
    const outer = this.parent.visible(crossed || this.closure);
    if (this.borrowed) {
      for (const v of outer) if (this.borrowed.has(v.name)) v.mutable = false;
    }
    return [...outer, ...own];
  }
  ofType(ty) { return this.visible().filter(v => v.ty === ty && !(v.crossed && v.ty === 'u64')); }
  mutable(ty) { return this.visible().filter(v => v.mutable && !v.crossed && (!ty || v.ty === ty)); }
  add(name, ty, mutable) { this.vars.push({ name, ty, mutable }); }
}

class Gen {
  constructor(program, callable) {
    this.p = program;
    this.callable = callable; // helpers this function may call (no recursion)
    this.noClosure = 0;
  }

  // Every expression and statement is wrapped in reduction markers (see
  // `mark`), so a failing crate can be shrunk to a small reproduction.
  expr(ty, depth, scope) {
    return mark('E', ty, this.exprRaw(ty, depth, scope));
  }

  exprRaw(ty, depth, scope) {
    if (depth <= 0) return this.leaf(ty, scope);
    const d = depth - 1;
    if (ty === 'bool') return this.boolExpr(d, scope);
    if (ty === 'usize') return this.usizeExpr(d, scope);
    const s = SUPPORT[ty];
    const helpers = this.callable.filter(h => h.ret === ty);
    return weighted([
      [3, () => this.leaf(ty, scope)],
      // Checked operators panic on most edge inputs, and one panic hides the
      // whole result, so they are weighted below the wrapping forms.
      [2.5, () => `(${this.expr(ty, d, scope)} ${pick(s.arith)} ${this.expr(ty, d, scope)})`],
      [s.bit.length && on('bitwise') ? 2 : 0, () => `(${this.expr(ty, d, scope)} ${pick(s.bit)} ${this.expr(ty, d, scope)})`],
      [s.shift && on('shift') ? 1.5 : 0, () => {
        this.p.features.add('shift');
        const amount = chance(0.85) ? `${int(BITS[ty])}u32` : this.expr('u32', d, scope);
        return `(${this.expr(ty, d, scope)} ${pick(['<<', '>>'])} ${amount})`;
      }],
      [s.not ? 0.7 : 0, () => `(!${this.expr(ty, d, scope)})`],
      [s.neg ? 0.7 : 0, () => `(-${this.expr(ty, d, scope)})`],
      [s.methods.length && on('wrapping') ? 3.5 : 0, () => {
        this.p.features.add('wrapping');
        return `${this.recv(ty, d, scope)}.${pick(s.methods)}(${this.expr(ty, d, scope)})`;
      }],
      [s.checked && on('checked') ? 2.5 : 0, () => this.checked(ty, d, scope)],
      [2, () => `(if ${this.expr('bool', d, scope)} { ${this.expr(ty, d, scope)} } else { ${this.expr(ty, d, scope)} })`],
      [s.match && on('match') ? 1.5 : 0, () => this.intMatch(ty, d, scope)],
      [on('cast') ? 1.5 : 0, () => this.cast(ty, d, scope)],
      [helpers.length && on('call') ? 2.5 : 0, () => this.call(pick(helpers), d, scope)],
      [1.5, () => this.letBlock(ty, d, scope)],
      [ty === 'u32' && !this.noClosure && on('closure') ? 1 : 0, () => this.closure(ty, d, scope)],
      [ty === 'u32' && on('generic-closure') ? 0.7 : 0, () => {
        this.p.features.add('generic-closure');
        const name = this.p.name('p');
        const inner = new Scope(scope, true);
        inner.add(name, 'u32', false);
        const body = this.expr('u32', Math.min(d, 2), inner);
        return `twice(|${name}: u32| ${body}, ${this.expr('u32', d, scope.whileBorrowed(body))})`;
      }],
      [on('generic') ? 1 : 0, () => { this.p.features.add('generic'); return `pick(${this.expr('bool', d, scope)}, ${this.expr(ty, d, scope)}, ${this.expr(ty, d, scope)})`; }],
      [ty === 'u32' && this.p.resultHelpers.length ? 1.5 : 0, () => this.resultUse(d, scope)],
      [ty === this.p.recordTy && on('record') ? 1 : 0, () => this.record(d, scope)],
      [(ty === 'i32' || ty === 'u32') && on('enum') ? 1 : 0, () => this.shape(ty, d, scope)],
      [ty === 'u32' && !this.noClosure && on('closure-mut') ? 0.7 : 0, () => this.mutCapture(d, scope)],
      [(ty === 'u32' || ty === 'i32') && on('loop') ? 0.8 : 0, () => this.loopExpr(ty, d, scope)],
    ]);
  }

  // Method receivers need parentheses around literals and casts.
  recv(ty, d, scope) { return `(${this.expr(ty, d, scope)})`; }

  // Leaves prefer variables, converting from another type when none has the
  // wanted one, so results depend on the inputs rather than on constants.
  leaf(ty, scope) {
    const vars = scope.ofType(ty);
    if (vars.length && chance(0.8)) return pick(vars).name;
    const others = scope.visible().filter(v => !(v.crossed && v.ty === 'u64') && v.ty !== ty);
    if (others.length && chance(0.75)) {
      const v = pick(others);
      const derived = this.convert(v.name, v.ty, ty);
      if (derived) return derived;
    }
    if (ty === 'usize') return `${int(12)}usize`;
    return codeLiteral(ty);
  }

  convert(name, from, to) {
    if (to === 'bool') {
      if (from === 'usize') return `(${name} > ${int(5)}usize)`;
      return `(${name} ${pick(['<', '<=', '>', '>=', '==', '!='])} ${codeLiteral(from)})`;
    }
    if (from === 'bool') return `(if ${name} { ${codeLiteral(to)} } else { ${codeLiteral(to)} })`;
    if (to === 'usize') return from === 'u8' ? `(${name} as usize)` : null;
    if (CASTS[from]?.includes(to)) return `(${name} as ${to})`;
    for (const mid of CASTS[from] ?? []) {
      if (CASTS[mid]?.includes(to)) return `((${name} as ${mid}) as ${to})`;
    }
    // u64 has no casts: branch on it.
    return `(if ${name} ${pick(['<', '>'])} ${codeLiteral(from)} { ${codeLiteral(to)} } else { ${codeLiteral(to)} })`;
  }

  boolExpr(d, scope) {
    const cmpTy = pick(allowed([...INTS, 'u32', 'i32', 'f64']));
    const cmps = ['<', '<=', '>', '>=', '==', '!='];
    return weighted([
      [2, () => this.leaf('bool', scope)],
      [5, () => `(${this.expr(cmpTy, d, scope)} ${pick(cmps)} ${this.expr(cmpTy, d, scope)})`],
      [2, () => `(${this.expr('bool', d, scope)} ${pick(['&&', '||', '==', '!='])} ${this.expr('bool', d, scope)})`],
      [1, () => `(!${this.expr('bool', d, scope)})`],
      [on('option-closure') && on('checked') ? 1 : 0, () => {
        const t = pick(allowed(['u32', 'i32']));
        const name = this.p.name('v');
        const inner = new Scope(scope, true);
        inner.add(name, t, false);
        this.p.features.add('option-closure');
        const m = pick(SUPPORT[t].checked);
        return `${this.recv(t, d, scope)}.${m}(${this.expr(t, d, scope)}).${pick(['is_some_and', 'is_none_or'])}(|${name}: ${t}| ${this.expr('bool', Math.min(d, 2), inner)})`;
      }],
      [this.callable.some(h => h.ret === 'bool') ? 1.5 : 0, () => this.call(pick(this.callable.filter(h => h.ret === 'bool')), d, scope)],
      [1, () => `(if ${this.expr('bool', d, scope)} { ${this.expr('bool', d, scope)} } else { ${this.expr('bool', d, scope)} })`],
    ]);
  }

  usizeExpr(d, scope) {
    this.p.features.add('usize');
    // Keep generated magnitudes in the range shared by both target widths.
    return weighted([
      [3, () => this.leaf('usize', scope)],
      [2, () => `((${this.expr('u8', d, scope)}) as usize)`],
      // Nested products can exceed u32::MAX.
      [2, () => `(${this.expr('usize', d, scope)} ${pick(['+', '/', '%', '-'])} ${this.expr('usize', d, scope)})`],
    ]);
  }

  checked(ty, d, scope) {
    this.p.features.add('checked');
    const m = pick(SUPPORT[ty].checked);
    const call = `${this.recv(ty, d, scope)}.${m}(${this.expr(ty, d, scope)})`;
    const name = this.p.name('v');
    const inner = new Scope(scope);
    inner.add(name, ty, false);
    const lambda = new Scope(scope, true);
    lambda.add(name, ty, false);
    return weighted([
      [3, () => `${call}.unwrap_or(${this.expr(ty, d, scope)})`],
      [2, () => `(match ${call} {\n Some(${name}) => ${this.expr(ty, d, inner)},\n None => ${this.expr(ty, d, scope)},\n })`],
      [1, () => `(if let Some(${name}) = ${call} { ${this.expr(ty, d, inner)} } else { ${this.expr(ty, d, scope)} })`],
      [on('option-closure') ? 1.5 : 0, () => { this.p.features.add('option-closure'); return `${call}.map(|${name}: ${ty}| ${this.expr(ty, Math.min(d, 2), lambda)}).unwrap_or(${this.expr(ty, d, scope)})`; }],
      [on('option-closure') ? 1 : 0, () => { this.p.features.add('option-closure'); return `${call}.map_or(${this.expr(ty, d, scope)}, |${name}: ${ty}| ${this.expr(ty, Math.min(d, 2), lambda)})`; }],
      [1, () => {
        this.p.features.add('option-guard');
        return `(match ${call} {\n Some(${name}) if ${this.expr('bool', d, inner)} => ${this.expr(ty, d, inner)},\n Some(_) => ${this.expr(ty, d, scope)},\n None => ${this.expr(ty, d, scope)},\n })`;
      }],
      [0.5, () => { this.p.features.add('panic-unwrap'); return `${call}.unwrap()`; }],
    ]);
  }

  intMatch(ty, d, scope) {
    this.p.features.add('match');
    const st = pick(allowed(['u8', 'u32', 'i32']).filter(t => SUPPORT[t].match));
    const seen = new Set();
    const arms = [];
    for (let i = 0, n = 1 + int(3); i < n; i++) {
      const v = randomValue(st, true);
      if (seen.has(v)) continue;
      seen.add(v);
      arms.push(`${v} => ${this.expr(ty, d, scope)},`);
    }
    if (chance(0.3) && st !== 'i32') {
      const lo = BigInt(30 + int(5)), hi = lo + BigInt(int(4));
      arms.push(`${lo}..=${hi} => ${this.expr(ty, d, scope)},`);
    }
    return `(match ${this.expr(st, d, scope)} {\n ${arms.join('\n ')}\n _ => ${this.expr(ty, d, scope)},\n })`;
  }

  cast(ty, d, scope) {
    const sources = allowed(Object.keys(CASTS)).filter(src => CASTS[src].includes(ty));
    if (!sources.length) return this.leaf(ty, scope);
    this.p.features.add('cast');
    const src = pick(sources);
    return `((${this.expr(src, d, scope)}) as ${ty})`;
  }

  call(helper, d, scope) {
    this.p.features.add('call');
    return `${helper.name}(${helper.params.map(t => this.expr(t, d, scope)).join(', ')})`;
  }

  letBlock(ty, d, scope) {
    const t = pick(VALUE_TYPES);
    const name = this.p.name('v');
    const inner = new Scope(scope);
    const init = this.expr(t, d, scope);
    inner.add(name, t, false);
    return `{\n let ${name}: ${t} = ${init};\n ${this.expr(ty, d, inner)}\n }`;
  }

  closure(ty, d, scope) {
    this.p.features.add('closure');
    const name = this.p.name('c');
    const param = this.p.name('p');
    // A closure taking an `i32` is refused ("only non-generic named records").
    const pt = pick(['u32', 'bool']);
    const inner = new Scope(scope, true);
    inner.add(param, pt, false);
    const body = this.expr(ty, Math.min(d, 2), inner);
    const uses = 1 + int(2);
    const args = scope.whileBorrowed(body);
    const calls = Array.from({ length: uses }, () => `${name}(${this.expr(pt, d, args)})`);
    return `{\n let ${name} = |${param}: ${pt}| -> ${ty} { ${body} };\n ${calls.join(` ${pick(SUPPORT[ty].methods.length ? ['^', '|', '&'] : ['+'])} `)}\n }`;
  }

  mutCapture(d, scope) {
    this.p.features.add('closure-mut');
    const acc = this.p.name('n');
    const f = this.p.name('c');
    const param = this.p.name('p');
    const inner = new Scope(scope, true);
    inner.add(param, 'u32', false);
    const step = this.expr('u32', Math.min(d, 2), inner);
    // A closure built inside the argument of a closure that mutably captures
    // is refused ("only non-generic named records"), so arguments have none.
    this.noClosure++;
    const args = scope.whileBorrowed(step);
    const calls = Array.from({ length: 1 + int(3) }, () => `${f}(${this.expr('u32', d, args)});`);
    this.noClosure--;
    return `{\n let mut ${acc} = ${this.expr('u32', d, scope)};\n {\n let mut ${f} = |${param}: u32| { ${acc} = ${acc}.wrapping_add(${step}); };\n ${calls.join('\n ')}\n }\n ${acc}\n }`;
  }

  record(d, scope) {
    this.p.features.add('record');
    const t = this.p.recordTy;
    const name = this.p.name('r');
    const bumps = Array.from({ length: 1 + int(3) }, () => `${name}.bump(${this.expr(t, d, scope)});`);
    return `{\n let mut ${name} = Acc { total: ${this.expr(t, d, scope)}, flag: ${this.expr('bool', d, scope)} };\n ${bumps.join('\n ')}\n if ${name}.flag { ${name}.total } else { ${this.expr(t, d, scope)} }\n }`;
  }

  shape(ty, d, scope) {
    this.p.features.add('enum');
    const [a, b] = this.p.enumTys;
    const name = this.p.name('s');
    const x = this.p.name('x');
    const y = this.p.name('y');
    const one = new Scope(scope); one.add(x, a, false);
    const two = new Scope(scope); two.add(x, a, false); two.add(y, b, false);
    // An enum built in an `if` arm is refused (unsupported rvalue: Aggregate),
    // so assign it in statements.
    return `{\n let mut ${name} = Shape::Empty;\n if ${this.expr('bool', d, scope)} {\n ${name} = Shape::One(${this.expr(a, d, scope)});\n } else if ${this.expr('bool', d, scope)} {\n ${name} = Shape::Two(${this.expr(a, d, scope)}, ${this.expr(b, d, scope)});\n }\n match ${name} {\n Shape::Empty => ${this.expr(ty, d, scope)},\n Shape::One(${x}) => ${this.expr(ty, d, one)},\n Shape::Two(${x}, ${y}) => ${this.expr(ty, d, two)},\n }\n }`;
  }

  resultUse(d, scope) {
    this.p.features.add('result');
    const h = pick(this.p.resultHelpers);
    const call = `${h.name}(${h.params.map(t => this.expr(t, d, scope)).join(', ')})`;
    const v = this.p.name('v');
    const n = this.p.name('n');
    const okScope = new Scope(scope); okScope.add(v, 'u32', false);
    const errScope = new Scope(scope); errScope.add(n, 'u32', false);
    return weighted([
      [2, () => `${call}.unwrap_or(${this.expr('u32', d, scope)})`],
      [2, () => `(match ${call} {\n Ok(${v}) => ${this.expr('u32', d, okScope)},\n Err(Bad::Small) => ${this.expr('u32', d, scope)},\n Err(Bad::Big(${n})) => ${this.expr('u32', d, errScope)},\n })`],
      // No `.unwrap()`: it needs `Bad: Debug`, and derives are not supported yet.
    ]);
  }

  loopExpr(ty, d, scope) {
    this.p.features.add('loop');
    // a0, a1, ... are parameters. A loop accumulator must never shadow
    // one of them while Scope still offers that parameter at its old type.
    const acc = this.p.name('n');
    const inner = new Scope(scope);
    inner.add(acc, ty, true);
    const body = this.block(Math.min(d, 2), inner, 2, true);
    return `{\n let mut ${acc}: ${ty} = ${this.expr(ty, d, scope)};\n ${this.loopStmt(Math.min(d, 2), inner, body)}\n ${acc}\n }`;
  }

  loopStmt(d, scope, bodyFor) {
    const i = this.p.name('it');
    const inner = new Scope(scope);
    return weighted([
      [on('for') ? 3 : 0, () => {
        const t = pick(allowed(['u32', 'i32', ...(on('usize') ? ['usize'] : [])]));
        const lo = t === 'i32' ? int(9) - 4 : int(4);
        const hi = lo + int(7);
        inner.add(i, t, false);
        const range = `${lo}${t}..${chance(0.3) ? '=' : ''}${hi}${t}`;
        const iter = chance(0.25) ? `(${range}).rev()` : range;
        this.p.features.add('for');
        return `for ${i} in ${iter} {\n${bodyFor(inner)}\n }`;
      }],
      [2, () => {
        this.p.features.add('while');
        inner.add(i, 'u32', false);
        const limit = 1 + int(7);
        return `let mut ${i}k = 0u32;\n while ${i}k < ${limit}u32 {\n let ${i}: u32 = ${i}k;\n ${i}k += 1;\n${bodyFor(inner)}\n }`;
      }],
      [on('array') ? 1 : 0, () => {
        this.p.features.add('array');
        // Arrays of u32 only: `[i32; N]` is refused (unsupported rvalue: Aggregate).
        const t = 'u32';
        const items = Array.from({ length: 1 + int(4) }, () => this.expr(t, Math.min(d, 1), scope));
        inner.add(i, t, false);
        const arr = this.p.name('arr');
        const byIndex = chance(0.4);
        if (byIndex) inner.add(`${i}n`, 'usize', false);
        const head = byIndex ? `for (${i}n, ${i}r) in ${arr}.iter().enumerate()` : `for ${i}r in &${arr}`;
        return `let ${arr} = [${items.join(', ')}];\n ${head} {\n let ${i}: ${t} = *${i}r;\n${bodyFor(inner)}\n }`;
      }],
    ]);
  }

  // A statement list. `inLoop` allows break/continue.
  block(d, scope, count, inLoop) {
    return inner => {
      const lines = [];
      for (let k = 0; k < count; k++) lines.push(this.stmt(d, inner, inLoop));
      return lines.join('\n');
    };
  }

  stmt(d, scope, inLoop) {
    return mark('S', '', this.stmtRaw(d, scope, inLoop));
  }

  stmtRaw(d, scope, inLoop) {
    const targets = scope.mutable();
    return weighted([
      [3, () => {
        const t = pick(VALUE_TYPES);
        const name = this.p.name('v');
        const init = this.expr(t, d, scope);
        scope.add(name, t, true);
        return ` let mut ${name}: ${t} = ${init};`;
      }],
      [targets.length ? 5 : 0, () => {
        const target = pick(targets);
        if (target.ty !== 'bool' && chance(0.4)) {
          const op = pick(SUPPORT[target.ty].arith.filter(o => o === '+' || o === '-' || (o === '*' && target.ty !== 'u64')));
          return ` ${target.name} ${op}= ${this.expr(target.ty, d, scope)};`;
        }
        return ` ${target.name} = ${this.expr(target.ty, d, scope)};`;
      }],
      [d > 0 ? 2 : 0, () => {
        const then = new Scope(scope);
        const other = new Scope(scope);
        return ` if ${this.expr('bool', d, scope)} {\n${this.stmt(d - 1, then, inLoop)}\n } else {\n${this.stmt(d - 1, other, inLoop)}\n }`;
      }],
      [d > 0 && on('loop') ? 1 : 0, () => ` ${this.loopStmt(d - 1, scope, this.block(d - 1, scope, 2, true))}`],
      [inLoop ? 1 : 0, () => ` if ${this.expr('bool', d, scope)} {\n ${pick(['break', 'continue'])};\n }`],
    ]);
  }

  fnBody(params, ret, depth, allowEarlyReturn) {
    const scope = new Scope();
    params.forEach((t, k) => scope.add(`a${k}`, t, false));
    const lines = [];
    for (let k = 0, n = int(4); k < n; k++) lines.push(this.stmt(depth, scope, false));
    if (allowEarlyReturn && chance(0.3)) {
      lines.push(` if ${this.expr('bool', depth, scope)} {\n return ${this.expr(ret, depth, scope)};\n }`);
    }
    lines.push(` ${this.expr(ret, depth, scope)}`);
    return { scope, text: lines.join('\n') };
  }
}

// ---------------------------------------------------------------- boundary probes
//
// Random programs mostly compute with ordinary values, so a guard that is off
// by one (shift == 32, checked sub at 0, i32::MIN / -1, -0) is rarely reached.
// Each program therefore also gets --probes small exports that apply one
// operation straight to their parameters, and those are called on every
// combination of the boundary values below instead of on random inputs.

const PROBE_VALUES = {
  u8: [0n, 1n, 2n, 127n, 128n, 254n, 255n],
  u32: [0n, 1n, 2n, 31n, 32n, 33n, 0x7fffffffn, 0x80000000n, 0xfffffffen, 0xffffffffn],
  i32: [0n, 1n, -1n, 2n, -2n, 46341n, -46341n, 0x7fffffffn, -0x7fffffffn, -0x80000000n],
  u64: [0n, 1n, 0xffffffffn, 0x1fffffffffffffn, 0x20000000000001n, 0xfffffffffffffffen, 0xffffffffffffffffn],
  f64: [0, -0, 0.5, -1, 2147483647.9, 2147483648, -2147483649, 4294967295.5, 4294967296, NaN, Infinity, -Infinity],
  bool: [false, true],
};
// Shift amounts: the in-range edge, the first out-of-range values and u32::MAX.
const SHIFT_VALUES = [0n, 1n, 31n, 32n, 33n, 0xffffffffn];
const SENTINEL = { u32: '12345u32', i32: '(-12345i32)' };

// [feature, params, ret, body over a0/a1, values per param (default PROBE_VALUES)]
function probeTemplates() {
  const out = [];
  for (const t of INTS.concat(TYPES.has('f64') ? ['f64'] : [])) {
    for (const op of SUPPORT[t].arith) out.push(['arith', [t, t], t, `a0 ${op} a1`]);
    if (SUPPORT[t].neg) out.push(['arith', [t], t, `-a0`]);
    for (const to of CASTS[t] ?? []) if (on('cast')) out.push(['cast', [t], to, `a0 as ${to}`]);
  }
  for (const t of allowed(['u32', 'i32'])) {
    if (on('shift')) for (const op of ['<<', '>>']) out.push(['shift', [t, 'u32'], t, `a0 ${op} a1`, [PROBE_VALUES[t], SHIFT_VALUES]]);
    if (on('wrapping')) for (const m of SUPPORT[t].methods) out.push(['wrapping', [t, t], t, `a0.${m}(a1)`]);
    if (on('checked')) {
      for (const m of SUPPORT[t].checked) {
        out.push(['checked', [t, t], t, `a0.${m}(a1).unwrap_or(${SENTINEL[t]})`]);
      }
      // An i32 product of 0 and a negative is 0 in Rust; JS must not leak -0,
      // which only a float return can show.
      if (t === 'i32' && TYPES.has('f64') && on('cast')) out.push(['checked', [t, t], 'f64', `a0.checked_mul(a1).unwrap_or(7i32) as f64`]);
    }
  }
  if (TYPES.has('f64') && TYPES.has('i32') && on('cast')) out.push(['cast', ['i32', 'i32'], 'f64', `(a0 * a1) as f64`]);
  return out;
}

function addProbes(p, cases) {
  const templates = probeTemplates();
  for (let k = 0; k < probesPerProgram && templates.length; k++) {
    // Pick the kind of operation first, so the many arithmetic templates do
    // not crowd out shifts, checked methods and casts.
    const kind = pick([...new Set(templates.map(t => t[0]))]);
    const [feature, params, ret, body, values] = pick(templates.filter(t => t[0] === kind));
    const name = `probe_${k}`;
    p.features.add(`probe-${feature}`);
    p.items.push(mark('I', '', `pub fn ${name}(${params.map((t, i) => `a${i}: ${t}`).join(', ')}) -> ${ret} {\n ${body}\n}`));
    p.exports.push({ name, params, ret });
    const pools = params.map((t, i) => values?.[i] ?? PROBE_VALUES[t]);
    const combos = pools.reduce((acc, pool) => acc.flatMap(xs => pool.map(v => [...xs, v])), [[]]);
    for (const args of combos) cases.push({ fn: name, args });
  }
}

function generateProgram(seed) {
  state = seed;
  const p = new Program();
  // Helpers, each may call earlier ones.
  for (let k = 0, n = 2 + int(3); k < n; k++) {
    const params = Array.from({ length: 1 + int(3) }, () => pick(VALUE_TYPES));
    const ret = pick(VALUE_TYPES);
    const name = p.name('helper');
    const g = new Gen(p, [...p.helpers]);
    const { text } = g.fnBody(params, ret, Math.min(2, exportDepth), true);
    p.items.push(mark('I', '', `fn ${name}(${params.map((t, i) => `a${i}: ${t}`).join(', ')}) -> ${ret} {\n${text}\n}`));
    p.helpers.push({ name, params, ret });
  }
  // Result helpers with `?`.
  for (let k = 0, n = on('result') ? 1 + int(2) : 0; k < n; k++) {
    const params = Array.from({ length: 1 + int(2) }, () => pick(allowed(['u32', 'i32', 'bool'])));
    const name = p.name('fallible');
    const g = new Gen(p, [...p.helpers]);
    const scope = new Scope();
    params.forEach((t, i) => scope.add(`a${i}`, t, false));
    const lines = [];
    lines.push(` if ${g.expr('bool', 2, scope)} {\n return Err(Bad::Small);\n }`);
    lines.push(` if ${g.expr('bool', 2, scope)} {\n return Err(Bad::Big(${g.expr('u32', 1, scope)}));\n }`);
    if (p.resultHelpers.length && chance(0.8)) {
      const prev = pick(p.resultHelpers);
      const v = p.name('q');
      lines.push(` let ${v}: u32 = ${prev.name}(${prev.params.map(t => g.expr(t, 1, scope)).join(', ')})?;`);
      scope.add(v, 'u32', false);
      p.features.add('try');
    }
    lines.push(` Ok(${g.expr('u32', 2, scope)})`);
    p.items.push(mark('I', '', `fn ${name}(${params.map((t, i) => `a${i}: ${t}`).join(', ')}) -> Result<u32, Bad> {\n${lines.map(l => mark('S', '', l)).join('\n')}\n}`));
    p.resultHelpers.push({ name, params, ok: 'u32' });
  }
  for (let k = 0; k < exportsPerProgram; k++) {
    const params = Array.from({ length: 1 + int(3) }, () => pick(EXPORT_TYPES));
    const ret = pick(EXPORT_TYPES);
    const name = `export_${k}`;
    const g = new Gen(p, p.helpers);
    const { text } = g.fnBody(params, ret, exportDepth, true);
    p.items.push(mark('I', '', `pub fn ${name}(${params.map((t, i) => `a${i}: ${t}`).join(', ')}) -> ${ret} {\n${text}\n}`));
    p.exports.push({ name, params, ret });
  }
  const cases = [];
  for (const e of p.exports) {
    for (let k = 0; k < inputsPerExport; k++) cases.push({ fn: e.name, args: e.params.map(t => randomValue(t)) });
  }
  // After the random cases, so a seed's random part stays the same crate.
  addProbes(p, cases);
  return { program: p, cases };
}

// ---------------------------------------------------------------- rendering

const HEADER = `// Generated by tools/rust_js_differential.mjs.
#![allow(warnings, arithmetic_overflow, unconditional_panic)]
`;

// The generator uses fixed formatting, including during reduction. The
// --crate path gets signatures from Charon instead.
function generatedExports(body) {
  const out = new Map();
  for (const m of strip(body).matchAll(/pub fn (\w+)\(([^)]*)\) -> (\w+)/g)) {
    const params = m[2] ? m[2].split(',').map(x => x.split(':')[1].trim()) : [];
    out.set(m[1], { name: m[1], params, ret: m[3] });
  }
  return out;
}

function renderNative(exports, cases, library) {
  const calls = cases.map(({ fn, args }) => {
    const e = exports.get(fn);
    const target = library ? `differential::r#${fn}` : fn;
    return `    show(|| ${target}(${args.map((v, i) => lit(e.params[i], v)).join(', ')}));`;
  });
  return `${HEADER}
${library ? 'extern crate differential;' : 'include!("lib_body.rs");'}

trait Show {
    fn show(&self) -> String;
}
macro_rules! show_display {
    ($($t:ty),*) => { $(impl Show for $t { fn show(&self) -> String { self.to_string() } })* };
}
show_display!(u8, u32, i32, u64, bool);
// Floats compare bit for bit, except that every NaN is one NaN (as in JS).
impl Show for f64 {
    fn show(&self) -> String {
        if self.is_nan() { "NaN".into() } else { format!("f{:016x}", self.to_bits()) }
    }
}

fn show<T: Show>(f: impl FnOnce() -> T + std::panic::UnwindSafe) {
    match std::panic::catch_unwind(f) {
        Ok(value) => println!("{}", value.show()),
        Err(_) => println!("panic"),
    }
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
${calls.join('\n')}
}
`;
}

const JS_RUNNER = `
import { pathToFileURL } from 'node:url';
import { readFileSync } from 'node:fs';
const [moduleFile, casesFile] = process.argv.slice(2);
const js = await import(pathToFileURL(moduleFile));
const { exports, cases } = JSON.parse(readFileSync(casesFile, 'utf8'));
const view = new DataView(new ArrayBuffer(8));
const fromBits = hex => { view.setBigUint64(0, BigInt('0x' + hex)); return view.getFloat64(0); };
const toBits = x => { view.setFloat64(0, x); return view.getBigUint64(0).toString(16).padStart(16, '0'); };
const out = [];
for (const { fn, args } of cases) {
  const e = exports[fn];
  const values = args.map((v, i) => e.params[i] === 'bool' ? v : e.params[i] === 'u64' ? BigInt(v)
    : e.params[i] === 'f64' ? fromBits(v) : Number(v));
  try {
    const got = js[fn](...values);
    if (e.ret === 'f64') {
      out.push(typeof got !== 'number' ? 'bad-type:' + typeof got + ':' + String(got) : Number.isNaN(got) ? 'NaN' : 'f' + toBits(got));
      continue;
    }
    const typeOk = e.ret === 'u64' ? typeof got === 'bigint'
      : e.ret === 'bool' ? typeof got === 'boolean'
      : typeof got === 'number' && Number.isInteger(got) && !Object.is(got, -0);
    out.push(typeOk ? String(got) : 'bad-type:' + typeof got + ':' + (Object.is(got, -0) ? '-0' : String(got)));
  } catch (error) {
    out.push(error instanceof Error && error.constructor === Error && error.message === 'Rust panic'
      ? 'panic' : 'throw:' + (error?.name ?? typeof error) + ':' + (error?.message ?? String(error)));
  }
}
process.stdout.write(out.join('\\n') + '\\n');
`;

// ---------------------------------------------------------------- running

function run(cmd, args, opts = {}) {
  const r = spawnSync(cmd, args, { encoding: 'utf8', maxBuffer: 1 << 28, ...opts });
  return { ok: r.status === 0 && !r.error, out: r.stdout ?? '', err: (r.stderr ?? '') + (r.error ? String(r.error) : ''), status: r.status, signal: r.signal };
}

function writeSource(dir, source) {
  rmSync(dir, { recursive: true, force: true });
  mkdirSync(join(dir, 'src'), { recursive: true });
  writeFileSync(join(dir, 'Cargo.toml'), '[package]\nname = "differential"\nversion = "0.1.0"\nedition = "2024"\npublish = false\n\n[lib]\npath = "src/lib.rs"\n\n[profile.dev]\noverflow-checks = true\n');
  writeFileSync(join(dir, 'src/lib.rs'), source);
}

function writeCrate(dir, body, cases) {
  const plain = strip(body);
  writeSource(dir, `${HEADER}\n${plain}`);
  writeFileSync(join(dir, 'lib_body.rs'), plain);
  const exports = generatedExports(body);
  return writeDriver(dir, exports, cases.filter(c => exports.has(c.fn)), false);
}

function writeDriver(dir, exports, cases, library) {
  writeFileSync(join(dir, 'native.rs'), renderNative(exports, cases, library));
  writeFileSync(join(dir, 'bindings.json'), JSON.stringify({ exports: Object.fromEntries([...exports.keys()].map(n => [n, n])), imports: {} }, null, 2) + '\n');
  writeFileSync(join(dir, 'cases.json'), JSON.stringify({
    exports: Object.fromEntries(exports),
    cases: cases.map(c => ({ fn: c.fn, args: c.args.map((v, i) => typeof v === 'bigint' ? String(v)
      : exports.get(c.fn).params[i] === 'f64' ? f64Bits(v) : v) })),
  }));
  writeFileSync(join(dir, 'runner.mjs'), JS_RUNNER);
  return cases;
}

function nativeResults(dir, library = false) {
  const bin = join(dir, 'native');
  // Match the dev profile used by Charon even with an optimized native driver.
  const flags = [`+${TOOLCHAIN}`, '--edition', '2024', '-C', 'overflow-checks=on',
    '-C', 'debug-assertions=on', '-C', 'opt-level=1'];
  if (library) {
    // Compile the same source as Charon, including inner attributes. Keep
    // the driver and its helpers out of the source crate's namespace.
    const lib = join(dir, 'libdifferential.rlib');
    const built = run('rustc', [...flags, '--crate-type=rlib', '--crate-name=differential',
      '-o', lib, join(dir, 'src/lib.rs')]);
    if (!built.ok) return { error: `rustc failed:\n${built.err}` };
    flags.push('--extern', `differential=${lib}`);
  }
  const c = run('rustc', [...flags, '-o', bin, join(dir, 'native.rs')]);
  if (!c.ok) return { error: `rustc failed:\n${c.err}` };
  const r = run(bin, [], { timeout: 60_000 });
  if (!r.ok) return { error: `native run failed (${r.status ?? r.signal}):\n${r.err}` };
  return { lines: r.out.trimEnd().split('\n') };
}

function charon(dir) {
  const llbc = join(dir, 'crate.llbc');
  const r = run(join(aeneas, 'charon'), ['cargo', '--preset=aeneas', '--sysroot=default', '--no-dedup-serialized-ast',
    `--dest-file=${llbc}`], { cwd: dir, env: {
      ...process.env, RUSTUP_TOOLCHAIN: TOOLCHAIN, CARGO_TARGET_DIR: join(dir, 'target'),
      CARGO_PROFILE_DEV_OVERFLOW_CHECKS: 'true', CARGO_PROFILE_DEV_DEBUG_ASSERTIONS: 'true',
    } });
  if (!r.ok) return { error: `charon failed:\n${r.err.slice(-4000)}` };
  return { llbc };
}

function emit(dir, llbc, backend) {
  const outDir = join(dir, backend);
  mkdirSync(outDir, { recursive: true });
  // Both modes must be self-contained. Never inject a runtime, even when
  // a command saved before the cutover includes the old --scalar argument.
  const out = join(outDir, 'crate.mjs');
  const types = join(outDir, 'crate.d.mts');
  const args = backend === 'shared' ? ['--shared', llbc, out, join(dir, 'bindings.json')] : [llbc, out, join(dir, 'bindings.json')];
  const r = run(emitter, args);
  if (!r.ok) {
    // A process failure or a partially published module is never a refusal.
    if (backend === 'shared' && (r.status !== 1 || r.signal !== null || r.out !== '' ||
        !r.err.startsWith('LLBC emission failed: ') || existsSync(out) || existsSync(types))) {
      throw new Error(`invalid shared refusal in ${dir} (${r.status ?? r.signal}): ${r.err}${r.out}`);
    }
    return { error: (r.err || r.out).trim() || `emitter failed (${r.status ?? r.signal})`, stderr: r.err };
  }
  if (!existsSync(out) || !existsSync(types)) throw new Error(`incomplete ${backend} output in ${outDir}`);
  if (existsSync(join(outDir, 'scalar.mjs')) ||
      readFileSync(out, 'utf8').startsWith('// Generated from Charon LLBC.')) {
    throw new Error(`legacy emitter output on the ${backend} path in ${outDir}`);
  }
  return { module: out };
}

function jsResults(dir, module) {
  const r = run(process.execPath, [join(dir, 'runner.mjs'), module, join(dir, 'cases.json')], { timeout: 60_000 });
  if (!r.ok) return { error: `node failed (${r.status ?? r.signal}):\n${r.err.slice(-4000)}` };
  return { lines: r.out.trimEnd().split('\n') };
}

// Function names differ between crates; drop them so messages group.
const normalize = msg => msg.split('\n')[0].replace(/\b(export_|helper|fallible)\d+/g, 'FN').slice(0, 200);

// Prepare once per generated source. Each reduction candidate gets its own
// preparation, while the two backends of one seed share exactly the same inputs.
function prepare(dir, body, cases) {
  cases = writeCrate(dir, body, cases);
  const native = nativeResults(dir);
  if (native.error) return { kind: 'invalid', detail: native.error, native };
  if (native.lines.length !== cases.length) return { kind: 'invalid', detail: 'native output length', native };
  const llbc = charon(dir);
  if (llbc.error) return { kind: 'invalid', detail: llbc.error, native };
  return { dir, cases, native, llbc: llbc.llbc };
}

function check(prepared, backend) {
  if (prepared.kind === 'invalid') return prepared;
  return compare(prepared.dir, prepared.cases, backend, prepared.native, prepared.llbc);
}

function compare(dir, cases, backend, native, llbc) {
  const out = emit(dir, llbc, backend);
  if (out.error) return { kind: 'refused', detail: out.error, key: normalize(out.error), stderr: out.stderr, native };
  const js = jsResults(dir, out.module);
  if (js.error) {
    const line = js.error.split('\n').find(l => /^\w*Error\b/.test(l)) ?? 'crash';
    return { kind: 'crash', detail: js.error, key: line.replace(/\$f\d+/g, '$fN'), native };
  }
  if (js.lines.length !== cases.length) return { kind: 'crash', detail: 'JS output length', native };
  const mismatches = [];
  cases.forEach((c, k) => {
    if (native.lines[k] !== js.lines[k]) mismatches.push({ ...c, expected: native.lines[k], got: js.lines[k] });
  });
  if (mismatches.length) return { kind: 'mismatch', detail: mismatches, key: 'mismatch', native };
  return { kind: 'ok', native, cases };
}

// Mutants of the emitted module, each a plausible emitter bug. With
// --mutants, every compiled crate is rerun once per mutant that changes its
// text, and the report says how often each was caught. It measures how
// sharp the generated programs are; it does not fail the run.
// These edits target the checked integer runtime printed by Oxc. Each
// boundary edit admits one adjacent out-of-range value for one operation.
function relax(kind, op, edge, mode = 'Panic') {
  const exception = 'kind === "' + kind + '" && op === "' + op + '" && mode === "' + mode + '" && n === ' + edge + 'n';
  return ['n !== truncated && mode !== "Wrap"', 'n !== truncated && mode !== "Wrap" && !(' + exception + ')'];
}
const MUTANTS = [
  ['u8 overflow bound', ...relax('U8', 'Add', 256)],
  ['shift amount bound', 'n >= bits', 'n > bits'],
  ['i32 division rounds down', 'n = left / right;', 'n = signed ? BigInt(Math.floor(a / b)) : left / right;'],
  ['i32 remainder sign', 'n = left % right;', 'n = signed ? BigInt(Math.abs(a % b)) : left % right;'],
  ['f64 NaN cast', 'if (Number.isNaN(x)) x = 0;', 'if (Number.isNaN(x)) x = 1;'],
  ['f64 to i32 saturation', 'signed ? 0x7fffffff :', 'signed ? 0x7ffffffe :'],
  ['checked u32 sub lower bound', ...relax('U32', 'Sub', -1, 'Option')],
  ['u64 sub underflow', ...relax('U64', 'Sub', -1)],
  ['u64 add overflow', ...relax('U64', 'Add', 18446744073709551616n)],
  ['i32 multiply', 'Math.imul(a, b)', 'Number(BigInt.asIntN(32, BigInt(a * b)))'],
  ['range step', 'ends[0]++', '++ends[0]'],
  ['negative zero', 'Math.trunc(x))) || 0;', 'Math.trunc(x)));'],
  ['arithmetic shift', 'right ? x >> Number(n)', 'right ? x >>> Number(n)'],
  ['i32 MIN / -1', 'signed && left === -2147483648n && right === -1n', 'false'],
  ['u32 product bound', ...relax('U32', 'Mul', 4294967296)],
  ['i32 overflow bound', ...relax('I32', 'Add', 2147483648)],
  ['f64 to u32 saturation', 'bits === 8 ? 255 : 0xffffffff;', 'bits === 8 ? 255 : 0xfffffffe;'],
  ['u32 division rounds down', 'n = left / right;', 'n = kind === "U32" ? BigInt(Math.round(a / b)) : left / right;'],
  ['checked i32 add bound', ...relax('I32', 'Add', 2147483648, 'Option')],
];

function runMutants(dir, cases, nativeLines, tally) {
  const module = join(dir, 'default', 'crate.mjs');
  const original = readFileSync(module, 'utf8');
  const changed = join(dir, 'default', 'mutant.mjs');
  try {
    for (const [name, pattern, replacement] of MUTANTS) {
      const mutated = original.replace(pattern, replacement);
      if (mutated === original) continue;
      const entry = tally.get(name);
      entry.applied++;
      writeFileSync(changed, mutated);
      const js = jsResults(dir, changed);
      if (js.error || js.lines.length !== cases.length) {
        throw new Error('invalid mutant ' + name + ': ' + (js.error || 'missing results'));
      }
      if (js.lines.some((line, k) => line !== nativeLines[k])) entry.killed++;
    }
  } finally {
    rmSync(changed, { force: true });
  }
}

// Shrink a failing crate while it keeps failing the same way.
function reduce(dir, body, cases, backend, failure, budget) {
  const same = r => r.kind === failure.kind && r.key === failure.key;
  if (failure.kind === 'mismatch') {
    // Keep only the first failing call.
    const m = failure.detail[0];
    cases = [{ fn: m.fn, args: m.args }];
  }
  let tests = 0;
  const attempt = candidate => {
    if (tests >= budget) return false;
    tests++;
    return same(check(prepare(dir, candidate, cases), backend));
  };
  // Drop whole items first (other exports, unused helpers), then shrink.
  let changed = true;
  while (changed && tests < budget) {
    changed = false;
    const all = spans(body);
    for (const kind of ['I', 'S', 'E']) {
      for (const sp of all.filter(x => x.kind === kind)) {
        if (tests >= budget) break;
        const before = body.slice(0, sp.start), after = body.slice(sp.end);
        const candidates = [];
        if (kind === 'I' || kind === 'S') candidates.push('');
        else {
          const nested = spans(body.slice(sp.inner, sp.innerEnd)).filter(x => x.kind === 'E' && x.ty === sp.ty);
          const inner = body.slice(sp.inner, sp.innerEnd);
          if (strip(inner) !== defaultLiteral(sp.ty)) candidates.push(defaultLiteral(sp.ty));
          // Outermost nested same-typed expressions only (closest to the root).
          for (const n of nested.slice(0, 4)) candidates.push(inner.slice(n.start, n.end));
        }
        for (const c of candidates) {
          const next = before + c + after;
          if (next !== body && attempt(next)) { body = next; changed = true; break; }
        }
        if (changed) break;
      }
      if (changed) break;
    }
  }
  const final = check(prepare(dir, body, cases), backend);
  return { body, cases, result: final, tests };
}
// Drop the blank lines that deleted statements and items leave behind.
const tidy = text => text.replace(/\n\s*\n(\s*\n)+/g, '\n\n').replace(/\n[ \t]*\n( *[})])/g, '\n$1');
const defaultLiteral = ty => ty === 'bool' ? 'false' : `0${ty}`;

// ---------------------------------------------------------------- main

const aeneas = options.aeneas && resolve(options.aeneas);
const emitter = options.emitter && resolve(options.emitter);
const backends = options.shared ? ['default', 'shared'] : ['default'];
const reduceBudget = Number(options['reduce-budget'] ?? 300);

if (options['only-generate']) {
  const { program, cases } = generateProgram(firstSeed);
  writeCrate(resolve(options['only-generate']), program.items.join('\n\n') + '\n', cases);
  console.log(`wrote crate for seed ${firstSeed} to ${options['only-generate']}`);
  process.exit(0);
}
for (const [flag, value] of [['--aeneas', aeneas], ['--emitter', emitter]]) {
  if (!value || !existsSync(value)) throw new Error(`${flag} is required and must exist`);
}

const workRoot = options.keep ? resolve(options.keep) : mkdtempSync(join(tmpdir(), 'rust-js-differential-'));

// --crate FILE.rs: compare one hand-written crate (a regression fixture, or
// your own code) on random inputs instead of generating crates.
function compareFile() {
  if (!Number.isSafeInteger(inputsPerExport) || inputsPerExport < 1) throw new Error('--inputs must be a positive integer');
  state = firstSeed;
  const dir = join(workRoot, 'crate-default');
  writeSource(dir, readFileSync(resolve(options.crate), 'utf8'));
  const llbc = charon(dir);
  if (llbc.error) throw new Error(llbc.error);
  const exports = scalarExports(JSON.parse(readFileSync(llbc.llbc, 'utf8')));
  const cases = [];
  for (const e of exports.values()) {
    for (let k = 0; k < inputsPerExport; k++) cases.push({ fn: e.name, args: e.params.map(t => randomValue(t)) });
  }
  writeDriver(dir, exports, cases, true);
  const native = nativeResults(dir, true);
  if (native.error) throw new Error(native.error);
  if (native.lines.length !== cases.length) throw new Error('native output length');
  let failed = false;
  for (const backend of backends) {
    const result = compare(dir, cases, backend, native, llbc.llbc);
    if (result.kind === 'ok') { console.log(`${options.crate} (${backend}): ${result.cases.length} calls agree`); continue; }
    failed = true;
    console.log(`${options.crate} (${backend}): ${result.kind}`);
    if (Array.isArray(result.detail)) {
      for (const m of result.detail.slice(0, 8)) console.log(`  ${m.fn}(${m.args.map(String).join(', ')}): Rust ${m.expected}, JS ${m.got}`);
    } else console.log(String(result.detail).split('\n').slice(0, 30).join('\n'));
  }
  return failed ? 1 : 0;
}
if (options.crate) {
  try {
    process.exitCode = compareFile();
  } finally {
    if (!options.keep) rmSync(workRoot, { recursive: true, force: true });
  }
  process.exit(process.exitCode);
}
const totals = { programs: 0, cases: 0, panics: 0, invalid: 0 };
const features = new Map();
const failures = [];
const sharedCompared = new Map();
const sharedRefusals = new Map();
const mutantTally = new Map(MUTANTS.map(([name]) => [name, { applied: 0, killed: 0 }]));

for (let k = 0; k < programs; k++) {
  const seed = firstSeed + k;
  const { program, cases } = generateProgram(seed);
  const body = program.items.join('\n\n') + '\n';
  const dir = join(workRoot, `seed-${seed}`);
  const prepared = prepare(dir, body, cases);
  for (const backend of backends) {
    const result = check(prepared, backend);
    if (result.kind === 'invalid') {
      // rustc or Charon refused generated Rust: a generator bug.
      failures.push({ seed, backend, kind: 'invalid Rust (generator bug)', detail: result.detail });
      totals.invalid++;
      break;
    }
    if (backend === 'shared' && result.kind === 'refused') {
      sharedRefusals.set(seed, result.stderr);
      if (options['reduce-refusals']) {
        const reduced = reduce(join(workRoot, `seed-${seed}-shared-refusal`), body, cases, backend, result, reduceBudget);
        console.log(`\nseed ${seed}: shared refusal ${result.key}, reduced:\n${tidy(strip(reduced.body))}`);
      }
      continue;
    }
    if (result.kind === 'ok') {
      if (backend === 'shared') sharedCompared.set(seed, result.cases.length);
      if (backend === 'default') {
        totals.programs++;
        totals.cases += result.cases.length;
        totals.panics += result.native.lines.filter(l => l === 'panic').length;
        for (const f of program.features) features.set(f, (features.get(f) ?? 0) + 1);
        if (options.mutants) runMutants(dir, result.cases, result.native.lines, mutantTally);
      }
      continue;
    }
    console.log(`seed ${seed} (${backend}): ${result.kind} ${result.key ?? ''} — reducing`);
    const reduced = reduce(join(workRoot, `seed-${seed}-${backend}-reduced`), body, cases, backend, result, reduceBudget);
    failures.push({ seed, backend, kind: result.kind, detail: reduced.result.detail ?? result.detail, source: strip(reduced.body), tests: reduced.tests, dir: join(workRoot, `seed-${seed}-${backend}-reduced`) });
  }
  if (options.verbose) console.log(`seed ${seed}: done`);
}

console.log(`\n${totals.programs}/${programs} programs compiled and compared with the default emitter, ` +
  `${totals.cases} calls, ${totals.panics} of them panic natively.`);
console.log(`features: ${[...features].sort((a, b) => b[1] - a[1]).map(([f, n]) => `${f} ${n}`).join(', ')}`);
if (options.shared) {
  console.log(`shared backend: compared ${sharedCompared.size}, refused ${sharedRefusals.size}`);
  for (const [seed, calls] of sharedCompared) console.log(`  seed ${seed}: ${calls} calls agree`);
  for (const [seed, stderr] of sharedRefusals) console.log(`  seed ${seed} refused: ${stderr.trimEnd()}`);
}
if (options.mutants) {
  console.log('mutants (caught/applied):');
  for (const [name, { applied, killed }] of mutantTally) {
    console.log(`  ${killed}/${applied} ${name}`);
  }
}
if (failures.length) {
  console.log(`\n${failures.length} failure(s):`);
  for (const f of failures) {
    console.log(`\n--- seed ${f.seed} (${f.backend}): ${f.kind}${f.dir ? ` — reduced crate in ${f.dir}` : ''}`);
    if (Array.isArray(f.detail)) {
      for (const m of f.detail.slice(0, 8)) console.log(`  ${m.fn}(${m.args.map(String).join(', ')}): Rust ${m.expected}, JS ${m.got}`);
    } else console.log(String(f.detail).split('\n').slice(0, 30).join('\n'));
    if (f.source) console.log(`reduced Rust (${f.tests} reduction tests):\n${tidy(f.source)}`);
  }
  process.exit(1);
}
if (options['shared-ci']) checkSharedProfile(sharedCompared, sharedRefusals);
if (options.shared && !sharedCompared.size) throw new Error('no shared programs compared');
if (!options.keep) rmSync(workRoot, { recursive: true, force: true });
console.log('Rust and JavaScript agree.');
