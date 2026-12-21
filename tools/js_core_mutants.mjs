#!/usr/bin/env node
// Checks that tools/js_core_fuzz.mjs has teeth: each mutant below plants one
// semantic bug in proof/JsCore.lean, and the fuzzer must fail on every one.
//
// Usage (about a minute per mutant; not part of the regular build):
//   node tools/js_core_mutants.mjs --scalar dist/scalar.mjs --counter dist/counter.mjs \
//     --scanner dist/scanner.mjs --scalar-add dist/scalar-add.mjs [--cases 3000]
// `lean` must be on PATH.
import { spawnSync } from 'node:child_process';
import { checkComparison, checkLean, checkScope } from './js_core_mutant_evidence.mjs';
import { copyFileSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

const app = join(dirname(fileURLToPath(import.meta.url)), '..');
const args = process.argv.slice(2);
const option = name => { const i = args.indexOf(`--${name}`); return i < 0 ? undefined : args[i + 1]; };

// Target the getField clause without changing the identical Map-method guard.
const fieldEnd = '\n  | _ => .error .stuck\n\ndef setFieldIn';
const MUTANTS = [
  ['signed right shift inserts zero bits',
    'ofInt32Bits (toUint32 x) >>> (toUint32 y % 32)', '(toUint32 x) >>> (toUint32 y % 32)'],
  ['signed remainder rounds down for a negative dividend',
    'bitwise Nat.lor (x.tmod y) 0', 'bitwise Nat.lor (x % y) 0'],
  ['<= behaves as <', '| .le, .num x, .num y => .ok (.bool (decide (x ≤ y)))', '| .le, .num x, .num y => .ok (.bool (decide (x < y)))'],
  ['!== behaves as ===', '| .strictNe, x, y => .ok (.bool (decide (x ≠ y)))', '| .strictNe, x, y => .ok (.bool (decide (x = y)))'],
  ['- swaps operands', '| .sub, .num x, .num y => exact (x - y)', '| .sub, .num x, .num y => exact (y - x)'],
  ['&& evaluates its right operand after false', '| .bool false => return (x, h)', '| .bool false => evalExpr f p path ls h r'],
  ['continue leaves the loop', '| .cont none => execStmt f p path ls h s', '| .cont none => return (.next, ls, h)'],
  ['labelled continue stops at the innermost loop',
    'if label == some l then execStmt f p path ls h s else return (flow, ls, h)', 'execStmt f p path ls h s'],
  ['labelled break stops at the innermost loop',
    'if label == some l then return (.next, ls, h) else return (flow, ls, h)', 'return (.next, ls, h)'],
  ['break escapes a switch', '| .brk none => return (.next, inner.take ls.length, h)', '| .brk none => return (.brk none, inner.take ls.length, h)'],
  ['an if without else breaks', '| .bool false, none => return (.next, ls, h)', '| .bool false, none => return (.brk none, ls, h)'],
  ['switch ignores its cases', 'match clauses.findIdx? (fun c => c.1.map Lit.value == some subject) with',
    'match clauses.findIdx? (fun c => c.1.map Lit.value == some subject && false) with'],
  ['blocks keep their declarations', 'execList f p path ls h body\n        return (flow, inner.take ls.length, h)',
    'execList f p path ls h body\n        return (flow, inner, h)'],
  ['const can be assigned', 'if b.constant then .error .thrown else', 'if false then .error .thrown else'],
  ['typeof null is "null"', '| .null => "object"', '| .null => "null"'],
  ['typeof a number is "string"', '| .num _ => "number"', '| .num _ => "string"'],
  ['Number.isInteger rejects negatives', 'return (.bool (match v with | .num _ => true | _ => false), h)',
    'return (.bool (match v with | .num n => n ≥ 0 | _ => false), h)'],
  ['Number(x) negates', '| .num n => return (.num n, h)', '| .num n => return (.num (-n), h)'],
  ['a conditional takes the other arm', '| .bool true => evalExpr f p path ls h y', '| .bool true => evalExpr f p path ls h n'],
  ['an index past the end reads 0', 'else .ok .undef', 'else .ok (.num 0)'],
  ['missing arguments are 0', '| p :: ps, [] => ⟨p, false, .undef⟩ :: bindParams ps []', '| p :: ps, [] => ⟨p, false, .num 0⟩ :: bindParams ps []'],
  ['falling off a function returns null', '| .next => return (.undef, h)', '| .next => return (.null, h)'],
  ['+= ignores the old value', '| .add, old, v => binary .add old v', '| .add, old, v => binary .add v v'],
  ['BigInt drops the high bit', 'then return (.big n, h) else .error .stuck',
    'then return (.big (n % 2147483648), h) else .error .stuck'],
  ['Number of a BigInt negates', '| .big n => return (← exact n, h)', '| .big n => return (← exact (-n), h)'],
  ['BigInt xor loses the high word', '.big (Nat.xor x.toNat y.toNat)', '.big ((Nat.xor x.toNat y.toNat) % 4294967296)'],
  ['field writes are lost', '| some (.record fields) => .ok (h.set a (.record (setFieldIn fields key value)))', '| some (.record fields) => .ok h'],
  ['reading a property of undefined returns undefined',
    '| .undef | .null => .error .thrown' + fieldEnd, '| .undef | .null => .ok .undef' + fieldEnd],
  ['dense length counts an extra slot',
    '.ok (.num fields.length)', '.ok (.num (fields.length + 1))'],
  ['dense index loses the high bit of a byte',
    'fields.lookup (toString i.toNat)', 'fields.lookup (toString (i.toNat % 128))'],
];

const cases = Number(option('cases') ?? 3000);
if (!Number.isSafeInteger(cases) || cases < 1) throw new Error('positive --cases required');
const shipped = 200 * ['counter', 'scanner'].filter(name => option(name)).length;
const flags = ['-j1', '-DElab.async=false', '-DwarningAsError=true'];
const fuzzArgs = ['--cases', String(cases), '--seed', '11', '--scalar', option('scalar'), '--mutation-report', '1'];
for (const name of ['counter', 'scanner', 'scalar-add']) if (option(name)) fuzzArgs.push(`--${name}`, option(name));

// The ordinary evaluator cannot observe an unbound name via typeof. Inspect
// the final Lean environment separately, after the identical source prefix.
const scopeBody = 'let outer = 0; { const $inner = 7; outer = $inner; }';
const nodeScope = new Function('"use strict"; ' + scopeBody + ' return [outer, typeof $inner];')();
let differential = 0, scopeOnly = 0;
const selected = MUTANTS.slice(Number(option('from') ?? 0), Number(option('to') ?? MUTANTS.length));
if (!selected.length) throw new Error('no mutants selected');
for (const [label, before, after] of [['control'], ...selected]) {
  const dir = mkdtempSync(join(tmpdir(), 'js-core-mutant-'));
  try {
    for (const f of ['JsCore.lean', 'JsCoreParse.lean', 'JsCoreRun.lean']) copyFileSync(join(app, 'proof', f), join(dir, f));
    const spec = readFileSync(join(dir, 'JsCore.lean'), 'utf8');
    if (before) {
      if (spec.split(before).length !== 2) throw new Error(`mutant "${label}" does not match exactly once`);
      writeFileSync(join(dir, 'JsCore.lean'), spec.replace(before, after));
    }
    const env = { ...process.env, LEAN_PATH: dir };
    for (const f of ['JsCore', 'JsCoreParse']) {
      // Planted jumps can leave the original label unused. Keep the original
      // compiler warning policy for the mutated file only, with every error fatal.
      const compile = before && f === 'JsCore' ? ['-j1', '-DElab.async=false'] : flags;
      const built = spawnSync('lean', [...compile, `--root=${dir}`, '-o', join(dir, `${f}.olean`), join(dir, `${f}.lean`)], { env, encoding: 'utf8' });
      checkLean(built, `${label} compile ${f}: ${built.stdout ?? ''}${built.stderr ?? ''}`);
    }
    const run = spawnSync(process.execPath, [join(app, 'tools/js_core_fuzz.mjs'), ...fuzzArgs, '--', 'lean', ...flags, '--run', join(dir, 'JsCoreRun.lean')],
      { env, encoding: 'utf8', maxBuffer: 1 << 28 });
    const fuzz = checkComparison(run, cases, shipped);
    const scope = checkScope(spawnSync('lean', [...flags, '--run',
      join(app, 'tools/fixtures/JsCoreScopeProbe.lean'), scopeBody], { env, encoding: 'utf8' }), nodeScope);
    if (!before && (run.status !== 0 || scope.mismatch)) throw new Error('unmutated control failed: ' + run.stdout);
    let outcome = before ? 'survived' : 'control';
    if (fuzz.mismatches) { outcome = 'differential'; differential++; }
    else if (scope.mismatch) { outcome = 'scope-only'; scopeOnly++; }
    else if (fuzz.inconclusive) outcome = 'inconclusive';
    console.log(JSON.stringify({ label, outcome, fuzz, scope }));
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}
const killed = differential + scopeOnly;
console.log(`${killed}/${selected.length} mutants killed (${differential} differential, ${scopeOnly} scope-only)`);
process.exitCode = killed === selected.length ? 0 : 1;
