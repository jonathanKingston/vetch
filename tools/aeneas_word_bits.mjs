import {checkNegationLink} from './aeneas_negation_checks.mjs';
// The exact closed source and byte claims cover the same module exercised by
// the runtime comparison. Negative controls must finish with their own errors.
import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {requireKernelFalseClaim, requireLeanRejection} from './lean_rejection.mjs';
import {absent, Contracts, hash, load, matchPair, moduleAt, pair, read, root, save} from './cli_parity/checks.mjs';
import * as words from './aeneas_word_bits_cases.mjs';
import * as optionResults from './aeneas_checked_returns_cases.mjs';

const wrappingNeg = process.argv[6] === '--wrapping-neg';
const checkedNeg = process.argv[6] === '--checked-neg';
const linkedNeg = wrappingNeg || checkedNeg;
const wrapping = process.argv[6] === '--wrapping';
const methods = process.argv[6] === '--checked';
const chain = process.argv[6] === '--chain';
const returns = process.argv[6] === '--returns';
const negate = process.argv[6] === '--negate';
assert.equal(process.argv.length, returns ? 8 : linkedNeg || wrapping || methods || chain || negate ? 7 : 6);
const [stage, bundle, bin, out] = process.argv.slice(2, 6).map(v => resolve(v));
const {check, names, samples} = negate ? words.negation : returns ? optionResults
  : chain ? words.chain : methods ? words.checked
    : checkedNeg ? words.checkedNeg : wrappingNeg ? words.wrappingNeg : wrapping ? words.wrapping : words;
const source = linkedNeg || wrapping || methods ? 'wrapping_checked' : 'bit_ops';
const file = name => join(out, name);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated: true});
const roots = names.map(name => 'BitSource.' + name);
let rust = join(root, 'tools/' + source + '.rs');
let driver = join(root, 'tools/' + source + '_native.rs');
function retained(group, name) {
  const entries = read(join(root, 'tools/cli_equivalence/inventory/' + group + '.jsonl')).trim().split('\n')
    .map(line => JSON.parse(line)).filter(row => row.name === name);
  assert.equal(entries.length, 1);
  return entries[0].rust;
}
if (negate) {
  rust = save(file('signed.rs'), [retained('isolated', 'numbers_9'), retained('audit', 'neg_shift'), retained('audit', 'explicit_if')].join('\n'));
  driver = save(file('signed_native.rs'), `mod signed;
use std::panic;
fn main() {
    panic::set_hook(Box::new(|_| {}));
    for line in std::io::stdin().lines() {
        let line = line.unwrap();
        let args: Vec<_> = line.split_whitespace().collect();
        let x = args[1].parse().unwrap();
        let result = match &args[..] {
            ["sneg", _] => panic::catch_unwind(|| signed::sneg(x)),
            ["explicit_if", _] => panic::catch_unwind(|| signed::explicit_if(x)),
            ["neg_shift", _, n] => {
                let n = n.parse().unwrap();
                panic::catch_unwind(|| signed::neg_shift(x, n))
            }
            _ => panic!("unexpected native request"),
        };
        match result {
            Ok(v) => println!("{v}"),
            Err(_) => println!("panic"),
        }
    }
}
`);
} else if (returns) {
  // Exercise the unmodified declarations together. The inventory also
  // selects each independent crate and the mixed module separately.
  rust = save(file('operations.rs'), [retained('isolated', 'numbers_8'), retained('isolated', 'numbers_11'),
    retained('modules', 'with_signed_div')].join('\n'));
  driver = save(file('returns_native.rs'), `mod operations;
use std::io;
use std::panic;
fn main() {
    panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lines() {
        let line = line.unwrap();
        let args: Vec<_> = line.split_whitespace().collect();
        let value = match &args[..] {
            ["opt_plus", x] => operations::opt_plus(x.parse().unwrap()).map(i64::from),
            ["checked_signed", x] => operations::checked_signed(x.parse().unwrap()).map(i64::from),
            ["div", x, y] => operations::div(x.parse().unwrap(), y.parse().unwrap()).map(i64::from),
            ["plus", x] => {
                let x = x.parse().unwrap();
                match panic::catch_unwind(|| operations::plus(x)) {
                    Ok(n) => Some(i64::from(n)),
                    Err(_) => {
                        println!("panic");
                        continue;
                    }
                }
            }
            _ => panic!("unexpected native input"),
        };
        match value {
            Some(n) => println!("{n}"),
            None => println!("none"),
        }
    }
}
`);
} else if (chain) {
  // Keep the extracted crate identical to the retained public CLI case.
  rust = save(file('chain.rs'), retained('audit', 'checked_twice'));
  driver = save(file('chain_native.rs'), `mod chain;
fn main() {
    for line in std::io::stdin().lines() {
        let line = line.unwrap();
        let mut args = line.split_whitespace();
        assert_eq!(args.next(), Some("checked_twice"));
        let x = args.next().unwrap().parse().unwrap();
        let n = args.next().unwrap().parse().unwrap();
        assert!(args.next().is_none());
        println!("{}", chain::checked_twice(x, n));
    }
}
`);
}
f.receipt.extraction = f.extract('WordBits', 'BitSource', rust);
const flag = checkedNeg || methods || chain || returns ? '--checked-words' : '--word-bits';
const declarations = checkedNeg ? [...roots, 'BitSource.found'] : methods ? [...roots, 'BitSource.or_zero', 'BitSource.found'] : roots;
const doc = file('unit.json'), cert = file('unit.lean');
if (linkedNeg) checkNegationLink(f, file, stage, roots, flag, checkedNeg);
f.run('export', 'lean', f.exportArgs(linkedNeg ? 'Linked' : 'WordBits', roots, 'unit', [flag]));
const proof = read(cert);
const kernel = (label, path) => f.invoke(label, 'lean', [...f.kernel, path]);
requireClosedCompletion(kernel('positive', cert), proof, 'word operations', declarations.length);
assert.deepEqual(load(doc).functions.map(fn => fn.name), declarations);

// Changing the first bind of the two-stage method produces one failed
// source equation per branch. Require all three and no other error.
function rejectedChain(outcome, label, path) {
  const diagnostic = requireKernelFalseClaim(outcome, label);
  const errors = [...diagnostic.matchAll(/^(.+?\.lean):(\d+):\d+: error(?:\([^)]*\))?: (.*)$/gm)];
  const cases = ['none', 'some.none', 'some.some'];
  assert.equal(errors.length, cases.length, label);
  assert.equal([...diagnostic.matchAll(/\berror(?:\([^)]*\))?: /g)].length, cases.length);
  const lines = read(path).split('\n');
  for (const [i, row] of errors.entries()) {
    const [, source, number, reason] = row;
    assert.equal(source, path);
    assert.match(reason, /^Tactic .apply. failed: could not unify the conclusion of the term$/);
    const line = Number(number);
    assert.equal([...lines.slice(0, line).join('\n').matchAll(/^theorem (\w+)\b/gm)].at(-1)[1], 'source_eq0');
    assert(lines[line - 1].trimStart().startsWith(i === 0
      ? '| none => scalar_finish ' : '| some y => cases nextResult : I32.checked_mul y p0 <;> scalar_finish '));
    const part = diagnostic.slice(row.index, errors[i + 1]?.index);
    assert.deepEqual([...part.matchAll(/^case (\S+)$/gm)].map(m => m[1]), [cases[i]]);
    assert(part.includes('p0.checked_sub p1'));
    assert(part.includes('first : p0.checked_add p1 = ' + (i === 0 ? 'none' : 'some y')));
  }
}

// Prove the modified document in isolation before checking the original
// declaration. Both coherent forgeries and stale documents must fail.
function changeOperation(name, root, from, to, termFrom, termTo, checked) {
  const index = names.indexOf(root);
  assert(index >= 0);
  const dir = file('wrong-' + name);
  mkdirSync(dir);
  const unit = load(doc);
  const body = unit.functions[index].body;
  const node = negate ? body[3] : methods || chain ? body[2][1] : checked ? body : body[1];
  assert.deepEqual(node, [from, [negate ? 'local' : 'param', 0], ['param', 1]]);
  node[0] = to;
  save(join(dir, 'unit.json'), JSON.stringify(unit));
  const forged = mutateProgramCertificate(proof, index, termFrom, termTo,
    JSON.stringify(from), JSON.stringify(to));
  checkForgery(name, index, dir, forged);
}
function checkForgery(name, index, dir, forged) {
  const bytes = withoutSourceProofs(forged);
  requireClosedCompletion(kernel(name + '-coherent', save(join(dir, 'Coherent.lean'), bytes)),
    bytes, 'coherent ' + name + ' mutation', declarations.length, 'callee-only');
  for (const [label, text, claim] of [
    [name + 'Forgery', forged, 'source_eq' + index], [name + 'Stale', proof, 'json_matches'],
  ]) {
    const path = save(join(dir, label + '.lean'), text);
    const result = kernel(label, path);
    if (chain && label === 'ChainForgery') rejectedChain(result, label, path);
    else falseClaim(result, label, path, claim);
  }
}

const signedRemainder = 'signed checked remainder has no Rust agreement at the minimum value';
if (checkedNeg) {
  const unit = load(doc), fn = unit.functions[0];
  assert.deepEqual(fn.body,['bind',{option:'i32'},['ret',['checked_sub',['signed_literal',0],['param',0]]],
    ['call','BitSource.found',[['local',0]]]]);
  fn.body[2][1][0] = 'checked_add';
  const dir = file('wrong-CheckedNeg');
  mkdirSync(dir);
  save(join(dir, 'unit.json'),JSON.stringify(unit));
  const forged = mutateProgramCertificate(proof,0,'.checked .sub','.checked .add','"checked_sub"','"checked_add"');
  checkForgery('CheckedNeg',0,dir,forged);
} else if (wrappingNeg) {
  for (const [i, literal] of ['literal', 'signed_literal'].entries()) {
    const name = 'WrapNeg' + i;
    const unit = load(doc), fn = unit.functions[i];
    assert.deepEqual(fn.body, ['ret', ['wrapping_sub', [literal, 0], ['param', 0]]]);
    fn.body[1][0] = 'wrapping_add';
    const dir = file('wrong-' + name);
    mkdirSync(dir);
    save(join(dir, 'unit.json'), JSON.stringify(unit));
    const forged = mutateProgramCertificate(proof, i, '.wrap .sub', '.wrap .add',
      '"wrapping_sub"', '"wrapping_add"');
    checkForgery(name, i, dir, forged);
  }
} else if (negate) {
  changeOperation('NegShift', 'neg_shift', 'shr', 'shl',
    '.shift .shr', '.shift .shl', true);
} else if (returns) {
  changeOperation('OptionResult', 'div', 'checked_div', 'checked_add',
    '.checked .div', '.checked .add', false);
} else if (chain) {
  changeOperation('Chain', 'checked_twice', 'checked_add', 'checked_sub',
    '.checked .add', '.checked .sub', false);
  const outer = load(doc).functions[0].body;
  assert.deepEqual(outer[2][1], ['checked_add', ['param', 0], ['param', 1]]);
  const inner = outer[3][3];
  assert.deepEqual(inner[2][1], ['checked_mul', ['local', 1], ['param', 0]]);
  assert.deepEqual(inner[3][3], ['ret', ['local', 3]]);
} else if (methods) {
  changeOperation('Checked', 'checked_add_u32', 'checked_add', 'checked_sub',
    '.checked .add', '.checked .sub', false);
  const rejected = f.invoke('unsupported-rem', 'lean',
    f.exportArgs('WordBits', ['BitSource.checked_rem_i32'], 'unsupported-rem', [flag]));
  f.refused(rejected, signedRemainder, 'uncaught exception: ', file('unsupported-rem'), ['.json', '.lean']);
  const privateRoot = f.invoke('private-handler', 'lean',
    f.exportArgs('WordBits', ['BitSource.or_zero'], 'private-handler', [flag]));
  f.refused(privateRoot, 'expected checked word roots with immediate Option consumption',
    'uncaught exception: ', file('private-handler'), ['.json', '.lean']);
  // Retain a checked counterexample for the actual library version. Rust
  // returns None at MIN % -1, while Aeneas returns Some(0).
  const limits = save(file('Limits.lean'), `import WordBits
open Aeneas Aeneas.Std
theorem minimumRemainder :
    BitSource.checked_rem_i32 ((-2147483648)#i32) ((-1)#i32) = .ok 0#i32 := by
  simp [BitSource.checked_rem_i32, Aeneas.Std.lift, I32.checked_rem,
    Aeneas.Std.core.num.checked_rem_IScalar, IScalar.rem, Option.ofResult]
  rfl
theorem minimumDivision :
    BitSource.checked_div_i32 ((-2147483648)#i32) ((-1)#i32) = .ok 7#i32 := by
  simp [BitSource.checked_div_i32, Aeneas.Std.lift, I32.checked_div,
    Aeneas.Std.core.num.checked_div_IScalar, IScalar.div, Option.ofResult, I32.min, I32.numBits]
theorem zeroDivisor :
    BitSource.checked_rem_i32 ((-2147483648)#i32) 0#i32 = .ok 7#i32 := by
  simp [BitSource.checked_rem_i32, Aeneas.Std.lift, I32.checked_rem,
    Aeneas.Std.core.num.checked_rem_IScalar, IScalar.rem, Option.ofResult]
#print axioms minimumRemainder
#print axioms minimumDivision
#print axioms zeroDivisor
`);
  const verified = f.run('limits', 'lean', [...f.kernel, limits]);
  assert(!verified.includes('sorryAx'));
  assert.deepEqual([...verified.matchAll(/^'([a-zA-Z]+)' depends on axioms: \[[^\]]+\]$/gm)].map(m => m[1]),
    ['minimumRemainder', 'minimumDivision', 'zeroDivisor']);
} else if (wrapping) {
  changeOperation('Wrap', 'wrapping_add_i32', 'wrapping_add', 'wrapping_sub',
    '.wrap .add', '.wrap .sub', false);
  changeOperation('WrapShift', 'wrapping_shr_i32', 'wrapping_shr', 'wrapping_shl',
    '.wrap .shr', '.wrap .shl', false);
  // The pinned extraction supplies axioms for negation. They have no
  // unfolding equations and cannot grant authority to this profile.
  // checked_neg encounters Option<i32> before dependency resolution.
  for (const [name, declaration, reason] of [
    ['wrapping_neg_u32', 'U32.wrapping_neg', 'source has no unfolding theorem'],
    ['wrapping_neg_i32', 'I32.wrapping_neg', 'source has no unfolding theorem'],
    ['checked_neg_i32', 'I32.checked_neg', 'unsupported option payload type'],
  ]) {
    assert(read(file('WordBits.lean')).includes('axiom core.num.' + declaration + ' : '));
    const r = f.invoke(name, 'lean', f.exportArgs('WordBits', ['BitSource.' + name], name, [flag]));
    f.refused(r, reason, 'uncaught exception: ', file(name), ['.json', '.lean']);
  }
} else {
  changeOperation('Bits', 'and_u32', 'bit_and', 'bit_or', '.word .and', '.word .or', false);
  changeOperation('SignedBits', 'xor_i32', 'bit_xor', 'bit_or', '.word .xor', '.word .or', false);
  changeOperation('Shift', 'shl_u32', 'shl', 'shr', '.shift .shl', '.shift .shr', true);

  changeOperation('Divide', 'div_u32', 'div', 'rem', '.arithmetic .div', '.arithmetic .rem', true);

  // Neither an instance with different semantics nor a different argument
  // schedule is authority for this direct-parameter profile.
  const controls = save(file('Controls.lean'), `import WordBits
open Aeneas.Std
abbrev wrong : HAnd U32 U32 U32 where hAnd a _ := a
def substituted (a b : U32) : Result U32 :=
  .ok (@HAnd.hAnd U32 U32 (UScalar .U32) wrong a b)
def reversed (a b : U32) : Result U32 := .ok (b &&& a)
abbrev wrongShift : HShiftLeft U32 U32 (Result U32) where hShiftLeft a _ := .ok a
def substitutedShift (a b : U32) : Result U32 :=
  @HShiftLeft.hShiftLeft U32 U32 (Result (UScalar .U32)) wrongShift a b
def reversedShift (a b : U32) : Result U32 := b <<< a
abbrev wrongNeg : HNeg I32 (Result I32) where hNeg a := .ok a
def substitutedNeg (a : I32) : Result I32 :=
  @HNeg.hNeg I32 (Result (IScalar .I32)) wrongNeg a
abbrev wrongDivide : HDiv U32 U32 (Result U32) where hDiv a _ := .ok a
def substitutedDivide (a b : U32) : Result U32 :=
  @HDiv.hDiv U32 U32 (Result (UScalar .U32)) wrongDivide a b
def reversedDivide (a b : U32) : Result U32 := b / a
def stale (a b : U32) : Result U32 := do
  let i ← a / b
  let _ ← a % b
  .ok (i ||| i)
`);
  f.run('controls', 'lean', [...f.kernel, '-o', file('Controls.olean'), controls]);
  for (const [name, reason] of [
    ['substituted', 'expected an Aeneas bitwise instance'],
    ['substitutedShift', 'expected an Aeneas checked shift instance'],
    ['substitutedNeg', 'expected the pinned checked i32 negation instance'],
    ['substitutedDivide', 'expected an Aeneas checked u32 arithmetic instance'],
    ['reversedDivide', 'expected direct bitwise operations on i32 or u32 parameters'],
    ['stale', 'expected direct bitwise operations on i32 or u32 parameters'],
    ['reversedShift', 'expected direct bitwise operations on i32 or u32 parameters'],
    ['reversed', 'expected direct bitwise operations on i32 or u32 parameters'],
  ]) {
    const r = f.invoke(name, 'lean', f.exportArgs('Controls', [name], name, [flag]));
    f.refused(r, reason, 'uncaught exception: ', file(name), ['.json', '.lean']);
  }
}

const selection = {roots, exports: names.map((name, i) => ({name, function: i})), boundary: returns ? 'checked_rust_options' : 'checked_rust_scalars'};
const spec = save(file('selection.json'), selection);
const emit = join(bin, 'scalar-unit-emit');
const js = file('aeneas.mjs');
for (const dest of [js, file('repeat.mjs')]) {
  absent(pair(dest));
  f.run('emit-' + dest.split('/').at(-1), emit, ['aeneas', doc, spec, dest, flag]);
}
matchPair(js, file('repeat.mjs'));
if (returns || methods || checkedNeg) {
  const other = returns ? 'checked_rust_scalars' : 'checked_rust_options';
  const mismatch = save(file('wrong-boundary.json'), {...selection, boundary: other});
  const failed = file('wrong-boundary.mjs');
  absent(pair(failed));
  const r = f.invoke('wrong-boundary', emit, ['aeneas', doc, mismatch, failed, flag]);
  requireLeanRejection(r, 'wrong-boundary', 'scalar unit refused: ' +
    (returns ? 'expected checked word roots with immediate Option consumption' : 'expected direct checked word results'));
  assert.equal(r.stdout, '');
  absent(pair(failed));
}
const shape = returns ? 'expected direct checked word results' : checkedNeg || methods || chain ? 'expected checked word roots with immediate Option consumption'
  : 'expected direct bitwise operations on i32 or u32 parameters';
function mutations() {
  if (checkedNeg) return [
    ['width', fn => { fn.parameters[0] = 'u32'; }],
    ['zero-kind', fn => { fn.body[2][1][1][0] = 'literal'; }],
    ['zero-value', fn => { fn.body[2][1][1][1] = 1; }],
    ['operand', fn => { fn.body[2][1][2][1] = 1; }],
    ['operation', fn => { fn.body[2][1][0] = 'checked_add'; }],
    ['wrong-local', fn => { fn.body[3][2] = [['local', 1]]; }],
    ['wrong-callee', fn => { fn.body[3][1] = 'BitSource.or_zero'; }],
    ['forged-handler', fn => { fn.body = ['ret', ['boolean', true]]; }, 1],
  ];
  if (wrappingNeg) return [
    ['width', fn => { fn.parameters[0] = 'i32'; }],
    ['result', fn => { fn.result = 'i32'; }],
    ['zero-kind', fn => { fn.body[1][1][0] = 'literal'; }, 1],
    ['zero-value', fn => { fn.body[1][1][1] = 1; }],
    ['operand', fn => { fn.body[1][2][1] = 1; }, 1],
    ['arity', fn => { fn.parameters.push('u32'); }],
    ['operation', fn => { fn.body[1][0] = 'wrapping_add'; }],
    ['reversed', fn => { fn.body[1] = ['wrapping_sub', ['param', 0], ['literal', 0]]; }],
  ];
  if (negate) return [
    ['inverted-guard', fn => { fn.body[2][1] = fn.body[2][1][1]; }, 2],
    ['dropped-trap', fn => { fn.body[2][3] = ['ret', ['unit']]; }, 2],
    ['wide-guard', fn => { fn.body[2][1][1][2] = ['signed_literal', 2147483648]; }, 2],
    ['unsigned-negate', fn => { fn.parameters[0] = 'u32'; }],
    ['total-negate', fn => { fn.body = ['ret', fn.body]; }],
    ['wrong-negate-bind', fn => { fn.body[1] = 'u32'; }, 1],
    ['reused-input', fn => { fn.body[3][1] = ['param', 0]; }, 1],
    ['out-of-scope', fn => { fn.body[3][1] = ['local', 1]; }, 1],
  ];
  if (returns) return [
    ['wrong-payload', fn => { fn.result.option = 'i32'; }],
    ['wide-addend', fn => { fn.body[1][2] = ['literal', 4294967296]; }],
    ['wide-factor', fn => { fn.body[1][2] = ['signed_literal', -2147483649]; }, 1],
    ['div-argument', fn => { fn.body[1][2] = ['param', 0]; }, 2],
    ['signed-rem', fn => { fn.body[1][0] = 'checked_rem'; }, 2, signedRemainder],
    ['other-companion', fn => { fn.body[0] = 'sub'; }, 3],
  ];
  if (chain) return [
    ['outer-option', fn => { fn.body[3][3][2][1][1] = ['local', 0]; }],
    ['input-swap', fn => { fn.body[3][3][2][1][2] = ['param', 1]; }],
    ['outer-payload', fn => { fn.body[3][3][3][3] = ['ret', ['local', 1]]; }],
    ['inner-rem', fn => { fn.body[3][3][2][1][0] = 'checked_rem'; }, 0, signedRemainder],
  ];
  if (methods) return [
    ['wrong-width', fn => { fn.parameters[1] = 'i32'; }],
    ['return', fn => { fn.result = 'i32'; }],
    ['wrong-bind', fn => { fn.body[1] = {option: 'i32'}; }],
    ['reorder', fn => { fn.body[2][1][1] = ['param', 1]; }],
    ['wrong-op', fn => { fn.body[2][1][0] = 'wrapping_add'; }],
    ['late-slot', fn => { fn.body[3][2] = [['local', 1]]; }],
    ['wrong-handler', fn => { fn.body[3][1] = 'BitSource.found'; }],
    ['stale', fn => { fn.body[3][3] = ['ret', ['local', 0]]; }, names.indexOf('checked_add_i32')],
    ['signed-rem', fn => { fn.body[2][1][0] = 'checked_rem'; },
      names.indexOf('checked_div_i32'), signedRemainder],
    ['forged-consumer', fn => { fn.body[3] = ['ret', ['literal', 42]]; }, names.length],
  ];
  const shiftIndex = names.indexOf(wrapping ? 'wrapping_shl_i32' : 'shl_u32');
  assert(shiftIndex >= 0);
  const badShifts = wrapping ? [
    ['signed-count', fn => { fn.parameters[1] = 'i32'; }, shiftIndex],
    ['wrap-total', fn => { fn.body = fn.body[1]; }, shiftIndex],
    ['wrap-checked', fn => { fn.body[1][0] = 'shl'; }, shiftIndex],
    ['wrap-neg', fn => { fn.body[1][0] = 'wrapping_neg'; }],
  ] : [
    ['divide-reversed', fn => { fn.body = ['div', ['param', 1], ['param', 0]]; }, names.indexOf('div_u32')],
    ['mul-total', fn => { fn.body = ['ret', fn.body]; }, names.indexOf('mul_u32')],
    ['mask-width', fn => { fn.body[1][2][1] = 4294967296; }, names.indexOf('low_byte')],
    ['count-width', fn => { fn.body[2][2] = ['signed_literal', 2147483648]; }, names.indexOf('pack')],
    ['local-order', fn => { fn.body[3][3][1][2] = ['local', 0]; }, names.indexOf('pack')],
    ['compare-local', fn => { fn.body[3][1][1] = ['param', 0]; }, names.indexOf('even')],
    ['shift-width', fn => { fn.parameters[1] = 'u8'; }, shiftIndex],
    ['shift-result', fn => { fn.result = 'i32'; }, shiftIndex],
    ['shift-order', fn => { fn.body = ['shl', ['param', 1], ['param', 0]]; }, shiftIndex],
    ['shift-total', fn => { fn.body = ['ret', fn.body]; }, shiftIndex],
  ];
  return [
    ['width', fn => { fn.parameters[1] = 'i32'; }],
    ['return', fn => { fn.result = 'i32'; }],
    ['op', fn => { fn.body[1][0] = 'shift'; }],
    ['operand', fn => { fn.body[1][2] = ['param', 0]; }],
    ['arity', fn => { fn.body[1].pop(); }],
    ...badShifts,
  ];
}
for (const [name, edit, index = 0, reason = shape] of [...mutations(), ['ordinary', null]]) {
  assert(index >= 0 && index < declarations.length);
  const unit = load(doc), failed = file(name + '.mjs');
  if (edit) edit(unit.functions[index]);
  absent(pair(failed));
  const r = f.invoke(name, emit, ['aeneas', save(file(name + '.json'), unit), spec, failed, ...(edit ? [flag] : [])]);
  const ordinary = returns ? 'checked Option inputs require LLBC' : 'Aeneas scalar JSON:';
  requireLeanRejection(r, name, 'scalar unit refused: ' + (edit ? reason : ordinary));
  if (!edit && returns) assert.equal(r.stderr, 'scalar unit refused: ' + ordinary + '\n');
  assert.equal(r.stdout, '');
  assert.match(r.stderr, /^scalar unit refused: [^\n]+\n$/);
  absent(pair(failed));
}
// Changing the order of the public functions must fail before publication.
const swapped = load(spec);
if (checkedNeg || chain) swapped.exports[0].function = 1;
else [swapped.exports[0].function, swapped.exports[1].function] = [1, 0];
const dest = file('reordered.mjs');
absent(pair(dest));
const reordered = f.invoke('reordered', emit, ['aeneas', doc, save(file('reordered.json'), swapped), dest, flag]);
requireLeanRejection(reordered, 'reordered',
  'scalar unit refused: ' + (checkedNeg || methods || chain || returns
    ? 'checked word operations require ordered roots'
    : 'word bit operations require ordered roots with a checked scalar boundary'));
assert.equal(reordered.stdout, '');
absent(pair(dest));
const bindings = save(file('bindings.json'), {owned_collections: true, export_only: names});
const legacy = file('legacy.mjs');
f.run('legacy', legacyReference(bin), [file('WordBits.llbc'), legacy, bindings]);
if (returns) {
  // The reference emitter imports its verified u32 addition helper.
  copyFileSync(process.argv[7], file('scalar.mjs'));
  assert.equal(hash(process.argv[7]), hash(file('scalar.mjs')));
}
const contracts = new Contracts(out);
const map = Object.fromEntries(names.map(name => [name, name]));
contracts.compare(await contracts.surface(legacy, names), await contracts.surface(js, names), map);
contracts.check();
const native = file('native');
f.run('rustc', 'rustc', ['--edition=2024', '-C', 'overflow-checks=on',
  driver, '-o', native]);
const results = f.run('rows', native, [], samples().map(row => row.join(' ')).join('\n') + '\n');
if (methods) {
  const edge = 'checked_rem_i32 -2147483648 -1\nchecked_div_i32 -2147483648 -1\nchecked_rem_i32 -2147483648 0\n';
  assert.equal(f.run('native-limits', native, [], edge), '7\n7\n7\n');
}
const observations = check(await moduleAt(js), results);
assert.deepEqual(check(await moduleAt(legacy), results), observations);
f.receipt.result = observations;
f.receipt.hashes = Object.fromEntries(['unit.json', 'unit.lean', 'WordBits.llbc', 'WordBits.lean',
  'aeneas.mjs', 'aeneas.d.mts', 'legacy.mjs', 'legacy.d.mts', 'bindings.json', 'rows.stdout', ...(returns ? ['scalar.mjs'] : []),
  ...(linkedNeg ? ['Linked.lean'] : [])]
  .map(name => [name, hash(file(name))]));
f.receipt.complete = true;
f.save();
console.log('Aeneas word operations', observations);
