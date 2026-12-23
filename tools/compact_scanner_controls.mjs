// Exact syntax challenges for the two frozen structured loop layouts.
import assert from 'node:assert/strict';
import fs from 'node:fs';
import {requireKernelFalseClaim, requireLeanRejection, requireLeanSuccess, requireProcessSuccess} from './lean_rejection.mjs';

// Compiled in this order in an empty project search path. Include every
// dependency in the scanner's input hashes as well as its command ledger.
export const scannerExporter = ['AeneasNominal', 'AeneasSourceTarget', 'AeneasBorrowedText', 'AeneasDecimal', 'AeneasTextMap', 'AeneasFormat', 'TextParse', 'AeneasParse', 'AeneasMutString', 'AeneasScalar',
  'AeneasScalarMatcher', 'AeneasCalls', 'AeneasScalarTactics', 'AeneasVectorRemove', 'ExportAeneasScalar',
  // The emitted certificate also imports the encoding and loop proof libraries.
  'AeneasEncoding', 'AeneasLoopState', 'AeneasLoopResult', 'AeneasFunctionalLoops'];

// Lean reports type errors and missing imports on stdout. Print both streams
// on a failed positive check, preserving the original process classification.
export function requireScannerSuccess(result, label, log = console.error) {
  try {
    requireProcessSuccess(result, label);
  } catch (error) {
    log(label + ' status=' + result?.status + ' signal=' + result?.signal);
    for (const channel of ['stdout', 'stderr']) {
      if (result?.[channel]) log(label + ' ' + channel + '\n' + result[channel]);
    }
    throw error;
  }
}

function mutations(route) {
  const llbc = route === 'llbc';
  assert(llbc || route === 'aeneas');
  const [view, phase, count, i, len, idx, byte, next, updated, add, sum, arg, p, h, pair] =
    llbc ? ['$n', '$o', '$p', '$q', '$r', '$t', '$u', '$v', '$y', '$f', '$i', '$A', '$B', '$C', '$e']
         : ['$A', '$E', '$F', '$G', '$H', '$I', '$J', '$K', '$L', '$s', '$v', '$N', '$O', '$P', '$f'];
  return [
    ['view bound', `${arg}.length > 0xffffffff`, `${arg}.length >= 0xffffffff`],
    ['scalar bound', '$b > 0xffffffff', '$b > 0xfffffffe'],
    ['guard order', `$a(${p});\n\t$a(${h});`, `$a(${h});\n\t$a(${p});`],
    ['overflow', `${sum} > 0xffffffff`, `${sum} >= 0xffffffff`],
    ['loop bound', `${i} < ${len}`, `${i} <= ${len}`],
    ['exit slots', `return [${phase}, ${count}]`, `return [${count}, ${phase}]`],
    ['index cap', `${idx} >= 0xffffffff`, `${idx} > 0xffffffff`],
    ['index conversion', `${idx} = Number(${idx})`, `${idx} = Number(${len})`],
    ['index source', `let ${idx} = ${i};`, `let ${idx} = ${count};`],
    ['load', `${view}[${idx}]`, `${view}[${len}]`],
    ['offset increment', `${add}(${i}, 1)`, `${add}(${i}, 2)`],
    ['byte test', `${byte} === 35`, `${byte} === 36`],
    ['phase write', `${phase} = 1;`, `${phase} = 2;`],
    ['count write', `${count} = ${updated};`, `${count} = ${next};`],
    ['offset write', `${phase} = 0;\n\t\t\t${i} = ${next};`, `${phase} = 0;\n\t\t\t${i} = ${count};`],
    ['continue edge', `${i} = ${next};\n\t\tcontinue;`, `${i} = ${next};\n\t\tbreak;`],
    ['false edge', `!(${byte} === 32)`, `(${byte} === 32)`],
    ['projection', `["headings"]: ${pair}[1]`, `["headings"]: ${pair}[0]`],
    ['export', 'as scan };', 'as scanner };'],
    ['trailing byte', 'as scan };\n', 'as scan };\n '],
    ...(llbc ? [
      ['initial offset', 'let $q = 0;', 'let $q = 1;'],
      ['saved predicate', 'if (!$x)', 'if (!$s)'],
    ] : [
      ['initial offset', 'const $m = 0;', 'const $m = 1;'],
      ['loop call', '$i($j, $k, $l, $m)', '$i($j, $l, $k, $m)'],
      ['carried phase', 'let $E = $x;', 'let $E = $y;'],
      ['private projection', '$p = $n[1]', '$p = $n[0]'],
    ]),
  ];
}

// Batch independent claims in one process. Require exactly one failed rfl
// with the right goal on every challenged line and no unrelated errors.
function checkClaims(lean, local, label, imports, claims, negative) {
  const lines = [...imports];
  const expected = [];
  for (const [index, {setup, goal}] of claims.entries()) {
    if (setup) lines.push(setup);
    lines.push(`theorem claim${index} : ${goal} := by rfl`);
    expected.push({line: lines.length, goal});
  }
  if (!negative) lines.push(`#print axioms claim${claims.length - 1}`);
  const file = local(label + '.lean');
  fs.writeFileSync(file, lines.join('\n') + '\n', {flag: 'wx'});
  const result = lean(label, file);
  if (!negative) {
    const ledger = label === 'ValidSemantics' ? 'depends on axioms: [propext]' : 'does not depend on any axioms';
    requireLeanSuccess(result, label, `'claim${claims.length - 1}' ${ledger}`);
    return;
  }
  const output = requireKernelFalseClaim(result, label);
  assert.equal(output.split('error:').length - 1, expected.length);
  const errors = output.split(new RegExp(label + String.raw`\.lean:`)).slice(1);
  assert.equal(errors.length, expected.length);
  for (const [i, {line, goal}] of expected.entries()) {
    assert.match(errors[i], new RegExp('^' + line + ':\\d+: error: Tactic .rfl. failed'));
    assert(errors[i].split('\n').includes('⊢ ' + goal), label + ' wrong failed claim ' + i);
  }
}

export function checkMutations(route, bytes, local, lean, preflight) {
  const text = bytes.toString('utf8');
  const claims = [], paths = [], labels = [];
  const imports = ['import CompactScannerBytes', 'open CompactScannerArtifact'];
  const claim = (id, name) => ({
    setup: `def candidate${id} := include_str "${name}"`,
    goal: `javascript CompactScanner.Route.${route} = candidate${id}`,
  });
  checkClaims(lean, local, 'Valid_' + route, imports, [claim(0, 'scanner-' + route + '.mjs')], false);
  for (const [label, from, to] of mutations(route)) {
    assert.equal(text.split(from).length, 2, label + ' must match exactly once');
    const changed = text.replace(from, () => to);
    assert.notEqual(changed, text);
    const id = labels.length;
    const name = label === 'byte test' ? `altered-${route}.mjs` : `edit-${route}-${id}.mjs`;
    fs.writeFileSync(local(name), changed, {flag: 'wx'});
    labels.push(label);
    claims.push(claim(id, name));
    paths.push(local(name));
  }
  paths.push(local('invalid-' + route + '.mjs'));
  fs.writeFileSync(paths.at(-1), Buffer.concat([bytes, Buffer.of(0xff)]), {flag: 'wx'});
  const refused = preflight(route, 'negative', paths);
  requireLeanRejection(refused, route, route + ' byte mismatch ');
  assert.equal(refused.stdout, '');
  assert.equal(refused.stderr, paths.map(p => `${route} byte mismatch ${p}\n`).join(''));
  checkClaims(lean, local, 'Stale_' + route, imports, claims, true);
  return labels;
}

export function checkForgedSemantics(local, lean) {
  const imports = ['import CompactScannerForgery', 'open CompactScannerForgery CompactScanner'];
  const claims = altered => ['llbc', 'aeneas'].map(r => ({
    goal: `observation (${altered ? 'alter (body Route.' + r + ')' : 'body Route.' + r}) = expected`,
  }));
  checkClaims(lean, local, 'ValidSemantics', imports, claims(false), false);
  checkClaims(lean, local, 'FalseSemantics', imports, claims(true), true);
}

export function checkOrder(scan) {
  const first = scan(Uint8Array.of(35), 0, 0);
  const second = scan(Uint8Array.of(32), first.phase, first.headings);
  assert.notEqual(first, second);
  assert.deepEqual(first, {phase: 1, headings: 0});
  assert.deepEqual(second, {phase: 2, headings: 1});

  const marker = Error('unexpected access');
  const events = [];
  let failAt = 1;
  const view = Object.create(Uint8Array.prototype, {
    length: {get() {
      events.push('length');
      if (events.length === failAt) throw marker;
      return 2;
    }},
    0: {get() { events.push(0); return 35; }},
    1: {get() {
      events.push(1);
      if (events.length === failAt) throw marker;
      return 32;
    }},
  });
  assert.throws(() => scan(view, -1, -1), e => e === marker);
  assert.deepEqual(events.splice(0), ['length']);
  failAt = 2;
  assert.throws(() => scan(view, 0, -1), RangeError);
  assert.deepEqual(events.splice(0), ['length']);
  // An exception reading the space escapes before overflow can occur.
  failAt = 5;
  assert.throws(() => scan(view, 0, 0xffffffff), e => e === marker);
  assert.deepEqual(events.splice(0), ['length', 'length', 0, 'length', 1]);
  // A heading overflow must win over a throwing next length getter.
  failAt = 6;
  assert.throws(() => scan(view, 0, 0xffffffff), e => e.constructor === Error && e.message === 'Rust panic');
  assert.deepEqual(events.splice(0), ['length', 'length', 0, 'length', 1]);
  assert.throws(() => scan(view, 0, 0), e => e === marker);
  assert.deepEqual(events.splice(0), ['length', 'length', 0, 'length', 1, 'length']);
}
