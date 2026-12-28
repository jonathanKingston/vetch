import { llbcDecls } from '../../llbc.mjs';
// Alter the negative discriminant independently in LLBC, source text
// and the lowered program. Only the final mutation has coherent new bytes.
import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync, readdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {boundaries} from './flow.mjs';
import {functionalFixture} from '../../aeneas_functional_fixture.mjs';
import {checkProductClaim} from '../../aeneas_product_claim.mjs';
import {signedPatterns} from '../../aeneas_signed_patterns.mjs';
import {hash, load, read, root} from '../../cli_parity/checks.mjs';

assert.equal(process.argv.length, 6, 'expected BUNDLE CLEAN_BUILD FLOW_RUN NEW_DIRECTORY');
const [bundle, build, work, out] = process.argv.slice(2).map(p => resolve(p));
const stage = join(build, 'stage');
const path = join(work, 'flow.json');
const report = load(path);
assert.equal(hash(join(stage, 'ExportAeneasScalar.olean')), report.identities.exporter);
assert.equal(hash(join(bundle, 'aeneas')), report.identities.translator);
// Negative zero is invalid for i32, including shift counts. Keep -0
// for u32 in the ordinary comparisons and count malformed calls separately.
let guards = 0;
for (const [id, row] of Object.entries(report.cases)) {
  if (['tuple', 'grouped'].includes(row.name)) continue;
  const [, name, mode] = id.split('/');
  const signedPair = ['shift', 'checked_twice'].includes(name);
  const root = join(work, 'audit-' + name);
  const apis = [];
  for (const side of ['oracle', 'candidate']) {
    const path = join(root, mode + '-' + side + '.mjs');
    assert.equal(hash(path), (side === 'oracle' ? row.reference : row.candidate).js);
    apis.push((await import(pathToFileURL(path)))[name]);
  }
  for (const args of boundaries[name]) {
    if (!Object.is(args[0], -0) && !(signedPair && Object.is(args[1], -0))) continue;
    for (const api of apis)
      assert.throws(() => api(...args), {name: 'RangeError', message: 'Expected a Rust i32'});
    guards++;
  }
}
assert.equal(guards, 304);
const dir = join(work, 'audit-select_signed');
const receipt = join(dir, 'evidence.json');
assert.equal(hash(receipt), report.receipts['audit/select_signed']);
const entry = load(receipt);
const src = join(dir, 'proof');
for (const [name, field] of [['Probe.llbc', 'input'], ['Probe.lean', 'extracted'], ['bound/Probe.lean', 'source'],
  ['Artifact.lean', 'proof'], ['unit.json', 'document'], ['Residues.lean', 'residues']])
  assert.equal(hash(join(src, name)), entry[field]);
const raw = read(join(src, 'Probe.lean'));
const input = load(join(src, 'Probe.llbc'));
const corrected = signedPatterns(raw, input);
assert.deepEqual(corrected.tags, [-1, 0]);
assert.equal(corrected.source, read(join(src, 'bound/Probe.lean')));
assert.equal(corrected.source, raw.replace('(-1)#iscalar', '4294967295#iscalar'));
assert.throws(() => signedPatterns(corrected.source, input), /pattern spelling/);
const wrong = structuredClone(input);
const sw = llbcDecls(wrong.translated.fun_decls).flatMap(d => d?.body?.Structured?.body?.statements ?? [])
  .find(s => s.kind.Switch).kind.Switch;
sw.data.branches[0][0].Untagged.kind.Integer.Signed[1] = '-2';
assert.throws(() => signedPatterns(raw, wrong), /pattern spelling/);

mkdirSync(out);
const file = name => join(out, name);
for (const name of readdirSync(src).filter(n => /^Probe\.(olean|ir)(\.|$)/.test(n)))
  copyFileSync(join(src, name), file(name));
copyFileSync(join(src, 'Artifact.lean'), file('unit.lean'));
copyFileSync(join(src, 'unit.json'), file('unit.json'));
const f = functionalFixture({root, stage, bundle, out, lean: 'lean'});
checkProductClaim(f, file, 1, 'signed match', 0, fn => {
  const literal = fn.body[1][2];
  assert.deepEqual(literal, ['signed_literal', -1]);
  literal[1] = -2;
}, ['.signedLiteral (-1)', '.signedLiteral (-2)', '["signed_literal",-1]', '["signed_literal",-2]']);
Object.assign(f.receipt, {comparison: hash(path), guards, rejected: ['source_eq0', 'json_matches'], complete: true});
f.save();
