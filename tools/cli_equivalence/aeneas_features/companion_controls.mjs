// Single-root documents must select the corresponding programs in the
// full document. A byte-consistent edit must fail at the intended root.
import assert from 'node:assert/strict';
import {copyFileSync, existsSync, mkdirSync, readdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {checkProductClaim} from '../../aeneas_product_claim.mjs';
import {functionalFixture} from '../../aeneas_functional_fixture.mjs';
import {checkLiteralClaim, checkOffsetClaim} from '../../aeneas_offset_claim.mjs';
import {hash, load, root} from '../../cli_parity/checks.mjs';
import {profiles as companions} from './companions.mjs';
import {profiles as views} from './views.mjs';
import {profiles as pairs} from './pairs.mjs';
import {profiles as joined} from './joined.mjs';
import {profiles as replace_module} from './replace_module.mjs';

assert.equal(process.argv.length, 6, 'expected BUNDLE STAGE MODULE_RUN NEW_DIRECTORY');
const [bundle, stage, work, out] = process.argv.slice(2).map(p => resolve(p));
const suites = {companions, joined, replace_module, pairs, views};
const entries = Object.keys(suites).filter(key => existsSync(join(work, key + '.json')));
assert.equal(entries.length, 1, 'one complete module report required');
const [suite] = entries;
const profiles = suites[suite];
const path = join(work, suite + '.json');
const report = load(path);
assert.equal(hash(join(stage, 'ExportAeneasScalar.olean')), report.identities.exporter);
assert.equal(hash(join(bundle, 'aeneas')), report.identities.translator);
for (const [slug, requests] of Object.entries(profiles.modules)) {
  const dir = join(work, 'modules-' + slug);
  const receipt = join(dir, 'evidence.json');
  assert.equal(hash(receipt), report.receipts['modules/' + slug]);
  const evidence = load(receipt);
  function program(mode) {
    const prefix = 'modules/' + slug + '/' + mode;
    const proof = join(dir, 'proof-' + mode);
    const checked = evidence[mode];
    const names = report.cases[prefix].names;
    assert.equal(hash(join(proof, 'unit.json')), checked.document);
    assert.equal(hash(join(proof, 'Artifact.lean')), checked.proof);
    assert.equal(hash(join(proof, 'Probe.llbc')), checked.input);
    assert.equal(hash(join(proof, 'selection.json')), checked.selection);
    assert.equal(checked.input, report.cases[prefix].input);
    assert.equal(checked.input, evidence.all.input);
    assert.equal(checked.source, evidence.all.source);
    if (requests[mode].external === 'replacement') {
      assert.deepEqual(checked.pattern, evidence.all.pattern);
      assert.equal(checked.pattern.input, checked.input);
      assert.equal(checked.pattern.plan, hash(join(proof, 'plan.json')));
      assert.equal(checked.pattern.projected, hash(join(proof, 'projected/Probe.llbc')));
    }
    assert.equal(checked.checked, names.length);
    const doc = load(join(proof, 'unit.json'));
    const {field} = requests[mode];
    const {functions} = field ? doc[field] : doc;
    assert.deepEqual(functions.map(f => f.name), names.map(n => 'AuditSource.' + n));
    return functions;
  }
  const all = program('all');
  assert.deepEqual(program('first'), [all[0]], slug);
  assert.deepEqual(program('last'), [all.at(-1)], slug);
}

const example = {
  views: 'all_text', pairs: 'mix_complex_flag_complex_check',
  companions: 'with_signed_shift', joined: 'with_words_lookup', replace_module: 'with_text_change'
}[suite];
const dir = join(work, 'modules-' + example, 'proof-all');
mkdirSync(out);
const file = name => join(out, name);
for (const name of readdirSync(dir).filter(name => /^Probe\.(olean|ir)(\.|$)/.test(name))) {
  copyFileSync(join(dir, name), file(name));
}
copyFileSync(join(dir, 'Artifact.lean'), file('unit.lean'));
copyFileSync(join(dir, 'unit.json'), file('unit.json'));
const f = functionalFixture({root, stage, bundle, out, lean: 'lean'});
const {names, field} = profiles.modules[example].all;
const unwrap = doc => field ? doc[field] : doc;
let claim = 'source_eq1';
if (suite === 'views') {
  const index = names.indexOf('change');
  assert.equal(index, 3);
  claim = 'source_eq' + index;
  const before = ['str_literal', [111, 108, 100]];
  const after = ['str_literal', [112, 108, 100]];
  const literal = node => '(String.ofList [' + node[1].map(b => 'Char.ofNat ' + b).join(',') + '])';
  checkProductClaim(f, file, names.length, 'full text module', index, fn => {
    assert.equal(fn.body[0], 'str_replace');
    assert.deepEqual(fn.body[1], before);
    fn.body[1] = after;
  }, [literal(before), literal(after), JSON.stringify(before), JSON.stringify(after)]);
} else if (suite === 'pairs') {
  checkLiteralClaim(f, file, names, 'paired result matches', doc => {
    const body = unwrap(doc).functions[1].body;
    assert.deepEqual(body, ['match_result', ['param', 0], ['ret', ['literal', 1]], ['ret', ['local', 0]]]);
    return body[2][1];
  });
} else {
  checkOffsetClaim(f, file, names, 'selected exports', unwrap);
}
f.receipt.comparison = hash(path);
f.receipt.rejected = [claim, 'json_matches'];
f.receipt.complete = true;
f.save();
