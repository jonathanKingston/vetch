import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {absent, Contracts, hash, load, matchPair, moduleAt, pair, read, run, save, success} from './cli_parity/checks.mjs';
import * as optionResults from './aeneas_checked_returns_cases.mjs';
import * as copyChoices from './aeneas_copy_choices_cases.mjs';
import * as signedMatches from './aeneas_signed_matches_cases.mjs';
import * as signedOperations from './aeneas_signed_operations_cases.mjs';
import * as words from './aeneas_word_bits_cases.mjs';

const profile = process.argv[5];
const suite = new Map([[undefined, words], ['--wrapping', words.wrapping],
  ['--checked', words.checked], ['--chain', words.chain], ['--returns', optionResults], ['--negate', words.negation], ['--copy-choices', copyChoices],
  ['--signed-casts', signedOperations.casts], ['--signed-operations', signedOperations], ['--signed-matches', signedMatches], ['--signed-classification', signedMatches.unsigned], ['--wrapping-neg', words.wrappingNeg],
  ['--checked-neg', words.checkedNeg]]).get(profile);
assert(suite && process.argv.length === (profile ? 6 : 5));
const {check, names} = suite;
const input = new Map([['--copy-choices', 'Generics.llbc'], ['--signed-matches', 'Signed.llbc'], ['--signed-classification', 'Signed.llbc']]).get(profile) ?? 'WordBits.llbc';
const [out, pkg, reference] = process.argv.slice(2, 5).map(p => resolve(p));
const file = p => join(out, p);
const proof = load(file('report.json'));
assert.equal(proof.complete, true);
for (const [name, expected] of Object.entries(proof.hashes)) assert.equal(hash(file(name)), expected);
const llbc = join(pkg, 'llbc-emit-js-standalone');
assert.equal(hash(llbc), load(join(pkg, 'package.json')).standalone);
const dir = file('comparison');
mkdirSync(dir);
const types = new Contracts(dir);
const map = Object.fromEntries(names.map(name => [name, name]));
const results = read(file('rows.stdout'));
const artifacts = {};
for (const [key, binary] of [['reference', reference], ['llbc', llbc]]) {
  const js = file(key + '.mjs');
  absent(pair(js));
  success(run(binary, [file(input), js, file('bindings.json')], {PATH: ''}), key);
  if (key === 'reference') matchPair(js, file('legacy.mjs'));
}
const original = await types.surface(file('reference.mjs'), names);
for (const key of ['reference', 'llbc', 'aeneas']) {
  const js = file(key + '.mjs');
  artifacts[key] = pair(js).map(hash);
  if (key !== 'reference') types.compare(original, await types.surface(js, names), map);
  assert.deepEqual(check(await moduleAt(js), results), proof.result);
}
types.check();
save(file('comparison.json'), {complete: true, reference: hash(reference), llbc: hash(llbc),
  proofReceipt: hash(file('report.json')), artifacts, result: proof.result});
console.log('Word operators against native Rust, reference, LLBC and Aeneas', proof.result);
