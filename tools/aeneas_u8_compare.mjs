import assert from 'node:assert/strict';
import {join, resolve} from 'node:path';
import {absent, Contracts, hash, load, matchPair, moduleAt, pair, root, run, save, success} from './cli_parity/checks.mjs';
import {checkBytes} from './shared_u8_cases.mjs';

const [out, pkg, native] = process.argv.slice(2).map(x => resolve(x));
const file = name => join(out, name);
const receipt = load(file('report.json'));
assert.equal(receipt.complete, true);
for (const [name, digest] of Object.entries(receipt.hashes)) assert.equal(hash(file(name)), digest);
const source = file('U8Ops.llbc');
assert.equal(hash(source), receipt.extraction.llbc);
assert.equal(hash(join(root, 'tools/u8_ops.rs')), receipt.extraction.rust);
const compiler = join(pkg, 'llbc-emit-js-reviewed');
assert.equal(hash(compiler), load(join(pkg, 'package.json')).reviewed);
const empty = save(file('empty.json'), {});
const owned = save(file('owned.json'), {owned_collections:true});
for (const [id, config] of [['packaged', join(root, 'bindings.json')], ['bare', empty], ['owned', owned]]) {
  const js = file(id + '.mjs');
  absent(pair(js));
  success(run(compiler, [source, js, config], {PATH: ''}), id);
}
matchPair(file('owned.mjs'), file('packaged.mjs'));
matchPair(file('bare.mjs'), file('packaged.mjs'));
const contracts = new Contracts(out);
const original = file('default.mjs');
success(run(process.execPath, [join(root, 'tools/u8_ops.mjs'), native, original]), 'default native');
const reference = await moduleAt(original);
const names = Object.keys(reference);
const signatures = await contracts.surface(original, names);
const apis = [];
for (const id of ['llbc', 'aeneas', 'packaged', 'legacy']) {
  const js = file(id + '.mjs');
  success(run(process.execPath, [join(root, 'tools/u8_ops.mjs'), native, js]), id + ' native');
  contracts.compare(signatures, await contracts.surface(js, names), Object.fromEntries(names.map(n => [n,n])));
  apis.push(await moduleAt(js));
}
contracts.check();
assert.equal(checkBytes(reference, apis), 5916);
console.log('Byte arithmetic matched native Rust, the shared default, both frontends, the reviewed CLI and the historical reference with strict declarations.');
