// The unchanged native model, public JavaScript and pinned production
// results must all agree, including live reads and exceptions.
import assert from 'node:assert/strict';
import {join} from 'node:path';
import {actionCertificate} from '../../aeneas_collection_source.mjs';
import {verifyCollectionLedger} from '../../aeneas_collection_ledger.mjs';
import * as plain from '../../aeneas_collection_model_cases.mjs';
import * as storage from '../../aeneas_collection_codec_cases.mjs';
import {projectCodec, bindCodec, verifyCodecLedger} from './checked_codec.mjs';
import {storageWitness} from './storage_witness.mjs';
import {hash, load, moduleAt, read, root, run, save, success} from '../../cli_parity/checks.mjs';
import {collectionModel} from './checked_collection.mjs';

export function verifyModel(dir, receipt, row, codec) {
  const {names} = codec ? storage : plain;
  const file = key => join(dir, key);
  assert.equal(receipt.policy, codec ? 'collection-codec' : 'collection-actions');
  assert.deepEqual(receipt.hosts, []);
  assert.deepEqual(receipt.names, names.map((n, i) => 'Probe.' + (codec ? (i < 8 ? 'todo.' : 'json.') : '') + n));
  assert.deepEqual(names.toSorted(), row.exports);
  assert.deepEqual(receipt.declarations, receipt.names);
  assert.deepEqual(receipt.commands.map(c => [c.label, c.status, c.signal, c.error]),
    ['version','first','second','source','width',...(codec ? ['raw','storage-Raw','storage-Probe'] : []),'certificate'].map(label => [label, 0, null, undefined]));
  const {hashes} = receipt;
  const generated = codec ? 'Projection.lean' : 'Probe.lean';
  for (const [k, key] of Object.entries({source:'Probe.lean', module:'Probe.olean',
    document:'unit.json', certificate:'Claims.lean', first:'first/'+generated, second:'second/'+generated}))
    assert.equal(hash(file(key)), hashes[k]);
  assert.equal(hashes.first, hashes.second);
  if (!codec) assert.equal(hashes.first, hashes.source);
  assert.equal(hash(file('Probe.llbc')), row.input);
  const header = load(file('header.json'));
  assert.equal(header.llbc_sha256, row.input);
  assert.equal(header.lean_sha256, hashes.source);
  assert.equal(header.pointer_bytes, 8);
  const model = collectionModel(read(file('Probe.lean')), 'Probe', receipt.names);
  if (codec) {
    const input = read(file('Probe.llbc'));
    const plan = load(file('patterns.json'));
    const {data, counts, loops} = projectCodec(input, plan);
    assert.equal(read(file('Projection.llbc')), data);
    const {prefix, suffix, replace, split} = plan.roles;
    assert.deepEqual(counts, {[prefix]:17, [suffix]:1, [replace]:1, [split]:2});
    assert.deepEqual(loops, {outer:1, joins:1, returns:2});
    assert.deepEqual(receipt.projection, {counts, loops});
    const {printed, code} = bindCodec(read(file('first/Projection.lean')), input);
    assert.equal(read(file('Raw.lean')), printed);
    assert.equal(read(file('Probe.lean')), code);
    for (const key of ['Projection.llbc','patterns.json','Raw.lean','Raw.olean','StorageRaw.lean','StorageProbe.lean'])
      assert.equal(receipt.storage[key], hash(file(key)));
    for (const key of ['Probe','Raw'])
      assert.equal(read(file('Storage'+key+'.lean')), storageWitness(code, model, key));
  }
  const {proof, data, names:claims} = actionCertificate(model, header);
  assert.equal(read(file('unit.json')), JSON.stringify(data));
  assert.equal(read(file('Claims.lean')), proof);
  assert.deepEqual(receipt.claims, claims);
  const verify = codec ? verifyCodecLedger : verifyCollectionLedger;
  verify({...receipt.commands.at(-1),
    stdout:read(file('certificate.stdout')), stderr:read(file('certificate.stderr'))}, 'Probe', claims);
  return {proof:hash(file('report.json')), document:hashes.document, declarations:receipt.declarations};
}

export const checkModels = (_work, out, files) => exercise(out, files, false);
export const checkCodecs = (_work, out, files) => exercise(out, files, true);
async function exercise(out, files, codec) {
  const {check, expected} = codec ? storage : plain;
  const driver = join(root, 'tools/aeneas_collection_native.rs');
  const native = join(out, 'native');
  success(run('rustc', ['--edition=2024','-Dwarnings','-C','overflow-checks=on',driver,'-o',native]), 'native model');
  let rows = success(run(native, ['model']), 'model histories');
  if (codec) {
    const code = join(root,'tools/aeneas_collection_codec_native.rs');
    const bin = join(out,'native-codec');
    success(run('rustc',['--edition=2024','-Dwarnings','-C','overflow-checks=on',code,'-o',bin]), 'native codec');
    rows = JSON.stringify({rows, codec:success(run(bin, []), 'native storage').trim().split('\n').map(JSON.parse)});
  }
  const result = {driver:hash(driver), rows:hash(save(join(out, 'rows.stdout'), rows)), checked:{}};
  for (const [id, {legacy, candidate}] of Object.entries(files)) {
    for (const js of [legacy, candidate]) assert.deepEqual(check(await moduleAt(js), rows), expected);
    if (codec) success(run(process.execPath, [join(root,'tools/todo_json.mjs'), candidate]), 'roundtrip');
    result.checked[id] = expected;
  }
  return result;
}
