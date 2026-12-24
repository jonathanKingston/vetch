// One functional document covers the constructor, update, projection
// and restore paths. The Charon join checks the live reads and writes.
// Selection comes from the ordered Rust signatures, with no fixture names.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join} from 'node:path';
import {appendCodec, bindCodec, checkStorage, projectCodec, verifyCodecLedger} from './checked_codec.mjs';
import {actionCertificate, actions} from '../../aeneas_collection_source.mjs';
import {updates} from '../../aeneas_collection_writes.mjs';
import {projections} from '../../aeneas_collection_views.mjs';
import {state} from '../../aeneas_collection_restore.mjs';
import {verifyCollectionLedger} from '../../aeneas_collection_ledger.mjs';
import {target64} from '../../aeneas_target64_fixture.mjs';
import {requireProcessSuccess} from '../../lean_rejection.mjs';
import {hash, read, save} from '../../cli_parity/checks.mjs';

export function collectionModel(code, module, names) {
  assert([8,10].includes(names.length));
  const ids = names.map(name => {
    assert(name.startsWith(module + '.'));
    return name.slice(module.length + 1);
  });
  const p = actions(code, module, ids[1]);
  p.writes = updates(code, p, ids.slice(2, 5));
  p.reads = projections(code, p, ids.slice(5, 7));
  p.restore = state(code, p, [ids[0], ids[7]]);
  assert.deepEqual([p.restore.empty, p.root, ...p.writes.map(([n]) => n),
    ...p.reads.map(([n]) => n), p.restore.load], names.slice(0, 8));
  if (names.length === 10) appendCodec(p, code, names);
  return p;
}

export function checkedCollection({plan, file, identity, policy, names, translator, lean, f, kernel, run}) {
  const module = 'Probe';
  const llbc = file('Probe.llbc');
  const codec = policy === 'collection-codec';
  let selected = llbc;
  if (codec) {
    save(file('patterns.json'), plan);
    const {data, counts, loops} = projectCodec(read(llbc), JSON.parse(plan));
    selected = save(file('Projection.llbc'), data);
    f.receipt.projection = {counts, loops};
  }
  const generated = codec ? 'Projection.lean' : 'Probe.lean';
  const extract = label => {
    const dir = file(label);
    mkdirSync(dir);
    const result = run(label, translator, ['-backend', 'lean', selected, '-namespace', module,
      '-dest', dir, '-no-progress-bar']);
    requireProcessSuccess(result, 'functional model');
    assert.doesNotMatch(result.stdout + result.stderr, /partial file|ignoring the body|could not translate/i);
    return read(join(dir, generated));
  };
  const raw = extract('first');
  assert.equal(raw, extract('second'));
  const {printed, code} = codec ? bindCodec(raw, read(llbc)) : {code:raw};
  if (codec) save(file('Raw.lean'), printed);
  assert.doesNotMatch(code, /^\s*opaque\s|\b(?:sorry|sorryAx|admit)\b/m);
  const source = save(file('Probe.lean'), code), compiled = file('Probe.olean');
  requireProcessSuccess(kernel('source', ['-o', compiled, source]), 'model module');
  const {header} = target64({kernel:f.kernel, run:(key, _tool, args) => f.run(key, lean, args)}, file, module);
  assert.equal(header.llbc_sha256, identity.input);
  const p = collectionModel(code, module, names);
  if (codec) f.receipt.storage = checkStorage(file, p, code, kernel);
  const {proof, data, names:claims} = actionCertificate(p, header);
  const doc = save(file('unit.json'), JSON.stringify(data));
  const cert = save(file('Claims.lean'), proof);
  const digest = () => ({source:hash(source), module:hash(compiled),
    document:hash(doc), certificate:hash(cert), first:hash(file('first/'+generated)), second:hash(file('second/'+generated))});
  const hashes = digest();
  const verify = codec ? verifyCodecLedger : verifyCollectionLedger;
  verify(kernel('certificate', [cert]), module, claims);
  assert.deepEqual(hashes, digest());
  if (!codec) assert.equal(hashes.first, hashes.source);
  assert.equal(hashes.second, hashes.first);
  if (codec) for (const [key, value] of Object.entries(f.receipt.storage)) assert.equal(hash(file(key)), value);
  assert.equal(hashes.source, header.lean_sha256);
  Object.assign(f.receipt, {identity, policy, hosts:[], names, declarations:names, claims, hashes, complete:true});
  return JSON.stringify({document:read(doc), source:code});
}
