// Check the same selections against the independently emitted full module.
// Each section's proof binds its original file, not a re-serialized JSON fragment.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join} from 'node:path';
import {absent, hash, load, matchPair, pair, read, refusal, run, save} from '../../cli_parity/checks.mjs';

function programs(base, profile, receipt) {
  const file = name => join(base, name);
  const doc = load(file('unit.json'));
  assert.equal(hash(file('unit.json')), receipt.document);
  assert.equal(hash(file('selection.json')), receipt.selection);
  assert.equal(hash(file('Probe.llbc')), receipt.input);
  assert(receipt.commands.every(c => c.status === 0 && c.signal === null && !c.error));
  const names = profile.names ?? [profile.name];
  const roots = names.map(n => 'AuditSource.' + n);
  assert.deepEqual(load(file('selection.json')).roots, roots);
  assert.equal(receipt.checked, roots.length);
  const tags = receipt.commands.filter(c => c.tag.startsWith('certificate')).map(c => c.tag);
  if (!profile.sections) {
    assert.deepEqual(tags, ['certificate']);
    assert.equal(hash(file('Artifact.lean')), receipt.proof);
    const {functions} = profile.field ? doc[profile.field] : doc;
    assert.deepEqual(functions.map(f => f.name), roots);
    return functions;
  }

  assert.equal(doc.length, profile.sections.length);
  assert.equal(receipt.proof.length, doc.length);
  assert.deepEqual(tags, profile.sections.map(s => 'certificate-' + s.id));
  const ordered = Array(roots.length);
  for (const [i, {id, slots, role, field}] of profile.sections.entries()) {
    const stem = 'part-' + id;
    const json = file(stem + '.json');
    assert.deepEqual(receipt.proof[i], {id, slots, document: hash(json), proof: hash(file(stem + '.lean'))});
    const entry = {slots, document: read(json)};
    if (role !== undefined) entry.role = role;
    assert.deepEqual(doc[i], entry);
    const section = load(json);
    const unit = field ? section[field] : section;
    assert.deepEqual(unit.functions.map(f => f.name), slots.map(n => roots[n]));
    for (const [k, slot] of slots.entries()) {
      assert.equal(ordered[slot], undefined);
      ordered[slot] = unit.functions[k];
    }
  }
  assert.deepEqual(ordered.map(f => f.name), roots);
  return ordered;
}

export function checkSections({report, profiles, work, emitter, out}) {
  assert.equal(hash(emitter), report.identities.compiler);
  mkdirSync(out);
  const results = {};
  for (const [slug, requests] of Object.entries(profiles.modules)) {
    const key = 'modules/' + slug;
    const dir = join(work, 'modules-' + slug);
    const receipt = join(dir, 'evidence.json');
    assert.equal(hash(receipt), report.receipts[key]);
    const evidence = load(receipt);
    const selected = {};
    for (const [mode, spec] of Object.entries(requests)) {
      const proof = join(dir, 'proof-' + mode);
      const row = evidence[mode];
      const reference = report.cases[key + '/' + mode];
      assert.equal(row.input, reference.input);
      assert.equal(row.input, evidence.all.input);
      assert.equal(row.source, evidence.all.source);
      assert.deepEqual({js: row.js, ts: row.ts}, reference.candidate);
      const js = join(proof, 'out.mjs');
      matchPair(js, join(proof, 'repeat.mjs'));
      matchPair(js, join(dir, mode + '-candidate.mjs'));
      assert.deepEqual(pair(js).map(hash), [row.js, row.ts]);
      selected[mode] = programs(proof, spec, row);
    }
    assert.deepEqual(selected.first, [selected.all[0]], slug);
    assert.deepEqual(selected.last, [selected.all.at(-1)], slug);
    const full = join(dir, 'proof-all');
    const spec = join(full, 'selection.json');
    const checks = [];
    for (const [name, edit] of [
      ['missing', parts => parts.pop()],
      ['duplicate', parts => { parts[1].slots[0] = parts[0].slots[0]; }]
    ]) {
      const parts = load(join(full, 'unit.json'));
      edit(parts);
      const label = slug + '-' + name;
      const dest = join(out, label + '.mjs');
      const modified = save(join(out, label + '.json'), parts);
      absent(pair(dest));
      const result = run(emitter, ['aeneas', modified, spec, dest, requests.all.mode], {PATH: ''});
      refusal(result, label, 'scalar unit refused: ' + requests.all.partition, pair(dest));
      checks.push({name, status: result.status, diagnostic: result.stderr, input: hash(modified)});
    }
    results[key] = {receipt: hash(receipt), roots: selected.all.length, checks};
  }
  return results;
}
