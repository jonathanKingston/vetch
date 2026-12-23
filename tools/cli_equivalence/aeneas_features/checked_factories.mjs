// Charon supplies transfer paths and callback identity. Aeneas supplies
// the constructor, accessor, handler bodies and any forwarding equation.
// Rust rechecks all of these against the original input before publication.
import assert from 'node:assert/strict';
import {mkdirSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {parseChecked, project} from '../../aeneas_callback_projection.mjs';
import {readSource, certificate} from '../../aeneas_named_factory_source.mjs';
import {target64} from '../../aeneas_target64_fixture.mjs';
import {requireLeanSuccess, requireProcessSuccess} from '../../lean_rejection.mjs';
import {hash, read, save} from '../../cli_parity/checks.mjs';

export function verifyFactoryLedger(result, model) {
  const log = requireLeanSuccess(result, 'named callback claims', "'FactoryWitness.json_matches' depends on axioms:");
  const records = [...log.matchAll(/^'FactoryWitness\.(\w+)' depends on axioms: \[([^\]]*)\]/gm)];
  const {steps} = model.program;
  const claims = ['source_eq0', 'source_eq1', 'json_matches', ...steps.map((_, i) => 'callee_eq' + i)];
  if (model.helper) claims.push('forward_eq');
  assert.deepEqual(records.map(m => m[1]).sort(), claims.sort());
  const hosts = [...new Set(steps.map(s => s.host))].sort();
  for (const [, key, list] of records) {
    const foreign = list.split(/,\s*/).filter(s => !['propext', 'Quot.sound', 'Classical.choice'].includes(s));
    assert.deepEqual(foreign.sort(), key === 'source_eq0' ? hosts : key === 'forward_eq' ? [steps[0].host] : []);
  }
  return claims;
}

export function checkedFactories({file, identity, policy, plan, names, hosts, translator, lean, f, kernel, run}) {
  const input = file('Probe.llbc');
  const original = parseChecked(read(input));
  const {sites, edits} = parseChecked(plan);
  const paths = {plan:'plan.json', projection:'Projection.llbc', original:'Named.llbc',
    source:'Named.lean', module:'Named.olean', certificate:'Claims.lean', document:'unit.json',
    first:'first/Projection.lean', second:'second/Projection.lean'};
  const digest = () => Object.fromEntries(Object.entries(paths).map(([key, name]) => [key, hash(file(name))]));
  save(file(paths.plan), plan);
  save(file(paths.original), read(input));
  const projection = save(file(paths.projection), project(original, edits));
  const extract = label => {
    const dir = file(label);
    mkdirSync(dir);
    const result = run(label, translator, ['-backend', 'lean', projection, '-namespace', 'Named',
      '-dest', dir, '-no-progress-bar']);
    requireProcessSuccess(result, 'named callback projection');
    assert.doesNotMatch(result.stdout + result.stderr, /partial file|could not translate|ignoring the body/i);
    return read(join(dir, 'Projection.lean'));
  };
  const code = extract('first');
  assert.equal(code, extract('second'));
  assert.doesNotMatch(code, /^\s*opaque\s|\b(?:sorry|sorryAx|admit)\b/m);
  assert.deepEqual([...code.matchAll(/^\s*axiom\s+(\S+)/gm)].map(m => m[1]).sort(), hosts);
  const model = readSource(code, original, sites, names.map(n => n.slice('Named.'.length)));
  const declarations = [...names, ...new Set(model.program.steps.map(step => step.handler))];
  if (model.helper) declarations.push(model.helper);
  assert.equal(new Set(declarations).size, declarations.length);
  writeFileSync(file(paths.source), code, {flag:'wx'});
  requireProcessSuccess(kernel('source', ['-o', file(paths.module), file(paths.source)]), 'Aeneas factory source');
  const {header} = target64({kernel:f.kernel, run:(key, _tool, args) => f.run(key, lean, args)}, file, 'Named');
  assert.equal(header.llbc_sha256, identity.input);
  const {proof, data} = certificate(model, header);
  const document = JSON.stringify(data);
  save(file(paths.document), document);
  const cert = save(file(paths.certificate), proof);
  const hashes = digest();
  const claims = verifyFactoryLedger(kernel('certificate', [cert]), model);
  assert.deepEqual(hashes, digest());
  assert.equal(hashes.first, hashes.second);
  assert.equal(hashes.first, hashes.source);
  assert.equal(hashes.original, identity.input);
  assert.equal(hashes.source, header.lean_sha256);
  Object.assign(f.receipt, {identity, policy, hosts, names, declarations, claims, hashes, complete:true});
  return JSON.stringify({document, source:code});
}
