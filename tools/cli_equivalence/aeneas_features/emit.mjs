import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {copyFileSync, mkdirSync} from 'node:fs';
import {delimiter, join} from 'node:path';
import {bindBorrowedText} from '../../aeneas_borrowed_text_externals.mjs';
import {requireClosedCompletion} from '../../aeneas_completion.mjs';
import {bindFrontRemoval} from '../../aeneas_front_removal.mjs';
import {signedPatterns} from '../../aeneas_signed_patterns.mjs';
import {requireLeanSuccess} from '../../lean_rejection.mjs';
import {bindWrappingNeg} from '../../aeneas_wrapping_neg_binding.mjs';
import {artifacts, hash, load, matchPair, read, root, save, success} from '../../cli_parity/checks.mjs';
import {replacement} from './replacement.mjs';

const kernel = ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true'];

function signedMatch(run, dir, raw) {
  const {source, equations} = signedPatterns(raw, load(join(dir, 'Probe.llbc')));
  const proof = save(join(dir, 'Residues.lean'), 'import Aeneas\nopen Aeneas Aeneas.Std\n' +
    equations.map(e => e.proof).join('\n') + '\n');
  const checked = run('residues', 'lean', [...kernel, proof]);
  const ledger = requireLeanSuccess(checked, 'signed pattern residues', "'" + equations[0].id + "'");
  for (const {id} of equations) {
    const lines = ledger.split('\n').filter(line => line.startsWith("'" + id + "' "));
    assert.equal(lines.length, 1);
    const axioms = lines[0].match(/depends on axioms: \[(.*)\]$/);
    if (axioms) assert(axioms[1].split(', ').every(a => ['propext', 'Classical.choice', 'Quot.sound'].includes(a)));
    else assert.equal(lines[0], "'" + id + "' does not depend on any axioms");
  }
  return source;
}

function extraction(run, dir, translator, external) {
  const split = external === 'split';
  const dest = split ? join(dir, 'Probe') : dir;
  if (split) mkdirSync(dest);
  const pattern = external === 'replacement' ? replacement(run, dir) : undefined;
  const extraction = run('extract', translator, [
    '-backend', 'lean', pattern?.projected ?? 'Probe.llbc', '-dest', dest, '-namespace', 'AuditSource',
    ...(split ? ['-split-files'] : [])
  ]);
  if (pattern) {
    assert.doesNotMatch(extraction.stdout + extraction.stderr, /partial file|ignoring the body|could not translate/i);
    assert.equal(hash(pattern.projected), pattern.receipts.projected);
  }
  const original = join(dest, split ? 'FunsExternal_Template.lean' : 'Probe.lean');
  const extracted = hash(original);
  if (external) {
    const text = read(original);
    const bind = {
      signedPatterns: raw => signedMatch(run, dir, raw),
      front: bindFrontRemoval, text: bindBorrowedText, split: bindBorrowedText,
      replacement: pattern?.bind,
      wrappingNeg: raw => bindWrappingNeg(raw, load(join(dir, 'Probe.llbc')))
    };
    assert(Object.hasOwn(bind, external), external);
    const bound = bind[external](text);
    assert.notEqual(bound, text);
    assert.doesNotMatch(bound, /^\s*axiom\b/m);
    if (split) save(join(dest, 'FunsExternal.lean'), bound);
    else {
      // Preserve the original source. Compile the explicitly bound copy.
      mkdirSync(join(dir, 'bound'));
      save(join(dir, 'bound/Probe.lean'), bound);
    }
  }
  const modules = split ? ['Probe/Types', 'Probe/FunsExternal', 'Probe/Funs'] : ['Probe'];
  const sourceRoot = external && !split ? join(dir, 'bound') : dir;
  for (const name of modules) {
    run('compile-' + name.replace('/', '-'), 'lean', [
      ...kernel, '--root=' + sourceRoot, '-o', name + '.olean', join(sourceRoot, name + '.lean')
    ]);
  }
  const residues = external === 'signedPatterns' ? hash(join(dir, 'Residues.lean')) : undefined;
  return {extracted, residues, pattern: pattern?.receipts, source: join(sourceRoot, modules.at(-1) + '.lean'),
    module: split ? 'Probe.Funs' : 'Probe'};
}

function header(run, dir, llbc, lean) {
  save(join(dir, 'Width.lean'), 'def main : IO Unit := IO.println System.Platform.numBits\n');
  const bits = run('width', 'lean', [...kernel, '--run', 'Width.lean']).stdout.trim();
  assert.equal(bits, '64');
  const doc = load(llbc);
  assert.equal(doc.has_errors, false);
  assert.equal(doc.charon_version, '0.1.343');
  assert.equal(doc.translated.preset, 'Aeneas');
  const targets = doc.translated.target_information;
  assert.equal(targets.length, 1);
  assert.equal(targets[0].value.target_pointer_size, 8);
  return save(join(dir, 'target.json'), {
    version: 1, module_name: 'Probe', target_key: targets[0].key,
    pointer_bytes: 8, lean_pointer_bits: Number(bits),
    llbc_sha256: hash(llbc), llbc_bytes: Buffer.byteLength(read(llbc)),
    lean_sha256: hash(lean), lean_bytes: Buffer.byteLength(read(lean))
  });
}

export function emit({profile, input, dir, translator, emitter, stage, stem = 'owned'}) {
  mkdirSync(dir);
  const file = name => join(dir, name);
  const commands = [];
  function run(tag, exe, args) {
    const leanPath = [dir, stage, process.env.LEAN_PATH].filter(Boolean).join(delimiter);
    const result = spawnSync(exe, args, {
      cwd: dir, timeout: 240000, maxBuffer: 16 * 1024 * 1024, encoding: 'utf8',
      env: {...process.env, LEAN_PATH: leanPath, ...(exe === emitter ? {PATH: ''} : {})}
    });
    const {status, signal, error, stdout, stderr} = result;
    save(file(tag + '.stdout'), stdout ?? '');
    save(file(tag + '.stderr'), stderr ?? '');
    const record = {tag, exe, args, status, signal, error: error?.message};
    save(file(tag + '.json'), record);
    success(result, profile.name + ' ' + tag);
    commands.push(record);
    return result;
  }
  const llbc = file('Probe.llbc');
  copyFileSync(input, llbc);
  const {extracted, residues, source, module, pattern} = extraction(run, dir, translator, profile.external);
  assert.equal(hash(llbc), hash(input));
  const names = profile.names ?? [profile.name];
  const roots = names.map(name => 'AuditSource.' + name);
  const selection = {roots, exports: names.map((name, i) => ({name, function: i})),
    boundary: 'checked_rust_' + (profile.boundary ?? 'scalars')};
  const flags = [];
  if (profile.target) {
    assert.equal(module, 'Probe');
    flags.push('--source-target64', header(run, dir, llbc, source), llbc, source);
    selection.source_artifacts = {module_name: module, llbc: read(llbc), lean_module: read(source)};
  }
  const claims = checkDocuments({run, file, dir, module, roots, profile, flags});
  save(file('selection.json'), selection);
  for (const tag of ['out', 'repeat']) {
    run(tag, emitter, [
      'aeneas', 'unit.json', 'selection.json', tag + '.mjs', ...(profile.mode ? [profile.mode] : [])
    ]);
  }
  matchPair(file('out.mjs'), file('repeat.mjs'));
  const [js, ts] = artifacts(file('out.mjs'));
  for (const path of ['.mjs', '.d.mts']) {
    copyFileSync(file('out' + path), join(dir, '../' + stem + '-candidate' + path));
  }
  return {commands, extracted, residues, pattern, input: hash(llbc), source: hash(source), ...claims,
    selection: hash(file('selection.json')),
    js: js.sha256, ts: ts.sha256};
}

// A batch shares the immutable module setup. Each proof file still
// needs its own successful kernel invocation and exact claim inventory.
function checkDocuments({run, file, dir, module, roots, profile, flags}) {
  const single = !profile.sections;
  const groups = profile.sections ?? [{
    id: 'unit', slots: roots.map((_, i) => i), flags: profile.flags ?? [], field: profile.field
  }];
  const requests = groups.map(({id, slots, flags: modes}) => {
    const selected = slots.map(i => roots[i]);
    // A section may itself be named "unit". Never replace a document
    // covered by a kernel check with the bundle handed to the emitter.
    const stem = single ? id : 'part-' + id;
    return [module, selected.join(','), stem + '.json', single ? 'Artifact.lean' : stem + '.lean',
      stem + '.json', '--closed-calls', ...flags, ...modes];
  });
  const exporter = ['-j1', '-DwarningAsError=true', '--run', join(root, 'proof/RunAeneasScalar.lean')];
  if (single) {
    run('export', 'lean', [...exporter, ...requests[0]]);
  } else {
    assert(profile.target && !profile.helper && groups.length > 1);
    assert.equal(new Set(groups.map(group => group.id)).size, groups.length);
    assert.deepEqual(groups.flatMap(group => group.slots).sort((a, b) => a - b), roots.map((_, i) => i));
    const calls = save(file('calls.json'), requests);
    run('export', 'lean', [...exporter, '--batch', module, calls, file('outcomes.json')]);
    assert.deepEqual(load(file('outcomes.json')), groups.map(() => ({exit_code: 0, error: ''})));
  }

  const parts = [], proofs = [];
  let count = 0;
  for (const [i, {id, slots, field, role}] of groups.entries()) {
    const document = file(requests[i][2]), certificate = file(requests[i][3]);
    const doc = load(document);
    if (field) assert.deepEqual(Object.keys(doc), [field]);
    const unit = field ? doc[field] : doc;
    if (profile.target) assert.deepEqual(unit.source_target, load(file('target.json')));
    const expected = slots.map(slot => roots[slot]);
    if (profile.helper) expected.push('AuditSource.' + profile.helper);
    assert.deepEqual(unit.functions.map(f => f.name), expected);
    const label = single ? 'certificate' : 'certificate-' + id;
    const checked = run(label, 'lean', [...kernel, '--root=' + dir, certificate]);
    const ledger = requireClosedCompletion(checked, read(certificate), expected.join(','), expected.length);
    for (const [, list] of ledger.matchAll(/depends on axioms: \[([^\]]*)\]/g)) {
      assert(list.split(',').every(a => ['propext', 'Classical.choice', 'Quot.sound'].includes(a.trim())));
    }
    count += expected.length;
    parts.push({role, slots, document: read(document)});
    proofs.push({id, slots, document: hash(document), proof: hash(certificate)});
  }
  if (!single) save(file('unit.json'), parts);
  return {checked: count, document: hash(file('unit.json')), proof: single ? proofs[0].proof : proofs};
}
