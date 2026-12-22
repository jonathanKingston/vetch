import {legacyReference} from './aeneas_legacy_reference.mjs';
import {recordGroups as groups} from './aeneas_module_groups.mjs';
import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {target64} from './aeneas_target64_fixture.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';
import {check, names} from './aeneas_record_module_cases.mjs';

assert.equal(process.argv.length, 7);
const [stage, bundle, bin, out, runtime] = process.argv.slice(2).map(v => resolve(v));
const file = name => join(out, name);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated:true});
const rows = read(join(root, 'tools/cli_equivalence/inventory/modules.jsonl')).trim()
  .split('\n').map(line => JSON.parse(line)).filter(r => r.name === 'all_complex');
assert.equal(rows.length, 1);
assert(rows[0].cases.some(r => r.length === 1 && r[0] === 'all'));
const rust = save(file('example.rs'), rows[0].rust);
f.receipt.extraction = f.extract('Probe', 'AuditSource', rust, false, 'example');
const {artifacts, header, llbc, flags} = target64(f, file, 'Probe');
const roots = names.map(n => 'AuditSource.' + n);
// Share only the immutable module setup. Each section still gets its own
// kernel invocation, and the ordinary single scalar export must still refuse.
const requests = [['Probe', roots.join(','), 'all.json', 'all.lean', 'all.json', '--closed-calls'],
  ...groups.map(([id, slots, , , ...modes]) =>
    ['Probe', slots.map(i => roots[i]).join(','), id+'.json', id+'.lean', id+'.json',
      '--closed-calls', ...flags, ...modes])];
f.run('exports', 'lean', ['-j1', '-DwarningAsError=true', '--run', join(root, 'proof/RunAeneasScalar.lean'),
  '--batch', 'Probe', save(file('calls.json'), requests), file('outcomes.json')]);
assert.deepEqual(load(file('outcomes.json')), [
  {exit_code:1, error:'unsupported option payload type'}, ...groups.map(() => ({exit_code:0,error:''})),
]);
absent([file('all.json'),file('all.lean')]);
const kernel = (name, path) => f.invoke(name, 'lean', [...f.kernel, path]);
const parts = [];
for (const [id, slots, role, envelope] of groups) {
  const document = read(file(id+'.json')), data = JSON.parse(document);
  if (envelope) assert.deepEqual(Object.keys(data), [envelope]);
  const unit = envelope ? data[envelope] : data;
  assert.deepEqual(unit.source_target, header);
  assert.deepEqual(unit.functions.map(fn => fn.name), slots.map(i => roots[i]));
  const cert = file(id+'.lean'), proof = read(cert);
  if (id === 'new') assert.match(proof, /^theorem source_eq0 .*\(capacity : p0.val.length \+ 1 ≤ 4294967295\)/m);
  requireClosedCompletion(kernel(id, cert), proof, id, slots.length);
  parts.push({role, slots, document});
}

// Byte-coherent replacement of the wrapping increment. The mutated encoding
// and callee must check before attributing a failure to the source claim.
const wrong = file('wrong');
mkdirSync(wrong);
const original = read(file('increment.lean'));
const from = '["literal",1]', to = '["literal",2]';
const changed = mutateProgramCertificate(original, 0, '(.literal ⟨1, by decide⟩)',
  '(.literal ⟨2, by decide⟩)', from, to);
const before = read(file('increment.json'));
assert.equal(before.split(from).length, 2);
save(join(wrong,'increment.json'), before.replace(from,to));
const bytes = withoutSourceProofs(changed);
requireClosedCompletion(kernel('coherent',save(join(wrong,'Coherent.lean'),bytes)),bytes,
  'mutated wrapping increment',1,'callee-only');
for (const [label, proof, claim] of [['Forged',changed,'source_eq0'],['Stale',original,'json_matches']]) {
  const path = save(join(wrong,label+'.lean'),proof);
  const result = kernel(label,path);
  falseClaim(result,label,path,claim);
  if (label === 'Forged') {
    assert.match(result.stdout, /^⊢ U32\.bv \(U32\.ofNatCore 2 ⋯\) = 1#32$/m);
    assert.match(result.stdout, /^'AeneasCallsArtifact\.json_matches' depends on axioms: \[[^\]]+\]$/m);
  }
}

const selection = {roots, exports:names.map((name,i) => ({name,function:i})),
  boundary:'checked_rust_options', source_artifacts:artifacts};
const manifest = save(file('selection.json'), selection);
const doc = save(file('sections.json'), parts);
const emit = join(bin,'scalar-unit-emit'), js = file('aeneas.mjs');
const mode = '--record-module';
for (const dest of [js,file('repeat.mjs')]) {
  absent(pair(dest));
  f.run('emit-'+dest.split('/').at(-1),emit,['aeneas',doc,manifest,dest,mode]);
}
matchPair(js,file('repeat.mjs'));

const partition = 'expected a closed partition of named Aeneas record roots';
const stale = 'Aeneas source artifact byte binding mismatch';
const fields = 'expected closed source-bound record arithmetic';
const controls = [
  ['unflagged', () => {}, 'checked Option inputs require LLBC', []],
  ['missing', p => { p.pop(); }, partition],
  ['duplicate', p => { p[1].slots[0] = 0; }, partition],
  ['out-of-range', p => { p[0].slots[0] = names.length; }, partition],
  ['empty', p => { p[2].slots = []; }, partition],
  ['order', p => p[0].slots.reverse(), fields],
  ['swap', p => { [p[0].document,p[1].document] = [p[1].document,p[0].document]; }, fields],
  ['wrong-role', p => { p[0].role = 'write'; }, 'expected one nested word update or a sibling copy and replacement'],
  ['wrong-export', (_,s) => { s.exports[2].function = 0; }, partition],
  ['alias', (_,s) => { s.exports[1].name = 'renamed'; }, partition],
  ['foreign', (_,s) => { s.roots[1] = 'Other.flip'; }, 'expected a single top-level extraction namespace'],
  ['wrong-boundary', (_,s) => { s.boundary = 'checked_rust_scalars'; }, partition],
  ['missing-source', (_,s) => { delete s.source_artifacts; }, partition],
  ['wrong-llbc', (_,s) => { s.source_artifacts.llbc += ' '; }, stale],
  ['wrong-lean', (_,s) => { s.source_artifacts.lean_module += ' '; }, stale],
  ...groups.map(([, , , envelope],i) => ['mixed-source-'+i, p => {
    const part = JSON.parse(p[i].document);
    (envelope ? part[envelope] : part).source_target.lean_sha256 = '0'.repeat(64);
    p[i].document = JSON.stringify(part);
  }, stale]),
];
for (const [name,edit,message,modes = [mode]] of controls) {
  const p = structuredClone(parts), s = structuredClone(selection), dest = file(name+'.mjs');
  edit(p,s);
  absent(pair(dest));
  const result = f.invoke(name,emit,['aeneas',save(file(name+'.json'),p),
    save(file(name+'-spec.json'),s),dest,...modes]);
  refusal(result,name,'scalar unit refused: '+message,pair(dest));
}

const bindings = save(file('bindings.json'), {owned_collections:true});
copyFileSync(runtime,file('scalar.mjs'));
assert.equal(hash(runtime),hash(file('scalar.mjs')));
const legacy = file('legacy.mjs');
f.run('legacy',legacyReference(bin),[llbc,legacy,bindings]);
copyFileSync(join(root,'tools/aeneas_record_module_native.rs'),file('native.rs'));
const native = file('native');
f.run('rustc','rustc',['--edition=2024','-Dwarnings','-C','overflow-checks=on',file('native.rs'),'-o',native]);
const results = f.run('rows',native,[]);
f.receipt.result = check(await moduleAt(js),results);
assert.deepEqual(check(await moduleAt(legacy),results),f.receipt.result);
f.receipt.refusals = controls.length;
f.receipt.hashes = Object.fromEntries([...groups.flatMap(([id]) => [id+'.json',id+'.lean']),
  'example.rs', 'Probe.llbc', 'Probe.lean', 'sections.json', 'selection.json', 'calls.json', 'outcomes.json',
  'aeneas.mjs', 'aeneas.d.mts', 'legacy.mjs', 'legacy.d.mts', 'bindings.json', 'rows.stdout', 'scalar.mjs',
].map(name => [name,hash(file(name))]));
f.receipt.complete = true;
f.save();
console.log('Aeneas record module', f.receipt.result, controls.length, 'refusals');
