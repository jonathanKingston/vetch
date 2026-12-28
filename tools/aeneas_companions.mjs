import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync, writeFileSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {bindBorrowedText} from './aeneas_borrowed_text_externals.mjs';
import {bindWrappingNeg} from './aeneas_wrapping_neg_binding.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {checkOffsetClaim} from './aeneas_offset_claim.mjs';
import {companions} from './aeneas_companion_cases.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';
import {target64} from './aeneas_target64_fixture.mjs';
import {bindFrontRemoval} from './aeneas_front_removal.mjs';
import {receivers} from './aeneas_effect_companion_cases.mjs';
import {corrupt} from './aeneas_effect_mutations.mjs';

// Fixtures state which profile is expected. Never select a second one
// after an export or source check has failed.
function profile(family, name, live) {
  if (live) {
    if (family === 'words') return {
      flag:'--live-front-removal', envelope:'live_aeneas_remove_front',
      error:'expected a checked vector front removal',
    };
    if (name === 'toggle') return {
      flag:'--live-pair-updates', envelope:'live_aeneas_pair',
      error:'expected one checked pair of updated record states or a word and updated state',
    };
    return {
      flag:'--result-inputs', envelope:'live_aeneas_result_input',
      error:'expected a direct scalar Rust Result match',
    };
  }
  if (name === 'fun') return {
    flag:'--scalar-results', envelope:'aeneas_scalar_results',
    error:'expected a direct or arithmetic scalar Rust Result',
  };
  if (family === 'text') return {
    flag:'--text-values', mode:'--borrowed-text',
    error:'expected closed text operations or shared string choices',
  };
  if (family === 'words') return {
    flag:'--fresh-vectors', mode:'--vector-append', error:'fresh vector result required',
  };
  return {
    flag:'--word-bits', error:'expected direct bitwise operations on i32 or u32 parameters',
  };
}

const live = process.argv[7] === '--live';
assert.equal(process.argv.length, live ? 8 : 7);
const [stage,bundle,bin,base,runtime] = process.argv.slice(2,7).map(p => resolve(p));
const inventory = read(join(root,'tools/cli_equivalence/inventory/modules.jsonl')).trim().split('\n').map(JSON.parse);
for (const {family, name, directory, names, check, expected, lateInvalid} of live ? receivers : companions) {
  const out = join(base, directory), file = p => join(out, p);
  mkdirSync(out);
  const rows = inventory.filter(row => row.name === 'with_' + family + '_' + name);
  assert.equal(rows.length, 1);
  const source = save(file('source.rs'), rows[0].rust);
  const f = functionalFixture({root, stage, bundle, out, lean:'lean', integrated:true});
  f.receipt.extraction = f.extract('Companion', 'CompanionSource', source);
  const roots = names.map(n => 'CompanionSource.' + n);
  const text = family === 'text', vector = family === 'words';
  const {flag, mode, error, envelope} = profile(family, name, live);
  const unwrap = value => envelope ? value[envelope] : value;
  let module = 'Companion';
  if (live && vector) {
    const path = file('Companion.lean'), raw = read(path);
    save(file('Pristine.lean'), raw);
    writeFileSync(path, bindFrontRemoval(raw));
    f.run('linked','lean',[...f.kernel,'-o',file('Companion.olean'),path]);
  } else if (name === 'neg' || text) {
    const raw = read(file('Companion.lean'));
    const linked = text ? bindBorrowedText(raw) : bindWrappingNeg(raw,load(file('Companion.llbc')));
    assert.notEqual(linked,raw);
    assert.doesNotMatch(linked,/^axiom /m);
    module = 'Linked';
    const path = save(file('Linked.lean'),linked);
    f.run('linked','lean',[...f.kernel,'-o',file('Linked.olean'),path]);
  }
  const target = live ? target64(f, file, module) : undefined;
  const modes = live ? [...target.flags,flag] : [mode ?? flag];
  if (live || flag === '--word-bits' || flag === '--scalar-results') {
    const refused = f.invoke('offset-only','lean',f.exportArgs(module, [roots[1]], 'offset-only', modes));
    f.refused(refused, error, 'uncaught exception: ', file('offset-only'), ['.json','.lean']);
  }
  f.run('export','lean',f.exportArgs(module,roots,'unit',modes));
  const doc = file('unit.json'), unit = unwrap(load(doc));
  if (live) assert.deepEqual(unit.source_target, target.header);
  assert.deepEqual(unit.functions.map(fn => fn.name), roots);
  assert.deepEqual(unit.functions[1], {name:roots[1], parameters:['u32'], result:'u32',
    body:['add',['param',0],['literal',1]]});
  checkOffsetClaim(f, file, names, 'scalar companions ' + name, unwrap);
  const select = list => ({roots:list, boundary:text ? 'checked_rust_text' : 'checked_rust_scalars',
    source_artifacts:target?.artifacts,
    exports:list.map((root, i) => ({name:root.split('.')[1], function:i}))});
  const manifest = save(file('selection.json'), select(roots));
  const emit = join(bin, 'scalar-unit-emit');
  for (const label of ['aeneas','repeat']) {
    const js = file(label + '.mjs');
    absent(pair(js));
    f.run(label, emit, ['aeneas', doc, manifest, js, flag]);
  }
  matchPair(file('aeneas.mjs'), file('repeat.mjs'));
  if (live) {
    for (const [label,reason,change] of corrupt(name)) {
      const bad = load(doc), unit = unwrap(bad), spec = load(manifest);
      change(unit.functions,spec,unit);
      const altered = save(file(label + '.json'), JSON.stringify(bad));
      const selection = save(file(label + '-selection.json'),spec);
      const js = file(label + '.mjs');
      absent(pair(js));
      const result = f.invoke(label,emit,['aeneas',altered,selection,js,flag]);
      refusal(result,label,'scalar unit refused: ' + reason,pair(js));
    }
  } else {
    const malformed = [
      ['width', fn => fn.body[2][1] = 2**32],
      ['operand', fn => fn.body[1][1] = 1],
      ['wrong-result', fn => fn.result = 'bool'],
      ['call', fn => fn.body[2] = ['call',roots[0],[]]],
    ];
    // The text path validates the whole Core program first. Use a well-typed
    // identity to isolate its rejection of an unrelated scalar companion.
    const invalid = text ? [['identity', fn => fn.body = ['ret',['param',0]]]] : malformed;
    invalid.push(['only', (_, functions) => functions.shift()]);
    for (const [label, change] of invalid) {
      const bad = load(doc), functions = unwrap(bad).functions;
      change(functions[1], functions);
      const altered = save(file(label + '.json'), JSON.stringify(bad));
      const spec = save(file(label + '-selection.json'), select(functions.map(x => x.name)));
      const target = file(label + '.mjs');
      absent(pair(target));
      const result = f.invoke(label, emit, ['aeneas',altered,spec,target,flag]);
      refusal(result, label, 'scalar unit refused: ' + error, pair(target));
    }
  }
  const bindings = save(file('bindings.json'), family === 'signed' ? {export_only:names} : {owned_collections:true});
  copyFileSync(runtime, file('scalar.mjs'));
  assert.equal(hash(file('scalar.mjs')), hash(runtime));
  f.run('legacy',legacyReference(bin),[file('Companion.llbc'),file('legacy.mjs'),bindings]);
  const driver = live ? 'tools/aeneas_effect_companion_native.rs' : 'tools/aeneas_companion_native.rs';
  copyFileSync(join(root,driver),file('native.rs'));
  f.run('native-build','rustc',['--edition=2024','-Dwarnings','-C','overflow-checks=on',
    '--cfg',name,file('native.rs'),'-o',file('native')]);
  const native = f.run('rows',file('native'),[]);
  for (const key of ['legacy','aeneas'])
    assert.deepEqual(check(await moduleAt(file(key + '.mjs')), native), expected);
  f.receipt.hashes = Object.fromEntries(['source.rs','native.rs','Companion.llbc','Companion.lean',
    'unit.json','unit.lean','selection.json','bindings.json','aeneas.mjs','aeneas.d.mts',
    'legacy.mjs','legacy.d.mts','scalar.mjs','rows.stdout',...(module === 'Linked' ? ['Linked.lean'] : []),
    ...(live ? ['header.json'] : []),...(live && vector ? ['Pristine.lean'] : [])].map(p => [p,hash(file(p))]));
  if (lateInvalid) {
    lateInvalid(await moduleAt(file('legacy.mjs')),true);
    lateInvalid(await moduleAt(file('aeneas.mjs')),false);
    f.receipt.stricterLateRefusals = 3;
  }
  f.receipt.result = expected;
  f.receipt.complete = true;
  f.save();
  console.log(directory, expected);
}
