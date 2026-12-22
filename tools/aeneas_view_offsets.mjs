import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {target64} from './aeneas_target64_fixture.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {bindBorrowedText} from './aeneas_borrowed_text_externals.mjs';
import {checkOffsetClaim} from './aeneas_offset_claim.mjs';
import {checkOffset, names} from './aeneas_text_projections_cases.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';

// Re-extract the original two-export modules. A proof for either root alone
// does not validate the document, export order or independent checked sum.
export async function checkViewOffsets({stage, bundle, bin, out, runtime, results}) {
  const inventory = read(join(root, 'tools/cli_equivalence/inventory/modules.jsonl')).trim().split('\n').map(JSON.parse);
  const receipts = {};
  for (const name of names) {
    const dir = join(out, name), file = p => join(dir, p);
    mkdirSync(dir);
    const rows = inventory.filter(r => r.name === 'with_text_' + name);
    assert.equal(rows.length, 1);
    const source = save(file('source.rs'), rows[0].rust);
    const f = functionalFixture({root, stage, bundle, out: dir, lean: 'lean', integrated: true});
    f.receipt.extraction = f.extract('Companion', 'CompanionSource', source);
    const original = read(file('Companion.lean'));
    const linked = bindBorrowedText(original);
    assert.equal(linked !== original, name === 'norm');
    assert.doesNotMatch(linked, /^axiom /m);
    if (linked !== original) {
      save(file('Pristine.lean'), original);
      writeFileSync(file('Companion.lean'), linked);
      f.run('linked', 'lean', [...f.kernel, '-o', file('Companion.olean'), file('Companion.lean')]);
    }
    const target = target64(f, file, 'Companion');
    const modes = [...target.flags, '--borrowed-text', '--string-choices'];
    const exports = [name, 'plus'].map((name, i) => ({name, function: i}));
    const roots = exports.map(e => 'CompanionSource.' + e.name);
    const args = f.exportArgs('Companion', [roots[1]], 'offset-only', modes);
    f.refused(f.invoke('offset-only', 'lean', args), 'expected a closed choice between borrowed text parameters',
      'uncaught exception: ', file('offset-only'), ['.json', '.lean']);
    f.run('export', 'lean', f.exportArgs('Companion', roots, 'unit', modes));
    const doc = file('unit.json');
    assert.deepEqual(load(doc).source_target, target.header);
    checkOffsetClaim(f, file, roots, 'returned view and scalar offset', u => u);
    const manifest = save(file('selection.json'), {roots, exports, boundary: 'checked_rust_text',
      source_artifacts: target.artifacts});
    const emit = join(bin, 'scalar-unit-emit');
    const argsFor = (src, dest) => ['aeneas', src, manifest, dest, '--text-values'];
    for (const id of ['aeneas', 'repeat']) {
      const js = file(id + '.mjs');
      absent(pair(js));
      f.run(id, emit, argsFor(doc, js));
    }
    matchPair(file('aeneas.mjs'), file('repeat.mjs'));
    for (const edit of ['literal', 'operator']) {
      const changed = load(doc), body = changed.functions[1].body;
      assert.deepEqual(body, ['add', ['param', 0], ['literal', 1]]);
      if (edit === 'literal') body[2][1] = 2;
      else body[0] = 'sub';
      const dest = file(edit + '.mjs');
      absent(pair(dest));
      const src = save(file(edit + '.json'), JSON.stringify(changed));
      refusal(f.invoke(edit, emit, argsFor(src, dest)), edit,
        'scalar unit refused: expected an owned String move and matching closed scalar exports', pair(dest));
    }
    const bindings = save(file('bindings.json'), {owned_collections: true});
    copyFileSync(runtime, file('scalar.mjs'));
    f.run('legacy', legacyReference(bin), [target.llbc, file('legacy.mjs'), bindings]);
    for (const tag of ['legacy', 'aeneas']) checkOffset(await moduleAt(file(tag + '.mjs')), name, results);
    f.receipt.hashes = Object.fromEntries(['source.rs', 'Companion.llbc', 'Companion.lean', 'unit.json',
      'unit.lean', 'selection.json', 'bindings.json', 'legacy.mjs', 'legacy.d.mts', 'aeneas.mjs',
      'aeneas.d.mts', 'scalar.mjs'].map(p => [p, hash(file(p))]));
    f.receipt.complete = true;
    f.save();
    receipts[name] = hash(file('report.json'));
  }
  return receipts;
}
