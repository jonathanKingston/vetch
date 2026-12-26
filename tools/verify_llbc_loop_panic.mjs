// The oracle uses the ordinary production bindings and both runtime modules.
// Keep this regression independent of the Aeneas source-certificate assertions.
import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {existsSync, mkdtempSync, readFileSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {loopNames, loopRequests, loopArguments, normalizeLoopRow, checkAeneasLoops} from './aeneas_loop_checks.mjs';
import {requireLeanRejection, requireProcessSuccess} from './lean_rejection.mjs';

const [bin, target, tsc, stage] = process.argv.slice(2);
const corpus = join(target, 'aeneas-loop-export');
const source = join(target, 'aeneas-loop-proof/LoopProofSource.llbc');
const out = mkdtempSync(join(stage, 'llbc-panic-loop-'));
const config = join(corpus, 'legacy.json');
const cli = join(bin, 'llbc-emit-js');
const emit = join(bin, 'scalar-unit-emit');
const unit = join(out, 'unit.json');
const load = path => import(pathToFileURL(path));
const run = (cmd, args, input) => spawnSync(cmd, args, {input, encoding: 'utf8', timeout: 60000});
function checked(cmd, args, input) {
    const result = run(cmd, args, input);
    requireProcessSuccess(result, cmd);
    return result.stdout;
}

// Captured with llbc-emit-js built from 3769bd9cf01e5d05ab036a0cef144ded7c1ea92b.
// A change to either side of the comparison requires an explicit oracle review.
for (const [file, expected] of Object.entries({
    'legacy.json': '4542d53865cec506abca6500687113d734e9b10a77a67d718df14ebb6f4ef1ad',
    'legacy.mjs': 'c71607acb62af3d315480bbe212cb893356d4bd918c23719f8cdad65ce07e034',
    'legacy.d.mts': 'a03a1247e5ae4f03516bb0fbd2445af71e77b2e70d0e28c3703113c73849b2bb',
    'scalar.mjs': '07df53f42ac5278b4e66dce07da1d23de65230cff752d1f3abc7432379b2a18f',
    'scalar-add.mjs': '6b8e36bbff2cbf49a803625f525524e504e21fc57e386efe5b7302fd82d61fec',
})) {
    const actual = createHash('sha256').update(readFileSync(join(corpus, file))).digest('hex');
    assert.equal(actual, expected, file);
}
assert.equal(createHash('sha256').update(readFileSync(new URL('./aeneas_loop_fixture.rs', import.meta.url))).digest('hex'),
    '7a144c7b1f8f8f9c5ddc328da81fdf19ee11b89ea01353c73ff6950ba540b524');

writeFileSync(unit, JSON.stringify({
    roots: loopNames, exports: loopNames.map((name, i) => ({name, function: i})),
    boundary: 'checked_rust_scalars',
}));
const production = join(out, 'production.mjs');
checked(cli, [source, production, config]);
const shared = join(out, 'shared.mjs');
for (const name of ['shared', 'repeat']) {
    checked(cli, ['--shared', source, join(out, name + '.mjs'), config, '--canonical-output']);
}
checked(emit, ['llbc', source, unit, join(out, 'unit.mjs')]);
for (const suffix of ['.mjs', '.d.mts']) {
    const bytes = readFileSync(join(out, 'shared' + suffix));
    for (const name of ['production', 'repeat', 'unit']) assert.deepEqual(readFileSync(join(out, name + suffix)), bytes);
}

const requests = loopRequests();
assert.equal(requests.length, 400);
const lines = rows => rows.map(row => row.join(' ')).join('\n') + '\n';
const normalize = output => output.trim().split('\n').map(normalizeLoopRow);
const expected = normalize(checked(join(corpus, 'native'), [], lines(requests)));
assert.equal(expected.length, requests.length);
const inputs = requests.map(row => [row[0], ...loopArguments(row)]);
assert.deepEqual(normalize(checked(join(bin, 'scalar-unit-check'), ['llbc', source, unit], lines(inputs))), expected);
for (const path of [production, shared, join(corpus, 'legacy.mjs'), join(corpus, 'module.mjs')]) {
    checkAeneasLoops(await load(path), requests, expected);
}
const consumer = join(out, 'consumer.mts');
writeFileSync(consumer, `import * as old from ${JSON.stringify(join(corpus, 'legacy.mjs'))};
import * as shared from './shared.mjs';
import * as production from './production.mjs';
const current: typeof old = production;
const reference: typeof production = old;
const canonical: typeof old = shared;
const candidate: typeof shared = old;
`);
checked(process.execPath, [tsc, '--strict', '--noEmit', '--module', 'NodeNext', consumer]);

// Charon keeps one site inside the loop and reaches another through a break.
// Both must have independent witnesses even though their messages agree.
function* sites(value) {
    if (!value || typeof value !== 'object') return;
    if (value.statements?.at(-1)?.kind?.Panic) yield value.statements;
    for (const child of Object.values(value)) yield* sites(child);
}
const document = JSON.parse(readFileSync(source, 'utf8'));
const negatives = [
    ['continuation', 'literal panic requires one adjacent promoted string constructor and terminal PanicFmt',
        (block) => block.push({kind: 'Return'})],
    ['unwind', 'literal panic refuses observable or unclassified unwind effects',
        (_, site) => site.on_unwind.statements.unshift({kind: {StorageDead: 1000000}})],
    ['aliased', 'literal panic temporaries must each have exactly one checked use',
        (_, site) => { site.call.args[0].Move.kind.Local = 0; }],
    ['region', 'literal panic requires exactly typed local and call regions',
        (_, site, body) => { site.call.func.Regular.generics.regions[0].Body = body.bound_body_regions; }],
];
for (const [name, reason, change] of negatives) for (const location of ['inside', 'exit']) {
    const label = location + '-' + name;
    const copy = structuredClone(document);
    const body = llbcDecls(copy.translated.fun_decls).find(f => f?.item_meta.name.Untagged.elem?.Ident?.[0] === 'guarded').body.Structured;
    const loop = body.body.statements.find(s => s.kind.Loop).kind.Loop;
    const blocks = [...sites(loop)];
    assert.equal(blocks.length, 1);
    const block = location === 'inside' ? blocks[0] : body.body.statements;
    assert(block.at(-1).kind.Panic);
    change(block, block.at(-1).kind.Panic, body);
    const input = join(out, label + '.llbc');
    const output = join(out, label + '.mjs');
    writeFileSync(input, JSON.stringify(copy));
    for (const [cmd, args, prefix] of [
        [emit, ['llbc', input, unit, output], 'scalar unit refused: '],
        [cli, [input, output, config], 'LLBC emission failed: '],
    ]) {
        const result = run(cmd, args);
        const diagnostic = prefix + reason + '\n';
        requireLeanRejection(result, label, diagnostic);
        assert.equal(result.stderr, diagnostic);
        assert.equal(result.stdout, '');
        assert(!existsSync(output) && !existsSync(join(out, label + '.d.mts')));
    }
}
console.log('LLBC loop module: 400 native/Core/default CLI/canonical/pinned/Aeneas observations, repeat bytes, strict TS and eight malformed terminals rejected by both CLIs');
