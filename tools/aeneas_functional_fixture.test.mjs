import assert from 'node:assert/strict';
import {mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, unlinkSync, writeFileSync} from 'node:fs';
import {spawnSync} from 'node:child_process';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import test from 'node:test';
import {functionalFixture} from './aeneas_functional_fixture.mjs';

test('refusal checks both actual destinations for relative and absolute stems', t => {
  const out = mkdtempSync(join(tmpdir(), 'aeneas-refusal-'));
  t.after(() => rmSync(out, {recursive:true, force:true}));
  mkdirSync(join(out, 'backends/lean/.lake/packages'), {recursive:true});
  const fixture = functionalFixture({root:out, stage:out, bundle:out, out});
  for (const [marker, suffixes] of [
    ['uncaught exception: ', ['.json','.lean']],
    ['scalar unit refused: ', ['.mjs','.d.mts']],
  ]) {
    const result = {status:1, signal:null, stdout:'', stderr:marker + 'unsupported shape\n'};
    for (const bad of ['', '../attempt', join(out, 'nested', 'attempt')]) {
      assert.throws(() => fixture.refused(result, 'unsupported shape', marker, bad, suffixes), {name:'AssertionError'});
    }
    assert.throws(() => fixture.refused(result, 'unsupported shape', marker, 'attempt', suffixes.slice(0, 1)),
      {name:'AssertionError'});
    for (const stem of [join(out, 'attempt'), 'attempt']) {
      const check = () => fixture.refused(result, 'unsupported shape', marker, stem, suffixes);
      check();
      for (const suffix of suffixes) {
        const path = join(out, 'attempt' + suffix);
        writeFileSync(path, '', {flag:'wx'});
        assert.throws(check, {name:'AssertionError', message:path});
        unlinkSync(path);
        symlinkSync('missing-output', path);
        assert.throws(check, {name:'AssertionError', message:path});
        unlinkSync(path);
        check();
      }
      assert.throws(() => fixture.refused({...result, signal:'SIGTERM'},
        'unsupported shape', marker, stem, suffixes), /terminated by a signal/);
    }
  }
});

test('only a checked expected rejection is summarized and preserved', {skip: process.platform === 'win32'}, t => {
  const out = mkdtempSync(join(tmpdir(), 'aeneas-progress-'));
  t.after(() => rmSync(out, {recursive: true, force: true}));
  mkdirSync(join(out, 'backends/lean/.lake/packages'), {recursive: true});
  const log = join(out, 'expected.log');
  const lean = join(out, 'stub-lean');
  const path = join(out, 'Wrong.lean');
  const tool = new URL('./aeneas_functional_fixture.mjs', import.meta.url).href;
  writeFileSync(path, 'theorem source_eq0 : False := by\n  rfl\n');
  writeFileSync(lean, `#!/bin/sh
for source do :; done
printf '%s:2:3: error: Tactic \`rfl\` failed: equality lhs\\n' "$source"
echo "full diagnostic" >&2
case "$MODE" in
  accepted) exit 0 ;;
  signal) kill -TERM $$ ;;
esac
exit 1
`, {mode: 0o755});
  const run = (mode, obligation, pretty = true) => spawnSync(process.execPath, ['--input-type=module', '-e',
    `import {functionalFixture} from ${JSON.stringify(tool)};
     const fixture = functionalFixture({root:process.env.OUT, stage:process.env.OUT, bundle:process.env.OUT,
         out:process.env.OUT, lean:process.env.LEAN, integrated:true});
     fixture.checkFalseClaim('attempt', 'changed fixture', process.env.SOURCE, process.env.OBLIGATION);`], {
    env: {...process.env, OUT: out, LEAN: lean, SOURCE: path, MODE: mode, OBLIGATION: obligation,
      VETCH_EXPECTED_REJECTIONS_LOG: pretty ? log : ''},
    encoding: 'utf8',
  });
  const expected = run('refused', 'source_eq0');
  assert.equal(expected.status, 0, expected.stderr);
  assert.equal(expected.stdout, '[validation] expected Lean rejection passed: changed fixture (source_eq0)\n');
  assert.equal(expected.stderr, '');
  const evidence = readFileSync(log, 'utf8');
  assert(evidence.includes(readFileSync(join(out, 'attempt.stdout'), 'utf8')));
  assert(evidence.includes(readFileSync(join(out, 'attempt.stderr'), 'utf8')));
  for (const [mode, obligation] of [['refused', 'json_matches'], ['accepted', 'source_eq0'], ['signal', 'source_eq0']]) {
    const result = run(mode, obligation);
    assert.equal(result.status, 1);
    assert.match(result.stdout, /error: Tactic/);
    assert.match(result.stderr, /full diagnostic/);
    assert.doesNotMatch(result.stdout, /expected Lean rejection passed/);
    assert.equal(readFileSync(log, 'utf8'), evidence);
  }
  const ordinary = run('refused', 'source_eq0', false);
  assert.equal(ordinary.status, 0, ordinary.stderr);
  assert.match(ordinary.stdout, /error: Tactic/);
  assert.match(ordinary.stderr, /full diagnostic/);
  assert.equal(readFileSync(log, 'utf8'), evidence);
});

test('positive exports get fresh preloaded requests and refusals keep the standalone CLI', t => {
  const out = mkdtempSync(join(tmpdir(), 'aeneas-export-'));
  t.after(() => rmSync(out, {recursive: true, force: true}));
  mkdirSync(join(out, 'backends/lean/.lake/packages'), {recursive: true});
  // Inspect the invocation even when the executable is unavailable. A launch
  // failure must never count as a successful export or an expected refusal.
  const lean = join(out, 'missing-lean');
  const f = functionalFixture({root: out, stage: out, bundle: out, lean, out});
  const files = [];
  for (const stem of ['first', 'second']) {
    const args = f.exportArgs('Source.Funs', ['Model.read', 'Model.write'], stem, ['--scalar-results']);
    assert.throws(() => f.run(stem, lean, args), /process failed to start/);
    const [warning, root, file] = f.receipt.commands.at(-1).argv;
    assert.equal(warning, '-DwarningAsError=true');
    assert(root.startsWith('--root='));
    const path = root.slice('--root='.length);
    files.push(file);
    assert.equal(file, join(path, 'ExportOne.lean'));
    const source = readFileSync(file, 'utf8');
    assert.match(source, /^import «Source»\.«Funs»$/m);
    assert(!source.includes('Model.read'));
    assert.deepEqual(JSON.parse(readFileSync(join(path, 'request.json'))), args.slice(3));
    const failure = f.invoke(stem + '-refusal', lean, args);
    assert(failure.error);
    assert.deepEqual(f.receipt.commands.at(-1).argv, args);
  }
  assert.notEqual(files[0], files[1]);
});

test('command overrides are scoped to a single invocation and retain the fixture Lean path', t => {
  const out = mkdtempSync(join(tmpdir(), 'aeneas-invoke-'));
  t.after(() => rmSync(out, {recursive: true, force: true}));
  mkdirSync(join(out, 'backends/lean/.lake/packages'), {recursive: true});
  const fixture = functionalFixture({root: out, stage: out, bundle: out, out, integrated: true});
  const args = ['-p', 'JSON.stringify([process.env.LEAN_PATH, process.env.VETCH_FIXTURE_OVERRIDE])'];
  const invoke = (label, extra) => JSON.parse(fixture.run(label, process.execPath, args, undefined, out, 10000, extra));
  assert.equal(fixture.leanPath.split(':')[0], out);
  assert.deepEqual(invoke('with-extra', {VETCH_FIXTURE_OVERRIDE: 'child'}), [fixture.leanPath, 'child']);
  assert.deepEqual(invoke('ordinary'), [fixture.leanPath, process.env.VETCH_FIXTURE_OVERRIDE ?? null]);
  assert.deepEqual(fixture.receipt.commands.map(c => c.status), [0, 0]);
});
