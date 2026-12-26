// Exercise the public build wrapper. There is no legacy emitter in PATH.
import assert from 'node:assert/strict';
import {execFile} from 'node:child_process';
import {copyFileSync, mkdirSync, mkdtempSync, realpathSync, readdirSync, readFileSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import test from 'node:test';
import {promisify} from 'node:util';

const run = promisify(execFile);
function fixture(t) {
  const root = realpathSync(mkdtempSync(join(tmpdir(), 'vetch compile-')));
  t.after(() => rmSync(root, {recursive: true, force: true}));
  const read = file => readFileSync(join(root, file), 'utf8');
  const write = (file, text) => writeFileSync(join(root, file), text);
  const stub = (file, code) => writeFileSync(join(root, file), '#!/bin/bash\nset -eu\n' + code, {mode: 0o755});
  for (const dir of ['tools', 'bin/backends/lean', 'target/compact-scanner/debug'])
    mkdirSync(join(root, dir), {recursive: true});
  for (const name of ['compile_crate.sh', 'certify_crate.py', 'llbc.py'])
    copyFileSync(new URL(name, import.meta.url), join(root, 'tools', name));
  write('tools/lean_checker.py', 'def build_checker(*args): raise AssertionError("unexpected Lean request")\n');
  write('rust-toolchain.toml', 'channel = "nightly"\n');
  write('bindings.json', '{}');
  write('metadata.json', JSON.stringify({packages: [
    {manifest_path: 'Cargo.toml', id: 'test-package'},
    {manifest_path: 'member/Cargo.toml', id: 'member'},
  ]}));
  stub('bin/charon', `
    if [[ $1 == toolchain-version ]]; then echo nightly; exit; fi
    echo "$@" > "$ROOT/charon-args"
    for arg in "$@"; do
        case $arg in --dest-file=*) echo "$VERSION" > "\${arg#--dest-file=}";; esac
    done
    if [[ $FAIL == extract ]]; then exit 5; fi`);
  stub('bin/cargo', `
    if [[ $1 == metadata ]]; then cat metadata.json; exit; fi
    echo "$@" >> "$ROOT/builds"
    [[ $* == *"--bin llbc-emit-js"* && $* == *"--features backend-js/compact-control"* ]]
    [[ $* != *legacy* ]]`);
  stub('target/compact-scanner/debug/llbc-emit-js', `
    if (( $# >= 7 )) && [[ $4 == --cargo-roots ]]; then
        [[ $PWD == "$ROOT" && ! -e $1 && $RUSTUP_TOOLCHAIN == nightly ]]
        [[ $5 == "$ROOT/bin/charon" && $6 == test-package ]]
        printf '%s\\n' "\${@:4}" > "$ROOT/selection"
        echo "$VERSION" > "$1"
        if [[ $FAIL == extract ]]; then exit 5; fi
    fi
    [[ -s $1 && ! -e $2 ]]
    echo "shared-$VERSION" > "$2"
    if [[ $FAIL == emit ]]; then exit 6; fi
    echo "types-$VERSION" > "\${2%.mjs}.d.mts"
    if (( $# > 3 )) && [[ $4 == --export-inventory ]]; then
        [[ ! -e $5 ]]
        echo '[[0,"score","score"]]' > "$5"
    fi`);
  stub('bin/lake', `
    echo "$@" >> "$ROOT/lake-calls"
    inventory=\${!#}
    [[ $(cat "$inventory") == '[[0,"score","score"]]' ]]
    if [[ $FAIL == certificate ]]; then exit 4; fi`);
  stub('bin/lean', 'echo "unexpected Lean runtime generation" >&2; exit 7');
  const invoke = (args, env) => run('bash', args, {
    cwd: root,
    env: {PATH: join(root, 'bin') + ':' + process.env.PATH, ROOT: root,
      VERSION: 'v1', FAIL: '', ...env},
  });
  const build = (out = 'out', env = {}, flags = []) => invoke([
    'tools/compile_crate.sh', ...flags, 'bin', '.', 'bindings.json', `${out}/crate.mjs`
  ], env);
  return {root, build, read, write};
}

test('repeated shared builds use no runtime or Lean and preserve previous output on errors', async t => {
  const {root, build, read} = fixture(t);
  await build();
  for (const [FAIL, code] of [['extract', 5], ['emit', 6]]) {
    await assert.rejects(build('out', {FAIL, VERSION: 'v2'}), {code});
    assert.equal(read('out/crate.mjs'), 'shared-v1\n');
    assert.equal(read('out/crate.d.mts'), 'types-v1\n');
    assert.equal(read('out/crate.llbc'), 'v1\n');
  }
  await build('out', {VERSION: 'v2'});
  assert.equal(read('out/crate.mjs'), 'shared-v2\n');
  assert.deepEqual(readdirSync(join(root, 'out')).sort(), ['crate.d.mts','crate.llbc','crate.mjs']);
  assert.equal(read('builds').trim().split('\n').length, 4);
});

test('failed Cargo root resolution cannot replace a published module or leave a partial LLBC', async t => {
  const {root, build, read} = fixture(t);
  const flags = ['--start-from', 'crate::twice'];
  await build('out', {}, flags);
  for (const [FAIL, code] of [['extract', 5], ['emit', 6]]) {
    await assert.rejects(build('out', {FAIL, VERSION: 'v2'}, flags), {code});
    assert.equal(read('out/crate.mjs'), 'shared-v1\n');
    assert.equal(read('out/crate.d.mts'), 'types-v1\n');
    assert.equal(read('out/crate.llbc'), 'v1\n');
    assert.deepEqual(readdirSync(join(root, 'out')).sort(), ['crate.d.mts', 'crate.llbc', 'crate.mjs']);
  }
});

test('special extraction keeps the package, dependency and certificate policies separate', async t => {
  const {build, read, write} = fixture(t);
  write('bindings.json', JSON.stringify({monomorphic: {entry: 'local::bytes', include: ['dep']}}));
  await build();
  const mono = read('charon-args');
  assert.match(mono, /--monomorphize --start-from local::bytes .*--include dep /);
  assert.match(mono, / -- --lib --package test-package\s*$/);
  assert.doesNotMatch(mono, /--preset/);
  await assert.rejects(build('out', {}, ['--certify']), {code: 2});
  await assert.rejects(build('out', {}, ['--start-from', 'crate::f']), {code: 2});
  write('bindings.json', JSON.stringify({fixed_arrays: true, dependency_root: 'dep::inner::process'}));
  await build();
  assert.match(read('charon-args'), /--preset=aeneas --start-from dep::inner::process --include dep /);
  write('bindings.json', JSON.stringify({fixed_arrays: true, dependency_root: 'dep::inner,*'}));
  await assert.rejects(build(), /dependency root/);
  write('bindings.json', JSON.stringify({byte_wrapper: {entry: 'f'}}));
  await assert.rejects(build(), /fixed arrays/);
});

test('certification uses the same module, without a second compiler invocation', async t => {
  const {build, read} = fixture(t);
  await build();
  const plain = read('out/crate.mjs');
  await build('warn', {}, ['--certify']);
  await build('strict', {}, ['--certify=require']);
  for (const dir of ['warn', 'strict']) assert.equal(read(`${dir}/crate.mjs`), plain);
  assert.equal(read('builds').trim().split('\n').length, 3);
  assert.match(read('lake-calls'), /certify_crate.py --require/);
});

test('explicit roots must be literal public function paths and cannot request certificates', async t => {
  const {build} = fixture(t);
  for (const path of ['f', 'crate::_', 'crate::_::f', 'crate::a::b::c', 'crate::f*', 'crate::f,crate::g']) {
    await assert.rejects(build('out', {}, ['--start-from', path]),
      {code: 2, stderr: /--start-from expects/});
  }
  for (const flags of [['--certify', '--start-from', 'crate::f'],
                       ['--start-from', 'crate::f', '--certify=require']]) {
    await assert.rejects(build('out', {}, flags),
      {code: 2, stderr: /--start-from cannot be combined with --certify/});
  }
});

test('the certification inventory reaches Lake and is removed on success or failure', async t => {
  const {root, build} = fixture(t);
  const inventories = () => readdirSync(join(root, 'out')).filter(name => name.startsWith('.vetch-build.'));
  await build('out', {}, ['--certify']);
  assert.deepEqual(inventories(), []);
  await assert.rejects(build('out', {FAIL: 'certificate'}, ['--certify=require']), {code: 4});
  assert.deepEqual(inventories(), []);
});

test('all modes pin the library package before extraction', async t => {
  const {root, build, read, write} = fixture(t);
  const env = {};
  const modes = [[], ['--start-from', 'crate::score'], ['--certify=require'],
    ['--start-from', 'crate::twice', '--start-from', 'crate::math::sum']];
  for (const flags of modes) {
    write('charon-args', '');
    write('selection', '');
    await build('out', env, flags);
    if (flags[0] === '--start-from') {
      assert.equal(read('charon-args'), '');
      const roots = flags.filter((_, i) => i % 2);
      assert.deepEqual(read('selection').trimEnd().split('\n'),
        ['--cargo-roots', join(root, 'bin/charon'), 'test-package', ...roots]);
    } else {
      assert.equal(read('selection'), '');
      assert.match(read('charon-args'), / -- --lib --package test-package\s*$/);
    }
  }
  write('metadata.json', JSON.stringify({packages: [{manifest_path: 'member/Cargo.toml', id: 'member'}]}));
  for (const flags of modes) {
    await assert.rejects(build('out', env, flags), {code: 1, stderr: /single Cargo library package/});
  }
  assert.equal(read('builds').trim().split('\n').length, modes.length);
});

test('recompile retires only unmodified Vetch evidence after successful emission', async t => {
  const {root, build, read, write} = fixture(t);
  await build();
  const report = 'out/crate.certified/report.json';
  mkdirSync(join(root, 'out/crate.certified/work'), {recursive: true});
  write(report, 'original report\n');
  await assert.rejects(build('out', {VERSION: 'v2'}), {code: 1, stderr: /refusing to replace/});
  assert.equal(read('out/crate.mjs'), 'shared-v1\n');
  assert.equal(read(report), 'original report\n');
  await run('python3', ['-B', '-c', `
from certify_crate import MARKER, tree_manifest
from pathlib import Path
module = Path("../out/crate.mjs")
directory = module.with_suffix(".certified")
(directory / MARKER).write_bytes(tree_manifest(directory, module))
`], {cwd: join(root, 'tools')});
  await assert.rejects(build('out', {FAIL: 'emit', VERSION: 'v2'}), {code: 6});
  assert.equal(read(report), 'original report\n');
  await build('out', {VERSION: 'v2'});
  assert.equal(read('out/crate.mjs'), 'shared-v2\n');
  assert.deepEqual(readdirSync(join(root, 'out')).sort(), ['crate.d.mts','crate.llbc','crate.mjs']);
});
