// Toolchain-free checks of the generator and the CI admission policy.
// The comparison itself needs rustc, Charon and the emitter, and runs in verify.py.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { test } from 'node:test';
import { scalarExports } from './rust_js_exports.mjs';

const tool = new URL('./rust_js_differential.mjs', import.meta.url).pathname;

function declaration(name, inputs, output) {
  const ident = (name, parent = null) => ({ Untagged: { parent, elem: { Ident: [name, 0] } } });
  const type = Scalar => ({ Untagged: { Scalar } });
  return { Ok: {
    src: 'Normal',
    item_meta: { name: ident(name, ident('differential')), is_local: true, attr_info: { public: true } },
    generics: { types: [], const_generics: [] },
    signature: { inputs: inputs.map(type), output: type(output), is_unsafe: false, is_variadic: false },
  } };
}

test('hand-written comparisons use public root signatures from indexed LLBC slots', () => {
  const hidden = declaration('hidden', [], 'Bool');
  hidden.Ok.item_meta.attr_info.public = false;
  const foreign = declaration('foreign', [], 'Bool');
  foreign.Ok.item_meta.is_local = false;
  const word = { Integer: { Unsigned: 'U64' } };
  const run = declaration('run', [{ Integer: { Signed: 'I32' } }, word, 'Bool'], { Float: 'F64' });
  const exports = scalarExports({ translated: { fun_decls: [{ Err: {} }, hidden, foreign, run] } });
  assert.deepEqual([...exports.values()], [{ name: 'run', params: ['i32', 'u64', 'bool'], ret: 'f64' }]);
});

test('an incomplete or unsupported crate cannot pass by dropping public functions', () => {
  const first = declaration('first', [], 'Bool');
  const doc = (...fun_decls) => ({ translated: { fun_decls } });
  const bad = declaration('second', ['Char'], 'Bool');
  assert.throws(() => scalarExports(doc(first, bad)), /unsupported differential signature for second/);
  assert.throws(() => scalarExports({ ...doc(first), has_errors: true }), /incomplete/);
  assert.throws(() => scalarExports(doc()), /no public scalar functions/);
  assert.throws(() => scalarExports(doc(first, first)), /duplicate/);
  first.Ok.generics.types.push({});
  assert.throws(() => scalarExports(doc(first)), /monomorphic/);
});

function generate(seed, ...extra) {
  const dir = mkdtempSync(join(tmpdir(), 'rjd-test-'));
  const r = spawnSync(process.execPath, [tool, '--only-generate', dir, '--seed', String(seed), ...extra], { encoding: 'utf8' });
  assert.equal(r.status, 0, r.stderr);
  const files = Object.fromEntries(['src/lib.rs', 'native.rs', 'cases.json', 'bindings.json']
    .map(f => [f, readFileSync(join(dir, f), 'utf8')]));
  rmSync(dir, { recursive: true, force: true });
  return files;
}

test('generation is deterministic and free of reduction markers', () => {
  const a = generate(7), b = generate(7), c = generate(8);
  assert.deepEqual(a, b);
  assert.notEqual(a['src/lib.rs'], c['src/lib.rs']);
  for (const text of Object.values(a)) assert.doesNotMatch(text, /[\u0001\u0002]/);
});

test('loop accumulators do not shadow function parameters of other types', () => {
  for (const seed of [334, 495]) {
    const lib = generate(seed)['src/lib.rs'];
    assert.match(lib, /\ba1: u8\b/);
    assert.match(lib, /\blet mut n\d+: [ui]32\b/);
    assert.doesNotMatch(lib, /\blet mut a\d+\b/);
  }
});

test('every export has bindings and cases, and the native driver calls each case', () => {
  const files = generate(3);
  const exports = [...files['src/lib.rs'].matchAll(/pub fn (\w+)/g)].map(m => m[1]);
  assert.ok(exports.length > 0);
  assert.deepEqual(Object.keys(JSON.parse(files['bindings.json']).exports).sort(), [...exports].sort());
  const { cases } = JSON.parse(files['cases.json']);
  assert.deepEqual([...new Set(cases.map(c => c.fn))].sort(), [...exports].sort());
  assert.equal(files['native.rs'].match(/show\(\|\| /g).length, cases.length);
});

test('--types and --without narrow the generated subset', () => {
  const lib = generate(11, '--types', 'u32,bool', '--without', 'generic,generic-closure,closure,closure-mut,option-closure,enum,record,result')['src/lib.rs'];
  assert.doesNotMatch(lib, /\b(i32|u64|f64|u8)\b|fn pick|fn twice|enum Shape|struct Acc|\|\w+: \w+\|/);
});

// Exercise the CLI and the real JS runner. Stand-ins give every native and
// emitted call the same panic so that only the shared admission policy varies.
function sharedRun(t, control, flags = ['--shared-ci']) {
  const dir = mkdtempSync(join(tmpdir(), 'rjd-shared-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const script = (name, body) => writeFileSync(join(dir, name), '#!/bin/sh\nset -eu\n' + body, { mode: 0o755 });
  script('rustc', `
    printf '%s\\n' "rustc $*" >> "$TMPDIR/preparations"
    while [ "$1" != -o ]; do shift; done
    echo '#!/bin/sh' > "$2"
    sed -n 's/^    show(.*/echo panic/p' "$3" >> "$2"
    chmod +x "$2"
  `);
  script('charon', `
    printf '%s\\n' "charon \${CARGO_PROFILE_DEV_DEBUG_ASSERTIONS:-unset} $CARGO_PROFILE_DEV_OVERFLOW_CHECKS $(pwd -P)" >> "$TMPDIR/preparations"
  `);
  script('emitter', `
    body='throw Error("Rust panic");'
    if [ "$1" = --shared ]; then
      shift
      case "$CONTROL:$1" in
        mismatch:*/seed-5000/*) body='return 0;' ;;
        accept:*/seed-5001/*|swap:*/seed-5001/*) ;;
        legacy:*/seed-5000/*)
          echo '// Generated from Charon LLBC.' > "$2"
          : > "\${2%.mjs}.d.mts"
          exit 0 ;;
        all:*|lost:*/seed-5000/*|swap:*/seed-5000/*|*:*/seed-5001/*|*:*/seed-5003/*|*:*/seed-5010/*)
          echo "LLBC emission failed: scalar Core block budget exceeded" >&2
          if [ "$CONTROL" = wrong ]; then echo "unexpected diagnostic" >&2; fi
          if [ "$CONTROL" = partial ]; then : > "\${2%.mjs}.d.mts"; fi
          if [ "$CONTROL" = exit ]; then exit 2; fi
          exit 1 ;;
      esac
    elif [ "$CONTROL" = missing-types ]; then
      : > "$2"
      exit 0
    elif [ "$CONTROL" = runtime ]; then
      : > "\${2%/*}/scalar.mjs"
    fi
    test ! -f "\${2%/*}/scalar.mjs" || test "$CONTROL" = runtime
    src="\${1%/*}/src/lib.rs"
    sed -n "s/^pub fn \\([^(]*\\).*/export function \\1() { $body }/p" "$src" > "$2"
    : > "\${2%.mjs}.d.mts"
  `);
  const keep = join(dir, 'retained');
  const result = spawnSync(process.execPath, [tool, ...flags, '--aeneas', dir, '--emitter', join(dir, 'emitter'),
    ...(control === 'normal' ? ['--keep', keep] : []), '--reduce-budget', '0'], {
    encoding: 'utf8', env: { ...process.env, PATH: dir + ':' + process.env.PATH, TMPDIR: dir, CONTROL: control },
  });
  return { ...result, dir, keep };
}

test('the pinned shared profile compares all required seeds and accepts exact refusals', t => {
  const result = sharedRun(t, 'normal');
  assert.equal(result.status, 0, result.stderr + result.stdout);
  assert.match(result.stdout, /shared backend: compared 9, refused 3/);
  const calls = readFileSync(join(result.dir, 'preparations'), 'utf8').trimEnd().split('\n');
  assert.equal(calls.length, 24);
  for (let i = 0; i < 12; i++) {
    const seed = join(result.keep, `seed-${5000 + i}`);
    assert.ok(calls[2 * i].startsWith('rustc ') && calls[2 * i].endsWith(join(seed, 'native.rs')));
    assert.match(calls[2 * i], /-C debug-assertions=on\b/);
    assert.match(calls[2 * i], /-C overflow-checks=on\b/);
    assert.equal(calls[2 * i + 1], `charon true true ${realpathSync(seed)}`);
    for (const backend of [5001, 5003, 5010].includes(5000 + i) ? ['default'] : ['default', 'shared']) {
      for (const file of ['crate.mjs', 'crate.d.mts']) readFileSync(join(seed, backend, file));
    }
  }
});

test('a shared JS mismatch fails and does not count as a comparison', t => {
  const result = sharedRun(t, 'mismatch');
  assert.equal(result.status, 1, result.stderr + result.stdout);
  assert.match(result.stdout, /seed 5000 \(shared\): mismatch/);
  assert.match(result.stdout, /compared 8, refused 3/);
});

test('even exploratory --shared runs require a comparison', t => {
  const result = sharedRun(t, 'all', ['--shared', '--programs', '1']);
  assert.equal(result.status, 1);
  assert.match(result.stderr, /no shared programs compared/);
});

for (const [control, reason, summary] of [
  ['all', /seed 5000 must compile/, /compared 0, refused 12/],
  ['lost', /seed 5000 must compile/, /compared 8, refused 4/],
  ['accept', /seed 5001 must refuse/, /compared 10, refused 2/],
  ['swap', /seed 5000 must compile/, /compared 9, refused 3/],
  ['wrong', /seed 5001 must refuse/, /compared 9, refused 3/],
  ['partial', /invalid shared refusal/],
  ['exit', /invalid shared refusal/],
  ['legacy', /legacy emitter output/],
  ['missing-types', /incomplete default output/],
  ['runtime', /legacy emitter output on the default path/],
]) {
  test(`--shared-ci rejects a faulty emitter (${control})`, t => {
    const result = sharedRun(t, control);
    assert.equal(result.status, 1, result.stderr + result.stdout);
    assert.match(result.stderr, reason);
    if (summary) assert.match(result.stdout, summary);
  });
}
