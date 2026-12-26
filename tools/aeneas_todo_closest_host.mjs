// Replay the conditional Event::closest source proof and its authorized host input.
import { llbcDecls, llbcPath } from './llbc.mjs';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { requireLeanRejection, requireLeanSuccess, requireProcessSuccess } from './lean_rejection.mjs';

const args = process.argv.slice(2);
assert.equal(args.length, 8, 'usage: aeneas_todo_closest_host.mjs STAGE LEAN CHECKED LLBC BINDINGS HOST_MJS CORE_HOST_CALL_LEAN SHARED_EMITTER');
const [stage, lean, checked, llbc, table, host, core, sharedEmitter] = args.map(path => resolve(path));
const root = fileURLToPath(new URL('..', import.meta.url));
const out = mkdtempSync(join(tmpdir(), 'aeneas-todo-closest-host-'));
console.log(out);
const env = { ...process.env, LEAN_PATH: [out, checked, stage, process.env.LEAN_PATH].filter(Boolean).join(':') };
const kernel = ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true', '--root=' + out];
const read = file => readFileSync(file, 'utf8');
const json = file => JSON.parse(read(file));
const write = (name, data) => writeFileSync(join(out, name), data);
const sha = file => createHash('sha256').update(readFileSync(file)).digest('hex');

const manifest = join(checked, 'input-manifest.json');
const leanSource = join(checked, 'TodoDom.lean');
const leanObject = join(checked, 'TodoDom.olean');
const accepted = json(join(checked, 'accepted.json'));
const sourceInput = json(manifest);
assert(accepted.complete && accepted.checks.every(check => check.status === 0 && check.fresh_object));
assert.equal(sha(manifest), accepted.manifest);
assert.equal(sha(llbc), sourceInput.input);
assert.equal(sha(leanSource), sourceInput.generated);
assert.equal(sha(leanSource), accepted.generated);
assert.equal(sha(leanObject), accepted.objects.TodoDom);

// The authorized table and host bytes from the retained browser replay.
const authorizedTable = '352088312b288a5566b80afecfc01b9929cb6a2c9538614e985a0e70c31b0280';
const authorizedHost = 'e42f38da5c3cde00d43c9924632f12977168c91ef3b6502ac2b7d41a8c9f261c';
function requireAuthorizedBytes(bindings, executable) {
  assert.equal(sha(bindings), authorizedTable, 'authorized browser table bytes mismatch');
  assert.equal(sha(executable), authorizedHost, 'authorized browser host bytes mismatch');
}
requireAuthorizedBytes(table, host);
const fixture = join(root, 'tools/fixtures/AeneasTodoClosestHost.lean');
const report = { complete: false, commands: [], inputs: Object.fromEntries(Object.entries({
  llbc, leanSource, leanObject, manifest, table, host, core, lean, sharedEmitter, fixture,
  exporter: join(stage, 'ExportAeneasScalar.olean'),
  platform: join(root, 'proof/BrowserPlatform.lean'), browserBoundary: join(root, 'proof/BrowserBoundary.lean'),
}).map(([key, path]) => [key, sha(path)])) };
const save = () => write('report.json', JSON.stringify(report, null, 2) + '\n');
function invoke(label, command, argv) {
  const result = spawnSync(command, argv, { cwd: out, env, encoding: 'utf8', timeout: 120_000, maxBuffer: 16 * 1024 * 1024 });
  for (const stream of ['stdout', 'stderr']) write(label + '.' + stream, result[stream] ?? '');
  report.commands.push({ label, command, argv, status: result.status, signal: result.signal, error: result.error?.message });
  save();
  return result;
}
const runLean = (label, flags, file) => invoke(label, lean, [...kernel, ...flags, file]);
const revision = invoke('revision', 'git', ['-C', root, 'rev-parse', 'HEAD']);
requireProcessSuccess(revision, 'working revision');
report.revision = revision.stdout.trim();
const sharedRevision = '717a4ec3966432ea1b98857979ad15bdb9f595d5';
const shared = invoke('shared-order-model', 'git', ['-C', root, 'show', sharedRevision + ':proof/CoreHostCall.lean']);
requireProcessSuccess(shared, 'existing shared Core host model');
assert.equal(shared.stdout, read(core));
report.sharedModelRevision = sharedRevision;

for (const [name, file] of [['BrowserPlatform', join(root, 'proof/BrowserPlatform.lean')],
  ['BrowserBoundary', join(root, 'proof/BrowserBoundary.lean')], ['CoreHostCall', core]]) {
  const sourceFile = join(out, name + '.lean');
  write(name + '.lean', read(file));
  requireProcessSuccess(runLean(name, ['-o', join(out, name + '.olean')], sourceFile), name);
}
for (const [option, filename] of [['bindings', 'generated-bindings.json'], ['js', 'generated-dom-checked.mjs']]) {
  const generated = invoke('generate-' + option, lean, [...kernel, '--run', join(out, 'BrowserBoundary.lean'), option]);
  requireProcessSuccess(generated, 'BrowserBoundary ' + option);
  write(filename, generated.stdout);
}
const retained = json(table);
const generated = json(join(out, 'generated-bindings.json'));
assert.deepEqual(generated.imports, retained.imports);
assert.deepEqual(generated.host_signatures, retained.host_signatures);
assert.equal(sha(join(out, 'generated-dom-checked.mjs')), sha(host));
report.generated = { table: sha(join(out, 'generated-bindings.json')),
  host: sha(join(out, 'generated-dom-checked.mjs')) };
assert.deepEqual(retained.imports.dom_closest, ['./dom-checked.mjs', 'dom_closest']);
assert.deepEqual(retained.host_signatures.dom_closest, [['u32', 'text'], 'u32']);

const declarations = llbcDecls(json(llbc).translated.fun_decls).filter(Boolean);
const closest = declarations.filter(decl => decl.body?.Extern?.symbol === 'dom_closest');
assert.equal(closest.length, 1);
const [declaration] = closest;
assert.deepEqual(llbcPath(declaration.item_meta.name), [{ Ident: ['js_dom', 0] }, { Ident: ['dom_closest', 0] }]);
assert.deepEqual(declaration.body, { Extern: { symbol: 'dom_closest', definition: 'Unlinked' } });
assert.equal(declaration.item_meta.is_extern, true);
assert.equal(declaration.item_meta.is_local, true);
const [event, selector] = declaration.signature.inputs;
assert.deepEqual(event, { Untagged: { Scalar: { Integer: { Unsigned: 'U32' } } } });
assert.deepEqual(declaration.signature.output, event);
assert.deepEqual(selector.Untagged.Ref[0], { Var: { Free: 0 } });
assert.equal(selector.Untagged.Ref[1].Untagged.Adt.builtin, 'Str');
assert.equal(selector.Untagged.Ref[2], 'Shared');
assert.equal(declaration.generics.regions.length, 1);
assert.equal(declaration.generics.regions[0].late_bound, true);
const stringViews = declarations.filter(decl => decl.item_meta.diagnostic_item === 'string_as_str');
assert.equal(stringViews.length, 1);
assert.equal(stringViews[0].body, 'Opaque');
report.join = { capability: declaration, stringView: stringViews[0],
  import: retained.imports.dom_closest, shape: retained.host_signatures.dom_closest };

const forged = structuredClone(retained);
forged.host_signatures.dom_closest[1] = 'bool';
write('forged-bindings.json', JSON.stringify(forged));
const wrongModule = structuredClone(retained);
wrongModule.imports.dom_closest[0] = './different-module.mjs';
write('wrong-module.json', JSON.stringify(wrongModule));
assert.throws(() => requireAuthorizedBytes(join(out, 'wrong-module.json'), host), /authorized browser table bytes mismatch/);
write('target-id-roots.json', JSON.stringify({ roots: ['target_id'],
  exports: [{ name: 'target_id', function: 0 }], boundary: 'checked_rust_scalars' }));
for (const [label, bindings, diagnostic] of [
  ['shared-authorized-table', table, 'scalar unit refused: storage plan requires u32/bool/unit or flat records'],
  ['shared-forged-shape', join(out, 'forged-bindings.json'), 'scalar unit refused: host schema disagrees with authorized capability: dom_closest'],
]) {
  const result = invoke(label, sharedEmitter,
    ['llbc', llbc, 'target-id-roots.json', label + '.mjs', '--host-bindings', bindings, '--wire-views']);
  requireLeanRejection(result, label, diagnostic);
  assert.equal(result.stdout, '');
  assert.equal(result.stderr.trimEnd(), diagnostic);
  assert(!existsSync(join(out, label + '.mjs')));
}

const proof = join(out, 'AeneasTodoClosestHost.lean');
write('AeneasTodoClosestHost.lean', read(fixture));
const result = runLean('closest-conditional-proof', [], proof);
requireLeanSuccess(result, 'actual Event::closest conditional source proof',
  'Checked exact Event::closest host declaration and four opaque boundaries');
for (const claim of ['closest_binding', 'arguments_valid', 'closest_refines', 'invalid_utf8_refuses',
  'malformed_result_refuses', 'zero_is_absence', 'nonzero_preserves_handle', 'max_handle_keeps_identity',
  'error_preserves_state_and_identity', 'unmount_remove_failure_skips_unlisten', 'unmount_unlisten_failure_skips_continuation'])
  assert.match(result.stdout, new RegExp("^'AeneasTodoClosestHost." + claim + "' ", 'm'));

const exactPremise = 'agrees : js_dom.dom_closest event.raw view = sourceHost classify outcome';
assert.equal(read(fixture).split(exactPremise).length, 2);
write('ForgedClosest.lean', read(fixture).replace(exactPremise, exactPremise.replace('dom_closest', 'dom_query')));
const wrongCallee = runLean('wrong-callee-proof', [], join(out, 'ForgedClosest.lean'));
const wrongCalleeDiagnostic = requireLeanRejection(wrongCallee, 'substituted closest host declaration');
assert.equal(wrongCallee.stderr, '');
assert.match(wrongCalleeDiagnostic, /error: Tactic `rewrite` failed: Did not find an occurrence[\s\S]*js_dom\.dom_query/);

const driver = join(out, 'UnconditionalClosest.lean');
write('UnconditionalClosest.lean', [
  'import TodoDom',
  'import ExportAeneasScalar',
  'open Lean Elab Command',
  'run_cmd do',
  '  let env ← getEnv',
  '  let code ← liftIO (AeneasExport.fromEnvironment env ["TodoDom", "TodoMvcModel.js_dom.Event.closest", "unconditional.json", "Unconditional.lean", "unconditional.json", "--closed-calls", "--borrowed-text", "--vector-append", "--private-product-results", "--private-optional-record"])',
  '  unless code == 0 do throwError "unexpected exporter response"',
  '',
].join('\n'));
const refusal = runLean('unconditional-export-still-refuses', [], driver);
assert.equal(requireLeanRejection(refusal, 'unconditional closest export').trimEnd(),
  driver + ':4:0: error: source has no unfolding theorem: TodoMvcModel.js_dom.dom_closest');
assert(!existsSync(join(out, 'unconditional.json')) && !existsSync(join(out, 'Unconditional.lean')));

report.complete = true;
save();
console.log('Conditional Event::closest source, host schema, exact table provenance and refusal checks passed.');
