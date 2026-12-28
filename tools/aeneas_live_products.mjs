// Independent from the ordinary owned-output record fixtures. Require a fresh
// source/callee/byte certificate before consuming this functional document.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {mkdirSync} from 'node:fs';
import {join} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {requireKernelFalseClaim} from './lean_rejection.mjs';
import {falseClaim, mutateCertificate, mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {replaceUnique} from './record_rejection_checks.mjs';
import {absent, artifacts, load, matchPair, moduleAt, pair, read, refusal, root, run, save, success} from './cli_parity/checks.mjs';
import {checkLiveProducts, checkSignedProducts, checkSignedCast} from './aeneas_live_product_checks.mjs';

const [bundle, bin, dir] = process.argv.slice(2);
mkdirSync(dir);
const file = name => join(dir, name);
const rust = {...process.env, RUSTUP_TOOLCHAIN: read(join(root, 'rust-toolchain.toml')).match(/channel = "([^"]+)"/)[1]};
for (const key of ['LD_LIBRARY_PATH', 'DYLD_LIBRARY_PATH', 'DYLD_FALLBACK_LIBRARY_PATH']) delete rust[key];
const env = {...process.env, LEAN_PATH: dir + ':' + process.env.LEAN_PATH};
const execute = (command, args, options) => spawnSync(command, args, {cwd: root, encoding: 'utf8', env: options});
const source = 'tools/aeneas_live_product_fixture.rs';
const opts = ['--edition=2024', '-C', 'overflow-checks=on'];
const llbc = file('Live.llbc'), doc = file('unit.json'), cert = file('Artifact.lean');
const names = ['both', 'value'], roots = names.map(name => 'ProductSource.' + name);
success(execute(join(bundle, 'charon'), ['rustc', '--preset=aeneas', '--sysroot=default',
  '--no-dedup-serialized-ast', '--dest-file=' + llbc, '--', '--crate-name=live_product_fixture',
  '--crate-type=lib', ...opts, source], rust), 'product Charon');
success(execute(join(bundle, 'aeneas'), ['-backend', 'lean', llbc, '-dest', dir, '-namespace', 'ProductSource'], rust), 'product Aeneas');
const lean = args => execute('lean', ['-DwarningAsError=true', ...args], env);
success(lean(['--root=' + dir, '-o', file('Live.olean'), file('Live.lean')]), 'product Lean');
const selected = ['read', 'second'];
const signedRoots = selected.map(name => 'ProductSource.' + name);
const signedDoc = file('signed.json'), signedCert = file('Signed.lean');
const denied = [
  ['read', [], 'unsupported or erased nominal functional type: Aeneas.Std.I32'],
  ['write', ['--signed-fields'], 'expected a direct signed field on a flat record'],
  ['cast', ['--signed-fields'], 'expected a direct signed field on a flat record'],
  ['sum', ['--signed-fields'], 'checked arithmetic is currently limited to u32'],
];
const castDoc = file('word.json'), castCert = file('Word.lean');
const castRoot = 'ProductSource.cast';
const requests = [
  ['Live', roots.join(','), doc, cert, 'unit.json', '--closed-calls'],
  ['Live', signedRoots.join(','), signedDoc, signedCert, 'signed.json', '--closed-calls', '--signed-fields'],
  ['Live', castRoot, castDoc, castCert, 'word.json', '--closed-calls', '--signed-casts'],
  ...denied.map(([name, flags]) => ['Live', 'ProductSource.' + name, file(name + '.json'),
    file(name + '.lean'), name + '.json', '--closed-calls', ...flags])
];
const outcomes = file('outcomes.json');
// Only the source-module load is shared. Each accepted artifact still passes
// a separate kernel check. Process failure never supplies a negative result.
success(lean(['--run', 'proof/RunAeneasScalar.lean', '--batch', 'Live', save(file('requests.json'), requests),
  outcomes]), 'product exporter');
assert.deepEqual(load(outcomes), [{exit_code:0,error:''}, {exit_code:0,error:''}, {exit_code:0,error:''},
  ...denied.map(([, , error]) => ({exit_code:1, error}))]);
for (const request of requests.slice(3)) absent(request.slice(2, 4));
const proof = path => lean(['-j1', '-M4096', '-DElab.async=false', path]);
const original = read(cert), text = read(doc);
assert.deepEqual(load(doc).functions.map(f => f.name), roots);
requireClosedCompletion(proof(cert), original, 'functional products', roots.length);

// Change the projected index to another bool field, keeping the encoding
// witnesses coherent. The source claim itself must then fail.
const wrong = file('wrong');
mkdirSync(wrong);
const from = '["field",0,1,["param",0]]', to = '["field",0,0,["param",0]]';
const altered = mutateCertificate(original, '(.field 0 1 (.param 0))', '(.field 0 0 (.param 0))', from, to);
save(join(wrong, 'unit.json'), replaceUnique(text, from, to, 'functional product field'));
const bytesOnly = withoutSourceProofs(altered);
requireClosedCompletion(proof(save(join(wrong, 'Bytes.lean'), bytesOnly)), bytesOnly,
  'functional product coherent forgery', roots.length, 'callee-only');
requireKernelFalseClaim(proof(save(join(wrong, 'Source.lean'), altered)), 'wrong selected property');
requireKernelFalseClaim(proof(save(join(wrong, 'Original.lean'), original)), 'changed document bytes');
assert.equal(read(doc), text);

const unit = join(bin, 'scalar-unit-emit'), legacy = file('legacy.mjs'), result = file('live.mjs');
const bindings = save(file('bindings.json'), {owned_collections: true, export_only: names});
success(run(legacyReference(bin), [llbc, legacy, bindings]), 'legacy reference');
const spec = {roots, exports: names.map((name, i) => ({name, function: i})), boundary: 'checked_rust_scalars'};
const manifest = save(file('selection.json'), spec);
const emit = (input, selection, js, options) => run(unit, ['aeneas', input, selection, js, ...options], {PATH: ''});
const live = ['--live-products'];
for (const output of [result, file('repeat.mjs')]) {
  absent(pair(output));
  success(emit(doc, manifest, output, live), 'live Aeneas products');
}
matchPair(result, file('repeat.mjs'));
function reject(name, input, selection, options, why) {
  const js = file(name + '.mjs');
  absent(pair(js));
  refusal(emit(input, selection, js, options), name, 'scalar unit refused: ' + why, pair(js));
}
reject('ordinary', doc, manifest, [], 'UnsupportedSignature');
const unsupported = 'expected a read-only functional record decision tree';
reject('hidden', doc, save(file('hidden.json'), {...spec, exports: spec.exports.slice(0, 1)}), live, unsupported);
const identity = load(doc);
Object.assign(identity.functions[0], {result: {record: 0}, body: ['ret', ['param', 0]]});
reject('escaped', save(file('escape.json'), identity), manifest, live, unsupported);
const twoInputs = load(doc);
twoInputs.functions[0].parameters.push({record: 0});
reject('second-receiver', save(file('two.json'), twoInputs), manifest, live, unsupported);

const aeneas = await moduleAt(result), reference = await moduleAt(legacy);
assert.deepEqual(Object.keys(aeneas), names);
const native = file('native');
success(execute('rustc', [...opts, '--cfg', 'native_oracle', source, '-o', native], rust), 'product native');
const all = success(run(native, []), 'product native rows').trim().split('\n');
const signedRows = all.slice(0,14), rows = all.slice(14);
assert.equal(signedRows.length, 14);
assert.equal(rows.length, 16);
for (const row of rows) {
  const [name, a, b, out] = row.split(' ');
  const arg = name === 'both' ? {a: JSON.parse(a), b: JSON.parse(b)} : {enabled: JSON.parse(a), count: JSON.parse(b)};
  for (const api of [reference, aeneas]) assert.equal(api[name](Object.freeze(arg)), JSON.parse(out));
}
const observations = checkLiveProducts(reference, aeneas);
assert.deepEqual(observations, {histories: 4, cuts: 26, invalid: 14});

// Same-type field substitution exercises the source claim, independently
// of the document proof, using a second signed receiver layout.
const signedProof = read(signedCert), signedText = read(signedDoc);
assert.deepEqual(load(signedDoc).functions.map(f => f.name), signedRoots);
requireClosedCompletion(proof(signedCert), signedProof, 'signed projections', signedRoots.length);
const fromField = '["field",1,1,["param",0]]', toField = '["field",1,0,["param",0]]';
const swapped = mutateCertificate(signedProof, '(.field 1 1 (.param 0))',
  '(.field 1 0 (.param 0))', fromField, toField);
save(join(wrong, 'signed.json'), replaceUnique(signedText, fromField, toField, 'signed field'));
const coherent = withoutSourceProofs(swapped);
requireClosedCompletion(proof(save(join(wrong, 'SignedBytes.lean'), coherent)), coherent,
  'signed coherent forgery', signedRoots.length, 'callee-only');
requireKernelFalseClaim(proof(save(join(wrong, 'SignedSource.lean'), swapped)), 'wrong signed index');
requireKernelFalseClaim(proof(save(join(wrong, 'SignedOriginal.lean'), signedProof)), 'wrong signed bytes');
const signedSpec = save(file('signed-selection.json'), {...spec, roots:signedRoots,
  exports:selected.map((name, i) => ({name, function:i}))});
const signed = file('signed.mjs'), oldSigned = file('old-signed.mjs');
const signedBindings = save(file('signed-bindings.json'), {owned_collections:true, export_only:selected});
success(run(legacyReference(bin), [llbc, oldSigned, signedBindings]), 'signed reference');
for (const js of [signed, file('signed-repeat.mjs')]) {
  absent(pair(js));
  success(emit(signedDoc, signedSpec, js, live), 'signed products');
}
matchPair(signed, file('signed-repeat.mjs'));
const before = await moduleAt(oldSigned), after = await moduleAt(signed);
assert.deepEqual(Object.keys(after), selected);
checkSignedProducts(before, after);
for (const row of signedRows) {
  const [name, x, y, out] = row.split(' ');
  const arg = name === 'read' ? {x:Number(x), y:JSON.parse(y)} : {first:Number(x), second:Number(y)};
  for (const api of [before, after]) assert.equal(api[name](Object.freeze(arg)), Number(out));
}
const signedFieldError = 'Aeneas scalar JSON: data did not match any variant of untagged enum Scalar at line 1 column 87';
reject('ordinary-signed', signedDoc, signedSpec, [], signedFieldError);
const changed = load(signedDoc);
changed.functions[0].body = ['branch', ['field', 0, 1, ['param', 0]], changed.functions[0].body, changed.functions[0].body];
reject('signed-branch', save(file('branch.json'), changed), signedSpec, live, unsupported);
save(file('signed-report.json'), {rows:signedRows.length, legacy:artifacts(oldSigned), live:artifacts(signed)});
// The same cast remains refused in the signed-field mode above.
const castProof = read(castCert), castBytes = read(castDoc);
const castBody = ['ret', ['cast', 'u32', ['param', 0]]];
assert.deepEqual(load(castDoc).functions, [{name:castRoot, parameters:['i32'], result:'u32', body:castBody}]);
requireClosedCompletion(proof(castCert), castProof, 'signed cast', 1);
const slot = '["param",0]', missing = '["param",1]';
const broken = mutateProgramCertificate(castProof, 0, '.param 0', '.param 1', slot, missing);
save(join(wrong, 'word.json'), replaceUnique(castBytes, slot, missing, 'cast operand'));
const bytesWitness = withoutSourceProofs(broken);
requireClosedCompletion(proof(save(join(wrong, 'WordBytes.lean'), bytesWitness)), bytesWitness,
  'cast with coherent changed bytes', 1, 'callee-only');
for (const [name, text, claim] of [['WordSource', broken, 'source_eq0'], ['WordStale', castProof, 'json_matches']]) {
  const path = save(join(wrong, name + '.lean'), text);
  falseClaim(proof(path), name, path, claim);
}
const castSpec = {...spec, roots:[castRoot], exports:[{name:'cast', function:0}]};
const castManifest = save(file('word-selection.json'), castSpec);
const word = file('word.mjs'), originalWord = file('old-word.mjs');
const castBindings = save(file('word-bindings.json'), {owned_collections:true,export_only:['cast']});
success(run(legacyReference(bin),[llbc,originalWord,castBindings]), 'cast reference');
const castMode = ['--signed-casts'];
reject('cast-ordinary', castDoc, castManifest, [],
  'Aeneas scalar JSON: data did not match any variant of untagged enum Scalar at line 1 column 75');
for (const js of [word, file('word-repeat.mjs')]) {
  absent(pair(js));
  success(emit(castDoc,castManifest,js,castMode), 'emit signed cast');
}
matchPair(word,file('word-repeat.mjs'));
const oldApi = await moduleAt(originalWord), newApi = await moduleAt(word);
const observationsCast = checkSignedCast(oldApi, newApi);
const runner = save(file('CastOracle.rs'), '#[path = '+JSON.stringify(join(root,source))+'] mod fixture;\n'+
  'fn main() { for x in [i32::MIN,-2147483647,-65537,-256,-1,0,1,255,65536,i32::MAX] { println!("{} {}",x,fixture::cast(x)); } }\n');
const binary = file('cast-oracle');
success(execute('rustc',[...opts,'--crate-name=cast_oracle',runner,'-o',binary],rust),'native cast');
const nativeCast = success(run(binary,[]),'native cast rows').trim().split('\n');
assert.equal(nativeCast.length,10);
for (const row of nativeCast) {
  const [input, output] = row.split(' ').map(Number);
  for (const api of [oldApi,newApi]) assert.equal(api.cast(input), output);
}
const shape = 'expected a direct cast between i32 and u32';
for (const [name, change] of [
  ['input', f => f.parameters[0]='u32'], ['width', f => f.body[1][1]='u8'],
  ['output', f => f.result='i32'], ['slot', f => f.body[1][2][1]=1],
  ['vector', f => f.parameters[0]={vector:'i32'}], ['literal', f => f.body[1][2]=['literal',0]],
]) {
  const v = load(castDoc);
  change(v.functions[0]);
  reject('cast-'+name,save(file('cast-'+name+'.json'),v),castManifest,castMode,shape);
}
reject('cast-options',castDoc,save(file('cast-options.json'),{...castSpec,boundary:'checked_rust_options'}),
  castMode,'signed casts require ordered roots with a checked scalar boundary');
// The restricted signature reader rejects signed record fields before operation selection.
reject('cast-field',signedDoc,signedSpec,castMode,signedFieldError);
save(file('cast-report.json'),{native:nativeCast.length,...observationsCast,legacy:artifacts(originalWord),shared:artifacts(word)});
console.log('Signed cast source, callee, byte, forgery, refusal, native and repeat checks passed.');
const types = save(file('check.mts'), `import * as before from './legacy.mjs';
import * as after from './live.mjs';
import * as oldSigned from './old-signed.mjs';
import * as signed from './signed.mjs';
import * as cast from './word.mjs';
import * as oldCast from './old-word.mjs';
const sameCast: typeof oldCast = cast;
const reverseCast: typeof cast = oldCast;
const unsigned: number = sameCast.cast(-1);
// @ts-expect-error A signed input is a number.
reverseCast.cast(1n);
const sameSigned: typeof oldSigned = signed;
const reverseSigned: typeof signed = oldSigned;
const x: number = sameSigned.read({x:-1,y:false});
// @ts-expect-error Signed fields require numbers.
reverseSigned.second({first:true,second:1});
const same: typeof before = after;
const reverse: typeof after = before;
const flag: boolean = same.both({a: true, b: false});
const n: number = reverse.value({enabled: true, count: 3});
// @ts-expect-error Both fields are required.
after.both({a: true});
// @ts-expect-error Bool is distinct from a numeric count.
after.value({enabled: true, count: false});
`);
success(run('node', [join(root, 'node_modules/typescript/bin/tsc'), '--noEmit', '--strict',
  '--module', 'NodeNext', types]), 'functional product types');
save(file('report.json'), {rows: rows.length, ...observations, legacy: artifacts(legacy), live: artifacts(result)});
console.log('Signed projection proofs, refusals, 14 native executions and live signed bounds passed.');
console.log('Aeneas live products passed both source/callee and document proofs, two forgeries, 16 native results, 4 getter histories, 26 throws, 14 guard cases and repeat JS/declarations.');
