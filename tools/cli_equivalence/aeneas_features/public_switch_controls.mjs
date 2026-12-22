// These are tests of the private document consumer. In particular, a
// coherent source digest cannot authorize a new callee or target width.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {hash, load, matchPair, pair, read, refusal, run, save, success} from '../../cli_parity/checks.mjs';
import {names} from '../../llbc_u8_switch_assertions.mjs';

assert.equal(process.argv.length, 6, 'expected AUDIT_BUILD PROOF_DIRECTORY CHECKED_JS NEW_DIRECTORY');
const [build, dir, js, out] = process.argv.slice(2).map(p => resolve(p));
const exe = join(build, 'dispatch/scalar-unit-emit');
const receipt = load(join(dir, 'report.json'));
assert.equal(receipt.complete, true);
assert(['byte-controls32', 'byte-controls64'].includes(receipt.policy));
const flag = '--' + receipt.policy;
const wide = flag === '--byte-controls64';
const input = join(dir, 'unit.json'), doc = load(input);
assert.equal(hash(input), receipt.hashes.document);
assert.deepEqual(receipt.names, names.map(n => 'AuditSource.' + n));
assert.deepEqual(doc.functions.map(f => f.name), [...receipt.names,
  'AuditSource.looping_loop', 'AuditSource.byte_state_loop']);
const manifest = {roots: receipt.names, boundary: 'checked_rust_scalars',
  exports: names.map((name, i) => ({name, function: i})),
  source_artifacts: {module_name: 'Probe', llbc: read(join(dir, 'Probe.llbc')),
    lean_module: read(join(dir, 'Probe.lean'))}};
mkdirSync(out);
const output = join(out, 'direct.mjs');
assert.equal(success(run(exe, ['aeneas', input, save(join(out, 'selection.json'), manifest), output, flag]),
  'byte loop lowering'), '');
matchPair(output, js);
const targets = 'expected only direct private byte-loop calls';
const restricted = 'expected unhosted fixed-width scalar decisions';
const binding = 'Aeneas source artifact byte binding mismatch';
const rejected = {};
function reject(label, why, edit) {
  const here = join(out, label);
  mkdirSync(here);
  const d = structuredClone(doc), m = structuredClone(manifest);
  edit(d, m);
  assert.notDeepEqual([d, m], [doc, manifest]);
  const dest = join(here, 'refused.mjs');
  const result = run(exe, ['aeneas', save(join(here, 'unit.json'), d),
    save(join(here, 'manifest.json'), m), dest, flag]);
  refusal(result, label, 'scalar unit refused: ' + why, pair(dest));
  rejected[label] = why;
}
reject('missing', 'pointer-aware Aeneas requires source_target', d => { delete d.source_target; });
reject('absent', 'pointer-aware Aeneas requires source_artifacts', (_, m) => { delete m.source_artifacts; });
reject('width', wide ? 'Aeneas pointer admission requires explicit matching 64-bit source and Lean widths'
  : 'bounded byte slices require a 32-bit source and 64-bit Lean', d => { d.source_target.pointer_bytes = wide ? 4 : 8; });
reject('llbc', binding, (_, m) => { m.source_artifacts.llbc += ' '; });
reject('lean', binding, (_, m) => { m.source_artifacts.lean_module += ' '; });
reject('export', restricted, (_, m) => { m.exports[0].function = 1; });
reject('other-root', targets, d => { d.functions[4].body[1] = d.functions[5].name; });
reject('direct-loop', targets, d => { d.functions[4].body = d.functions[6].body; });
reject('nested', targets, d => { d.functions[6].body[4] = d.functions[5].body; });
reject('indirect', targets, d => { d.functions[4].body[2][2] = ['cast', 'u32', ['param', 0]]; });
reject('unreachable', targets, d => { d.functions.push({...d.functions[6], name: 'Other'}); });
reject('order', targets, d => { d.functions.push(d.functions.splice(6, 1)[0]); });
reject('dead-arm', targets, d => { d.functions[0].body[3][3] = d.functions[5].body; });
reject('wrong-body', targets, d => { d.functions[7].body = ['ret', ['param', 0]]; });
save(join(out, 'checked.json'), {proof: hash(join(dir, 'report.json')), emitter: hash(exe),
  module: hash(output), rejected});
console.log(receipt.policy, Object.keys(rejected).length, 'private controls');
