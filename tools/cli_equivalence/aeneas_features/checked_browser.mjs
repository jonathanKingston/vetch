// The same whole-application checker is used by the direct fixture and
// the linked compiler. Never use a retained application or an LLBC target
// to fill in a missing call role.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {join} from 'node:path';
import {browserWitness} from '../../aeneas_browser_witness.mjs';
import {parseChecked} from '../../aeneas_callback_projection.mjs';
import {requireProcessSuccess} from '../../lean_rejection.mjs';
import {hash, load, read, root, save} from '../../cli_parity/checks.mjs';

export function browserPins() {
  const files = ['StructuredLoopExits', 'AeneasCallbackSelection', 'AeneasStorageWitness',
    'AeneasStorageCallers', 'AeneasNamedCallbacks', 'AeneasBrowserActions', 'AeneasBrowserRoles',
    'AeneasOrderedRemoval'].map(name => join(root, 'proof', name + '.lean'));
  files.push(import.meta.filename, ...['browser_witness', 'callback_projection', 'text_specialization',
    'private_callbacks', 'loop_exits', 'functional_fixture'].map(n => join(root, 'tools/aeneas_' + n + '.mjs')));
  return Object.fromEntries(files.map(path => [path.split('/').at(-1), hash(path)]));
}

export function checkedBrowser({input, plan, file, identity, names, policy, f, out, bundle, lean}) {
  assert.deepEqual(names, ['mount', 'unmount']);
  const original = parseChecked(input);
  assert(input.equals(Buffer.from(JSON.stringify(original))), 'lossy full browser input');
  const path = save(file('plan.json'), plan);
  const {authority, callbacks, patterns, source} = load(path);
  assert.equal(source, identity.input);
  assert.equal(authority, '0068455410d3af0535e24b2e5618790a47a1d7effaf24c342396db63c88db6cb');
  save(file('named.json'), callbacks);
  save(file('patterns.json'), patterns);
  const run = (label, cwd, bin, args, extra, negative = false) => {
    const result = f.invoke(label, bin, args, undefined, cwd, 300000, extra);
    if (!negative) {
      if (result.status !== 0) process.stderr.write((result.stdout ?? '') + (result.stderr ?? ''));
      requireProcessSuccess(result, label);
    }
    return result;
  };
  const checked = browserWitness({original, out, root, full: true, bundle, lean, run, env:{LEAN_PATH: f.leanPath}});
  checked.checkArtifacts();
  assert(input.equals(readFileSync(file('Probe.llbc'))));
  assert.equal(read(path), plan);
  const {baseline, roleHash, scheduleHash, declarationSelection, namedHash} = checked;
  const response = {input: source, authority, plan: hash(path), mount: load(file('roles.json')),
    ordered: load(file('schedule.json'))};
  const document = save(file('witness.json'), JSON.stringify(response));
  const declarations = declarationSelection.roots;
  assert.equal(declarations.length, 9);
  assert.equal(new Set(declarations).size, 9);
  assert.deepEqual(declarations.slice(0, 2), names);
  assert.equal(hash(file('roles.json')), roleHash);
  assert.equal(hash(file('schedule.json')), scheduleHash);
  checked.checkArtifacts();
  const hashes = {projection: baseline[0], source: baseline[1], module: baseline[2], sites: baseline[3],
    named: namedHash, roles: roleHash, schedule: scheduleHash, plan: hash(path), document: hash(document)};
  Object.assign(f.receipt, {complete: true, identity, names, declarations, policy, hashes, declarationSelection});
  return readFileSync(document);
}
