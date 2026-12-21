import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join} from 'node:path';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {requireLeanSuccess} from './lean_rejection.mjs';
import {load, read, root, save} from './cli_parity/checks.mjs';

// Change the returned argument and the companion's checked offset separately.
// The edited byte proof must succeed before its source claim can be refuted.
export function checkMoveClaims(f, file, names) {
  const cert = file('unit.lean'), doc = file('unit.json');
  const proof = read(cert);
  const kernel = (label, path) => f.invoke(label, 'lean', [...f.kernel, path]);
  const positive = f.invoke('positive', 'lean', [...f.kernel, '-o', file('unit.olean'), cert]);
  requireClosedCompletion(positive, proof, 'owned text moves', names.length);
  for (const [index, what, operand, replacement, from, to] of [
    [0, 'returned', ['param', 0], ['param', 1], '.param 0', '.param 1'],
    [1, 'offset', ['literal', 1], ['literal', 2], '.literal ⟨1,', '.literal ⟨2,'],
  ]) {
    const wrong = file('wrong-' + what);
    mkdirSync(wrong);
    const changed = load(doc);
    const body = changed.functions[index].body;
    assert.deepEqual(body.at(-1), operand);
    body[body.length - 1] = replacement;
    save(join(wrong, 'unit.json'), JSON.stringify(changed));
    const forged = mutateProgramCertificate(proof, index, from, to,
      JSON.stringify(operand), JSON.stringify(replacement));
    const coherent = withoutSourceProofs(forged);
    requireClosedCompletion(kernel(what + '-coherent', save(join(wrong, 'Coherent.lean'), coherent)),
      coherent, 'coherent ' + what + ' change', names.length, 'callee-only');
    for (const [label, text, claim] of [
      ['Forged', forged, 'source_eq' + index], ['Stale', proof, 'json_matches'],
    ]) {
      const path = save(join(wrong, label + '.lean'), text);
      falseClaim(kernel(what + '-' + label, path), what + ' ' + label, path, claim);
    }
  }
}

// Also certify the actual mixed browser module. The standalone certificates
// do not exercise export reordering or competition between worker names.
export function checkMoveJavaScript(f, file, selection) {
  const cert = file('MoveJavaScript.lean');
  const driver = f.invoke('js-driver', 'lean', [...f.kernel, '--run',
    join(root, 'proof/ValidateAeneasJsMain.lean'), 'MoveJavaScript', cert, 'unit', 'unit.lean',
    'unit.json', 'selection.json', 'aeneas.mjs', 'aeneas.mjs', 'aeneas.mjs', 'aeneas.mjs']);
  const names = selection.exports.map(e => e.name);
  requireLeanSuccess(driver, 'mixed string exports',
    'Aeneas exports certified: ' + names.length + ' (' + names.join(', ') + '); not certified: 0.');
  const claims = selection.exports.flatMap(e =>
    ['agrees', 'rejects'].map(k => 'e' + e.function + '_' + e.name + '_' + k));
  const text = read(cert);
  for (const name of ['bytes_match0', 'parses', 'e0_keep_move', ...claims])
    assert(text.includes('theorem ' + name + ' '), name);
  const result = f.invoke('js-kernel', 'lean', [...f.kernel, cert], undefined, undefined, 300_000);
  for (const name of claims) requireLeanSuccess(result, name, "'MoveJavaScript." + name + "'");
}
