import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join} from 'node:path';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {load, read, save} from './cli_parity/checks.mjs';

// These grouped fixtures use the second source root for an independent
// increment. Alter it coherently in the term, byte witness and document.
export function checkOffsetClaim(f, file, names, subject, unwrap, objectFile) {
  return checkLiteralClaim(f, file, names, subject, doc => unwrap(doc).functions[1].body[2], objectFile);
}

export function checkLiteralClaim(f, file, names, subject, selectLiteral, objectFile) {
  const cert = file('unit.lean'), doc = file('unit.json');
  const proof = read(cert);
  const kernel = (label, path) => f.invoke(label, 'lean', [...f.kernel, path]);
  const positive = objectFile === undefined ? kernel('positive', cert)
    : f.invoke('positive', 'lean', [...f.kernel, '-o', objectFile, cert]);
  requireClosedCompletion(positive, proof, subject, names.length);
  const wrong = file('wrong');
  mkdirSync(wrong);
  const changed = load(doc);
  const literal = selectLiteral(changed);
  assert.deepEqual(literal, ['literal', 1]);
  literal[1] = 2;
  save(join(wrong, 'unit.json'), JSON.stringify(changed));
  const forged = mutateProgramCertificate(proof, 1, '.literal ⟨1,', '.literal ⟨2,', '["literal",1]', '["literal",2]');
  const onlyBytes = withoutSourceProofs(forged);
  requireClosedCompletion(kernel('coherent', save(join(wrong, 'Coherent.lean'), onlyBytes)),
    onlyBytes, 'coherent scalar mutation', names.length, 'callee-only');
  for (const [label, text, claim] of [['Forged', forged, 'source_eq1'], ['Stale', proof, 'json_matches']]) {
    const path = save(join(wrong, label + '.lean'), text);
    falseClaim(kernel(label, path), label, path, claim);
  }
}
