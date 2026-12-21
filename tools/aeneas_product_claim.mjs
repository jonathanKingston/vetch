import {mkdirSync} from 'node:fs';
import {join} from 'node:path';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {load, read, save} from './cli_parity/checks.mjs';

// Require all source, callee and exact document theorems. Then distinguish
// a changed program with valid bytes from the original program with stale
// bytes. Only the named false proposition may account for each rejection.
export function checkProductClaim(f, file, count, subject, index, edit, mutation, envelope) {
  const cert = file('unit.lean'), proof = read(cert);
  const kernel = (label, path) => f.invoke(label, 'lean', [...f.kernel, path]);
  const compiled = f.invoke('positive', 'lean', [...f.kernel, '-o', file('unit.olean'), cert]);
  requireClosedCompletion(compiled, proof, subject, count);
  const wrong = file('changed');
  mkdirSync(wrong);
  const changed = load(file('unit.json'));
  edit((envelope === undefined ? changed : changed[envelope]).functions[index]);
  save(join(wrong, 'unit.json'), JSON.stringify(changed));
  const forged = mutateProgramCertificate(proof, index, ...mutation);
  const coherent = withoutSourceProofs(forged);
  requireClosedCompletion(kernel('coherent', save(join(wrong, 'Coherent.lean'), coherent)),
    coherent, 'coherent return mutation', count, 'callee-only');
  for (const [name, body, claim] of [['Forged', forged, 'source_eq' + index], ['Stale', proof, 'json_matches']]) {
    const path = save(join(wrong, name + '.lean'), body);
    falseClaim(kernel(name, path), name, path, claim);
  }
}
