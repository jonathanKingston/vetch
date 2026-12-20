import assert from 'node:assert/strict';
import {requireLeanRejection} from './lean_rejection.mjs';

// A blocked reduction, failed import or unrelated error cannot establish that
// an edit changed the translation. Require every expected kernel disagreement.
export function requireCheckerMismatch(result, label, file, certificate, index, name, computation) {
  const failure = requireLeanRejection(result, label);
  const id = 'e' + index + '_' + name;
  const lines = certificate.split('\n');
  assert.equal(failure.split('error:').length - 1, computation ? 2 : 1, failure.slice(0, 1200));

  function check(first, proposition) {
    assert(first >= 0, label + ': missing theorem');
    assert.equal(lines[first + 2], '  decide_closed_kernel');
    const position = file + ':' + (first + 3) + ':2: error:';
    const at = failure.indexOf(position);
    assert(at === 0 || (at > 0 && failure[at - 1] === '\n'), failure.slice(0, 1200));
    const decision = 'decide (' + proposition + ') = true';
    const expected = '(kernel) application type mismatch id (Eq.refl true) ' +
      'argument has type true = true but function has type ' + decision + ' → ' + decision;
    const diagnostic = failure.slice(at + position.length).trim().replace(/\s+/g, ' ');
    assert(diagnostic === expected || diagnostic.startsWith(expected + ' '),
      label + ': ' + diagnostic.slice(0, 1200));
  }

  if (computation) {
    const first = lines.indexOf('theorem ' + id + '_computes :');
    const call = 'symExport 1000 program "unit.mjs" "' + name + '" ';
    const target = ' = some ' + id + '_tree.canon';
    assert.equal(lines[first + 1], '    (' + call + computation + ').map Tree.canon' + target + ' := by');
    check(first, 'Option.map Tree.canon (' + call + computation.replaceAll('.', 'Ty.') + ')' + target);
  }
  const prefix = 'theorem ' + id + '_checks : ';
  const first = lines.findIndex(s => s.startsWith(prefix));
  assert(first >= 0, label + ': missing checker theorem');
  const proposition = (lines[first].slice(prefix.length) + ' ' + lines[first + 1].trim())
    .replace(/ := by$/, '');
  assert(proposition.startsWith('AeneasJsCoreCheck.chkTop tab '));
  assert(proposition.endsWith(' AeneasCallsArtifact.program' + index + ' ' + id + '_tree = true'));
  check(first, proposition);
  return failure;
}
