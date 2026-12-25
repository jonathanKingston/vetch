import assert from 'node:assert/strict';
import {join, relative} from 'node:path';

// check.mjs records work files relative to the repository when the
// workspace is under target/ and relative to the run directory elsewhere.
// Derive the only permitted files first. Never open an arbitrary recorded path.
export function supplementPaths(root, work, id, argv) {
  assert(['keywords', 'switch-host', 'switch-wasm32'].includes(id));
  const keyword = id === 'keywords';
  const src = join(work, keyword ? 'inputs/counter.llbc' : 'public/' + id + '.llbc');
  const output = join(work, 'equivalence/legacy/dist', id + '.mjs');
  const cfg = join(work, keyword ? 'audit/manifests/keywords.json' : 'equivalence/requests/' + id + '.json');
  const expected = [src, output, cfg].map(file => {
    const path = relative(root, file);
    return path.startsWith('../') ? 'run/' + relative(work, file) : 'repo/' + path;
  });
  assert.deepEqual(argv, expected, 'unexpected supplemental request for ' + id);
  return {src, cfg};
}
