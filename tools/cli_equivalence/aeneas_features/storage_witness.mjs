// Instantiate the retained escape and loop equations using the checked
// reader, writer and their callees. Only identifier slots vary. The
// language of strings, 34 escape pairs and every equation stay fixed.
import assert from 'node:assert/strict';
import {join} from 'node:path';
import {read, root} from '../../cli_parity/checks.mjs';

export function storageWitness(source, p, imported) {
  const {writer, reader} = p.restore;
  const ns = p.module + '.';
  const local = s => {
    assert(s.startsWith(ns));
    const key = s.slice(ns.length);
    assert.match(key, /^[a-zA-Z_]\w*\.[a-zA-Z_]\w*$/);
    return key;
  };
  const dir = local(writer.root).split('.')[0] + '.';
  function calls(key, count) {
    const parts = source.split('\ndef ').filter(s => s.startsWith(key+' ') || s.startsWith(key+'\n'));
    assert.equal(parts.length, 1);
    const body = parts[0].split('\n\n')[0];
    const result = [...body.matchAll(/←\s+(\w+\.\w+)\b/g)].map(m => m[1]).filter(n => n.startsWith(dir));
    assert.equal(result.length, count);
    return result;
  }
  const encodeText = local(writer.text), decodeText = local(reader.text[0]);
  const [length, loop] = calls(encodeText, 2);
  assert.equal(loop, encodeText+'_loop');
  const [body, character] = calls(loop+'.body', 2);
  const [parity, escapes] = calls(decodeText+'_loop.body', 2);
  const roles = new Map([
    ['json.escaped_count', length], ['json.escape_body', body], ['json.escaped_char', character],
    ['json.encode_text', encodeText], ['json.decode_text', decodeText],
    ['json.escapes_next', parity], ['json.decode_escapes', escapes],
    ['json.decode', local(reader.root)], ['json.decode_task', local(reader.row[0])],
    ['todo.SavedTask', local(p.reads[1][1].map.element[0])],
  ]);
  assert.equal(new Set(roles.values()).size, roles.size);
  assert(['Raw', 'Probe'].includes(imported));
  assert.equal(p.module, 'Probe');
  const seen = new Set();
  const result = read(join(root, 'proof/AeneasStorageWitness.lean'))
    .replace('import TodoDom', 'import ' + imported)
    .replaceAll('TodoMvcModel', p.module)
    .replace(/\b(?:json|todo)\.\w+/g, term => {
      const key = term.replace(/(?:_loop\d*)+$/, '');
      assert(roles.has(key), key);
      seen.add(key);
      return roles.get(key) + term.slice(key.length);
    });
  assert.deepEqual(seen, new Set(roles.keys()));
  return result;
}
