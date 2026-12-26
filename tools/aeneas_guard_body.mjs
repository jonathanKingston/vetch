import { llbcDecls } from './llbc.mjs';
// This deliberately synthetic compiler test uses the original kind-only
// assignments for the readable CLI. Only the Aeneas copy gets statement
// metadata. No deserializer or public source admission changes here.
import {legacyReference} from './aeneas_legacy_reference.mjs';
import assert from 'node:assert/strict';
import {copyFileSync} from 'node:fs';
import {join} from 'node:path';
import {absent, hash, load, matchPair, moduleAt, pair, root, save} from './cli_parity/checks.mjs';
import {observeScanner} from './scanner_unit_cases.mjs';

function loop(doc) {
  const local = llbcDecls(doc.translated.fun_decls).filter(f => f?.item_meta.is_local);
  assert.equal(local.length, 1);
  const block = local[0].body.Structured.body;
  const loops = block.statements.filter(s => s.kind.Loop);
  assert.equal(loops.length, 1);
  return {block, span:loops[0].span, statements:loops[0].kind.Loop.statements};
}

function supplyMetadata(original, path) {
  const doc = structuredClone(original);
  const {block,span,statements} = loop(doc);
  let next = 0;
  function visit(node) {
    if (!node || typeof node !== 'object') return;
    if (Object.hasOwn(node,'comments_before')) {
      assert(Number.isSafeInteger(node.id) && node.id >= 0);
      next = Math.max(next,node.id + 1);
    }
    for (const child of Object.values(node)) visit(child);
  }
  visit(block);
  const indexes = [0, statements.findIndex(s => s.kind.Switch) + 1];
  assert(indexes[1] > 1 && span);
  for (const index of indexes) {
    const row = statements[index];
    assert.deepEqual(Object.keys(row),['kind']);
    assert.deepEqual(Object.keys(row.kind),['Assign']);
    statements[index] = {span, id:next++, kind:row.kind, comments_before:[]};
  }
  save(path,doc);
  // Erasing the two added envelopes must recover every original field.
  const checked = load(path);
  const copy = loop(checked).statements;
  for (const index of indexes) copy[index] = {kind:copy[index].kind};
  assert.deepEqual(checked, original);
  return indexes;
}

export async function checkTemporary({f,out,bin,compact,runtime,scanner,types,inputs,
                                      translate,certify,checkClaims,checkEdits}) {
  const file = name => join(out,name);
  for (const name of ['scalar.mjs','scalar-add.mjs']) copyFileSync(join(runtime,name),file(name));
  const bindings = save(file('readable.json'), {readable_locals:true});
  f.run('original','python3',[join(root,'tools/test_readable_order.py'),legacyReference(bin),
    scanner, bindings, out]);
  const input = file('guard-body-use.llbc');
  const legacy = file('guard-body-use.mjs');
  const original = (await moduleAt(legacy)).scan;
  const names = ['scan'];
  const surface = await types.surface(legacy,names);
  const indexes = supplyMetadata(load(input), file('Temporary.llbc'));
  const {unit,certificate,spec} = translate(f,out,64,
    {source:'src/scanner.rs',module:'Temporary',names,functions:2});
  f.receipt.synthetic = true;
  const js = file('compact.mjs');
  for (const dest of [js,file('repeat.mjs')]) {
    absent(pair(dest));
    f.run('emit-'+dest.split('/').at(-1),compact,['aeneas',unit,spec,dest,'--bounded-byte-slices64']);
  }
  matchPair(js,file('repeat.mjs'));
  types.compare(surface,await types.surface(js,names),{scan:'scan'});
  const {scan} = await moduleAt(js);
  for (const input of inputs) assert.equal(observeScanner(scan,input),observeScanner(original,input));
  assert.deepEqual(scan(new Uint8Array(),0,5),{phase:0,headings:5});
  assert.deepEqual(scan(Uint8Array.of(65),0,5),{phase:2,headings:9});
  assert.deepEqual(scan(Uint8Array.of(35,32),0,5),{phase:2,headings:10});
  const proof = certify(f,out,names,'temporary-checked','compact.mjs',false);
  const directProof = certify(f,out,names,'temporary-direct','compact.mjs',false,true);
  checkClaims(f,out,false,unit,certificate);
  checkEdits(f,out,'scan','compact.mjs',['(9, 1)','(8, 1)']);
  assert.equal(hash(file('Temporary.lean')),f.receipt.extraction.header.lean_sha256);
  assert.equal(hash(unit),f.receipt.extraction.unit);
  assert.equal(hash(certificate),f.receipt.extraction.certificate);
  const result = {input:hash(input),generator:hash(join(root,'tools/test_readable_order.py')),indexes,
    legacy:hash(legacy),js:hash(js),types:hash(pair(js)[1]),proof,directProof,histories:inputs.length};
  f.receipt.temporary = result;
  f.receipt.complete = true;
  f.save();
  return result;
}
