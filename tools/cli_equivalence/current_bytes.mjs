// The frozen oracle predates public u8 parameters. Retain those refusals
// separately and require the current default to emit the same source.
import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync} from 'node:fs';
import {join} from 'node:path';
import {absent, artifacts, hash, load, matchPair, pair, refusal, root, run, save, success}
  from '../cli_parity/checks.mjs';
import {names} from '../llbc_u8_switch_assertions.mjs';
import {checkMutations} from '../llbc_u8_switch_mutations.mjs';

export async function currentBytes(work, dir, pkg, id, src, cfg, types) {
  assert(['switch-host','switch-wasm32'].includes(id));
  assert.deepEqual(load(cfg), {owned_collections:true, readable_locals:true, export_only:names});
  mkdirSync(dir);
  const file = name => join(dir, name);
  const inputs = [hash(src), hash(cfg)];
  const current = join(work,'bin/llbc-emit-js');
  const actual = file('reviewed.mjs');
  const expected = file('current.mjs');
  const repeat = file('repeat.mjs');
  copyFileSync(join(work,'inputs/scalar.mjs'), file('scalar.mjs'));
  function invoke(bin, input, dest, reason) {
    absent(pair(dest));
    const result = run(bin, [input,dest,cfg], {PATH:''});
    if (reason) return refusal(result,id,'LLBC emission failed: '+reason,pair(dest));
    assert.equal(success(result,id),'');
    assert.equal(result.stderr,'');
  }
  invoke(current,src,expected);
  invoke(pkg,src,actual);
  invoke(pkg,src,repeat);
  matchPair(repeat,actual);
  const control = id==='switch-wasm32' ? [join(work,'public/control.wasm')] : [];
  for (const js of [expected,actual]) {
    const result = run(process.execPath,[join(root,'tools/llbc_u8_switch_checks.mjs'),js,'source',...control]);
    assert.equal(success(result,id).trim(),'U8 SWITCH SOURCE COMPLETE 2560');
  }
  types.compare(await types.surface(expected,names),await types.surface(actual,names),
    Object.fromEntries(names.map(k=>[k,k])));
  const rejected = checkMutations(load(src),(label,data,reason) => {
    const input = save(file(label+'.json'),data);
    invoke(pkg,input,file(label+'.mjs'),reason);
  });
  assert.equal(rejected,28);
  assert.deepEqual([hash(src),hash(cfg)],inputs);
  return {inputs, compiler:hash(current), current:artifacts(expected), reviewed:artifacts(actual), rejected};
}
