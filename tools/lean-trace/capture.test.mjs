import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {mkdtempSync, readFileSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join,resolve} from 'node:path';
import {fileURLToPath,pathToFileURL} from 'node:url';
import {test} from 'node:test';

const fixture = mkdtempSync(join(tmpdir(), 'vetch-lean-fixture-'));
process.on('exit', () => rmSync(fixture, {recursive:true,force:true}));
const cli = fileURLToPath(new URL('./capture.mjs', import.meta.url));
const fixtureFile = (name, source) => {
  const file = join(fixture, name+'.lean'); writeFileSync(file, source); return file;
};
const run = (file, env=process.env) => spawnSync(process.execPath,[cli,file],{cwd:fixture,env,encoding:'utf8'});
const read = result => {
  assert.equal(result.status,0,result.stderr);
  return result.stdout.trim().split('\n').map(row=>JSON.parse(row));
};

test('extracts unchanged Unicode source without manual commands and suppresses ordinary Lean output',async()=>{
  const source = '#eval IO.println "not JSONL"\nexample («λ🌱» : Nat) : 0 + «λ🌱» = «λ🌱» := by simp\n';
  const input=fixtureFile('Unicode',source);
  const result=run(input);
  const rows=read(result);
  assert.deepEqual(rows.map(r=>[r.pos.line,r.vetch.phase,r.vetch.tactic]),[[2,'before','simp'],[2,'after','simp']]);
  assert.equal(rows[0].vetch.column,Array.from(source.split('\n')[1].split('simp')[0]).length+1);
  assert.match(rows[0].data,/⊢ 0 \+ «λ🌱» = «λ🌱»/);
  assert.equal(rows[1].data,'no goals');
  assert.equal(readFileSync(input,'utf8'),source);
  if (process.env.VETCH_TRACE_IMPORTER) {
    const {importTrace}=await import(pathToFileURL(resolve(process.env.VETCH_TRACE_IMPORTER)).href);
    assert.deepEqual(importTrace(result.stdout).map(({line,state})=>({line,state})),
      rows.map(r=>({line:r.pos.line,state:r.data})));
  }
});
test('captures nested induction goals from imported Lean modules',()=>{
  const source='import Lean\nexample (n : Nat) : 0 + n = n := by\n  induction n with\n  | zero => rfl\n  | succ n ih => exact congrArg Nat.succ ih\n';
  const rows=read(run(fixtureFile('Induction',source)));
  assert(rows.some(r=>r.pos.line===4 && r.vetch.phase==='before' && /⊢ 0 \+ 0 = 0/.test(r.data)));
  assert(rows.some(r=>r.pos.line===5 && r.vetch.phase==='before' && /ih/.test(r.data)));
});
test('fails closed on Lean errors without emitting a partial successful trace',()=>{
  const result=run(fixtureFile('Broken','example : True := by trivial\nexample : False := by rfl\n'));
  assert.equal(result.status,1); assert.equal(result.stdout,''); assert.match(result.stderr,/error|failed/);
});
test('does not imply term proofs have tactic states',()=>{
  const result=run(fixtureFile('Term','example : True := True.intro\n'));
  assert.equal(result.status,1); assert.equal(result.stdout,''); assert.match(result.stderr,/No source tactics/);
});
test('rejects oversized input and overlong traces without publishing partial output',()=>{
  const large=run(fixtureFile('Large','-- '+'x'.repeat(256*1024)));
  assert.equal(large.status,1); assert.equal(large.stdout,''); assert.match(large.stderr,/256 KiB/);
  const many=run(fixtureFile('Many','example : True := by trivial\n'.repeat(101)));
  assert.equal(many.status,1); assert.equal(many.stdout,''); assert.match(many.stderr,/100 recorded tactics/);
});
