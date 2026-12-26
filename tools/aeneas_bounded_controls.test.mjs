import assert from 'node:assert/strict';
import {existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import test from 'node:test';
import {boundedDriver, requireBoundedParse} from './aeneas_bounded_controls.mjs';

function workspace(t) {
  const out = mkdtempSync(join(tmpdir(),'bounded-bytes-'));
  t.after(() => rmSync(out,{recursive:true,force:true}));
  return out;
}

test('bounded certificates reuse the compiled generator and keep the two proof modes distinct', t => {
  const proof = join(workspace(t),'Exit.lean');
  const fixture = {kernel:['-j1','-M8192'], invoke:(label, cmd, argv) => ({label,cmd,argv})};
  for (const direct of [false,true]) {
    const {label,cmd,argv} = boundedDriver(fixture,'driver','ExitCheck',proof,'exit.mjs',
      {direct,selection:'exit.json'});
    assert.equal(label,'driver');
    assert.equal(cmd,'lean');
    assert.deepEqual(argv.slice(0,3), [...fixture.kernel,'--run']);
    assert(argv[3].endsWith('/proof/RunValidateAeneasJs.lean'));
    assert.deepEqual(argv.slice(4), ['--reflect-program',...(direct ? ['--direct-kernel'] : []),
      'ExitCheck',proof,'SourceUnit','SourceUnit.lean','unit.json','exit.json',
      'unit.mjs','unit.mjs','exit.mjs','exit.mjs']);
  }
});

test('a bounded proof cannot clobber its source or an earlier certificate', t => {
  const out = workspace(t);
  const source = join(out,'Temporary.lean');
  const proof = join(out,'temporary.lean');
  writeFileSync(source,'original source');
  // On a case-sensitive volume this is a separate, pre-existing certificate.
  if (!existsSync(proof)) writeFileSync(proof,'previous certificate');
  const before = readFileSync(proof);
  let calls = 0;
  const fixture = {kernel:[],invoke:() => { calls++; }};
  for (const file of [source,proof])
    assert.throws(() => boundedDriver(fixture,'driver','ValidateBytes',file,'compact.mjs'),
      {code:'ERR_ASSERTION'});
  assert.equal(calls,0);
  assert.equal(readFileSync(source,'utf8'),'original source');
  assert.deepEqual(readFileSync(proof),before);
  boundedDriver(fixture,'driver','ValidateBytes',join(out,'temporary-checked.lean'),'compact.mjs');
  assert.equal(calls,1);
});

test('edited bounded modules need the exact parser theorem and a clean axiom list', () => {
  const source = [
    'theorem bytes_match0 : javascript0 = include_str "edit.mjs" := by rfl',
    'theorem characters_match0 : String.ofList characters0 = javascript0 := by rfl',
    'def modules : List (String × List Char) := [("unit.mjs", characters0)]',
    'def program : Program := [("unit.mjs", jsCoreModule! javascript0)]',
    'theorem parses : parseProgramChars modules = some program :=',
    '  by check_js_parse',
    '#print axioms Edit.parses',
  ].join('\n');
  const ledger = "'Edit.parses' depends on axioms: [propext, Classical.choice, Quot.sound]\n";
  const check = (proof,stdout) => requireBoundedParse({stdout},proof,'Edit','edit.mjs');
  check(source,ledger);
  for (const text of ['edit.mjs','characters_match0','unit.mjs','jsCoreModule! javascript0',
    'parseProgramChars modules','check_js_parse','#print axioms Edit.parses'])
    assert.throws(() => check(source.replace(text,'wrong'),ledger));
  for (const output of ['',ledger+ledger,ledger.replace('propext','sorryAx'),ledger.replace('Edit','Other')])
    assert.throws(() => check(source,output));
});
