// Exercise the compiler's three-root command against the original pinned
// browser page. The reference module is used only in the comparison frame.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {copyFileSync, mkdirSync, readFileSync} from 'node:fs';
import {dirname, join} from 'node:path';
import {artifacts,hash,load,pair,root,run,save,success} from '../../cli_parity/checks.mjs';
import {stageSharedTodo} from '../../todo_shared_browser_fixture.mjs';
import {requireKernelFalseClaim} from '../../lean_rejection.mjs';

const digest = data => createHash('sha256').update(data).digest('hex');

export function stageDispatch(work,out) {
  const checked = join(work,'inputs/original/dist/dom-checked.mjs');
  for (const route of ['legacy','shared'])
    assert.equal(hash(join(work,'equivalence/original',route,'dist/dom-checked.mjs')),hash(checked));
  for (const dir of ['reference','candidate','repeat']) copyFileSync(checked,join(out,dir,'dom-checked.mjs'));
}

export function verifyDispatch(dir, receipt, row) {
  const file = x => join(dir,x);
  assert.equal(receipt.policy,'dispatched-browser');
  assert.deepEqual(receipt.declarations,['mount','on_event','unmount']);
  assert.deepEqual(receipt.names,receipt.declarations);
  assert.equal(hash(file('origin/todo-dom.llbc')),row.input);
  assert.equal(hash(file('origin/dom-bindings.json')),row.bindings);
  for (const name of ['BrowserPlatform', 'BrowserBoundary']) {
    const path = 'source/proof/' + name + '.lean';
    const expected = receipt.identity.dispatch.inputs[path];
    assert.equal(hash(file('origin/' + path)), expected);
    assert.equal(hash(file('proofs/linked/' + name + '.lean')), expected);
  }
  const proofs = file('proofs/report.json');
  assert.equal(hash(proofs),receipt.hashes.ledger);
  const {checks,inputs,rolesComplete} = load(proofs);
  assert.equal(rolesComplete,true);
  assert.equal(inputs.llbc.sha256,row.input);
  assert.equal(inputs.bindings.sha256,row.bindings);
  for (const c of checks) {
    assert.equal(c.signal,null);
    assert.equal(c.error,undefined);
    assert([0,1].includes(c.status));
  }
  for (const label of ['original-translation','TodoDomLinked','unlinked-roots','BrowserPlatform','BrowserBoundary','whole-mount',
    'keyboard-certificate','submit-certificate','change-certificate','matches-certificate']) {
    assert.deepEqual(checks.filter(x => x.label === label).map(x=>x.status),[0],label);
  }
  const label = 'forged-doubleclick-body';
  const failures = checks.filter(c=>c.label===label);
  assert.equal(failures.length,1);
  const stream = ext => readFileSync(file('proofs/'+label+'.'+ext),'utf8');
  requireKernelFalseClaim({...failures[0],stdout:stream('stdout'),stderr:stream('stderr')},label);
  const packet = readFileSync(file('roles.bin'));
  assert.equal(digest(packet),receipt.hashes.roles);
  const cut = packet.indexOf(10);
  assert(cut > 0);
  const [request, rows] = JSON.parse(packet.subarray(0,cut));
  assert.equal(request,receipt.hashes.request);
  const hashes = new Map();
  let offset = cut + 1;
  for (const [name,size,expected] of rows) {
    assert(!hashes.has(name) && size > 0 && Number.isSafeInteger(size));
    const bytes = packet.subarray(offset,offset+size);
    assert.equal(bytes.length,size);
    assert.equal(digest(bytes),expected);
    hashes.set(name,expected);
    offset += size;
  }
  assert.equal(offset,packet.length);
  assert.equal(hashes.get('source'),receipt.hashes.source);
  assert.equal(hashes.get('module'),receipt.hashes.module);
  assert.equal(hashes.get('mount_checked'),hashes.get('mount'));
  assert.equal(hashes.get('mount_checked'),receipt.hashes.document);
  assert.equal(hashes.get('host'),hash(file('origin/dist/dom-checked.mjs')));
  for (const role of ['dispatch','change','set_all','submit','click','keyboard','hash','double_click',
    'title','listeners','restore','storage_certificate','drain','closure']) assert(hashes.has(role));
  return {proof:hash(file('report.json')),document:receipt.hashes.document,declarations:receipt.declarations};
}

export async function checkDispatch(work,out,{original:{legacy,candidate}}) {
  const staged=join(out,'original');
  const input=join(work,'inputs/original');
  const build=join(out,'app');
  const copy=(src,dest) => {
    const target=join(staged,dest);
    mkdirSync(dirname(target),{recursive:true});
    copyFileSync(src,target);
    assert.equal(hash(src),hash(target));
  };
  for(const name of ['source-revision','todo-dom.llbc','dom-bindings.json','dist/todo-entry.mjs',
    'dist/dom-checked.mjs','source/tools/dom_listener_lifetime_checks.mjs','source/browser/todo/test.html',
    'source/browser/todo/index.html','source/browser/todo/app.css']) copy(join(input,name),name);
  copy(legacy,'dist/todo-dom-legacy.mjs');
  copy(join(work,'inputs/scalar.mjs'),'dist/scalar.mjs');
  const output='todo-shared-aeneas/';
  const proof=[];
  for (const [generation,phase,dir] of [['first','first','candidate'],['repeat','second','repeat']]) {
    const [js,types]=pair(join(out,dir,'original.mjs'));
    copy(js,output+generation+'/todo-dom.mjs');
    copy(types,output+generation+'/todo-dom.d.mts');
    proof.push(hash(join(out,'evidence/original-'+phase+'/report.json')));
  }
  save(join(staged,output,'roots.json'),{frontend:'aeneas',exports:['mount','on_event','unmount'],proof});
  await stageSharedTodo(root,staged,build,'aeneas');
  for(const [i,ext] of ['mjs','d.mts'].entries()) assert.equal(hash(pair(candidate)[i]),hash(join(build,'dist/todo-dom.'+ext)));
  const types=join(out,'api');
  mkdirSync(types);
  copyFileSync(join(root,'tools/fixtures/aeneas-todomvc/public-api.mts'),join(types,'public-api.mts'));
  copyFileSync(pair(legacy)[1],join(types,'legacy.d.mts'));
  copyFileSync(pair(candidate)[1],join(types,'candidate.d.mts'));
  copyFileSync(join(work,'equivalence/original/shared/dist/todo-dom.d.mts'),join(types,'llbc.d.mts'));
  success(run(process.execPath,[join(root,'node_modules/typescript/bin/tsc'),'--noEmit','--strict',
    '--target','es2024','--module','NodeNext',join(types,'public-api.mts')]),'dispatcher API');
  return {outputs:artifacts(candidate),proof,browser:hash(join(build,'build.json'))};
}
