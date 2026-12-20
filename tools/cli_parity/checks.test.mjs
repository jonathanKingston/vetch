import assert from 'node:assert/strict';
import {mkdtempSync, rmSync, symlinkSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import test from 'node:test';
import ts from 'typescript-legacy-parser';
import {Contracts, matchPair, pair, refusal, save} from './checks.mjs';

function scratch(t) {
  const dir = mkdtempSync(join(tmpdir(),'cli-parity-'));
  t.after(()=>rmSync(dir,{recursive:true,force:true}));
  return name=>join(dir,name);
}

test('the compatibility parser retains legacy syntax diagnostics and import inspection',()=>{
  const declaration = 'export function default(): void; export function class(): void;';
  const tree = ts.createSourceFile('legacy.d.mts',declaration,ts.ScriptTarget.ES2024);
  assert.deepEqual(tree.parseDiagnostics.filter(d=>d.code===1359)
    .map(d=>declaration.slice(d.start,d.start+d.length)),['default','class']);
  const js = "import {add} from './scalar-add.mjs'; export {add};";
  const module = ts.createSourceFile('legacy.mjs',js,ts.ScriptTarget.ES2024);
  assert.deepEqual(module.parseDiagnostics,[]);
  assert.deepEqual(module.statements.filter(ts.isImportDeclaration)
    .map(s=>s.moduleSpecifier.text),['./scalar-add.mjs']);
});

test('refusal needs the exact diagnostic, normal exit and both paths absent',t=>{
  const path = scratch(t);
  const expected = 'LLBC emission failed: unsupported shared output profile';
  const result = {stdout:'',stderr:expected+'\n',signal:null,status:1};
  const files = pair(path('module.mjs'));
  const check = changes=>refusal({...result,...changes},'fixture',expected,files);
  check({});
  for (const changes of [{status:0},{status:2},{signal:'SIGKILL'},{error:new Error('spawn')},
      {stderr:'wrong reason'},{stdout:'noise'},{stderr:result.stderr+'out of memory\n'}]) {
    assert.throws(()=>check(changes));
  }
  const oom = expected+' out of memory';
  assert.throws(()=>refusal({...result,stderr:oom+'\n'},'oom',oom,files),/resource failure/);
  save(files[1],'');
  assert.throws(()=>check({}));
  symlinkSync(path('missing'),files[0]);
  assert.throws(()=>refusal(result,'dangling link',expected,[files[0]]));
});

test('a changed JS module or declaration invalidates exact-byte evidence',t=>{
  const path = scratch(t);
  const emit = (name,js,types)=>{
    const file = path(name+'.mjs');
    save(file,js);
    save(pair(file)[1],types);
    return file;
  };
  const expected = emit('expected','module','types');
  matchPair(emit('same','module','types'),expected);
  assert.throws(()=>matchPair(emit('fallback','old','types'),expected));
  assert.throws(()=>matchPair(emit('different','module','types\n'),expected));
  assert.throws(()=>matchPair(emit('empty','module',''),expected));
});

test('strict comparisons catch each variance direction, any, hidden and partial exports',async t=>{
  const path = scratch(t);
  const contracts = new Contracts(path('.'));
  const api = (name,param,extra='')=>{
    const js = save(path(name+'.mjs'),'export function f(x) { return x; }');
    save(pair(js)[1],'export function f(x: '+param+'): number;'+extra);
    return contracts.surface(js,['f']);
  };
  const expected = await api('expected','number');
  contracts.compare(expected,await api('narrow','1'),{f:'f'});
  contracts.compare(expected,await api('wide','number | string'),{f:'f'});
  await api('any','any');
  await api('hidden','number','export const extra: number;');
  await assert.rejects(contracts.surface(save(path('empty.mjs'),'export {};'),['f']));
  // A failed compiler process or missing TypeScript is never a negative control.
  assert.throws(()=>contracts.check(),error=>{
    const lines = [...error.message.matchAll(/contracts\.mts\((\d+),\d+\): error TS2344:/g)];
    const labels = lines.map(m=>contracts.lines[Number(m[1])-1].match(/^type ([a-zA-Z]+)/)[1]);
    assert.deepEqual(labels,['Forward','Reverse','Args','KeysM']);
    return true;
  });
});
