import assert from 'node:assert/strict';
import {mkdirSync,mkdtempSync,rmSync,realpathSync,writeFileSync} from 'node:fs';
import {basename,dirname,join,resolve} from 'node:path';
import {tmpdir} from 'node:os';
import test from 'node:test';
import {bindInputs, requireInputs} from './scanner_unit_freshness.mjs';
import {typescriptInputs} from './typescript_inputs.mjs';

const platform='@typescript/typescript-'+process.platform+'-'+process.arch;
const suffix=process.platform==='win32'?'tsc.exe':'tsc';
const commonLibraries=['lib.d.ts','lib.dom.d.ts','lib.es2024.full.d.ts'];

test('installed TypeScript launcher, exact driver, and standard libraries are bound',()=>{
  const compiler=resolve('node_modules/typescript/bin/tsc');
  const files=typescriptInputs(compiler);
  assert(files.includes(compiler));
  assert(files.some(f=>basename(f)==='lib.esnext.d.ts'));
  if (files.some(f=>f.endsWith('lib/getExePath.js'))) {
    assert(files.some(f=>f.endsWith(join(platform,'lib',suffix))));
  } else {
    assert(files.some(f=>f.endsWith('lib/_tsc.js')));
  }
});

test('native launcher and binary must both remain present and match receipt',t=>{
  const folder=mkdtempSync(join(tmpdir(),'ts-native-inputs-'));
  t.after(()=>rmSync(folder,{recursive:true,force:true}));
  const root=join(folder,'node_modules','typescript');
  const native=join(folder,'node_modules',platform);
  const add=(base,name,text='fixture\n')=>{
    const file=join(base,name);mkdirSync(dirname(file),{recursive:true});writeFileSync(file,text);return file;
  };
  const version='7.0.2';
  add(root,'package.json',JSON.stringify({
    name:'typescript',version,bin:{tsc:'./bin/tsc'},
    imports:{'#getExePath':'./lib/getExePath.js'},optionalDependencies:{[platform]:version},
  }));
  add(native,'package.json',JSON.stringify({name:platform,version}));
  const launcher=add(root,'bin/tsc');
  add(root,'lib/tsc.js');
  add(root,'lib/getExePath.js');
  for (const name of commonLibraries) add(native,'lib/'+name);
  const driver=add(native,'lib/'+suffix);
  const inputs=typescriptInputs(launcher);
  assert(inputs.includes(realpathSync(driver)));
  const bound=bindInputs(inputs);
  add(native,'lib/'+suffix,'changed native compiler');
  assert.throws(()=>requireInputs(bound),/scanner input changed/);
  rmSync(driver);
  assert.throws(()=>typescriptInputs(launcher),/ENOENT/);
  add(native,'lib/'+suffix);
  rmSync(join(root,'lib/getExePath.js'));
  assert.throws(()=>typescriptInputs(launcher),/ENOENT/);
});

test('legacy compiler needs its separate JS implementation and declaration files',t=>{
  const folder=mkdtempSync(join(tmpdir(),'ts-legacy-inputs-'));
  t.after(()=>rmSync(folder,{recursive:true,force:true}));
  const root=join(folder,'typescript');
  const add=(name,text='fixture\n')=>{
    const file=join(root,name);mkdirSync(dirname(file),{recursive:true});writeFileSync(file,text);return file;
  };
  add('package.json',JSON.stringify({name:'typescript',version:'5.8.3',bin:{tsc:'./bin/tsc'}}));
  const launcher=add('bin/tsc');
  add('lib/tsc.js');
  const driver=add('lib/_tsc.js');
  for (const name of commonLibraries) add('lib/'+name);
  assert(typescriptInputs(launcher).includes(realpathSync(driver)));
  rmSync(join(root,'lib/lib.es2024.full.d.ts'));
  assert.throws(()=>typescriptInputs(launcher),/missing TypeScript library/);
});
