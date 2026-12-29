// Exact installed typechecker inputs used by the scanner validation receipts.
import assert from 'node:assert/strict';
import {createRequire} from 'node:module';
import {readFileSync,readdirSync,realpathSync,statSync} from 'node:fs';
import {dirname,join} from 'node:path';

const json = file => JSON.parse(readFileSync(file,'utf8'));

export function typescriptInputs(tsc) {
  const launcher = realpathSync(tsc);
  const root = dirname(dirname(launcher));
  const packageFile = join(root,'package.json');
  const pkg = json(packageFile);
  assert.equal(pkg.name,'typescript');
  assert(['bin/tsc','./bin/tsc'].includes(pkg.bin.tsc));
  assert.equal(launcher,join(root,'bin/tsc'));
  const major = Number(pkg.version.split('.')[0]);
  const inputs = [tsc,launcher,packageFile,join(root,'lib/tsc.js')];
  let libs = join(root,'lib');
  if (major===5) {
    inputs.push(join(root,'lib/_tsc.js'));
  } else if (major===7) {
    // 7.0 reaches the platform lookup through the '#getExePath' import map;
    // 7.1 imports './getExePath.js' from lib/tsc.js directly.
    if (pkg.imports?.['#getExePath']!==undefined) {
      assert.equal(pkg.imports['#getExePath'],'./lib/getExePath.js');
    } else {
      assert.match(readFileSync(join(root,'lib/tsc.js'),'utf8'),/from "\.\/getExePath\.js";/);
    }
    inputs.push(join(root,'lib/getExePath.js'));
    const platform = '@typescript/typescript-'+process.platform+'-'+process.arch;
    const platformFile = createRequire(launcher).resolve(platform+'/package.json');
    const installed = json(platformFile);
    assert.equal(installed.name,platform);
    assert.equal(installed.version,pkg.version);
    assert.equal(pkg.optionalDependencies[platform],pkg.version);
    libs = join(dirname(platformFile),'lib');
    inputs.push(platformFile,join(libs,process.platform==='win32'?'tsc.exe':'tsc'));
  } else {
    throw Error('unreviewed TypeScript input layout: '+pkg.version);
  }
  const declarations = readdirSync(libs).filter(n=>/^lib(?:\.[\w.]+)?\.d\.ts$/.test(n)).sort();
  for (const required of ['lib.d.ts','lib.dom.d.ts','lib.es2024.full.d.ts']) {
    assert(declarations.includes(required),'missing TypeScript library '+required);
  }
  inputs.push(...declarations.map(n=>join(libs,n)));
  for (const file of new Set(inputs)) {
    const stat = statSync(file);
    assert(stat.isFile()&&stat.size>0,'invalid TypeScript input '+file);
  }
  return [...new Set(inputs)].sort();
}
