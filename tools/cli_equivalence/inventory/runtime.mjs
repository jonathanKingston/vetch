// Generate small inhabited inputs from the frozen reference declarations.
// Only source cohorts with published Rust and constant fingerprints enter.
import assert from 'node:assert/strict';
import {copyFileSync,mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import ts from 'typescript-legacy-parser';
import {example} from './examples.mjs';
import {artifacts,Contracts,load,moduleAt,read,save} from '../../cli_parity/checks.mjs';
import {observe} from '../module_link/vectors.mjs';

const [dir,scalar]=process.argv.slice(2).map(x=>resolve(x));
const dest=join(dir,'runtime');
mkdirSync(dest);
const report=load(join(dir,'report.json'));
const types=new Contracts(dest);

const summary={commands:0,calls:0,panics:0,divergent:[]};
for(const [id,row] of Object.entries(report.cases)) {
  if(!id.startsWith('audit/')) continue;
  const [,slug,mode]=id.split('/');
  const root=join(dir,'audit-'+slug);
  copyFileSync(scalar,join(root,'scalar.mjs'));
  const [a,b]=['oracle','candidate'].map(side=>join(root,mode+'-'+side+'.mjs'));
  for(const [file,art] of [[a,row.reference],[b,row.candidate]])
    assert.deepEqual(artifacts(file).map(x=>x.sha256),[art.js,art.ts]);
  const file=a.slice(0,-4)+'.d.mts';
  const dts=ts.createSourceFile(file,read(file),ts.ScriptTarget.Latest,true);
  const declarations=dts.statements.filter(ts.isFunctionDeclaration);
  const names=declarations.map(d=>d.name.text);
  assert(names.length);
  types.compare(await types.surface(a,names),await types.surface(b,names),
    Object.fromEntries(names.map(n=>[n,n])));
  const before=await moduleAt(a),after=await moduleAt(b);
  for(const decl of declarations) {
    const name=decl.name.text;
    if(slug==='loop_fixture'&&name==='endless') {
      summary.divergent.push(id);
      continue; // Explicit infinite loop. Neither a timeout nor a passing observation.
    }
    for(let seed=0;seed<6;seed++) {
      const args=decl.parameters.map((p,i)=>example(p.type,seed+i));
      const want=observe(before[name],args);
      if(want.failure) {
        assert.deepEqual(want.failure,['Error','Rust panic'],id+' '+name);
        summary.panics++;
      }
      assert.deepEqual(observe(after[name],args),want,id+' '+name+' seed '+seed);
      summary.calls++;
    }
  }
  summary.commands++;
}
assert.deepEqual(summary,{commands:512,calls:4728,panics:288,divergent:[
  'audit/loop_fixture/module.bare','audit/loop_fixture/module.owned',
  'audit/loop_fixture/endless.bare','audit/loop_fixture/endless.owned',
]});
types.check();
save(join(dest,'results.json'),summary);
console.log('LLBC fixture audit',summary);
