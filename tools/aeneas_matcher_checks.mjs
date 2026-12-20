// Focused helper/model admission units, not Rust/JS source preservation.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {existsSync,mkdirSync,mkdtempSync,readFileSync,rmSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {createHash} from 'node:crypto';
import {requireLeanSuccess} from './lean_rejection.mjs';
const [stage,root]=process.argv.slice(2);assert(stage&&root,'usage: aeneas_matcher_checks.mjs STAGE ROOT');
mkdirSync(stage,{recursive:true});const out=mkdtempSync(join(stage,'matcher-checks-'));
const flags=['-j1','-M4096','-DElab.async=false','-DwarningAsError=true'];
const report={scope:'Focused Meta admission, signed pattern conversion and wrapper lemmas',complete:false,flags,checks:[]};
const hash=file=>createHash('sha256').update(readFileSync(file)).digest('hex');
const save=()=>writeFileSync(join(out,'report.json'),JSON.stringify(report,null,2)+'\n');save();
for(const [name,marker]of[['AeneasScalarMatcher',"'AeneasScalar.u8_cases'"],['AeneasScalarMatcherChecks','AENEAS FIXED MATCHER ADMISSION UNITS COMPLETE']]){
 const source=join(root,'proof',name+'.lean'),olean=join(stage,name+'.olean');
 for(const suffix of['','.private','.server'])rmSync(olean+suffix,{force:true});
 const args=[...flags,'--root='+join(root,'proof'),'-o',olean,source];
 const result=spawnSync('lean',args,{cwd:root,env:{...process.env,LEAN_PATH:stage+':'+process.env.LEAN_PATH},encoding:'utf8',maxBuffer:64*1024*1024});
 writeFileSync(join(out,name+'.stdout'),result.stdout??'');writeFileSync(join(out,name+'.stderr'),result.stderr??'');
 const row={name,args,status:result.status,signal:result.signal,error:result.error?.message??null,sourceSha256:hash(source),stdoutSha256:hash(join(out,name+'.stdout')),stderrSha256:hash(join(out,name+'.stderr'))};report.checks.push(row);save();
 requireLeanSuccess(result,name,marker);assert(existsSync(olean),name+': fresh olean missing');
 if(name==='AeneasScalarMatcher'){
  for (const name of ["'AeneasScalar.u8_cases'", "'AeneasScalar.i32_cases'",
      "'AeneasScalarMatcher.signedValue32_bounds'", "'AeneasScalarMatcher.signedValue32_eq'"]) {
   const lines=result.stdout.split('\n').filter(line=>line.startsWith(name));
   assert.equal(lines.length,1,'wrapper lemma ledger must occur exactly once');
   const suffix=lines[0].slice(name.length);
   const match=suffix.match(/^ depends on axioms: \[(.*)\]$/);
   assert(match||suffix===' does not depend on any axioms','wrapper lemma ledger malformed');
   if(match)for(const axiom of match[1].split(',').map(x=>x.trim()).filter(Boolean))
    assert(['propext','Classical.choice','Quot.sound'].includes(axiom),'unexpected wrapper lemma axiom');
  }
 }
 row.outputs=Object.fromEntries(['','.private','.server'].filter(suffix=>existsSync(olean+suffix)).map(suffix=>[name+'.olean'+suffix,hash(olean+suffix)]));save();
}
report.complete=true;save();console.log('AENEAS MATCHER CHECKS COMPLETE '+out);
