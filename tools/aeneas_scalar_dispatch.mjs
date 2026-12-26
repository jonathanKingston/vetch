// The Aeneas result describes the returned state. Only an independent
// check of the original Rust body can grant the external write.
import { llbcDecls } from './llbc.mjs';
import {createHash} from 'node:crypto';
import {names,expected,check} from './aeneas_scalar_dispatch_cases.mjs';
import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {target64} from './aeneas_target64_fixture.mjs';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireEnumCompletion, requireEnumResultConversion} from './aeneas_enum_checks.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';

assert.equal(process.argv.length, 7);
const [stage,bundle,bin,out,runtime] = process.argv.slice(2).map(v=>resolve(v));
const file = name => join(out,name);
mkdirSync(out);
const f = functionalFixture({root,stage,bundle,out,lean:'lean',integrated:true});
const rust = join(root,'tools/llbc_dispatch_prefix_fixture.rs');
const ns = 'AuditSource', roots = [ns+'.receive'];
f.receipt.extraction = f.extract('Dispatch',ns,rust,false,'llbc_dispatch_prefix_fixture');
const {artifacts, header, flags, llbc} = target64(f,file,'Dispatch');
for (const [label,policy,error] of [
  ['ordinary',[], 'unsupported functional type: Aeneas.Std.core.result.Result AuditSource.Choice Unit'],
  ['observer',['--enum-results'], 'expected scalar observers of internal enum Results'],
]) {
  const result=f.invoke(label,'lean',f.exportArgs('Dispatch',roots,label,policy));
  f.refused(result,error,'uncaught exception: ',label,['.json','.lean']);
}
const roles=['--private-product-results','--private-enum-parameters','--private-enum-result','--private-enum-match'];
f.run('export','lean',f.exportArgs('Dispatch',roots,'unit',[...flags,...roles]));
const doc=file('unit.json'), proof=read(file('unit.lean'));
const unit=load(doc).private_aeneas_result;
assert.deepEqual(unit.source_target,header);
assert.deepEqual(unit.functions.map(d=>d.name),[...roots,ns+'.Pulse.wrap',
  ns+'.Choice.Insts.CoreConvertTryFromU32Tuple.try_from',ns+'.save']);
requireEnumResultConversion(unit.functions[2],[2,8,13]);
const kernel=(label,path)=>f.invoke(label,'lean',[...f.kernel,path]);
function complete(label,path,source,document,mode) {
  const result=kernel(label,path);
  requireEnumCompletion(result,source,document,label,mode);
  const ledger=[...result.stdout.matchAll(/^'AeneasCallsArtifact\.(enum_(?:result_)?match\d+)' /gm)];
  assert.deepEqual(ledger.map(x=>x[1]),['enum_result_match0','enum_match0']);
  for (const [,axioms] of result.stdout.matchAll(/depends on axioms: \[([^\]]*)\]/g))
    assert(axioms.split(', ').every(n=>['propext','Classical.choice','Quot.sound'].includes(n)));
}
complete('positive',file('unit.lean'),proof,unit,'whole');

// Each forged program has internally consistent encoding witnesses.
// Check the false source equation and stale bytes independently.
for (const [i,term,other,from,to] of [
  [0,'(.literal ⟨0, by decide⟩)','(.literal ⟨1, by decide⟩)','["literal",0]','["literal",1]'],
  [2,'.enumLiteral 0 ⟨13,','.enumLiteral 0 ⟨8,','["enum_literal",0,13]','["enum_literal",0,8]'],
]) {
  const dir=file('altered-'+i);
  mkdirSync(dir);
  const bytes=read(doc);
  assert.equal(bytes.split(from).length,2);
  const changed=save(join(dir,'unit.json'),bytes.replace(from,to));
  const forged=mutateProgramCertificate(proof,i,term,other,from,to);
  const coherent=withoutSourceProofs(forged);
  complete('coherent-'+i,save(join(dir,'Coherent.lean'),coherent),coherent,load(changed).private_aeneas_result,'callee-only');
  for (const [id,text,claim] of [['Forged',forged,'source_eq'+i],['Stale',proof,'json_matches']]) {
    const path=save(join(dir,id+'.lean'),text);
    falseClaim(kernel(id+i,path),id+i,path,claim);
  }
}
const target={roots,exports:[{name:'receive',function:0}],boundary:'checked_rust_scalars'};
const spec=save(file('selection.json'),{...target,source_artifacts:artifacts});
const mode='--live-scalar-dispatch',emit=join(bin,'scalar-unit-emit');
const js=file('aeneas.mjs');
for(const dest of [js,file('repeat.mjs')]) {
  absent(pair(dest));
  f.run('emit-'+dest.split('/').at(-1),emit,['aeneas',doc,spec,dest,mode]);
}
matchPair(js,file('repeat.mjs'));
const policy=save(file('empty.json'),{imports:{},host_signatures:{}});
const original=save(file('llbc.json'),{...target,roots:names});
const direct=file('direct.mjs');
absent(pair(direct));
f.run('direct',emit,['llbc',llbc,original,direct,'--host-bindings',policy,'--wire-views','--external-views']);
matchPair(js,direct);

const privateError='Aeneas scalar JSON: unknown field `private_aeneas_result`, expected one of `version`, `functions`, `records`, `enums`, `hosts`, `source_target` at line 1 column 24';
for (const [id,opts,error] of [
  ['unflagged',[],privateError],
  ['ordinary-update',['--live-record-updates'],privateError],
  ['pair',['--live-pair-updates'],'expected an exact single-field state pair'],
  ['projection',['--owned-projections'],'expected each named projection at its original text boundary'],
]) {
  const dest=file(id+'.mjs');
  absent(pair(dest));
  refusal(f.invoke(id,emit,['aeneas',doc,spec,dest,...opts]),id,'scalar unit refused: '+error,pair(dest));
}
const bad='expected a closed functional dispatch with one word write per tag';
const source='scalar dispatch requires the original local receiver and event';
const mismatch='functional dispatch disagrees with the original Rust write';
const stale='Aeneas source artifact byte binding mismatch';
const wrongExport='expected the original scalar dispatch export';
const reject=[
  ['private-alias',(_,m)=>m.exports[0].name='helper',wrongExport],
  ['wrong-index',(_,m)=>m.exports[0].function=1,wrongExport],
  ['wrong-boundary',(_,m)=>m.boundary='checked_rust_text',wrongExport],
  ['changed-lean',(_,m)=>m.source_artifacts.lean_module+=' ',stale],
  ['changed-llbc',(_,m)=>m.source_artifacts.llbc+=' ',stale],
  ['stale-hash',d=>d.source_target.llbc_sha256='0'.repeat(64),stale],
  ['no-artifacts',(_,m)=>delete m.source_artifacts,'pointer-aware Aeneas requires source_artifacts'],
  ['event-layout',d=>d.records[1].fields[0].name='different',source],
  ['receiver-layout',d=>d.records[0].fields[0].ty='bool',source],
  ['enum-name',d=>d.enums[0].name='AuditSource.Foreign',source],
  ['enum-order',d=>d.enums[0].discriminants.reverse(),source],
  ['constructor-name',d=>d.functions[1].name='AuditSource.Pulse.other',source],
  ['constructor-arg',d=>d.functions[0].body[2][2][0]=['param',1],bad],
  ['wrong-selector',d=>d.functions[0].body[3][2][2][0]=['param',2],bad],
  ['changed-miss',d=>d.functions[0].body[3][3][5]=['ret',['local',0]],bad],
  ['changed-conversion',d=>d.functions[2].body[2][1][2][2]=8,bad],
  ['wrong-branch',d=>d.functions[0].body[3][3][4][3].reverse(),bad],
  ['changed-literal',d=>d.functions[0].body[3][3][4][3][1][1][1][2][0][1]=1,mismatch],
  ['delegated-input',d=>d.functions[0].body[3][3][4][3][0][1][2].reverse(),mismatch],
  ['helper-write',d=>d.functions[3].body[1][2][0]=['literal',9],bad],
  ['unused-helper',d=>d.functions.push({...d.functions[3],name:'AuditSource.unused'}),bad],
  ['duplicate-helper',d=>d.functions.push(d.functions[3]),bad],
];
// Rebind both the hash and the length so the original Rust sites must
// actually be checked, independently of the functional byte proofs.
function rustEdit(change) {
  return (d,m) => {
    const original=JSON.parse(m.source_artifacts.llbc);
    const body=name=>llbcDecls(original.translated.fun_decls).find(fn=>fn?.item_meta.name.Untagged.elem.Ident?.[0]===name)
      .body.Structured.body.statements.map(s=>s.kind);
    const [call,clear,copy]=body('receive')[16].Switch.branches.map(b=>b.statements.map(s=>s.kind));
    change({call,clear,copy,helper:body('save')});
    const text=JSON.stringify(original);
    m.source_artifacts.llbc=text;
    d.source_target.llbc_sha256=createHash('sha256').update(text).digest('hex');
    d.source_target.llbc_bytes=Buffer.byteLength(text);
  };
}
reject.push(
  ['source-literal',rustEdit(({clear})=>clear[0].Assign[1].Use[0].Const.Untagged.kind.Integer.Unsigned[1]='4294967295'),mismatch],
  ['source-loan',rustEdit(({call})=>call[4].Assign[1].Ref.kind='Mut'),
    'direct event arm requires its original scoped App and Event arguments'],
  ['source-cleanup',rustEdit(({helper})=>helper[6].StorageDead=1),
    'scalar dispatch requires one checked field write per successful arm'],
  ['source-stale',rustEdit(({copy})=>copy[4].StorageDead=4),
    'scalar dispatch requires one checked field write per successful arm'],
);
for (const [label,alter,error] of reject) {
  const d=load(doc),m=load(spec);
  alter(d.private_aeneas_result,m);
  const js=file(label+'.mjs');
  absent(pair(js));
  const args=['aeneas',save(file(label+'-unit.json'),d),save(file(label+'-spec.json'),m),js,mode];
  refusal(f.invoke(label,emit,args),label,'scalar unit refused: '+error,pair(js));
}

const bindings=save(file('bindings.json'),{owned_collections:true});
copyFileSync(runtime,file('scalar.mjs'));
assert.equal(hash(file('scalar.mjs')),hash(runtime));
const legacy=file('legacy.mjs');
f.run('legacy',legacyReference(bin),[llbc,legacy,bindings]);
const native=file('native');
f.run('rustc','rustc',['--edition=2024','-C','overflow-checks=on',
  join(root,'tools/cli_equivalence/dispatch_native.rs'),'-o',native]);
const rows=f.run('rows',native,[]);
for (const path of [legacy,direct,js]) assert.deepEqual(check(await moduleAt(path),rows),expected);
f.receipt.result=expected;
f.receipt.refusals={export:2,private:4,dispatch:reject.length};
f.receipt.hashes=Object.fromEntries(['Dispatch.llbc','Dispatch.lean','unit.json','unit.lean',
  'selection.json','empty.json','llbc.json','bindings.json','rows.stdout','scalar.mjs',
  'direct.mjs','direct.d.mts','legacy.mjs','legacy.d.mts','aeneas.mjs','aeneas.d.mts'].map(n=>[n,hash(file(n))]));
f.receipt.complete=true;
f.save();
console.log('Aeneas scalar dispatch',expected,f.receipt.refusals);
