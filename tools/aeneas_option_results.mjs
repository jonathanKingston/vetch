// Check Rust Result as data separately from the outer Aeneas evaluation.
import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {copyFileSync,mkdirSync,renameSync} from 'node:fs';
import {bindBorrowedText} from './aeneas_borrowed_text_externals.mjs';
import {join,resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {suites,checkInputs,nativeCases} from './aeneas_result_input_checks.mjs';
import {names as optionNames,checkOptionResults} from './aeneas_option_result_checks.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {falseClaim,mutateProgramCertificate,withoutSourceProofs} from './aeneas_certificate.mjs';
import {replaceUnique} from './record_rejection_checks.mjs';
import {absent,Contracts,hash,load,matchPair,moduleAt,pair,read,refusal,root,run,save,success} from './cli_parity/checks.mjs';

const [bundle,bin,out]=process.argv.slice(2).map(s=>resolve(s));
const suite=process.argv[5]??'option_results';
const option=suite==='option_results',text=suite==='text_result_flow';
assert(option||Object.hasOwn(suites,suite));
assert.equal(process.argv.length,option?5:6);
const names=option?optionNames:suites[suite];
const envelope=text?'live_aeneas_text_result':option?'live_aeneas_option_result':'live_aeneas_result_input';
mkdirSync(out);
const file=name=>join(out,name);
// The original checked addition imports the same verified helper as the other record fixtures.
if(suite==='unit_results')copyFileSync(file('../scalar.mjs'),file('scalar.mjs'));
const source='tools/cli_equivalence/'+suite+'.rs',mode=text?'--text-results':option?'--option-results':'--result-inputs';
const rust={RUSTUP_TOOLCHAIN:read(join(root,'rust-toolchain.toml')).match(/channel = "([^"]+)"/)[1]};
const opts=['--edition=2024','-C','overflow-checks=on'];
const kernel=['-j1','-M4096','-DElab.async=false','-DwarningAsError=true','--root='+out];
const env={LEAN_PATH:out+':'+process.env.LEAN_PATH};
const llbc=file('Options.llbc'),lean=file('Options.lean');
success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',
  '--dest-file='+llbc,'--','--crate-type=lib','--out-dir='+out,...opts,source],rust),'Result Charon');
success(run(join(bundle,'aeneas'),['-backend','lean',llbc,'-dest',out,'-namespace','Optional'],rust),'Result Aeneas');
if(text){
  const raw=file('Pristine.lean');
  renameSync(lean,raw);
  const bound=bindBorrowedText(read(raw));
  assert.notEqual(bound,read(raw));
  assert.equal(bound.split(':= AeneasBorrowedText.toOwned').length,2);
  assert.doesNotMatch(bound,/^\s*axiom\b/m);
  save(lean,bound);
}
success(run('lean',[...kernel,'-o',file('Options.olean'),lean],env),'Result source');
const width=save(file('Width.lean'),'def main : IO Unit := IO.println System.Platform.numBits\n');
const bits=Number(success(run('lean',[...kernel,'--run',width],env),'target width').trim());
const t=load(llbc).translated.target_information;
assert.equal(bits,64);
assert.equal(t.length,1);
assert.equal(t[0].value.target_pointer_size,8);
const header={version:1,module_name:'Options',target_key:t[0].key,pointer_bytes:8,lean_pointer_bits:bits,
  llbc_sha256:hash(llbc),llbc_bytes:Buffer.byteLength(read(llbc)),lean_sha256:hash(lean),lean_bytes:Buffer.byteLength(read(lean))};
const target=save(file('header.json'),header);
const roots=names.map(n=>'Optional.'+n);
const request=(key,flags)=>['Options',roots.join(','),file(key+'.json'),file(key+'.lean'),key+'.json',
  '--closed-calls','--source-target64',target,llbc,lean,...flags];
const requests=text?[
  ['Options',roots.join(','),file('Plain.json'),file('Plain.lean'),'Plain.json','--closed-calls','--borrowed-text'],
  request('Artifact',['--borrowed-text',mode]),
]:[request('Plain',[]),request('Artifact',[mode])];
const outcomes=file('outcomes.json');
success(run('lean',['-j1','-DwarningAsError=true','--run','proof/RunAeneasScalar.lean','--batch','Options',
  save(file('batch.json'),requests),outcomes],env),'Result exports');
assert.deepEqual(load(outcomes),[
  {exit_code:1,error:text?
    'unsupported functional type: Aeneas.Std.core.result.Result String Aeneas.Std.U32':
    suite==='unit_results'?
    'unsupported functional type: Aeneas.Std.core.result.Result Unit Aeneas.Std.U32':
    suite==='result_records'?
    'unsupported functional type: Aeneas.Std.core.result.Result Optional.Point Bool':
    suite==='signed_results'?
    'unsupported or erased nominal functional type: Aeneas.Std.I32':
    // Ordinary extraction now understands scalar Result helpers. An input
    // parameter still requires the separate, source-bound live decoder.
    option?'Aeneas option parameters are outside current admission':
    'Aeneas result parameters are outside current admission'},
  {exit_code:0,error:''},
]);
absent([file('Plain.json'),file('Plain.lean')]);
const cert=file('Artifact.lean'),doc=file('Artifact.json'),unit=load(doc)[envelope];
assert.deepEqual(unit.source_target,header);
assert.deepEqual(unit.functions.map(f=>f.name),roots);
const proof=p=>run('lean',[...kernel,p],env);
function checkProof(p,scope='whole'){
  const result=proof(p);
  if(result.status!==0)success(result,p);
  const log=requireClosedCompletion(result,read(p),p,names.length,scope);
  for(const [,axioms] of log.matchAll(/depends on axioms: \[([^\]]*)\]/g))
    assert(axioms.split(',').every(a=>['propext','Classical.choice','Quot.sound'].includes(a.trim())),p);
  if(suite==='result_records'){
    const ledgers=[...log.matchAll(/^'AeneasCallsArtifact\.(decodeResultPayload\d+_(?:roundtrip|sound))' /gm)].map(m=>m[1]);
    assert.deepEqual(ledgers,['decodeResultPayload0_roundtrip','decodeResultPayload0_sound',
      'decodeResultPayload1_roundtrip','decodeResultPayload1_sound']);
  }
  save(p+'.log',log);
}
checkProof(cert);
const selection={roots,exports:names.map((name,i)=>({name,function:i})),boundary:text?'checked_rust_text':option?'checked_rust_options':'checked_rust_scalars',
  source_artifacts:{module_name:'Options',llbc:read(llbc),lean_module:read(lean)}};
const spec=save(file('aeneas.json'),selection);
const emit=(input,manifest,path,flags=[mode])=>run(join(bin,'scalar-unit-emit'),['aeneas',input,manifest,path,...flags],{PATH:''});
const js=file('aeneas.mjs'),again=file('repeat.mjs');
for(const dest of [js,again]){
  absent(pair(dest));
  success(emit(doc,spec,dest),'Aeneas Result fixture');
}
matchPair(js,again);
const bindings=save(file('bindings.json'),{owned_collections:true,export_only:names});
const legacy=file('legacy.mjs');
success(run(legacyReference(bin),[llbc,legacy,bindings],{PATH:''}),'legacy Result fixture');
const contracts=new Contracts(out);
contracts.compare(await contracts.surface(legacy,names),await contracts.surface(js,names),
  Object.fromEntries(names.map(n=>[n,n])));
contracts.check();
const original=await moduleAt(legacy),api=await moduleAt(js);
const checks=option?checkOptionResults(original,api):checkInputs(suite,original,api);
const native=file('native');
success(run('rustc',[...opts,'--cfg','native_oracle',source,'-o',native],rust),'native compile');
const rows=success(run(native,[]),'native').trim().split('\n').map(s=>JSON.parse(s));
if(option)assert.equal(rows.length,16);
save(file('native.json'),rows);
const observations=option?rows.length*6:nativeCases(suite,original,rows);
if(!option)assert.equal(nativeCases(suite,api,rows),observations);
else for(const impl of [original,api])for(const [x,b,...expected] of rows){
  assert.deepEqual([impl.wrap({value:x}),impl.wrap(null),impl.reject({value:b},x),impl.reject(null,x),
    impl.presence({value:x}),impl.presence(null)],expected);
}
const report={source:hash(source),revision:success(run('git',['rev-parse','HEAD']),'revision').trim(),
  inputs:{},native:observations,refused:['plain'],checks};
// Prove altered bytes with the same source signature before checking
// that only the original source theorem (then the stale bytes) fails.
const [index,from,to,old,next]=option?
  [0,'.boolean false','.boolean true','["boolean",false]','["boolean",true]']:
  text?[6,'.literal ⟨4, by decide⟩','.literal ⟨5, by decide⟩','["literal",4]','["literal",5]']:
  suite==='result_records'?
    [0,'.literal ⟨0, by decide⟩','.literal ⟨1, by decide⟩','["literal",0]','["literal",1]']:
  suite==='unit_results'?
    [0,'.literal ⟨1, by decide⟩','.literal ⟨2, by decide⟩','["literal",1]','["literal",2]']:
  suite==='signed_results'?
    [0,'.signedLiteral (-1)','.signedLiteral (-2)','["signed_literal",-1]','["signed_literal",-2]']:
  suite==='result_inputs'?
    [0,'.literal ⟨3, by decide⟩','.literal ⟨4, by decide⟩','["literal",3]','["literal",4]']:
    [2,'.local 0','.param 1','["local",0]','["param",1]'];
const changed=mutateProgramCertificate(read(cert),index,from,to,old,next);
const body=JSON.stringify(unit.functions[index].body);
const altered=replaceUnique(body,old,next,'active arm');
mkdirSync(file('changed'));
const forged=save(file('changed/Artifact.json'),replaceUnique(read(doc),body,altered,'changed branch'));
checkProof(save(file('changed/Bytes.lean'),withoutSourceProofs(changed)),'callee-only');
for(const [tag,code,obligation] of [['Source',changed,'source_eq'+index],['Stale',read(cert),'json_matches']]){
  const p=save(file('changed/'+tag+'.lean'),code),result=proof(p);
  save(p+'.log',(result.stdout??'')+(result.stderr??''));
  falseClaim(result,tag,p,obligation);
  report.refused.push(tag);
}

function reject(tag,reason,input,manifest=spec,flags){
  const dest=file(tag+'.mjs');
  absent(pair(dest));
  refusal(emit(input,manifest,dest,flags),tag,'scalar unit refused: '+reason,pair(dest));
  report.refused.push(tag);
}
function change(tag,reason,mutate){
  const u=structuredClone(unit),s=structuredClone(selection);
  mutate(u,s);
  assert.notDeepEqual([u,s],[unit,selection]);
  reject(tag,reason,save(file(tag+'.json'),JSON.stringify({[envelope]:u})),save(file(tag+'-selection.json'),s));
}
const shape=text?'expected a conditional borrowed text Rust Result':option?'expected a scalar Option match returning a Rust Result':'expected a direct scalar Rust Result match';
const mismatch=text?'Aeneas text Result disagrees with the original Rust branches':option?'Aeneas Option match disagrees with the checked Rust projections':
  'Aeneas Result match disagrees with the original Rust branches';
const binding='Aeneas source artifact byte binding mismatch';
// Recompute the LLBC header too, so these cannot stop at the hash check.
function rebound(tag,reason,alter,selected=0){
  change(tag,reason,(u,s)=>{
    const source=JSON.parse(s.source_artifacts.llbc);
    const item=llbcDecls(source.translated.fun_decls).find(d=>d?.item_meta.name.Untagged.elem.Ident?.[0]===names[selected]);
    alter(item,source.translated);
    const bytes=JSON.stringify(source);
    s.source_artifacts.llbc=bytes;
    u.source_target.llbc_bytes=Buffer.byteLength(bytes);
    u.source_target.llbc_sha256=createHash('sha256').update(bytes).digest('hex');
  });
}
rebound('hidden',text?'expected an exact conditional text Result':'expected a unique public monomorphic payload root',d=>d.item_meta.attr_info.public=false);
if(option){
  rebound('disagrees',mismatch,d=>{
    d.body=JSON.parse(replaceUnique(JSON.stringify(d.body),'"Bool":false','"Bool":true','bound Err value'));
  });
  change('wrong-export','invalid Option to Result export',(_,s)=>s.exports[1].function=0);
  reject('ordinary','checked Option inputs require LLBC',doc,spec,[]);
  reject('option-values','expected ordered scalar Option roots',doc,spec,['--option-values']);
  change('wrong-boundary','expected a checked Aeneas Option to Result root',(_,s)=>s.boundary='checked_rust_scalars');
}else if(text){
  const roots='expected ordered text Result roots';
  change('wrong-export',roots,(_,s)=>s.exports[1].function=0);
  change('wrong-boundary',roots,(_,s)=>s.boundary='checked_rust_scalars');
  reject('result-inputs','expected ordered scalar Rust Result roots',doc,spec,['--result-inputs']);
  // Text moves accept source evidence, so a correct text boundary reaches
  // the plain document decoder. It must reject the live Result envelope.
  const wrongEnvelope='Aeneas scalar JSON: unknown field `live_aeneas_text_result`, expected one of `version`, `functions`, `records`, `enums`, `hosts`, `source_target` at line 1 column 26';
  reject('ordinary',wrongEnvelope,doc,spec,[]);
  reject('borrowed',wrongEnvelope,doc,spec,['--text-values']);
  reject('borrowed-boundary','text values require a plain checked text boundary',doc,
    save(file('borrowed-boundary.json'),{...selection,boundary:'checked_rust_scalars'}),['--text-values']);
}else{
  if(suite==='result_inputs')rebound('disagrees',mismatch,d=>{
    d.body=JSON.parse(replaceUnique(JSON.stringify(d.body),'["U32","3"]','["U32","4"]','bound Err fallback'));
  });
  const roots='expected ordered scalar Rust Result roots';
  change('wrong-export',roots,(_,s)=>s.exports[1].function=0);
  change('wrong-boundary',roots,(_,s)=>s.boundary='checked_rust_options');
  reject('option-mode','expected a checked Aeneas Option to Result root',doc,spec,['--option-results']);
  reject('ordinary','Aeneas scalar JSON: unknown field `live_aeneas_result_input`, expected one of `version`, `functions`, `records`, `enums`, `hosts`, `source_target` at line 1 column 27',doc,spec,[]);
}
reject('wrong-err',mismatch,forged);
reject('bare',shape,save(file('bare.json'),unit));
change('unbound','pointer-aware Aeneas requires source_artifacts',(_,s)=>delete s.source_artifacts);
change('stale-lean',binding,(_,s)=>s.source_artifacts.lean_module+=' ');
change('stale-llbc',binding,(_,s)=>s.source_artifacts.llbc+=' ');
change('wrong-width','Aeneas pointer admission requires explicit matching 64-bit source and Lean widths',u=>u.source_target.lean_pointer_bits=32);
change('wrong-root',shape,(_,s)=>s.roots.reverse());
change('extra-body',shape,u=>u.functions.push(u.functions[0]));
if(option){
  change('signed-option',shape,u=>u.functions[0].parameters[0].option='i32');
  change('wrong-arm-type',shape,u=>u.functions[0].body[2][1][1]='bool');
  change('absent-binder',shape,u=>u.functions[0].body[2][1]=['result_ok','bool',['local',0]]);
  change('wrong-local',shape,u=>u.functions[0].body[3][1][2][1]=1);
  change('wrong-receiver',shape,u=>u.functions[1].body[1][1]=1);
  change('wrong-parameter',shape,u=>u.functions[1].body[2][1][2][1]=0);
  change('wrong-binder',mismatch,u=>u.functions[0].body[3][1][2]=['literal',0]);
  change('wrong-result',mismatch,u=>u.functions[0].body[2][1]=['result_ok','bool',['literal',0]]);
  change('too-large',shape,u=>u.functions[2].body[2][1][2][1]=2**32);
}else if(text){
  const schedule='expected an exact conditional text Result';
  const cleanup='expected exact text Result cleanup';
  const steps=d=>d.body.Structured.body.statements.map(s=>s.kind);
  const no=d=>steps(d)[3].Switch.branches[1].statements.map(s=>s.kind);
  rebound('wrong-copy',schedule,d=>no(d)[1].Assign[1].Use[0].Copy[0].kind.Local=2);
  rebound('wrong-release',cleanup,d=>steps(d)[7].Call.on_unwind.statements[0].kind.StorageDead=2,2);
  rebound('wrong-drop',cleanup,d=>no(d)[6].Drop.on_unwind.statements[2].kind.StorageDead=2,3);
  rebound('wrong-code',mismatch,d=>{
    steps(d)[4].Assign[1].Aggregate[1][0].Const.Untagged.kind.Integer.Unsigned[1]='7';
  },6);
  change('mixed-namespace','expected a single top-level extraction namespace',(u,s)=>{
    s.roots[1]=u.functions[1].name='Rebound.'+names[1];
  });
  change('reversed',mismatch,u=>{
    const b=u.functions[0].body;
    [b[2],b[3]]=[b[3],b[2]];
  });
  change('flag',shape,u=>u.functions[0].body[1][1]=2);
  change('moved',shape,u=>u.functions[0].parameters[0]='string');
  change('foreign',shape,u=>u.functions[0].body[2][2][1][1]=3);
  change('local',shape,u=>u.functions[0].body[2][3][1][2][1]=1);
  change('no-transfer',shape,u=>u.functions[0].body[2]=u.functions[0].body[2][3]);
  change('unused-word',shape,u=>u.functions[0].body[3][1][2]=['literal',0]);
  change('out-of-range',shape,u=>u.functions[6].body[2][1][2][1]=2**32);
  change('wrong-target',shape,u=>u.functions[0].result.result[0]='str');
  change('wrong-opposite',shape,u=>u.functions[0].body[3][1][1]='u32');
  change('borrow',shape,u=>u.functions[0].body[2][2][0]='string_as_str');
  report.inputs['Pristine.lean']=hash(file('Pristine.lean'));
}else{
  change('wrong-receiver',shape,u=>u.functions[0].body[1][1]=1);
  change('unknown-slot',shape,u=>u.functions[0].body[1]=['local',0]);
  change('wrong-operation',shape,u=>u.functions[0].body[0]='match_option');
  change('mixed-namespace','expected a single top-level extraction namespace',(u,s)=>{
    s.roots[1]=u.functions[1].name='Rebound.'+names[1];
  });
  change('wrong-local',shape,u=>{
    const arg=u.functions[0].body[suite==='unit_results'?3:2][1];
    (suite==='result_records'?arg[3]:suite==='returned_results'?arg[2]:arg)[1]=1;
  });
  if(suite==='result_records'){
    const wrongName='Aeneas Result record identity disagrees with Rust';
    const wrongLayout='Aeneas Result record layouts disagree with Rust';
    change('wrong-brand',wrongName,u=>u.records[0].name='Optional.Alias');
    change('wrong-namespace',wrongName,u=>u.records[0].name='Other.Point');
    change('same-shape',wrongLayout,u=>u.records[0].fields[0].name='y');
    change('private-extra',wrongLayout,u=>u.records.push({...u.records[0],name:'Optional.Extra'}));
    change('duplicate-brand',shape,u=>u.records[0].name=u.records[1].name);
    change('foreign-tag',shape,u=>u.functions[0].body[2][1][1]=1);
    change('wrong-field',shape,u=>u.functions[0].body[2][1][2]=1);
    change('malformed-index',shape,u=>u.functions[0].body[2][1][2]=-1);
    change('wrong-source',shape,u=>u.functions[0].body[2][1][3]=['param',0]);
    change('dropped-capture',shape,u=>u.functions[0].body[2][1]=['literal',0]);
    rebound('hidden-field','Result requires a public named record',(fn,t)=>{
      const point=llbcDecls(t.type_decls).find(d=>d?.item_meta.name.Untagged.elem.Ident?.[0]==='Point');
      point.kind.Struct[0].attr_info.public=false;
    });
  }else if(suite==='signed_results'){
    change('wrong-literal',mismatch,u=>u.functions[0].body[3][1][1]=0);
    change('wrong-type',shape,u=>u.functions[0].body[3][1]=['literal',1]);
    change('underflow',shape,u=>u.functions[1].body[2][1][1]=-2147483649);
    change('overflow',shape,u=>u.functions[0].body[3][1][1]=2147483648);
    change('fractional',shape,u=>u.functions[0].body[3][1][1]=-1.5);
    change('wrong-parameter',shape,u=>u.functions[3].body[3][1][1]=2);
    change('signed-output',shape,u=>u.functions[0].result={result:['i32','bool']});
  }else if(suite==='unit_results'){
    change('project-unit',shape,u=>u.functions[0].body[2]=['ret',['local',0]]);
    change('unit-error',shape,u=>u.functions[0].parameters[0].result[1]='unit');
    change('drop-read',mismatch,u=>u.functions[2].body[2]=['ret',['param',1]]);
    // The changed subtraction is well typed and has coherent byte witnesses.
    // It must still fail the original success arm's source equation.
    const operator=mutateProgramCertificate(read(cert),2,'.add ','.sub ','"add"','"sub"');
    const term=replaceUnique(operator,'byte_node encode_add_bytes ','byte_node encode_sub_bytes ','byte lemma');
    mkdirSync(file('operator'));
    const wrong=save(file('operator/Artifact.json'),replaceUnique(read(doc),'"add"','"sub"','checked operator'));
    checkProof(save(file('operator/Bytes.lean'),withoutSourceProofs(term)),'callee-only');
    const claim=save(file('operator/Source.lean'),term),call=proof(claim);
    save(claim+'.log',(call.stdout??'')+(call.stderr??''));
    falseClaim(call,'Source',claim,'source_eq2');
    report.refused.push('operator-source');
    reject('wrong-op',shape,wrong);
    change('reverse-add',shape,u=>u.functions[2].body[2]=['add',['param',1],['local',0]]);
    change('unknown-arg',shape,u=>u.functions[2].body[2][2][1]=2);
    change('wrong-arg',mismatch,u=>u.functions[3].body[2][1][1]=2);
    rebound('wrong-addition',mismatch,d=>{
      d.body=JSON.parse(replaceUnique(JSON.stringify(d.body),'"Add":"Panic"','"Sub":"Panic"','bound checked operator'));
    },2);
  }else if(suite==='returned_results'){
    change('wrong-result-tag',mismatch,u=>u.functions[2].body[3][1][0]='result_ok');
    change('wrong-parameter',shape,u=>u.functions[2].body[3][1][2][1]=2);
    change('wrong-opposite',shape,u=>u.functions[0].body[2][1][1]='u32');
  }else{
    change('swapped-arguments',shape,u=>u.functions[0].body[3][1]=['param',0]);
    change('wrong-literal',mismatch,u=>u.functions[0].body[2][1]=['literal',3]);
    change('too-large',shape,u=>u.functions[0].body[3][1][1]=2**32);
  }
}
for(const key of ['Options.llbc','Options.lean','bindings.json','Artifact.lean','Artifact.json','native.json',
  'legacy.mjs','legacy.d.mts','aeneas.mjs','aeneas.d.mts'])report.inputs[key]=hash(file(key));
if(suite==='unit_results')report.inputs['scalar.mjs']=hash(file('scalar.mjs'));
report.complete=true;
save(file('report.json'),report);
console.log('Checked Rust Result data',suite,report.native,checks,report.refused.length);
