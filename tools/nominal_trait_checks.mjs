// Synthetic mutations of actual pinned metadata/LLBC, not a new Rust cohort.
import { llbcDecls } from './llbc.mjs';
import {writeFileSync,readFileSync} from 'node:fs';
import {join} from 'node:path';
import {spawnSync} from 'node:child_process';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {requireAeneasExporterRejection} from './lean_rejection.mjs';
import {requireAbsent} from './record_rejection_checks.mjs';
export function checkNominalTraits({out,meta,source,args,env,root}) {
 const empty=meta.types.filter(t=>t.lean_name==='EmptySource.Empty');assert.equal(empty.length,1);
 const selected=empty[0].def_id;
 const aliases=llbcDecls(source.translated.type_decls).filter(t=>t?.kind?.Alias?.Untagged?.Adt?.id===selected);
 assert.equal(aliases.length,1,'expected exact nongeneric alias metadata');
 const self=id=>({Untagged:{Adt:{id,builtin:null,generics:{regions:[],types:[],const_generics:[],trait_refs:[]}}}});
 const freshImpl=()=>{
  const entry=structuredClone(llbcDecls(source.translated.trait_impls).find(t=>t));assert(entry);
  entry.def_id=9000;entry.item_meta.is_local=false;entry.src='Normal';entry.generics={};entry.methods=[];
  entry.impl_trait.generics={regions:[],types:[self(selected)],const_generics:[],trait_refs:[]};return entry;
 };
 const add=(s,change=()=>{})=>{const entry=freshImpl();change(entry);s.translated.trait_impls.push({Ok: entry})};
 const erased={kind:'erased-nominal',declaration:'EmptySource.Empty'};
 const reason=name=>({kind:'nominal-trait-metadata',reason:name});
 const controls=[
  ['missing-table',s=>{delete s.translated.trait_impls},reason('missing-table')],
  ['null-table',s=>{s.translated.trait_impls=null},reason('missing-table')],
  ['omitted-method',s=>add(s),erased],
  ['opaque-method',s=>add(s,e=>{e.methods=[{opaque:true}]}),erased],
  ['drop-glue-method',s=>add(s,e=>{e.item_meta.name={Untagged:{parent:null,elem:{Builtin:['DropGlue',0]}}};e.methods=[]}),erased],
  ['alias-self',s=>add(s,e=>{e.impl_trait.generics.types=[self(aliases[0].def_id)]}),erased],
  ['unknown-self',s=>add(s,e=>{e.impl_trait.generics.types=[self(999999)]}),reason('unknown-self')],
  ['tagged-self-id',s=>add(s,e=>{e.impl_trait.generics.types[0].Untagged.Adt.id={Adt:selected}}),reason('malformed-self-id')],
  ['opaque-self',s=>add(s,e=>{e.impl_trait.generics.types=[{Untagged:{TypeVar:{Free:0}}}]}),reason('opaque-self')],
  ['generic-alias',s=>{llbcDecls(s.translated.type_decls).find(t=>t?.def_id===aliases[0].def_id).generics.types=['T'];add(s,e=>{e.impl_trait.generics.types=[self(aliases[0].def_id)]})},reason('generic-alias')],
  ['generic-local',s=>add(s,e=>{e.item_meta.is_local=true;e.generics={types:['T']};e.impl_trait.generics.types=[{Untagged:{Scalar:{Integer:{Unsigned:'U32'}}}}]}),reason('generic-local')],
  ['unknown-trait',s=>add(s,e=>{e.impl_trait.id=999999}),reason('unknown-trait')],
  ['duplicate-impl',s=>{const e=structuredClone(llbcDecls(s.translated.trait_impls).find(t=>t));s.translated.trait_impls.push({Ok: e})},reason('duplicate-impl')],
  ['mixed-kind',s=>{llbcDecls(s.translated.type_decls).find(t=>t?.def_id===aliases[0].def_id).kind={Struct:[],Alias:self(selected)};add(s,e=>{e.impl_trait.generics.types=[self(aliases[0].def_id)]})},reason('mixed-kind')],
  ['mixed-selected-kind',s=>{llbcDecls(s.translated.type_decls).find(t=>t?.def_id===selected).kind={Struct:[],Alias:self(selected)}},reason('mixed-kind')],
  ['duplicate-source-id',s=>{s.translated.type_decls.push({Ok: structuredClone(llbcDecls(s.translated.type_decls).find(t=>t?.def_id===selected))})},reason('duplicate-source-id')],
  ['alias-cycle',s=>{llbcDecls(s.translated.type_decls).find(t=>t?.def_id===aliases[0].def_id).kind.Alias=self(aliases[0].def_id);add(s,e=>{e.impl_trait.generics.types=[self(aliases[0].def_id)]})},reason('depth')],
  ['builtin-identity',s=>add(s,e=>{e.impl_trait.generics.types[0].Untagged.Adt.builtin='Tuple'}),reason('builtin')],
 ];
 const receipts=[];
 for(const [label,mutate,expected]of controls){
  const changed=structuredClone(source);mutate(changed);assert.notDeepEqual(changed,source,label+': source mutation did not change');
  const input=join(out,'trait-'+label+'.llbc'),metadata=join(out,'trait-'+label+'.json');
  const output=join(out,'trait-refused-'+label+'.json'),certificate=join(out,'TraitRefused'+label.replaceAll('-','')+'.lean');
  writeFileSync(input,JSON.stringify(changed));writeFileSync(metadata,JSON.stringify(meta));
  requireAbsent([output,certificate],label+' before');
  const command=args('EmptySource.empty',output,certificate,metadata,input);
  const result=spawnSync('lean',command,{env,cwd:root,encoding:'utf8'});
  requireAeneasExporterRejection(result,'nominal trait '+label,expected);
  requireAbsent([output,certificate],label+' after');
  receipts.push({label,expected,command,status:result.status,signal:result.signal,stdout:result.stdout,stderr:result.stderr,inputSha256:createHash('sha256').update(readFileSync(input)).digest('hex'),jsonExists:false,certificateExists:false});
 }
 writeFileSync(join(out,'trait-refusals.json'),JSON.stringify({scope:'Synthetic trait metadata mutations of the actual fresh LLBC pair; no new source conformance or formal metadata-join proof.',receipts},null,2)+'\n');
}
