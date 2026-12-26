import { llbcDecls } from '../llbc.mjs';
import {join} from 'node:path';
import {load,root,save} from '../cli_parity/checks.mjs';
import assert from 'node:assert/strict';
import {roots as empty} from '../empty_record_checks.mjs';
import {loopNames} from '../aeneas_loop_checks.mjs';
import {names as switches} from '../llbc_u8_switch_assertions.mjs';

export function publicRequests({inputs,dir,work}) {
  const requests=[];
  const corpus = join(work,'public');
  const generated = load(join(corpus,'generated-scalars.json'));
  assert.equal(generated.profiles.length,24);
  const config = (id,data)=>save(join(dir,'requests',id+'.json'),data);
  const input = name=>join(corpus,name+'.llbc');
  for (const profile of generated.profiles) {
    const id = 'generated-'+profile.name;
    const [rootName] = profile.exports;
    const options = profile.name.startsWith('core-')?{scalar_core_root:rootName,export_only:[rootName]}:
      {readable_locals:profile.name.includes('readable-True'),compact_locals:profile.name.includes('compact-True')};
    requests.push({id,source:input('generated-scalars'),bindings:config(id,options),oracle:profile.file});
  }
  const selected = (id,roots)=>config(id,{owned_collections:true,export_only:roots});
  for (const [id,source,bindings] of [
    ['calls',input('calls'),join(corpus,'calculate.json')],
    ['sequence',input('sequence'),join(corpus,'chain.json')],
    ['empty-records',input('empty'),selected('empty-records',empty)],
    ['record-pair',join(inputs,'record_value_fixture.llbc'),selected('record-pair',['snapshot','rewrite'])],
    ['loops',input('loops'),join(root,'bindings.json')],
    ['loop-proof',input('loop-proof'),selected('loop-proof',loopNames)],
  ]) requests.push({id,source,bindings});
  for (const width of ['host','wasm32']) for (const kind of ['bridge','switch']) {
    const id=kind+'-'+width;
    const bindings=config(id,{owned_collections:true,readable_locals:true,export_only:kind==='bridge'?['bridge']:switches});
    const refusal=kind==='switch'?{legacy:'boundary: unsupported owned value',reason:'unsupported shared public signature'}:{};
    requests.push({id,source:input(id),bindings,...refusal});
  }
  requests.push({id:'unit-argument',source:input('sequence'),bindings:selected('unit-argument',['unit_argument']),
    legacy:'unit_argument: public inputs must be u32, i32, f64 or bool',reason:'unsupported shared public signature'});
  const adjust=join(inputs,'scalar-fixture.llbc');
  requests.push({id:'missing-core',source:adjust,bindings:config('missing-core',{scalar_core_root:'missing'}),
    legacy:'scalar Core root must resolve uniquely',reason:'scalar Core root must be a selected public function'});
  for (const [name,kind] of [['unknown','UnknownCoreStatement'],['bad-call',{Call:{}}],['dead-loop',{Loop:{statements:[]}}],['fake-read',null]]) {
    const llbc=load(adjust);
    const fn=llbcDecls(llbc.translated.fun_decls).find(d=>d?.item_meta.name.Untagged.elem.Ident[0]==='adjust');
    const statements=fn.body.Structured.body.statements;
    if (kind) statements.push({kind});
    else statements.find(s=>s.kind.Borrowck).kind.Borrowck.FakeRead.kind={Local:0};
    const source=save(join(dir,'requests',name+'.llbc'),JSON.stringify(llbc));
    const variants='StorageLive StorageDead PlaceMention Borrowck Assign Drop Call Switch Loop Break Continue Return Panic UnwindResume UnwindTerminate UndefinedBehavior';
    const reason={
      unknown:'unknown variant `UnknownCoreStatement`, expected one of '+variants.split(' ').map(v=>'`'+v+'`').join(', '),
      'bad-call':'missing field `call`','dead-loop':'statement after LLBC return','fake-read':'uninitialized record/scalar local',
    }[name];
    // The frozen reference predates the shared LLBC Assert decoder.
    const sharedReason=name==='unknown'?reason.replace('`Call`, `Switch`','`Call`, `Assert`, `Switch`'):reason;
    const prefix=['unknown','bad-call'].includes(name)?'unsupported LLBC shape: ':'';
    requests.push({id:name,source,bindings:config(name,{scalar_core_root:'adjust'}),legacy:'adjust: '+prefix+reason,reason:sharedReason});
  }
  for (const [id,legacy,reason] of [
    ['generic_export','generic_export::identity: public generic functions cannot be exported; export a monomorphic wrapper','generic units require public monomorphic roots'],
    ['const_generic','const_generic::head: const generics are outside the subset','unsupported specialization parameters or const generics'],
    ['dyn_trait','dyn_trait::measure: dyn Trait is outside the subset','dyn Trait dispatch is outside scalar Core'],
    ['narrow_enum','register: only local fieldless #[repr(u32)] enums are supported','only local fieldless #[repr(u32)] enums are supported'],
    ['try_from_error','classify: only Result<fieldless #[repr(u32)] enum, ()> is supported','scalar Core requires local normal callees'],
  ]) {
    const bindings=id==='try_from_error'?config(id,{readable_locals:true,compact_locals:true,owned_collections:true}):join(root,'bindings.json');
    requests.push({id,legacy,reason,bindings,source:join(work,'fixtures',id+'.llbc')});
  }
  return requests;
}
