// Real public package, frozen legacy package and fresh host instances.
// Never rewrite the generated JS or run a fallback after an error.
import assert from 'node:assert/strict';
import {copyFileSync,mkdirSync} from 'node:fs';
import {dirname,join} from 'node:path';
import {absent,hash,load,moduleAt,pair,refusal,root,run,save} from '../cli_parity/checks.mjs';

const invalid = {name:'TypeError',message:'Invalid Rust value'};
const platform = 'typed-host-platform.mjs';

async function exercise(original,dir) {
  const actual=await moduleAt(original);
  const host=await moduleAt(join(dirname(original),platform));
  host.marks.length=0;
  assert.deepEqual(actual.evaluation_order(),[8,9]);
  assert.deepEqual(host.marks,[7,8,9]);
  for (const n of [0,-0,1,2,0xffffffff]) {
    assert.deepEqual(actual.find(n),n===0?null:{value:n===1?null:{value:'café'}});
  }
  for (const n of [-1,0x100000000,0.5,NaN,Infinity,1n,true,null,'1']) {
    assert.throws(()=>actual.find(n),{name:'RangeError',message:'Expected a Rust u32'});
  }
  assert.equal(actual.absent(null),true);
  for (const value of [undefined,0,[],Object.assign([],{value:'text'}),{},
    Object.create({value:'text'}),{value:new String('x')},{value:false},{value:'\ud800'}]) {
    assert.throws(()=>actual.absent(value),invalid);
  }
  const trace=[];
  const sentinel={};
  const observed=new Proxy({get value(){trace.push('read');return 'é🦀\0'}},{
    getOwnPropertyDescriptor(target,key){
      trace.push('own '+String(key));
      return Reflect.getOwnPropertyDescriptor(target,key);
    },
  });
  assert.equal(actual.absent(observed),false);
  assert.deepEqual(trace,['own value','read']);
  assert.throws(()=>actual.absent({get value(){throw sentinel}}),e=>e===sentinel);
  assert.throws(()=>actual.absent(new Proxy({},{getOwnPropertyDescriptor(){throw sentinel}})),e=>e===sentinel);

  // Keep the exact emitted bytes. Faults in the authorized platform must
  // preserve exception identity and suppress all subsequent observations.
  mkdirSync(dir);
  const js=join(dir,'module.mjs'),shim=join(dir,platform);
  copyFileSync(original,js);
  assert.equal(hash(js),hash(original));
  copyFileSync(join(root,'tools/cli_equivalence/optional-platform.mjs'),shim);
  const api=await moduleAt(js),test=await moduleAt(shim);
  const calls=[];
  const answer={get value(){throw new Error('premature field read')}};
  test.install(i=>{calls.push(i);return answer},()=>assert.fail('unexpected mark'));
  assert.equal(api.find(0),null);
  assert.equal(api.find(1).value,answer);
  assert.equal(api.find(0xffffffff).value,answer);
  assert.deepEqual(calls,[1,0xffffffff]);
  test.install(()=>{throw sentinel},()=>assert.fail('unexpected mark'));
  assert.throws(()=>api.find(1),e=>e===sentinel);
  const failures=[];
  for (const stop of [7,8,9]) {
    const prefix=[];
    test.install(()=>assert.fail('unexpected query'),i=>{
      prefix.push(i);
      if(i===stop) throw sentinel;
      return i;
    });
    assert.throws(()=>api.evaluation_order(),e=>e===sentinel);
    assert.deepEqual(prefix,[7,8,9].slice(0,stop-6));
    failures.push(prefix);
  }
  const nested=[];
  let depth=0;
  test.install(()=>assert.fail('unexpected query'),i=>{
    nested.push(i);
    if(depth) return i;
    if(i===8) {
      depth++;
      assert.deepEqual(api.evaluation_order(),[8,9]);
      depth--;
    }
    return i+10;
  });
  assert.deepEqual(api.evaluation_order(),[0,19]);
  assert.deepEqual(nested,[7,8,7,8,9,9]);
  return {trace,calls,failures,nested};
}

function mutations(source) {
  const st=(id,i)=>source.translated.fun_decls[id].Ok.body.Structured.body.statements[i].kind;
  const found=i=>st(20,5).Switch.branches[1].statements[i].kind;
  const observer=()=>st(21,2).Drop;
  const call=i=>st(23,i).Call;
  const release=i=>call(i).on_unwind.statements[0].kind.Drop;
  return {
    'wrong-return-source':()=>{found(6).Assign[1].Aggregate[1][0].Move.kind.Local=5},
    'wrong-inner-type':()=>{found(6).Assign[1].Aggregate[1][0].Move.ty.Untagged.Adt.id=7},
    'wrong-outer-tag':()=>{found(6).Assign[1].Aggregate[0].Adt[1]=0},
    'wrong-nested-drop':()=>{found(7).Drop.fn_ptr.kind.Fun=31},
    'observer-drop-id':()=>{observer().fn_ptr.kind.Fun=31},
    'observer-drop-type':()=>{observer().fn_ptr.generics.types[0].Untagged.Adt.id=7},
    'observer-drop-owner':()=>{observer().place.kind.Local=0},
    'observer-drop-region':()=>{observer().fn_ptr.generics.regions[0].Body=1},
    'observer-resume':()=>{observer().on_unwind.statements[1].kind='Return'},
    'observer-dead':()=>{observer().on_unwind.statements[0].kind.StorageDead=0},
    'forged-nominal-string':()=>{source.translated.type_decls[6].Ok.item_meta.name.Untagged.elem.Ident[1]=1},
    'lost-reservation':()=>{st(23,21).Assign[1].Ref.kind='Shared'},
    'wrong-owner':()=>{st(23,21).Assign[1].Ref.place.kind.Local=0},
    'stale-receiver':()=>{call(24).call.args[0].Move.kind.Local=3},
    'stale-value':()=>{call(24).call.args[1].Move.kind.Local=4},
    'twice-moved':()=>{call(12).call.args[1].Move.kind.Local=5},
    'alias-into-callee':()=>{call(12).call.args[0].Move.kind.Local=1},
    'missing-release':()=>{call(23).on_unwind.statements.shift()},
    'wrong-release':()=>{release(15).place.kind.Local=0},
    'wrong-unwind-drop':()=>{release(24).fn_ptr.kind.Fun=30},
    'wrong-resume':()=>{call(12).on_unwind.statements[1].kind='Return'},
    'wrong-termination':()=>{release(15).on_unwind.statements[0].kind='UnwindResume'},
    'wrong-vacated-drop':()=>{st(23,29).Drop.place.kind.Local=0},
    'wrong-final-move':()=>{st(23,28).Assign[1].Use[0].Move.kind.Local=0},
    'host-result-mismatch':()=>{source.translated.fun_decls[25].Ok.signature.output=source.translated.fun_decls[26].Ok.signature.output},
  };
}

// Pin controlled refusals, including the process result and absence of
// both artifacts. A crash or interrupted compiler cannot satisfy a case.
const badMove='scalar Core refuses statement/effect';
const drop='known empty Option requires exact conditional drop glue';
const privateVec='expected a private fresh Vec with ordered scalar appends';
const cleanup='fresh Vec needs its own exact release and resume';
const expected={
  'wrong-return-source':badMove,'wrong-inner-type':badMove,'wrong-outer-tag':badMove,
  'wrong-nested-drop':drop,'observer-drop-id':drop,'observer-drop-type':drop,
  'observer-drop-owner':'optional text inputs require a discriminant-only observer',
  'observer-drop-region':drop,'observer-resume':'unexpected text observer cleanup',
  'observer-dead':'unexpected text observer cleanup',
  'forged-nominal-string':'unexpected optional String declaration',
  'lost-reservation':'Vec::push requires a two-phase receiver loan',
  'wrong-owner':privateVec,'stale-receiver':privateVec,'stale-value':privateVec,
  'twice-moved':privateVec,'alias-into-callee':privateVec,
  'missing-release':cleanup,'wrong-release':privateVec,
  'wrong-unwind-drop':'unknown conditional Vec drop glue',
  'wrong-resume':cleanup,'wrong-termination':'known empty Option cleanup termination mismatch',
  'wrong-vacated-drop':privateVec,'wrong-final-move':privateVec,
  'host-result-mismatch':'host schema disagrees with authorized capability: query_value',
};

export async function checkOptional({inputs,strict,shared,files,dir}) {
  const out=join(dir,'optional');
  mkdirSync(out);
  const histories={};
  for (const id of ['typed_host-false','typed_host-true']) {
    const {before,after}=files[id];
    const reference=await exercise(before,join(out,id+'-legacy'));
    const candidate=await exercise(after,join(out,id+'-shared'));
    assert.deepEqual(candidate,reference);
    histories[id]=candidate;
  }
  const policy=join(root,'emitter/src/optional-text-host.json');
  const input=join(inputs,'typed_host.llbc');
  const config=join(strict,'manifests/typed_host-false.json');
  const reject=(name,reason,source=input,bindings=config,table=policy)=>{
    const js=join(out,name+'.mjs');
    absent(pair(js));
    const args=[source,js,bindings,'--host-bindings',table,'--checked-options'];
    refusal(run(shared,args,{PATH:''}),name,'LLBC emission failed: '+reason,pair(js));
  };
  assert.deepEqual(Object.keys(mutations(load(input))),Object.keys(expected));
  for (const [name,reason] of Object.entries(expected)) {
    const source=load(input);
    mutations(source)[name]();
    assert.notDeepEqual(source,load(input),name);
    reject(name,reason,save(join(out,name+'.llbc'),source));
  }
  const mismatch='production bindings disagree with optional text authority';
  const denied='unapproved optional text host table';
  reject('self-authorized',denied,input,config,config);
  for (const [name,change] of [
    ['renamed',b=>b.imports.mark[1]='renamed'],
    ['wrong-module',b=>b.imports.mark[0]='./elsewhere.mjs'],
    ['wrong-sig',b=>b.host_signatures.query_value[1]='text'],
    ['missing-sig',b=>delete b.host_signatures.mark],
    ['state',b=>b.callback_state='absent'],
  ]) {
    const b=load(config);
    change(b);
    const file=save(join(out,name+'.json'),b);
    reject(name,mismatch,input,file);
    reject(name+'-self',denied,input,file,file);
  }
  return {histories,mutations:expected,policy:hash(policy),authorityRefusals:11};
}
