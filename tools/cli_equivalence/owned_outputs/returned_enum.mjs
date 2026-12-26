import { llbcDecls } from '../../llbc.mjs';
// Return-only fieldless enum layouts. No authority for enum inputs, a host
// adapter or a bare record is implied by an owned collection selection.
import assert from 'node:assert/strict';
import {join,resolve} from 'node:path';
import {absent,artifacts,Contracts,hash,load,matchPair,moduleAt,pair,refusal,run,save,success}
  from '../../cli_parity/checks.mjs';

const [work,build,dir]=process.argv.slice(2).map(p=>resolve(p));
const file=n=>join(dir,n);
const original=join(work,'target-reference/debug/llbc-emit-js');
const pkg=join(build,'package');
const ids=load(join(pkg,'package.json'));
const bin=mode=>join(pkg,'llbc-emit-js-'+mode);
for (const [mode,id] of [['standalone','standalone'],['reviewed','reviewed'],['shared','sha256']])
  assert.equal(hash(bin(mode)),ids[id]);
const report={reference:hash(original),standalone:ids.standalone,reviewed:ids.reviewed,comparisons:[],refusals:[]};
const contracts=new Contracts(dir);
const emit=(tool,args,js,label)=>{
  absent(pair(js));
  success(run(tool,args,{PATH:''}),label);
  return artifacts(js);
};
function reject(mode,source,config,id,reason) {
  const js=file(id+'.mjs');
  absent(pair(js));
  refusal(run(bin(mode),[source,js,config],{PATH:''}),id,'LLBC emission failed: '+reason,pair(js));
  report.refusals.push(id);
}
const rows=success(run(file('native'),[]),'enum values').trim().split('\n').map(row=>JSON.parse(row));
assert.deepEqual(rows.map(r=>r.mode),[7,7,4294967295,4294967295]);
const model=JSON.parse(success(run(file('constructor'),[]),'model constructor'));
assert.deepEqual(model,{tasks:[],next_id:1,filter:0});
for(const width of ['host','wasm32']) {
  for(const [fixture,name] of [['returned','select'],['todo','new_model']]) {
    const id=fixture+'-'+width, source=file(id+'.llbc'), digest=hash(source);
    const owned=save(file(id+'.json'),{export_only:[name],owned_collections:true});
    const bare=save(file(id+'-bare.json'),{export_only:[name]});
    const old=file(id+'-old.mjs');
    emit(original,[source,old,owned],old,id);
    const manifest=save(file(id+'-unit.json'),{roots:[name],exports:[{name,function:0}],boundary:'checked_rust_scalars'});
    const direct=file(id+'-direct.mjs');
    emit(join(build,'strict/scalar-unit-emit'),['llbc',source,manifest,direct],direct,id);
    const surface=await contracts.surface(old,[name]);
    async function exercise(path) {
      const api=await moduleAt(path);
      if(fixture==='returned') {
        const stale=api.select(false,0);
        stale.mode=99;
        let i=0;
        for(const last of [false,true])for(const seq of [0,4294967295])
          assert.deepEqual(api.select(last,seq),rows[i++]);
        assert.throws(()=>api.select(1,0),TypeError);
        assert.throws(()=>api.select(false,4294967296),RangeError);
      } else {
        const stale=api.new_model();
        stale.tasks.push({id:7,title:'retained',done:false});
        stale.filter=2;
        assert.deepEqual(api.new_model(),model);
      }
    }
    await exercise(old);
    for(const mode of ['standalone','reviewed']) {
      const label=id+'-'+mode, js=file(label+'.mjs');
      const outputs=emit(bin(mode),[source,js,owned],js,label);
      matchPair(js,direct);
      contracts.compare(surface,await contracts.surface(js,[name]),{[name]:name});
      await exercise(js);
      report.comparisons.push({label,digest,outputs});
      reject(mode,source,bare,label+'-bare','unsupported shared record layout');
    }
    reject('shared',source,owned,id+'-explicit','unsupported shared record layout');
    if(fixture==='returned') {
      for (const [label,alter,reason] of [
        ['duplicate',d=>d.kind.Enum[1].discriminant=d.kind.Enum[0].discriminant,'duplicate enum variant or discriminant'],
        ['range',d=>d.kind.Enum[1].discriminant.Unsigned[1]='4294967296','invalid enum discriminant'],
        ['repr',d=>d.layout[0].value.repr.explicit_discr_type.Unsigned='U16','only local fieldless #[repr(u32)] enums are supported'],
        ['identity',d=>d.def_id++,'scalar Core refuses statement/effect'],
        ['layout',d=>d.layout=[],'scalar Core refuses statement/effect'],
      ]) {
        const doc=load(source);
        const [decl,...others]=llbcDecls(doc.translated.type_decls).filter(d=>d?.item_meta.is_local&&d.kind?.Enum);
        assert(decl && !others.length);
        alter(decl);
        const input=save(file(id+'-'+label+'.llbc'),doc);
        reject('standalone',input,owned,id+'-'+label,reason);
      }
    }
    assert.equal(hash(source),digest);
  }
}
contracts.check();
assert.equal(report.comparisons.length,8);
assert.equal(report.refusals.length,22);
save(file('report.json'),report);
console.log('Selected enum fields in owned outputs: 8 comparisons and 22 refusals');
