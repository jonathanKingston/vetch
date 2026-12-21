import { llbcDecls } from './llbc.mjs';
// Shared by the retained and positional storage checks.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {mkdirSync} from 'node:fs';
import {actionCertificate} from './aeneas_collection_source.mjs';
import {falseClaim} from './aeneas_certificate.mjs';
import {absent, pair, refusal, save} from './cli_parity/checks.mjs';

export function codecControls({f, file, kernel, program, data, proof, header, artifacts, selection, compiler, mode}) {
  const state=program.restore;
  const evidence=[];
  const mutations=[
    ['separator','writer_body','0#u32 < i','1#u32 < i'],
    ['advance','reader_body','text,next,false','text,next,true'],
    ['boolean','reader_row','bit.value = 1#u32','bit.value = 0#u32'],
  ];
  for(const [label,key,marker,alternative] of mutations){
    const from=proof.indexOf('theorem '+key+' '), to=proof.indexOf('#print axioms '+key,from);
    assert(from>0&&to>from);
    const body=proof.slice(from,to);
    assert.equal(body.split(marker).length,2);
    const path=save(file(label+'.lean'),proof.slice(0,from)+body.replace(marker,alternative)+proof.slice(to));
    falseClaim(kernel(label,path),label,path,key);
    evidence.push(label+'.lean');
  }
  // Reject a coherent change to the terminator and a stale document separately.
  const bad=structuredClone(program);
  bad.restore.writer.end+=']';
  const altered=actionCertificate(bad,header);
  mkdirSync(file('wrong'));
  save(file('wrong/unit.json'),JSON.stringify(altered.data));
  evidence.push('wrong/unit.json');
  for(const [label,body,key] of [['End',altered.proof,'writer_eq'],['Stale',proof,'json_matches']]){
    const path=save(file('wrong/'+label+'.lean'),body);
    const result=kernel(label,path);
    falseClaim(result,label,path,key);
    assert.deepEqual([...result.stdout.matchAll(/^'CollectionWitness\.(\w+)' depends on axioms: \[([^\]]*sorryAx[^\]]*)\]/gm)]
      .map(m=>m[1]),[key]);
    evidence.push('wrong/'+label+'.lean');
  }

  const controls={
    tags:({writer})=>writer.flags.reverse(),
    prefix:({writer})=>writer.fields.reverse(),
    numeric:({writer})=>writer.number=writer.text,
    ending:({writer})=>writer.end+=']',
    type:({reader})=>reader.row[1][0]=reader.number[1][0],
    suffix:({reader})=>reader.text[1][1].reverse(),
    terminator:({reader})=>reader.end=reader.close,
    helper:({reader})=>reader.flag=reader.number[0],
    entry:({reader,writer})=>reader.root=writer.root,
  };
  let refusals=0;
  function reject(label,candidate,spec){
    const unit=save(file(label+'.json'),JSON.stringify(candidate));
    const chosen=save(file(label+'-manifest.json'),spec);
    const dest=file(label+'.mjs');
    absent(pair(dest));
    refusal(f.invoke(label,compiler,['aeneas',unit,chosen,dest,mode]),label,
      'scalar unit refused: functional collection dispatch disagrees with the live source',pair(dest));
    evidence.push(label+'.json',label+'-manifest.json');
    refusals++;
  }
  for(const [id,apply] of Object.entries(controls)){
    const candidate=structuredClone(data);
    apply(candidate.program.restore);
    assert.notDeepEqual(candidate,data);
    reject(id,candidate,selection);
  }
  // Change the original instructions while recomputing the source hash.
  for(const [role,values] of [[state.writer.root,['0','0','1']],[state.reader.row[0],['1']],
    [state.reader.flag,['1','0']]]){
    const candidate=structuredClone(data),spec=structuredClone(selection);
    const source=JSON.parse(artifacts.llbc);
    const name=role.split('.').at(-1);
    const functions=llbcDecls(source.translated.fun_decls).filter(d=>d&&d.item_meta.name.Untagged.elem?.Ident?.[0]===name);
    assert.equal(functions.length,1);
    const literals=[];
    function walk(x){
      if(!x||typeof x!=='object')return;
      if(x.Integer?.Unsigned?.[0]==='U32')literals.push(x.Integer.Unsigned);
      for(const child of Object.values(x))walk(child);
    }
    walk(functions[0].body);
    assert.deepEqual(literals.map(x=>x[1]),values);
    literals.at(-1)[1]='2';
    const edited=JSON.stringify(source);
    spec.source_artifacts.llbc=edited;
    candidate.source_target.llbc_sha256=createHash('sha256').update(edited).digest('hex');
    candidate.source_target.llbc_bytes=Buffer.byteLength(edited);
    reject('source-'+name,candidate,spec);
  }

  return {refusals, evidence};
}
