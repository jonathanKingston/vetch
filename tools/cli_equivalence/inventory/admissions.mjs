// These commands have no reference module to run. Keep them separate from
// the paired comparisons and check the exact outputs of the frozen Rust inputs.
import assert from 'node:assert/strict';
import {join} from 'node:path';
import {artifacts,moduleAt} from '../../cli_parity/checks.mjs';

export async function checkAdmissions(dir,report,types) {
  const expected=`{
    sum_all: (bytes: Uint8Array) => number;
    update: (v: number[], index: number, value: number) => void;
    update_first: (v: number[], value: number) => void;
    len: (s: string) => number;
    str_eq: (x: string, y: string) => boolean;
    heading: (s: string) => string;
    copy: (s: string) => string;
    joined: (x: string, y: string) => string;
    plus: (x: number) => number;
    unknown: (s: string) => number;
  }`;
  async function candidate(id,...names) {
    const [group,slug,mode]=id.split('/');
    const {reference,candidate}=report.cases[id];
    assert.ok(reference.reason,id);
    const file=join(dir,group+'-'+slug,mode+'-candidate.mjs');
    assert.deepEqual(artifacts(file).map(x=>x.sha256),[candidate.js,candidate.ts],id);
    const surface=await types.surface(file,names);
    types.compare(surface,expected,Object.fromEntries(names.map(name=>[name,name])));
    return moduleAt(file);
  }

  for(const mode of ['bare','owned']) {
    const {sum_all}=await candidate('isolated/arrays_4/sum_all.'+mode,'sum_all');
    assert.equal(sum_all(new Uint8Array()),0);
    const bytes=Uint8Array.of(0,255,1,255);
    assert.equal(sum_all(bytes),511);
    assert.deepEqual(bytes,Uint8Array.of(0,255,1,255));
    assert.throws(()=>sum_all([1]),{name:'TypeError',message:'Expected a Rust byte slice'});
  }

  const panic={name:'Error',message:'Rust panic'};
  const {update}=await candidate('extra/words_update/owned','update');
  const {update_first}=await candidate('extra/words_update_first/owned','update_first');
  const words=[1,2,3];
  assert.equal(update(words,1,0xffffffff),undefined);
  assert.deepEqual(words,[1,0xffffffff,3]);
  assert.equal(update_first(words,0),undefined);
  assert.throws(()=>update(words,words.length,1),panic);
  assert.throws(()=>update_first([],1),panic);
  assert.throws(()=>update(words,0,-1),{name:'RangeError',message:'Expected a Rust u32'});
  assert.deepEqual(words,[0,0xffffffff,3]);

  const {len}=await candidate('isolated/strings_1/len.owned','len');
  const {str_eq}=await candidate('isolated/strings_2/str_eq.owned','str_eq');
  const {heading}=await candidate('isolated/strings_3/heading.owned','heading');
  const {copy}=await candidate('extra/text_copy/owned','copy');
  const {joined}=await candidate('extra/text_joined/owned','joined');
  const {plus,unknown}=await candidate('modules/bad_unknown/all','plus','unknown');
  assert.equal(plus(41),42);
  assert.throws(()=>plus(0xffffffff),panic);
  for(const [value,bytes] of [['',0],['a\0é🦀',8],['e\u0301',3]]) {
    assert.equal(len(value),bytes);
    assert.equal(unknown(value),bytes);
    assert.equal(str_eq(value,value),true);
    assert.equal(heading(value),value);
    assert.equal(copy(value),value);
    assert.equal(joined(value,'🦀'),value+'🦀');
  }
  assert.equal(str_eq('é','e\u0301'),false);
  for(const call of [()=>len(0),()=>unknown(0),()=>str_eq('',0),()=>heading(0),()=>copy(0),()=>joined('',0)])
    assert.throws(call,TypeError);
}
