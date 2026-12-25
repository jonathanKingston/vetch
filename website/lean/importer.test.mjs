import {test} from 'node:test';
import assert from 'node:assert/strict';
import {importTrace,MAX_BYTES} from './importer.mjs';
const line=(data,extra={})=>JSON.stringify({severity:'information',kind:'trace',pos:{line:2},data,...extra});
test('retains states, hypotheses, and exact empty trace',()=>{
 const states=importTrace(line('a : Nat\n⊢ a = a')+'\n'+line(''));
 assert.deepEqual(states,[{line:2,state:'a : Nat\n⊢ a = a'},{line:2,state:''}]);
});
test('returns hostile content only as data',()=>{
 const data='⊢ <img src=x onerror=alert(1)>';
 assert.equal(importTrace(line(data))[0].state,data);
});
test('refuses errors, junk, invalid positions and unbounded captures',()=>{
 for(const data of ['','not JSON',line('info'),line('⊢ X',{severity:'error'}),line('⊢ X',{pos:{line:-1}}),line('⊢ '+'x'.repeat(13000)),Array(201).fill(line('⊢ X')).join('\n'),'x'.repeat(MAX_BYTES+1)])assert.throws(()=>importTrace(data));
});
