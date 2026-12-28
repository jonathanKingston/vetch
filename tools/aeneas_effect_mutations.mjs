import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';

export function corrupt(name) {
  const update = name === 'toggle', remove = name === 'take' || name === 'drop_item';
  const mismatch = update ? 'expected an independent checked u32 offset beside a mutable record' : 'Aeneas checked offset disagrees with its Rust declaration';
  const invalid = update ? 'expected an exact single-field state pair' :
    remove ? 'expected a checked vector front removal' : 'expected a direct scalar Rust Result match';
  const receiver = update ? 'expected a transfer with reset or two checked writes and a return' :
    remove ? invalid : 'Aeneas Result match disagrees with the original Rust branches';
  const alias = update ? 'DuplicateExport("plus")' : 'expected unique ordered public roots and independent checked offsets';
  const select = update ? 'expected one scalar-boundary export per mutable product root' :
    remove ? 'expected an unhosted word vector root' : 'expected ordered scalar Rust Result roots';
  return [
    ['wrong-literal', mismatch, ([,f])=>f.body[2][1]=2],
    ['wrong-step', mismatch, ([,f])=>f.body[0]='sub'],
    ['wrong-input', invalid, ([,f])=>f.body[1][1]=1],
    ['overflow', invalid, ([,f])=>f.body[2][1]=2**32],
    ['cross-call', invalid, ([first,f])=>f.body=['call',first.name,[]]],
    ['wrong-effect', receiver, ([f])=>{
      if (update) f.body[1][2][0]=['field',0,1,['param',0]];
      else if (remove) (name==='take' ? f.body[2] : f.body)[2]=1;
      else f.body[2]=name==='check'?['ret',['literal',0]]:['ret',['param',1]];
    }],
    ['no-receiver', invalid, (fs,s)=>{
      fs.shift();s.roots.shift();s.exports.shift();s.exports[0].function=0;
    }],
    ['duplicate', alias, (_,s)=>s.exports[0].name=s.exports[1].name],
    ['reordered', select, (_,s)=>s.exports.reverse()],
    ['partial', select, (_,s)=>s.exports.pop()],
    ['forged-copy',mismatch, (_,s,u)=>{
      const raw=JSON.parse(s.source_artifacts.llbc);
      const d=llbcDecls(raw.translated.fun_decls).find(x=>x?.item_meta.name.Untagged.elem.Ident?.[0]==='plus');
      const [step]=d.body.Structured.body.statements.filter(x=>x.kind.Assign?.[1]?.BinaryOp);
      const role=step.kind.Assign[1].BinaryOp[1].Copy[1].Untagged.kind.TraitImpl;
      assert(Number.isSafeInteger(role.id));
      role.id++;
      const llbc=JSON.stringify(raw);
      s.source_artifacts.llbc=llbc;
      u.source_target.llbc_bytes=Buffer.byteLength(llbc);
      u.source_target.llbc_sha256=createHash('sha256').update(llbc).digest('hex');
    }]
  ];
}
