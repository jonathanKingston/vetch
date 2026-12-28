// The functional update does not authorize a writable place. Check the
// original receiver, inherent method and call (including its cleanup).
import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import {writeFileSync} from 'node:fs';
import {hash,read,save} from './cli_parity/checks.mjs';
import {falseClaim,mutateProgramCertificate,withoutSourceProofs} from './aeneas_certificate.mjs';
import {replaceUnique} from './record_rejection_checks.mjs';

export function wrappingControls({file,doc,cert,original,policy,manifest,invoke,env,kernel,checked,reject,refusedExport}) {
 const refused='expected a wrapping word field increment with optional scalar offsets';
 refusedExport('Live.plus',['--wrapping-stores'],refused,'OffsetOnly');
 refusedExport('Live.subtract',['--wrapping-stores'],refused,'Subtract');
 // Fixed-width arithmetic now accepts wrapping_add. A pure caller still
 // has no authority to consume a source binding or write back to the caller.
 const unused='unused Aeneas source_target/source_artifacts';
 reject('ordinary',doc,manifest,unused,[]);
 const stripped=JSON.parse(original);
 delete stripped.source_target;
 const unbound=structuredClone(policy);
 delete unbound.source_artifacts;
 const plain=save(file('no-target.json'),JSON.stringify(stripped));
 const spec=save(file('no-binding.json'),unbound);
 reject('no-target',plain,manifest,'pointer-aware Aeneas requires source_target');
 reject('no-binding',doc,spec,'pointer-aware Aeneas requires source_artifacts');
 reject('stripped-ordinary',plain,spec,'UnsupportedSignature',[]);
 const unknown=JSON.parse(original);
 assert.equal(unknown.functions[0].body[2][1][0],'wrapping_add');
 unknown.functions[0].body[2][1][0]='wrapping_unknown';
 reject('unknown-operator',save(file('unknown.json'),JSON.stringify(unknown)),manifest,'unsupported scalar expression',[]);
 const mismatch='flat update disagrees with the original borrow, reads or writes';
 const update='expected a closed scalar field update';
 const storage='invalid word update storage or value';
 const identity='invalid inherent integer method identity';
 const shape='expected one nested word update or a sibling copy and replacement';
 const change=(label,mutate,reason)=>{
  const u=JSON.parse(original);
  mutate(u,u.functions[0].body);
  assert.notDeepEqual(u,JSON.parse(original));
  reject(label,save(file(label+'.json'),JSON.stringify(u)),manifest,reason);
 };
 change('bad-width',u=>u.source_target.pointer_bytes=4,'Aeneas pointer admission requires explicit matching 64-bit source and Lean widths');
 change('wrong-operation',(_,b)=>b[2][1][0]='wrapping_sub',shape);
 change('wrong-slot',(_,b)=>b[2][1][1][2]=1,shape);
 change('wrong-sibling',(_,b)=>b[3][1][2][1]=['boolean',false],shape);
 change('companion',u=>u.functions[1].body[2][1]=2,'expected an independent checked u32 offset beside a mutable record');
 const forge=(label,mutate,reason)=>{
  const u=JSON.parse(original),spec=structuredClone(policy),input=JSON.parse(spec.source_artifacts.llbc);
  const decls=llbcDecls(input.translated.fun_decls);
  const inc=decls.find(d=>d?.item_meta.name.Untagged.elem.Ident?.[0]==='inc');
  const s=inc.body.Structured.body.statements;
  const call=s[4].kind.Call,method=decls[call.call.func.Regular.kind.Fun];
  mutate(inc,s,call,method,decls);
  assert.notDeepEqual(input,JSON.parse(spec.source_artifacts.llbc));
  const revised=save(file(label+'.llbc'),input);
  spec.source_artifacts.llbc=read(revised);
  u.source_target.llbc_sha256=hash(revised);
  u.source_target.llbc_bytes=Buffer.byteLength(spec.source_artifacts.llbc);
  reject(label,save(file(label+'.json'),JSON.stringify(u)),save(file(label+'-manifest.json'),spec),reason);
 };
 // Rebind all digests to the forged LLBC. The companion must still
 // prove that the copied operand uses the genuine primitive dictionary.
 forge('companion-copy',(_f,_s,_call,_method,decls)=>{
  const plus=decls.find(d=>d?.item_meta.name.Untagged.elem.Ident?.[0]==='plus');
  const [step]=plus.body.Structured.body.statements.filter(x=>x.kind.Assign?.[1]?.BinaryOp);
  const role=step.kind.Assign[1].BinaryOp[1].Copy[1].Untagged.kind.TraitImpl;
  assert(Number.isSafeInteger(role.id));
  role.id++;
 },'expected an independent checked u32 offset beside a mutable record');
 forge('read-only',f=>f.signature.inputs[0].Untagged.Ref[2]='Shared',update);
 forge('unsafe',f=>f.signature.is_unsafe=true,update);
 forge('unwind',(f,s,c)=>c.on_unwind.statements.shift(),storage);
 forge('move',(f,s)=>{
  const use=s[3].kind.Assign[1].Use[0];
  use.Move=use.Copy;delete use.Copy;
 },storage);
 forge('literal',(f,s,c)=>c.call.args[1].Const.Untagged.kind.Integer.Unsigned[1]='3',mismatch);
 forge('wrong-method',(f,s,c,m)=>m.item_meta.name.Untagged.elem.Ident[0]='wrapping_sub',identity);
 forge('wrong-binder',(f,s,c,m)=>m.item_meta.name.Untagged.elem.Ident[1]=1,identity);
 forge('local-method',(f,s,c,m)=>m.item_meta.is_local=true,identity);
 forge('return-type',(f,s,c,m)=>m.signature.output.Untagged.Scalar='Bool','invalid inherent integer method signature or call');

 // Both functions contain literal 1. Only the method operand changes.
 const from='["literal",1]',to='["literal",2]';
 const forged=mutateProgramCertificate(read(cert),0,'.literal ⟨1, by decide⟩','.literal ⟨2, by decide⟩',from,to);
 const bad=save(file('WrongIncrement.lean'),forged);
 const coherent=save(file('BytesOnly.lean'),withoutSourceProofs(forged));
 const first=JSON.stringify(JSON.parse(original).functions[0]);
 writeFileSync(doc,replaceUnique(original,first,replaceUnique(first,from,to,'delta'),'store root'));
 try {
  checked('coherent-bytes',coherent,'callee-only');
  falseClaim(invoke('forged-source','lean',[...kernel,bad],env),'different increment',bad,'source_eq0');
  falseClaim(invoke('stale-bytes','lean',[...kernel,cert],env),'stale increment',cert,'json_matches');
  reject('wrong-delta',doc,manifest,mismatch);
 }finally{writeFileSync(doc,original)}
 checked('restored',cert);
}
