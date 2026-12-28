// Verify canonical Vec::remove metadata and the separate Lean binding candidate.
import { llbcDecls, llbcPath } from './llbc.mjs';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { delimiter, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { requireLeanSuccess, requireProcessSuccess } from './lean_rejection.mjs';

assert.equal(process.argv.length, 8, 'usage: aeneas_vector_remove_binding.mjs LEAN LEAN_PATH_FILE CHECKED_BROWSER BROWSER_LLBC FRESH_DIR RUSTC');
const [lean, importsFile, browser, browserLlbc, fresh, rustc] = process.argv.slice(2).map(path => resolve(path));
const root = fileURLToPath(new URL('..', import.meta.url));
const out = mkdtempSync(join(tmpdir(), 'aeneas-vec-remove-binding-'));
const read = path => readFileSync(path, 'utf8');
const json = path => JSON.parse(read(path));
const sha = path => createHash('sha256').update(readFileSync(path)).digest('hex');
const freshLlbc = join(fresh, 'default.llbc');
const binding = join(root, 'proof/AeneasVectorRemoveBinding.lean');
const model = join(root, 'proof/AeneasVectorRemove.lean');
const fixture = join(root, 'tools/fixtures/AeneasVectorRemoveBindingChecks.lean');
const native = join(root, 'tools/fixtures/aeneas-vector-remove.rs');

const accepted = json(join(browser, 'accepted.json'));
assert.equal(accepted.complete, true);
assert.equal(sha(join(browser, 'TodoDom.lean')), accepted.generated);
assert.equal(sha(join(browser, 'TodoDom.olean')), accepted.objects.TodoDom);
const rustId = spawnSync(rustc, ['-Vv'], {encoding:'utf8', timeout:10000});
assert.match(requireProcessSuccess(rustId, 'Rust identity'), /commit-hash: 739adecd444342128b4ef32cbbd8352856cb1651/);
const sysroot = spawnSync(rustc, ['--print', 'sysroot'], {encoding:'utf8', timeout:10000});
const rustVec = join(requireProcessSuccess(sysroot, 'Rust sysroot').trim(), 'lib/rustlib/src/rust/library/alloc/src/vec/mod.rs');
const rustBody = read(rustVec);
assert.match(rustBody.split('\n')[2326], /pub fn remove\(&mut self, index: usize\) -> T/);
assert.match(rustBody, /pub fn remove\(&mut self, index: usize\) -> T[\s\S]{0,700}match self\.try_remove\(index\)[\s\S]{0,100}None => assert_failed/);
assert.match(rustBody, /pub fn try_remove\(&mut self, index: usize\)[\s\S]{0,900}if index >= len[\s\S]{0,1000}ptr::read\(ptr\)[\s\S]{0,500}ptr::copy\(ptr\.add\(1\), ptr, len - index - 1\)[\s\S]{0,250}self\.set_len\(len - 1\)/);

const tag = type => ({Untagged:type});
const varTy = slot => tag({TypeVar:{Free:slot}});
const usize = tag({Scalar:{Integer:{Unsigned:'Usize'}}});
const types = (...items) => ({regions:[],types:items,const_generics:[],trait_refs:[]});
const nominal = (id, ...args) => tag({Adt:{id,generics:types(...args),builtin:null}});
const ident = name => ({Ident:[name,0]});
function only(items) {
  assert.equal(items.length,1);
  return items[0];
}
function typeAt(types, path) {
  const expected = path.map(ident);
  return only(types.filter(type => type && JSON.stringify(llbcPath(type.item_meta.name)) === JSON.stringify(expected)));
}
function inputs(document) {
  assert.equal(document.charon_version, '0.1.343');
  assert.equal(document.has_errors,false);
  const source = document.translated;
  assert.equal(source.preset,'Aeneas');
  const vec = typeAt(llbcDecls(source.type_decls),['alloc','vec','Vec']);
  const allocator = typeAt(llbcDecls(source.type_decls),['alloc','alloc','Global']);
  assert.equal(vec.item_meta.is_local,false);
  assert.equal(vec.kind,'Opaque');
  assert.deepEqual(vec.generics.types,[{index:0,name:'T',variance:'Covariant'}]);
  assert.equal(allocator.item_meta.is_local,false);
  assert.deepEqual(allocator.kind,{Struct:[]});
  const declaration = only(llbcDecls(source.fun_decls).filter(decl => {
    if (!decl) return false;
    const [allocation, path, owner, method, ...rest] = llbcPath(decl.item_meta.name);
    return !rest.length && allocation?.Ident?.[0]==='alloc' && path?.Ident?.[0]==='vec'
      && owner?.Impl?.Ty && method?.Ident?.[0]==='remove';
  }));
  const meta = declaration.item_meta;
  const [allocation,path,impl,method] = llbcPath(meta.name);
  assert.deepEqual([allocation,path,method], ['alloc','vec','remove'].map(ident));
  assert.equal(meta.is_local,false);
  assert.equal(meta.is_extern,false);
  assert.equal(meta.opacity,'Foreign');
  assert.equal(declaration.body,'Opaque');
  const typeParams = ['T','A'].map((name,index) => ({index,name,variance:'Unknown'}));
  const owner = nominal(vec.def_id,varTy(0));
  assert.deepEqual(declaration.src,{InherentImpl:{self_ty:owner}});
  assert.equal(impl.Impl.Ty.kind,'InherentImplBlock');
  assert.deepEqual(impl.Impl.Ty.skip_binder,nominal(vec.def_id,tag({TypeVar:{Bound:[0,0]}})));
  assert.deepEqual(impl.Impl.Ty.params,{
    regions:[],types:typeParams,const_generics:[],trait_clauses:[],outlives:[],trait_type_constraints:[],
  });
  assert.deepEqual(declaration.generics,{
    regions:[{index:0,name:null,variance:'Covariant',mutability:'Unknown',late_bound:true}],
    types:typeParams,const_generics:[],trait_clauses:[],
    outlives:[0,1].map(slot => ({regions:[],outlives:[],skip_binder:[{Llo:varTy(slot)},{Var:{Free:0}}]})),
    trait_type_constraints:[],
  });
  assert.deepEqual(declaration.signature,{
    is_unsafe:false,abi:'Rust',is_variadic:false,inputs:[tag({Ref:[{Var:{Free:0}},owner,'Mut']}),usize],
    output:varTy(0),
  });
  const span = meta.span.Untagged.data;
  assert.deepEqual(span.beg,{line:2327,col:4});
  assert.deepEqual(span.end,{line:2327,col:47});
  const file = source.files[span.file_id];
  assert.deepEqual([file.crate_name,file.name.Local],['alloc','/rustc/library/alloc/src/vec/mod.rs']);
  return {source,vec,allocator,declaration};
}

function callSites(document) {
  const {source,vec,allocator,declaration} = inputs(document);
  const sites = [];
  function scan(node, owner) {
    if (!node || typeof node !== 'object') return;
    const call = node.kind?.Call;
    const ref = call?.call.func.Regular;
    if (ref?.kind.Fun === declaration.def_id) {
      const [region] = ref.generics.regions;
      const [row, alloc] = ref.generics.types;
      assert.deepEqual(ref.generics,{...types(row,alloc),regions:[region]});
      assert.deepEqual(alloc,nominal(allocator.def_id));
      assert(Number.isInteger(region.Body) && region.Body < owner.body.Structured.bound_body_regions);
      const [vector,index] = call.call.args;
      assert.equal(call.call.args.length,2);
      assert.equal(call.call.safety,'Inherit');
      const [borrowRegion,,mode] = vector.Move.ty.Untagged.Ref;
      assert.deepEqual(vector.Move.ty,tag({Ref:[borrowRegion,nominal(vec.def_id,row),'Mut']}));
      assert.equal(mode,'Mut');
      assert(Number.isInteger(borrowRegion.Body) && borrowRegion.Body < owner.body.Structured.bound_body_regions);
      assert.deepEqual(index.Const?.Untagged.ty ?? index.Move?.ty,usize);
      assert.deepEqual(call.dest.ty,row);
      sites.push({declaration:declaration.def_id,caller:owner.def_id,statement:node.id,row:row.Untagged.Adt.id});
    }
    for (const next of Object.values(node)) scan(next,owner);
  }
  for (const local of llbcDecls(source.fun_decls).filter(item => item?.item_meta.is_local && item.body.Structured)) {
    scan(local.body.Structured,local);
  }
  return sites;
}
const original = json(browserLlbc), generated = json(freshLlbc);
assert.equal(callSites(original).length,3);
assert.equal(callSites(generated).length,1);

const forgeries = {
  'wrong library span': record => { record.item_meta.span.Untagged.data.beg.col += 1; },
  'narrowed index': record => { record.signature.inputs[1].Untagged.Scalar.Integer.Unsigned = 'U32'; },
  'wrong removed row': record => { record.signature.output.Untagged.TypeVar.Free = 1; },
  'forged local provenance': record => { record.item_meta.is_local = true; },
};
for (const mutate of Object.values(forgeries)) {
  const forged = structuredClone(generated);
  mutate(inputs(forged).declaration);
  assert.throws(() => inputs(forged), {code:'ERR_ASSERTION'});
}

const env = { ...process.env, LEAN_PATH: [out,browser,fresh,read(importsFile).trim()].join(delimiter) };
const files = {browserLlbc,freshLlbc,rustVec,rustc,lean,binding,model,fixture,native,
  browserLean:join(browser,'TodoDom.lean'),browserObject:join(browser,'TodoDom.olean'),
  freshLean:join(fresh,'RemoveFresh.lean'),freshObject:join(fresh,'RemoveFresh.olean')};
const report = { complete:false, metadataRefusals:Object.keys(forgeries),
  inputs:Object.fromEntries(Object.entries(files).map(([key,path])=>[key,{path,sha256:sha(path)}])),
  sites:{original:callSites(original),fresh:callSites(generated)},checks:[] };
function run(name, command, args) {
  const result=spawnSync(command,args,{cwd:out,env,encoding:'utf8',timeout:30000});
  writeFileSync(join(out,name+'.stdout'),result.stdout ?? '');
  writeFileSync(join(out,name+'.stderr'),result.stderr ?? '');
  report.checks.push({name,args,status:result.status,signal:result.signal,error:result.error?.message});
  writeFileSync(join(out,'report.json'), JSON.stringify(report,null,2)+'\n');
  return result;
}
function kernel(file, compile) {
  const name=file.split('/').at(-1).replace(/\.lean$/,'');
  const path=join(out,name+'.lean');
  writeFileSync(path,read(file));
  const args=['-j1','-M4096','-DElab.async=false','-DwarningAsError=true','--root='+out];
  if (compile) args.push('-o',join(out,name+'.olean'));
  args.push(path);
  return run(name,lean,args);
}
requireProcessSuccess(run('native-build',rustc,['--edition=2024','-C','overflow-checks=on','--test',native,'-o',join(out,'native-remove')]),'native build');
assert.match(requireProcessSuccess(run('native-remove',join(out,'native-remove'),[]),'native remove'),/3 passed; 0 failed/);
requireLeanSuccess(kernel(model,true),'owned and live model',"'AeneasVectorRemove.live_inbounds_uses_original_receiver_and_index'");
requireProcessSuccess(kernel(binding,true),'canonical binding module');
requireLeanSuccess(kernel(fixture,false),'actual call binding','Checked two canonical opaque Vec::remove sites and five expression refusals');
report.complete=true;
writeFileSync(join(out,'report.json'), JSON.stringify(report,null,2)+'\n');
console.log('Checked pinned Rust/Charon removal binding and scoped owned/live semantics.');
console.log(out);
