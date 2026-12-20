import assert from 'node:assert/strict';
import {copyFileSync} from 'node:fs';
import {join} from 'node:path';
import {bindFrontRemoval} from './aeneas_front_removal.mjs';
import {requireLeanSuccess} from './lean_rejection.mjs';
import {target64} from './aeneas_target64_fixture.mjs';
import {hash,load,read,root,save} from './cli_parity/checks.mjs';

export function indexedTemplates({module,original,namespace,model,row,items,key,flag,remove,toggle,clear,change}) {
  for (const id of [module,original,namespace,model,row,items,key,flag,remove,toggle,clear,change]) {
    assert(typeof id==='string' && /^[A-Za-z][A-Za-z0-9_]*$/.test(id),'expected a simple indexed role identifier');
  }
  assert.notEqual(module,original);
  const qualify=name=>namespace+'.'+name;
  const targets={Module:module,Original:original,Namespace:namespace,Model:qualify(model),Row:qualify(row),
    Items:items,Key:key,Flag:flag,Change:qualify(change),Clear:qualify(clear),Toggle:qualify(toggle),Remove:qualify(remove)};
  const fill=name=>read(join(root,'proof',name+'.lean.in')).replace(/@([A-Za-z]+)@/g,(_,part)=>{
    assert(Object.hasOwn(targets,part));
    return targets[part];
  });
  return {sites:fill('AeneasIndexedSites'),proof:fill('AeneasIndexedEdits')};
}

// The pristine extraction supplies the actual opaque declaration and its
// call sites. Only the second module imports the ordered removal model.
export function certifyIndexed(f,file,roles) {
  const {module,original}=roles;
  const {sites,proof}=indexedTemplates(roles);
  const kernel=(name,path,args=[])=>f.invoke(name,'lean',[...f.kernel,...args,path]);
  const check=(name,text,ledger)=>{
    const src=save(file(name+'.lean'),text);
    return requireLeanSuccess(kernel(name,src,['-o',file(name+'.olean')]),name,ledger);
  };
  const emit=(name,term,dest)=>{
    const reader=save(file(name+'.lean'),'import '+(term==='IndexedArtifact.document'?'IndexedProof':'IndexedSites')+'\n\ndef main : IO Unit := IO.print '+term+'\n');
    const bytes=f.run(name,'lean',[...f.kernel,'--run',reader]);
    assert.equal(bytes,f.run(name+'-repeat','lean',[...f.kernel,'--run',reader]));
    return save(file(dest),bytes);
  };
  for (const name of ['AeneasVectorRemoveBinding','AeneasDrainWitness','AeneasDrainLayout',
    'AeneasLiveIndexedRemovalWitness','AeneasVectorWriteback','AeneasCapturedIndex']) {
    const src=name+'.lean';
    copyFileSync(join(root,'proof',src),file(src));
    f.run(name,'lean',[...f.kernel,'-o',file(name+'.olean'),file(src)]);
  }
  check('IndexedSites',sites,'Checked original indexed update sites and both wrappers');
  const rolesFile=emit('ReadSites','IndexedSites.roles','roles.json');
  const roleBytes="import IndexedSites\n\ntheorem indexed_sites_match : IndexedSites.roles = include_str \"roles.json\" := by rfl\n\n#print axioms indexed_sites_match\n";
  check('RoleBytes',roleBytes,"'indexed_sites_match' does not depend on any axioms");
  const pristine=read(file(original+'.lean'));
  const source=save(file(module+'.lean'),bindFrontRemoval(pristine));
  copyFileSync(file(original+'.llbc'),file(module+'.llbc'));
  f.run(module,'lean',[...f.kernel,'-o',file(module+'.olean'),source]);
  const bound=target64(f,file,module);
  const receipt=check('IndexedProof',proof,"'IndexedArtifact.before_index'");
  const claims=[...receipt.matchAll(/^'IndexedArtifact\.(\w+)' depends on axioms: \[([^\]]+)\]$/gm)];
  assert.deepEqual(claims.map(m=>m[1]),['remove_binding','change_step','clear_step','change_loop','clear_loop',
    'change_eq','remove_eq','toggle_eq','clear_eq','full_width','before_index']);
  for(const [,,axioms] of claims) assert(axioms.split(', ').every(n=>['propext','Classical.choice','Quot.sound'].includes(n)));
  const output=emit('ReadIndexed','IndexedArtifact.document','unit.json');
  const unitBytes="import IndexedProof\n\ntheorem indexed_document_matches : IndexedArtifact.document = include_str \"unit.json\" := by rfl\n\n#print axioms indexed_document_matches\n";
  check('UnitBytes',unitBytes,"'indexed_document_matches' does not depend on any axioms");
  assert.equal(read(source),bindFrontRemoval(read(file(original+'.lean'))));
  assert.equal(hash(file(original+'.llbc')),bound.header.llbc_sha256);
  assert.equal(hash(source),bound.header.lean_sha256);
  assert.deepEqual(load(output),{indexed_updates:load(rolesFile),source_target:bound.header});
  return {...bound,output,kernel,sites,proof,roleBytes,unitBytes};
}
