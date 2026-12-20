// Treat role suggestions as identifiers, never as Lean syntax or terms.
// The checker resolves their actual owners, projections and callees.
import assert from 'node:assert/strict';
import {join} from 'node:path';
import {copyFileSync} from 'node:fs';
import {requireLeanSuccess} from './lean_rejection.mjs';
import {load,read,root,save} from './cli_parity/checks.mjs';

export function mapCertificate({module,namespace,root:name,model,row,items,flag}) {
  for (const id of [module,namespace,name,model,row,items,flag]) {
    assert(typeof id === 'string' && /^[A-Za-z][A-Za-z0-9_]*$/.test(id),'expected a simple source identifier');
  }
  const targets={Module:module,Root:namespace+'.'+name,Model:namespace+'.'+model,
    Row:namespace+'.'+row,Items:items,Flag:flag};
  return read(join(root,'proof/AeneasBooleanMap.lean.in')).replace(/@([A-Za-z]+)@/g,(_,part)=>{
    assert(Object.hasOwn(targets,part));
    return targets[part];
  });
}

// Compile against the extracted module in the fixture's own directory.
// Only return an emission input after the source and byte checks succeed.
const dependencies=['AeneasVectorWriteback','AeneasCapturedIndex','AeneasVectorRemoveBinding',
  'AeneasDrainWitness','AeneasDrainLayout','AeneasLiveSetAllWitness'];
export function certifyMap(f,file,roles,header) {
  const kernel=(name,path,options=[])=>f.invoke(name,'lean',[...f.kernel,...options,path]);
  for (const name of dependencies) {
    const src=name+'.lean';
    copyFileSync(join(root,'proof',src),file(src));
    f.run(name,'lean',[...f.kernel,'-o',file(name+'.olean'),file(src)]);
  }
  const text=mapCertificate(roles);
  const proof=save(file('MapProof.lean'),text);
  const compiled=kernel('source-proof',proof,['-o',file('MapProof.olean')]);
  const done=requireLeanSuccess(compiled,'source-proof',"'BooleanMapArtifact.bounds_before_index'");
  const claims=[...done.matchAll(/^'BooleanMapArtifact\.(\w+)' depends on axioms: \[([^\]]+)\]$/gm)];
  assert.deepEqual(claims.map(c=>c[1]),['source_step','source_loop','source_eq','full_width_cursor','bounds_before_index']);
  for (const [,,axioms] of claims) {
    assert(axioms.split(', ').every(n=>['propext','Classical.choice','Quot.sound'].includes(n)));
  }
  const reader=save(file('ReadMap.lean'),"import MapProof\n\ndef main : IO Unit := IO.print BooleanMapArtifact.document\n");
  const bytes=f.run('read-map','lean',[...f.kernel,'--run',reader]);
  assert.equal(bytes,f.run('repeat-map','lean',[...f.kernel,'--run',reader]));
  const doc=save(file('unit.json'),bytes);
  assert.deepEqual(load(doc).source_target,header);
  const exact="import MapProof\n\nnamespace BooleanMapArtifact\n\ntheorem json_matches : document = include_str \"unit.json\" := by rfl\n\n#print axioms json_matches\n\nend BooleanMapArtifact\n";
  const match=requireLeanSuccess(kernel('bytes',save(file('MapBytes.lean'),exact)),
    'map bytes',"'BooleanMapArtifact.json_matches' does not depend on any axioms");
  assert(!match.includes('sorryAx'));
  assert.equal(read(doc),bytes);
  return {output:doc,text,exact,kernel};
}
