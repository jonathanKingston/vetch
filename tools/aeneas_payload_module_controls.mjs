import {absent, pair, refusal, save} from './cli_parity/checks.mjs';

// Identical reader and observation controls for the isolated and public paths.
export function checkParts(f, file, emit, mode, parts, target) {
  const invalid = 'expected one payload document per public root from the same extraction';
  const stale = 'Aeneas source artifact byte binding mismatch';
  const mismatch = 'functional read disagrees with original payload observations';
  const change = (index,edit) => docs => {
    const object=JSON.parse(docs[index]);
    edit(Object.values(object)[0]);
    docs[index]=JSON.stringify(object);
  };
  const controls = [
    ['missing', docs=>docs.pop(), invalid],
    ['extra', docs=>docs.push(docs[0]), invalid],
    ['single', (docs,m)=>{docs.length=m.roots.length=m.exports.length=1;},invalid],
    ['non-document', docs=>{docs[7]='{}';}, invalid],
    ['last-malformed', docs=>{docs[7]=docs[7].slice(0,30);}, 'Aeneas payload maps: EOF while parsing a string at line 1 column 30'],
    ['other-target', change(7,d=>{d.source_target.llbc_sha256='0'.repeat(64);}),stale],
    ['stale-lean',(_,m)=>{m.source_artifacts.lean_module+=' ';}, stale],
    ['stale-rust',(_,m)=>{m.source_artifacts.llbc+=' ';},stale],
    ['missing-source',(_,m)=>{delete m.source_artifacts;},invalid],
    ['bad-boundary',(_,m)=>{m.boundary='checked_rust_text';},invalid],
    ['rename',(_,m)=>{m.exports[0].name='other';},invalid],
    ['duplicate',(_,m)=>{m.roots[5]=m.roots[0];},'duplicate/empty selected root'],
    ['wrong-function',(_,m)=>{m.exports[2].function=4;},invalid],
    ['drop-export',(_,m)=>m.exports.pop(),invalid],
    ['wrong-namespace',(_,m)=>{m.roots[1]='Foreign.event';},'expected a single top-level extraction namespace'],
    ['swap-documents', docs=>{[docs[0],docs[1]]=[docs[1],docs[0]];},'expected a closed nested payload constructor'],
    ['same-document', docs=>{docs[1]=docs[0];},'expected a closed scalar payload constructor'],
    ['renamed-child',change(1,d=>{for(const r of d.records.slice(8)) r.name=r.name.replace('Light','Forged');}),
      'nested payload disagrees with Rust signature or nominal layout'],
    ['earlier-flag',change(4,d=>{const b=d.functions[0].body[3][3];b[3]=b[3][3];}),mismatch],
    ['helper-read-order',change(4,d=>{
      const sum=d.functions[1].body[2][3];
      [sum[1],sum[2]]=[sum[2],sum[1]];
    }),mismatch],
  ];
  for (const [id,edit,error] of controls) {
    const docs = [...parts], selection = structuredClone(target);
    edit(docs,selection);
    const bad = file(id+'.mjs');
    absent(pair(bad));
    const args = ['aeneas',save(file(id+'.json'),docs),save(file(id+'-spec.json'),selection),bad,mode];
    refusal(f.invoke(id,emit,args),id,'scalar unit refused: '+error,pair(bad));
  }
  return controls.map(([name]) => name);
}
