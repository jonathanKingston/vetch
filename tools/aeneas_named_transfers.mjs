// Shared by the original direct reader checks and the public package.
import {absent, pair, refusal, save} from './cli_parity/checks.mjs';

export function checkTransfers({f, file, data, selected, ordinary, policy, manifest}) {
  const invoke=(source,doc,selection,dest,auth)=>
    [source,doc,selection,dest,'--host-bindings',auth,'--functional-callbacks'];
  const mismatch='functional callbacks disagree with the original named transfers';
  const stale='Aeneas source artifact byte binding mismatch';
  const controls=[
    ['lost',p=>p.steps.pop()],
    ['order',p=>p.steps.reverse()],
    ['occurrence',p=>p.steps.at(-1).occurrence=p.steps.at(-2).occurrence],
    ['target',p=>p.steps[0].target=p.steps[1].target],
    ['host',p=>p.steps[0].host=p.steps[1].host],
    ['handler',p=>p.steps[0].handler=p.steps[1].handler],
    ['increment',p=>p.steps[0].action[1]++],
    ['counter',p=>p.steps[0].action[0]=(p.steps[0].action[0]+1)%p.words.length],
    ['event',p=>p.steps.find(s=>s.action[2]).action[2]=null],
    ['initial',p=>p.words[0][1]++],
    ['handles',p=>p.handles=p.raw],
    ['raw',p=>p.raw=p.handles],
    ['export',(_,m)=>m.exports[0].name='other'],
    ['stale-lean',(_,m)=>m.source_artifacts.lean_module+=' ',stale],
    ['stale-llbc',(_,m)=>m.source_artifacts.llbc+=' ',stale],
    ['authority',()=>{},'unapproved named callback authority',manifest],
  ];
  for (const [label,edit,reason=mismatch,authority=policy] of controls) {
    const d=structuredClone(data),m=structuredClone(selected),dest=file(label+'.mjs');
    edit(d.program,m);
    absent(pair(dest));
    const r=f.invoke(label,ordinary,invoke('aeneas',save(file(label+'.json'),d),
      save(file(label+'-spec.json'),m),dest,authority));
    refusal(r,label,'scalar unit refused: '+reason,pair(dest));
  }
  return controls.length;
}
