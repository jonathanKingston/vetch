const repos=['compiler','copse','docs','dom-bindings','scanner','runtime'];
const jobs=['build','unit','browser','verify','package','lint','integration'];
const platforms=['linux-x64','macos-arm64','windows-x64','linux-arm64'];
export function fixture(n){
 let seed=0x4319307b;
 const next=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed>>>8;};
 const rows=[];
 for(let i=0;i<n;i++){
   const repo=repos[next()%repos.length],job=jobs[next()%jobs.length],platform=platforms[next()%platforms.length];
   const dice=next()%100, failed=platform==='windows-x64'&&job==='browser'?dice<31:dice<9;
   const code=failed?'F':dice>=97?'S':'P';
   const base=[40,1000,18000,210000,50000,470,95000][jobs.indexOf(job)];
   const ms=code==='S'?0:base+(next()%(base+1));
   const malformed=['bad record','compiler||linux-x64|F|42','copse|build|linux-x64|F|3600001','docs|café|linux-x64|P|10','runtime|lint|linux-x64|?|9'];
   rows.push((i%117===116?malformed[Math.floor(i/117)%malformed.length]:[repo,job,platform,code,ms].join('|'))+(i%13===0?'\r\n':'\n'));
 }
 return new TextEncoder().encode(rows.join('')+'compiler|build|linux-x64|F|');
}
