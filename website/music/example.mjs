// Original deterministic synthesis. No recording, media asset, or network input.
export function exampleTracks(){
 const sr=22050, seconds=12, context=new OfflineAudioContext(1,sr*seconds,sr);
 const bass=context.createBuffer(1,sr*seconds,sr), melody=context.createBuffer(1,sr*seconds,sr), beat=context.createBuffer(1,sr*seconds,sr);
 const a=bass.getChannelData(0), b=melody.getChannelData(0), c=beat.getChannelData(0);
 const tau=Math.PI*2, hz=n=>440*2**((n-69)/12);
 const tones=[45,45,52,45,48,48,55,48], keys=[69,72,76,79,76,74,72,67,71,74,77,81,79,77,74,71];
 let seed=9617;
 for(let i=0;i<a.length;i++){
  const t=i/sr, step=Math.floor(t*8), pulse=t-step/8, quarter=t%0.5, bar=Math.floor(t/2);
  const f=hz(tones[Math.floor(step/4)%8]), k=hz(keys[(step+bar*3)%16]);
  const attack=Math.min(1,quarter*170), pluck=Math.min(1,pulse*260)*Math.exp(-pulse*27);
  const fade=Math.min(1,t*220,(seconds-t)*10);
  a[i]=fade*attack*Math.exp(-quarter*3)*.39*(Math.sin(tau*f*quarter)+.22*Math.sin(tau*f*2*quarter));
  b[i]=fade*pluck*(step%4!==2?.22:.06)*(Math.sin(tau*k*pulse+1.5*Math.sin(tau*k*2*pulse))+.24*Math.sin(tau*k*3*pulse));
  seed=(Math.imul(seed,1664525)+1013904223)>>>0;const rnd=seed/2147483648-1;
  const kick=Math.min(1,quarter*290)*Math.exp(-quarter*22)*Math.sin(tau*(47*quarter+1.6*(1-Math.exp(-quarter*35))));
  const hat=Math.min(1,pulse*430)*Math.exp(-pulse*65)*rnd;
  c[i]=fade*(.44*kick+(step%2?.12:.035)*hat+(step%8===4?.13*attack*Math.exp(-quarter*36)*rnd:0));
 }
 return [['Low current',bass],['Glass keys',melody],['Paper drums',beat]];
}
