// Host binding only: marshal the selected map into isolated kernel instances.
export async function compareSignals(instantiate, road, lights, [period, green, demand]) {
 const TICKS=240;
 async function run(staggered) {
  const k=await instantiate();
  new Uint8Array(k.memory.buffer,k.roads(),road.length).set(road);
  new Uint8Array(k.memory.buffer,k.signals(),lights.length).set(lights);
  const exited=k.trial(period,green,demand,staggered,TICKS);
  return {exited,peak:k.trial_peak(),mean:k.trial_total()/TICKS};
 }
 return Promise.all([run(false),run(true)]);
}
