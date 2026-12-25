// The sample library stays on this device. Files are not uploaded.
const localSamples=new Map();
let dbPromise;
function database(){
 if(!dbPromise)dbPromise=new Promise((resolve,reject)=>{
  const request=indexedDB.open('vetch-sequencer-audio',1);
  request.onupgradeneeded=()=>request.result.createObjectStore('samples');
  request.onsuccess=()=>resolve(request.result);request.onerror=()=>reject(request.error);
 });
 return dbPromise;
}
async function stored(id){
 try{
  const db=await database();
  return await new Promise((resolve,reject)=>{
   const q=db.transaction('samples','readonly').objectStore('samples').get(id);
   q.onsuccess=()=>resolve(q.result);q.onerror=()=>reject(q.error);
  });
 }catch{return null;}
}
export async function stashSample(id,file,buffer){
 localSamples.set(id,buffer);
 try{
  const db=await database();
  await new Promise((resolve,reject)=>{
   const tx=db.transaction('samples','readwrite'),store=tx.objectStore('samples');
   // Bound retained media. The current session still works if the browser refuses a save.
   const count=store.count();
   count.onsuccess=()=>{if(count.result<20)store.put(file,id);else tx.abort();};
   tx.oncomplete=resolve;tx.onabort=tx.onerror=()=>reject(tx.error??Error('Sample storage limit'));
  });
  return true;
 }catch{return false;}
}
export function sampleBuffer(id){return localSamples.get(id);}
export async function restoreSample(id,context){
 if(!id||localSamples.has(id))return;
 const file=await stored(id);
 if(!file)return;
 try{localSamples.set(id,await context.decodeAudioData(await file.arrayBuffer()));}catch{}
}
