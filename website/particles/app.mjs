const byId = id => document.getElementById(id);
const decoder = new TextDecoder();
const load = async name => {
  const r = await fetch(name);
  if (!r.ok) throw Error(`Could not load ${name}`);
  return r.arrayBuffer();
};
try {
  const uiBytes = await load('./ui.wasm');
  // Numeric IDs belong to ui.rs. The "js" URL selects the handwritten reference.
  const modes = ['wasm', 'js', 'emitted', 'js-vm', 'wasm-vm'];
  const backends = new Map();
  let activeMode;
  function ensure(mode) {
    if (!backends.has(mode)) {
      const entry = {};
      backends.set(mode, entry);
      entry.ready = loadBackend(mode).then(step=>{entry.step=step;}).catch(()=>{
        entry.failed=true;
        if(activeMode===mode)byId('status').textContent='Could not load the selected engine.';
      });
    }
    return backends.get(mode);
  }
  async function loadBackend(mode) {
    if (mode === 0) {
      const {instance:{exports:kernel}} = await WebAssembly.instantiate(await load('./particles.wasm'));
      const state = new Int32Array(kernel.memory.buffer,kernel.state(),4096*4);
      return (p,n,x,y,twist)=>{state.set(p);kernel.step(n,x,y,twist);p.set(state);};
    }
    if (mode === 1) return (await import('./reference.mjs')).step;
    const {loadStep} = await import('./adapter.mjs');
    const run = await loadStep(modes[mode]);
    return (state,_n,x,y,twist)=>run(state,x,y,twist);
  }
  const colors = ['#f9f3e8','#f9f3e815','#2f52464a','#633b524e','#9e612d69'];
  const ids = ['engine','spin','play','reset'];
  const controls = byId('controls');
  let ui, ctx;
  const str = (ptr,len) => decoder.decode(new Uint8Array(ui.memory.buffer,ptr,len));
  const {instance:{exports:uiExports}} = await WebAssembly.instantiate(uiBytes,{env:{
    canvas(w,h,ptr,len) {
      const c = document.createElement('canvas');
      c.id='scene'; c.width=w; c.height=h; c.setAttribute('aria-label',str(ptr,len));
      byId('canvas-slot').replaceChildren(c);
      ctx=c.getContext('2d');
      c.addEventListener('pointermove',event=>{
        if(event.pointerType==='touch'&&!event.buttons)return;
        const r=c.getBoundingClientRect();
        ui.pointer((event.clientX-r.left)/r.width,(event.clientY-r.top)/r.height);
      });
      c.addEventListener('pointerleave',()=>ui.pointer(.5,281/563));
    },
    control(kind,id,ptr,len,low,high,initial) {
      const control=document.createElement(['select','input','button'][kind]);
      const text=str(ptr,len);
      control.id=ids[id];
      if(kind===2){
        control.type='button'; control.textContent=text;
        control.addEventListener('click',()=>{
          if(id===3){ui.reset();}
          else ui.input(id,0);
        });
        controls.append(control);
      } else {
        const label=document.createElement('label');
        if(kind===1){control.type='range';control.min=low;control.max=high;control.value=initial;}
        control.addEventListener(kind===1?'input':'change',()=>ui.input(id,Number(control.value)));
        label.append(text+' ',control); controls.append(label);
      }
    },
    option(id,value,ptr,len) {
      const select=byId(ids[id]), option=new Option(str(ptr,len),value);
      if(modes[value]==='emitted')select.prepend(option);
      else select.add(option);
    },
    status(running,engine,count) {
      activeMode=engine;
      const select=byId('engine');
      select.value=String(engine);
      const text=count.toLocaleString()+' points · '+select.selectedOptions[0].textContent;
      const entry=ensure(engine);
      if(entry.step)byId('status').textContent=text;
      else {
        byId('status').textContent='Loading selected engine…';
        entry.ready.then(()=>{
          if(activeMode===engine)byId('status').textContent=entry.failed?'Could not load the selected engine.':text;
        });
      }
      byId('play').textContent=running?'Pause':'Resume';
    },
    step(mode,n,x,y,twist) {
      backends.get(mode)?.step?.(points(),n,x,y,twist);
    },
    fill(color) { ctx.fillStyle=colors[color]; },
    rect(x,y,w,h) { ctx.fillRect(x,y,w,h); },
    marks(ptr,count,size) {
      const xy = new Float32Array(ui.memory.buffer,ptr,count*2);
      for(let i=0;i<xy.length;i+=2)ctx.fillRect(xy[i],xy[i+1],size,size);
    },
  }});
  ui=uiExports;
  const points=()=>new Int32Array(ui.memory.buffer,ui.positions(),4096*4);
  const requested = new URLSearchParams(location.search).get('engine');
  const initialMode = modes.indexOf(modes.includes(requested) ? requested : 'emitted');
  ui.setup(Number(matchMedia('(prefers-reduced-motion: reduce)').matches), initialMode);
  ui.reset();
  byId('ui-size').textContent=uiBytes.byteLength.toLocaleString()+' B';
  requestAnimationFrame(function tick(ms){ui.tick(ms);requestAnimationFrame(tick);});
} catch (err) { byId('status').textContent='Could not start the simulation.'; throw err; }
