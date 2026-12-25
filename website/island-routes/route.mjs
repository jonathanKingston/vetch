const get = id => document.getElementById(id);
const map = get('map'), width = 32, height = 20, cells = width * height;
const colors = ['#b9d2c7','#e8d9a6','#a3a66a','#756e51'];
const weights = [0,1,3,7];
let seed = 0, start = 0, end = 0, cursor = null;
const ns = 'http://www.w3.org/2000/svg';
function shape(parent, tag, attrs) {
    const element = document.createElementNS(ns, tag);
    for (const [key,value] of Object.entries(attrs)) element.setAttribute(key,value);
    parent.append(element);
    return element;
}
const layers = Array.from({length:3},()=>shape(map,'g',{'aria-hidden':'true'}));
const center = node => [(node%width)*20+10, Math.floor(node/width)*20+10];
try {
const response = await fetch('./route.wasm');
if (!response.ok) throw Error('could not load engine');
const bytes = await response.arrayBuffer();
get('bytes').textContent = bytes.byteLength.toLocaleString();
const {instance:{exports:engine}} = await WebAssembly.instantiate(bytes);
const terrain = new Uint8Array(engine.memory.buffer, engine.terrain_ptr(), cells);
const path = new Uint16Array(engine.memory.buffer, engine.path_ptr(), cells);
const explored = new Uint8Array(engine.memory.buffer, engine.explored_ptr(), cells);

function island(){
    layers[0].replaceChildren();
    for(let i=0;i<cells;i++){
        const x=i%width,y=Math.floor(i/width), theta=seed*.83;
        const shore = ((x-15.5)/15)**2 + ((y-9.5)/9)**2;
        const ripple = Math.sin(x*.36+theta)*Math.cos(y*.52-theta);
        const ridge = Math.sin(x*.44+y*.21+theta)+Math.cos(y*.65-x*.13-theta);
        const t = shore > .94+ripple*.21 ? 0 : ridge > .95 ? 3 : ridge > .15 ? 2 : 1;
        terrain[i]=weights[t];
        shape(layers[0],'rect',{x:x*20,y:y*20,width:20,height:20,fill:colors[t],stroke:colors[t],'stroke-width':.2});
    }
    start = 9*width+4; end = 10*width+27; cursor = null;
    draw();
}
function draw(){
    layers[1].replaceChildren(); layers[2].replaceChildren();
    const len=engine.solve(start,end,Number(get('strategy').value));
    if(get('show').checked) for(let i=0;i<cells;i++) if(explored[i]){
        const [cx,cy]=center(i);shape(layers[1],'circle',{cx,cy,r:2.4,fill:'#393735',opacity:.4});
    }
    if(len){
        const nodes=Array.from(path.subarray(0,len));
        const points=nodes.map(n=>center(n).join(',')).join(' ');
        for(const [stroke,s] of [['#f9f0dc',9],['#7e3c55',5]])shape(layers[2],'polyline',{points,fill:'none',stroke,'stroke-width':s,'stroke-linejoin':'round','stroke-linecap':'round'});
        const effort=nodes.slice(0,-1).reduce((a,n)=>a+terrain[n],0);
        get('status').textContent=`${len-1} steps · ${effort} effort`;
    }else get('status').textContent='No route between these points.';
    for(const [point,label] of [[start,'A'],[end,'B']]){
        const [cx,cy]=center(point);
        shape(layers[2],'circle',{cx,cy,r:10,fill:'#242a28',stroke:'#fbf5e8','stroke-width':2});
        shape(layers[2],'text',{x:cx,y:cy+4,fill:'#fff','font-size':11,'text-anchor':'middle'}).textContent=label;
    }
    if(cursor!==null){const [x,y]=center(cursor);shape(layers[2],'rect',{x:x-11,y:y-11,width:22,height:22,fill:'none',stroke:'#242a28','stroke-width':2,'stroke-dasharray':'3 2'});}
}
function place(i){if(!terrain[i]){get('status').textContent='Choose a point on land.';return;}
    if(get('marker').value==='start')start=i;else end=i;draw();
}
map.addEventListener('click',e=>{
    const rect=map.getBoundingClientRect();
    const x=Math.floor(width*(e.clientX-rect.left)/rect.width),y=Math.floor(height*(e.clientY-rect.top)/rect.height);
    if(x>=0&&x<width&&y>=0&&y<height)place(y*width+x);
});
map.addEventListener('keydown',e=>{
    if(!['ArrowUp','ArrowDown','ArrowLeft','ArrowRight','Enter',' '].includes(e.key))return;
    e.preventDefault();cursor??=get('marker').value==='start'?start:end;
    const x=cursor%width,y=Math.floor(cursor/width);
    if(e.key==='Enter'||e.key===' '){place(cursor);return;}
    cursor=Math.min(height-1,Math.max(0,y+(e.key==='ArrowDown'?1:e.key==='ArrowUp'?-1:0)))*width+
        Math.min(width-1,Math.max(0,x+(e.key==='ArrowRight'?1:e.key==='ArrowLeft'?-1:0)));draw();
});
get('strategy').addEventListener('change',draw); get('show').addEventListener('change',draw);
get('next').addEventListener('click',()=>{ seed=(seed+1)%16;island(); });
island();
} catch { get('status').textContent='Could not load the route engine.'; }
