const lim=(v,a,b)=>Math.max(a,Math.min(b,v)), trunc=Math.trunc;
export function step(p,n,cx,cy,spin){
  cx=lim(cx,0,256000);cy=lim(cy,0,144000);spin=lim(spin,-32,32);
  for(let i=0;i<Math.min(n,4096)*4;i+=4){
    const x=lim(p[i],0,256000),y=lim(p[i+1],0,144000);
    const dx=cx-x,dy=cy-y;
    const vx=lim(trunc(lim(p[i+2],-3100,3100)*248/256)+trunc(dx/220)-trunc(dy*spin/5600),-3100,3100);
    const vy=lim(trunc(lim(p[i+3],-3100,3100)*248/256)+trunc(dy/220)+trunc(dx*spin/5600),-3100,3100);
    p[i]=lim(x+vx,0,256000);p[i+1]=lim(y+vy,0,144000);
    p[i+2]=p[i]===x+vx?vx:-trunc(vx/2);p[i+3]=p[i+1]===y+vy?vy:-trunc(vy/2);
  }
}
