import {calls} from '../module_link/vectors.mjs';

const max=0xffffffff,min=-0x80000000;
const px={x:6,y:7},high={x:max,y:3};
const text=[[''],['日本語\u0000🙂'],['e\u0301']];
export const isolated={
  mixed:[[-1,max,-1.5],[-1,1,0],[min,max,NaN]],
  max:[[NaN,3],[1,NaN],[0,-0],[-0,0],[-Infinity,Infinity]],
  truncate:[[NaN],[Infinity],[-Infinity],[-1.25],[-0],[3.9],[min-1],[max]],
  shifted:[[max,31],[1,0],[1,32],[4,max]],opt_plus:[[0],[max-3],[max-2]],
  sneg:[[0],[min],[-4],[1]],mod_signed:[[min,-1],[-6,3],[8,0],[-23,7],[23,-7]],
  checked_signed:calls.x,a:[[px]],sum:[[px],[high]],
  conditional:[[px,true],[px,false]],borrowed:[[px]],change:[[px,max]],
  swap:[[px]],create:[[0,max]],nested:[[{a:px,b:px}],[{a:px,b:high}]],
  fresh:[[px]],identity:[[px]],owned:[[px,2]],add_one:[[px],[high]],
  classify:[[{ $tag:'One',_0:max }],[{ $tag:'Two',left:2,right:7 }],
    [{ $tag:'Two',left:max,right:1 }],[{ $tag:'Neither' }]],
  either:[[0,true],[max,false]],pair:[[max,true],[0,false]],
  result:[[{ok:max}],[{err:false}]],optional:[[null],[{value:max}]],
  double:[[null],[{value:12}],[{value:max}]],
  byte_at:[[new Uint8Array([0,255]),1],[new Uint8Array(0),0],[new Uint8Array(1),max]],
  fixed:[[0],[3],[4],[max]],bucket:[[0],[max]],first:[[[4,5]],[[]]],
  push:[[[],max],[[1,2],4]],push_ref:[[[],1],[[0],max]],empty:text,own:text,copy:text,
};
