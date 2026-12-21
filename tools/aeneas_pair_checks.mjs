// Shared by Chromium and Node. Log own-property validation, fresh reads,
// writes and failures without inspecting the receiver a second time.
function equal(actual,expected,label){
  if(JSON.stringify(actual)!==JSON.stringify(expected))
    throw Error(label+' '+JSON.stringify({actual,expected}));
}
export const pairRoles = [
  {name:'transfer',field:'amount',reset:31},
  {name:'advance',field:'value',steps:[4,9]},
];
const MAX=0xffffffff;
function execute(fn,args,token){
  try{return {ok:true,value:fn(...args)};}
  catch(e){return e===token?{error:'token'}:{error:e.name,message:e.message};}
}
function observe(fn,role,mode,cut=0){
  const {field,steps}=role,token={},log=[];
  let writes=0;
  const left={[field]:mode==='first-overflow'?MAX:3},right={[field]:7};
  function add(...args){log.push(args);if(log.length===cut)throw token;}
  function watch(label,obj){
    let reads=0;
    return new Proxy(obj,{
      getOwnPropertyDescriptor(t,k){add(label,'own',k);return Reflect.getOwnPropertyDescriptor(t,k);},
      get(t,k){
        add(label,'get',k);
        if(++reads>3&&mode==='moving'&&label==='right')return 19;
        return t[k];
      },
      set(t,k,v){
        add(label,'set',k,v);
        writes++;
        if(mode==='second-overflow')t[k]=MAX;
        else if(mode==='moving')t[k]=v+1;
        else t[k]=v;
        add(label,'after',k,t[k]);
        return true;
      }
    });
  }
  const first=watch('left',left);
  const args=steps?[first]:[first,mode==='alias'?first:watch('right',right)];
  const result=execute(fn,args,token);
  return {log,left,right,writes,result};
}
export function checkPair(role,reference,...targets){
  const {name,field,steps,reset}=role;
  const modes=steps?['stable','moving','first-overflow','second-overflow']:['stable','moving','alias'];
  const counts={histories:0,cuts:0,invalid:0};
  for(const mode of modes){
    const expected=observe(reference[name],role,mode);
    const {writes,result,left,right,log}=expected;
    if(steps&&mode.endsWith('overflow')){
      equal(result,{error:'Error',message:'Rust panic'},'checked addition');
      equal(writes,mode==='first-overflow'?0:1,'preserve write prefix');
      equal(left[field],MAX,'observed overflow state');
    }else if(steps){
      const delta=mode==='moving'?1:0;
      const first=3+steps[0],second=first+delta+steps[1];
      equal([left[field],result,writes],[second+delta,{ok:true,value:second+delta},2],'fresh final read');
      equal(log.slice(-7),[['left','get',field],['left','set',field,first],['left','after',field,first+delta],
        ['left','get',field],['left','set',field,second],['left','after',field,second+delta],['left','get',field]],'checked order');
    }else{
      const source=mode==='alias'?'left':'right',copied=mode==='moving'?19:mode==='alias'?3:7;
      const delta=mode==='moving'?1:0;
      equal([result.ok,result.value===undefined,writes],[true,true,2],'transfer unit');
      equal(log.slice(-5),[[source,'get',field],['left','set',field,copied],['left','after',field,copied+delta],
        [source,'set',field,reset],[source,'after',field,reset+delta]],'transfer order');
      equal([left[field],right[field]],mode==='alias'?[reset,7]:[copied+delta,reset+delta],'visible transfer');
    }
    for(const impl of targets)equal(observe(impl[name],role,mode),expected,name+' '+mode);
    counts.histories++;
    for(let cut=1;cut<=log.length;cut++){
      const partial=observe(reference[name],role,mode,cut);
      equal(partial.result,{error:'token'},'exception identity');
      equal(partial.log,log.slice(0,cut),'no later observations');
      for(const impl of targets)equal(observe(impl[name],role,mode,cut),partial,'throw prefix '+cut);
      counts.cuts++;
    }
  }
  for(const invalid of [null,{},[],Object.create({[field]:0}),...[null,-1,MAX+1,1n,1.25,NaN,'1',true].map(n=>({[field]:n}))]){
    for(const pos of steps?[0]:[0,1]){
      for(const module of [reference,...targets]){
        const value={[field]:7},args=steps?[invalid]:pos?[value,invalid]:[invalid,value];
        equal(execute(module[name],args,{}),{error:'TypeError',message:'Invalid Rust value'},'guard');
        equal(value[field],7,'no early write');
      }
      counts.invalid++;
    }
  }
  return counts;
}
