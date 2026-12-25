self.onmessage=async({data:{engine:a,bytes:e}})=>{try{let s="./"+a+".mjs",{run:t}=await import(s);postMessage(t(e))}catch(s){postMessage({error:s.message})}};
