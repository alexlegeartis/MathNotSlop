const pc=x=>x?1+pc(x&(x-1)):0;
const masks=Array.from({length:16},(_,i)=>i);
const P=masks.filter(x=>pc(x)===2),T=masks.filter(x=>pc(x)===3),sing=masks.filter(x=>pc(x)===1);
const down=[];for(let v=0;v<1<<16;v++){
 if(!(v&1))continue;
 let ok=true;
 for(let z=1;z<16;z++)if(v>>z&1)for(let q=z;q;q=(q-1)&z)if(!(v>>q&1))ok=false;
 if(ok)down.push(v);
}
if(down.length!==167)throw Error('wrong number of downsets');
for(let ex=0;ex<4;ex++){
 let U=[3,12,...[9,6].filter((_,i)=>ex>>i&1)],V=[5,10];
 let X=[9,6].filter(p=>!U.includes(p));
 let Y=X.map(s=>15^s);
 let worst;
 for(let i=0;i<=12;i++){
  // Probabilities h are scaled by 12*|U|*|V|. The local comparison is doubled.
  const D=12*U.length*V.length;
  let cuts=[],w=Infinity;
  for(let side=0;side<2;side++){
   const h=(j)=> (side===0?(V.filter(v=>v&j).length*i*U.length+U.filter(u=>(u&j)===u).length*(12-i)*V.length):(V.filter(v=>(v&j)===v).length*i*U.length+U.filter(u=>u&j).length*(12-i)*V.length)); 
   const H=side?V:U,E=side?Y:X;
   for(let v of down){
    const has=t=>v>>t&1;
    const maxQ=masks.filter(t=>has(t)&&!masks.some(q=>q!==t&&has(q)&&(q&t)===t));
    let s=0;
    for(let p of P)if(has(p))s+=2*(h(p)-(H.includes(p)?D:0))-(E.includes(p)?D:0);
    for(let p of sing)if(has(p))s+=h(p)*Math.max(...maxQ.filter(t=>t&p).map(t=>5-pc(t)));
    for(let p of T)if(has(p))s-=D-h(p);
    if(s<w)w=s;
    if(s<0)cuts.push({side,v,s,tp:P.filter(has),tt:T.filter(has)});
   }
  }
  if(!worst||w>worst.w)worst={w,i,n:cuts.length,cuts:cuts.slice(0,10)};
 }
 if(worst.w<0||worst.i!==[6,7,7,8][ex]||worst.n!==0)throw Error(JSON.stringify({ex,worst}));
 console.log({ex, numerator:worst.i, denominator:12});
}
