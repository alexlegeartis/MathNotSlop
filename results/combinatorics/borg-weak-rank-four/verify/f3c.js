const maxWithTriple=Array(13).fill(-1);
const maxWithAllCoreOnly=Array(13).fill(-1);
const maxWithPairOnly=Array(13).fill(-1);
let cases=0,over=0;
function tuples(ranges, cb, a=[]){
  if(a.length===ranges.length){ cb(a); return; }
  const [u,v]=ranges[a.length];
  for(let i=u;i<=v;i++)tuples(ranges,cb,[...a,i]);
}
const S=(a)=>a.reduce((t,x)=>t+x,0);
const weight=(m,s)=>s>0 ? [0,5,3,3][s] : m===1 ? 7 : m===2 ? 5 : 4;
tuples(Array(4).fill([0,4]),(g)=>{
  if(g[0]+g[3]>6||g[1]+g[2]>6)return;
  const b=S(g);
  const ranges=[[0,1],[2,3],[0,2],[1,3]].map(([i,j])=>[Math.max(g[i],g[j]),g[i]+g[j]]);
  tuples(ranges,(m)=>{
    const sRanges=m.map(x=>[x===0?1:0,3]);
    if(m.every(x=>x>0)) {
      const Q=S(m.map(i=>weight(i,0)));
      const A=10+b+Q+1;
      const P=10+b+Q+(b===12?6:8);
      maxWithAllCoreOnly[b]=Math.max(maxWithAllCoreOnly[b],A);
      maxWithPairOnly[b]=Math.max(maxWithPairOnly[b],P);
      if(A>49)throw Error("All-core bound");
      if(P>49){
        if(P!==50||b!==4||m.some(k=>k!==1)||g.some(k=>k!==1))throw Error("Pair-only bound");
        over++;
      }
    }
    tuples(sRanges,(s)=>{
      if(S(s)===0)return;
      cases++;
      const T=10+b+S(m.map((k,i)=>weight(k,s[i])))+4+1;
      if(T>49)throw Error("Triple bound");
      maxWithTriple[b]=Math.max(maxWithTriple[b],T);
    });
  });
});
console.log({cases,over,maxWithTriple,maxWithAllCoreOnly,maxWithPairOnly});
