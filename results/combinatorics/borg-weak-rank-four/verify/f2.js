const ans=Array(10).fill(0), nn=Array(10).fill(0), ex={};
let nStates=0;
const base=[[0,1],[0,2],[1,2]];
for(let b=0;b<8;b++){
  const E=base.filter((_,i)=>b>>i&1);
  const evalG=()=>{
    nStates++;
    if(E.length<4||E.length>9)return;
    const V=Array.from(new Set(E.flat())).sort((a,b)=>a-b);
    const masks=E.map(([u,v])=>(1<<u)|(1<<v));
    const hits=(M)=>masks.every(e=>e&M);
    for(let j=0;j<V.length;j++)for(let k=j+1;k<V.length;k++)
      if(hits((1<<V[j])|(1<<V[k])))return;
    let covers=0;
    for(let i=0;i<V.length;i++)for(let j=i+1;j<V.length;j++)for(let k=j+1;k<V.length;k++)
      if(hits((1<<V[i])|(1<<V[j])|(1<<V[k])))covers++;
    if(covers>ans[E.length]) {ans[E.length]=covers; ex[E.length]=E.map(e=>e.slice());}
    nn[E.length]++;
  };
  const d=[0,0,0];for(let [u,v] of E){d[u]++;d[v]++;}
  const go=(mask,nb)=>{
    if(mask==8){evalG();return}
    const S=[0,1,2].filter(i=>mask>>i&1);
    const z=Math.min(...S.map(i=>3-d[i]));
    for(let q=0;q<=z;q++){
      go(mask+1,nb+q);
      if(q<z)for(let i of S){E.push([i,nb+q]);d[i]++;}
    }
    E.splice(E.length-z*S.length);
    for(let i of S)d[i]-=z;
  };
  go(1,3);
}
const table=ans.slice(4), expected=[6,5,4,3,2,2];
if(JSON.stringify(table)!==JSON.stringify(expected))throw Error(JSON.stringify(table));
console.log({nStates,nn:nn.slice(4),table,ex});
