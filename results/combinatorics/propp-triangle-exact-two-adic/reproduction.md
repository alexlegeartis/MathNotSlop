
# Supplementary reproducibility details

The following material was moved unchanged from the scientific proof; it preserves the computational checks.

```javascript
for(let k=1;k<=10;k++){
 let m=2*k,V=[];
 for(let u=0;u<m;u++){
  for(let v=-u-1;v<=u;v++)V.push([1,u,v]);
  for(let v=-u;v<=u;v++)V.push([0,u,v]);
 }
 let N=V.length,A=Array(N).fill(0n),map=new Map(V.map((z,i)=>[z.join(),i]));
 let add=(i,z)=>{let j=map.get(z.join());if(j!==undefined){A[i]|=1n<<BigInt(j);A[j]|=1n<<BigInt(i)}};
 V.forEach(([t,u,v],i)=>{
  if(t){add(i,[1,u,v+1]);add(i,[1,u+1,v])}
  else for(let w of [u-1,u])for(let x of [v-1,v])
   if(!(v===0&&u%2===1&&x===0)) add(i,[1,w,x]);
 });
 let rank=0;
 for(let c=0;c<N;c++){
  let j=rank;while(j<N&&!(A[j]>>BigInt(c)&1n))j++;
  if(j===N)continue;
  [A[rank],A[j]]=[A[j],A[rank]];
  for(let i=rank+1;i<N;i++)if(A[i]>>BigInt(c)&1n)A[i]^=A[rank];
  rank++;
 }
 console.log(4*k,N,rank)
}
```

