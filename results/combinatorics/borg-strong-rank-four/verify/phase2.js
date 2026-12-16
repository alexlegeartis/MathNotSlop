const p=65537;
const pc=x=>x?1+pc(x&(x-1)):0;
const mod=x=>((x%p)+p)%p;
const pow=(a,m)=>{let x=1;while(m){if(m&1)x=x*a%p;a=a*a%p;m>>=1;}return x};
const choose=(n,k)=>{if(k<0||n<k)return [];if(k===0)return [[]];let a=[];for(let i=k-1;i<n;i++)for(let z of choose(i,k-1))a.push([...z,i]);return a};
const perm=(a)=>a.length?a.flatMap((x,i)=>perm(a.filter((_,j)=>i!==j)).map(z=>[x,...z])):[[]];
const all=(n,k)=>choose(n,k).map(z=>z.reduce((t,x)=>t|1<<x,0));
const Vn=(n)=>Array.from({length:n},(_,i)=>i);
const vec=(n,d,rep)=>{let z=101+rep*367;return Array.from({length:n},()=>Array.from({length:d},()=>{z=(Math.imul(z,1664525)+1013904223)>>>0;return z%p}));};
const det=(a,b,c,i,j,k)=>mod(a[i]*mod(b[j]*c[k]-b[k]*c[j])-a[j]*mod(b[i]*c[k]-b[k]*c[i])+a[k]*mod(b[i]*c[j]-b[j]*c[i]));
const dir=choose(6,3);
const use=[0,1,2].map(i=>{
 let V=vec(14,6,i),M=new Map();
 for(let [a,b,c] of choose(14,3)){
  M.set((1<<a)|(1<<b)|(1<<c),dir.map(([i,j,k])=>det(V[a],V[b],V[c],i,j,k)));
 }
 return M;
});
const rank=(M)=>{M=M.map(x=>[...x]);const m=M.length,n=m?M[0].length:0;let r=0;for(let i=0;i<n;i++){let k=r;while(k<m&&M[k][i]===0)k++;if(k===m)continue;[M[k],M[r]]=[M[r],M[k]];let v=pow(M[r][i],p-2);for(let t=r+1;t<m;t++){let w=M[t][i]*v%p;if(w)for(let j=i;j<n;j++)M[t][j]=mod(M[t][j]-w*M[r][j]);}r++;}return r;};
const does=(E,t)=>E.every(e=>e&t);
const apply=(q,pm)=>pm.reduce((u,x,i)=>u|(q>>i&1?1<<x:0),0);
const types=[];
for(let n=4;n<=6;n++){
 let P=all(n,2),found=new Set(),ps=perm(Vn(n));
 for(let cl of choose(P.length,4)){
  let E=cl.map(i=>P[i]);
  if(E.reduce((u,q)=>u|q,0)!==(1<<n)-1)continue;
  if(Vn(n).some(i=>{let d=E.filter(q=>q>>i&1).length;return d>3;}))continue;
  const C=P.filter(t=>does(E,t));
  if(!C.length)continue;
  let k=ps.map(pm=>E.map(q=>apply(q,pm)).sort((a,b)=>a-b).join()).sort()[0];
  if(found.has(k))continue;found.add(k);
  types.push({n,E:k.split(",").map(Number)});
 }
}
let total=0,bad=[],tried=0;
const canon=(z)=>z.slice().sort((a,b)=>a-b).join();
for(let ga of types)for(let gb of types){
 const {n,E:G}=ga;
 const old=new Set();
 const go=(q,x,y)=>{
  if(y===gb.n){
   const H=gb.E.map(e=>apply(e,q));
   const k=canon(H);if(old.has(k))return;old.add(k);
   total++;
   let N=x;
   let X=all(N,2),T=all(N,3);
   let B0=T.filter(t=>does(G,t)&&does(H,t));
   let B1=X.filter(t=>does(H,t)).map(z=>z|(1<<N));
   let B2=X.filter(t=>does(G,t)).map(z=>z|(1<<(N+1)));
   let E=[...B0,...B1,...B2]; 
   if(use.some(M=>rank(E.map(e=>M.get(e)))===E.length))return;
   let cases=0;
   for(let s=1;s<(1<<E.length);s++){
    const Q=E.filter((_,i)=>s>>i&1);
    if(Q.length<6)continue;
    if(all(N+2,2).some(t=>Q.filter(a=>(a&t)===t).length>3))continue;
    tried++;
    if(use.some(M=>rank(Q.map(e=>M.get(e)))===Q.length))continue;
    cases++;
    if(bad.length<30)bad.push({G,H,N,B0,B1,B2,Q}); 
   }
   return;
  }
  for(let i=0;i<n;i++)if(!q.includes(i))go([...q,i],x,y+1);
  go([...q,x],x+1,y+1);
 };
 go([],n,0);
}
if(types.length!==6||total!==33068||tried!==42471||bad.length)throw Error(JSON.stringify({types,total,tried,bad}));console.log({types,total,tried,bad});
