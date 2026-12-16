# Appendix G. Exact finite certificates

Each block is a standalone Node.js program, with no external packages. Arithmetic is exact: finite-field products are smaller than the exact integer range of JavaScript, and the other checks are integer inequalities. A nonzero minor modulo a prime proves the true generic lower bound; a failed modular trial is never in itself used as a real rank obstruction.

## G.1. Leafless small triple ranks in dimension five

This is the leafless part of Appendix C's generic triple lemma. It exhausts the rows' labeled incidence type encodings. Counts expected at (m=4,5,6) are 27, 1,194, and 82,010; each has full rank. The degree-one reduction is proved separately in Appendix C.

```javascript
const p=65537;
const pc=x=>x?1+pc(x&(x-1)):0;
const mod=x=>((x%p)+p)%p;
const pow=(a,m)=>{let x=1;while(m){if(m&1)x=x*a%p;a=a*a%p;m>>=1;}return x};
const choose=(n,k)=>{if(k<0||n<k)return [];if(k===0)return [[]];let a=[];for(let i=k-1;i<n;i++)for(let z of choose(i,k-1))a.push([...z,i]);return a};
const vec=(n,d,rep)=>{let z=101+rep*367;return Array.from({length:n},()=>Array.from({length:d},()=>{z=(Math.imul(z,1664525)+1013904223)>>>0;return z%p}));};
const det=(a,b,c,i,j,k)=>mod(a[i]*mod(b[j]*c[k]-b[k]*c[j])-a[j]*mod(b[i]*c[k]-b[k]*c[i])+a[k]*mod(b[i]*c[j]-b[j]*c[i]));
const dir=choose(5,3);
const use=[0,1,2].map(i=>{
 let V=vec(10,5,i),M=new Map();
 for(let [a,b,c] of choose(10,3)){
  M.set((1<<a)|(1<<b)|(1<<c),dir.map(([i,j,k])=>det(V[a],V[b],V[c],i,j,k)));
 }
 return M;
});
const rank=(M)=>{M=M.map(x=>[...x]);const m=M.length,n=m?M[0].length:0;let r=0;for(let i=0;i<n;i++){let k=r;while(k<m&&M[k][i]===0)k++;if(k===m)continue;[M[k],M[r]]=[M[r],M[k]];let v=pow(M[r][i],p-2);for(let t=r+1;t<m;t++){let w=M[t][i]*v%p;if(w)for(let j=i;j<n;j++)M[t][j]=mod(M[t][j]-w*M[r][j]);}r++;}return r;};
for(let m=4;m<=6;m++){
 let rem=Array(m).fill(3),col=[],a=0,b=0,bb=[];
 const go=(i,last)=>{
  if(i===m){
   const E=Array.from({length:m},(_,r)=>col.reduce((t,c,j)=>t|((c>>r&1)<<j),0));
   if(new Set(E).size!==m)return;
   if(m===6&&E.reduce((x,y)=>x&y))return;
   a++;
   for(let M of use)if(rank(E.map(e=>M.get(e)))===m)return;
   b++;if(bb.length<20)bb.push(E);
   return;
  }
  if(rem[i]===0){go(i+1,0);return;}
  for(let t=Math.max(last,1<<i);t<1<<m;t++){
   if((t&((1<<(i+1))-1))!==(1<<i)||pc(t)<2||col.some(q=>pc(q&t)>3))continue;
   let S=rem.map((_,j)=>j).filter(j=>t>>j&1);if(S.some(j=>!rem[j]))continue;
   col.push(t);for(let j of S)rem[j]--;
   go(i,t);
   col.pop();for(let j of S)rem[j]++;
  }
 };
 go(0,0);if(a!==[27,1194,82010][m-4]||b)throw Error(JSON.stringify({m,a,b,bb}));console.log({m,a,b});
}
```

## G.2. Gluing two four-edge graphs with an ordinary two-cover

This checks the residual of Appendix C where the two selected pair graphs each have four edges and cover number two, with no labels outside the reduced union. The expected numbers are six graph types, 33,068 partial identifications, and 42,471 residual subsets for which full available-family rank did not already suffice.

```javascript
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
```

## G.3. Two noncentred pair bases on four core labels

This is the exact local transfer from Appendix D. The 167 downward-closed families containing the empty set exhaust the four-label link trace data. The mixture weights on the two candidate orientations are verified as 6/12, 7/12, 7/12, and 8/12 for the four optional-edge masks.

```javascript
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
```

## G.4. Staggered case with supported common pair

Checks the necessary integer inequalities from Appendix E when the number of off-centre selected triples is three or four. The exact constraints give zero surviving cases, without assuming that any particular ambient graph is small.

```javascript
const J=s=>s===0?0:s<3?3:s+(s%3!==0);
let bad=0;
for(const [t,e] of [[3,2],[4,1]])for(let m=4;m<=8;m++)
 for(const U of [3,5,6,7])if(U<m)for(let g=0;g<=4;g++)
  for(let a=1;a<=U;a++)for(let b=1;b<=a;b++)for(let k=0;k<=1;k++)
   for(let beta=0;beta<=14;beta++){
    if(3*a-g>2*U||3*b-g>2*U||J(m)>=b+t)continue;
    if(U<6&&(k!==1||a!==b||g<a||a!==(U===3?3:4)))continue;
    if(k===0&&(3*a>2*U||3*b>2*U))continue;
    if(a+b+g-t>=beta+e||J(m)+J(Math.max(0,beta-1))>=a+b+k+t-1)continue;
    bad++;
   }
if(bad!==0)throw Error(String(bad));
```

