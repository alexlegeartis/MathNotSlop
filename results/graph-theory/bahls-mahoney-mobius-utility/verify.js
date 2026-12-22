"use strict";
function build(L){
 const C=[];for(let x=0;x<=L;x++)for(let y=0;y<=L;y++)if(Math.abs(x-y)>=2)C.push([x,y]);const m=C.length;
 const adj=C.map(([a,b])=>C.flatMap(([c,d],i)=>Math.abs(a-c)>=2&&Math.abs(b-d)>=2&&a!==d&&b!==c?[i]:[]));
 const far=(i,j)=>C[i][0]!==C[j][0]&&C[i][1]!==C[j][1];
 const S=[],ids=new Map(),key=(a,b,c,d)=>((a*m+b)*m+c)*m+d;
 for(let a=0;a<m;a++)for(let b of adj[a])for(let c of adj[b])if(far(a,c))for(let d of adj[c])if(far(b,d)){ids.set(key(a,b,c,d),S.length);S.push([a,b,c,d]);}
 const Rc=C.map(([a,b])=>C.findIndex(([c,d])=>c===b&&d===a));
 const weight=(a,b,c,d,e)=>{
 let num=0;
 for(let t=0;t<2;t++)for(let r=0;r<=L;r++)if(Math.abs(r-C[c][t])>=2&&Math.abs(r-C[c][t^1])>=2&&Math.abs(r-C[b][t])>=2&&Math.abs(r-C[d][t])>=2&&r!==C[a][t]&&r!==C[e][t]&&r!==C[b][t^1]&&r!==C[d][t^1]){num++;break;}
 return num;};
 let wMax=0,W=[], Wct=[0,0,0],R=[];
 for(let [a,b,c,d] of S){let Q=[];for(let e of adj[d])if(far(c,e)){let v=weight(a,b,c,d,e);Q.push([ids.get(key(b,c,d,e)),v]);Wct[v]++;}W.push(Q);R.push(ids.get(key(Rc[a],Rc[b],Rc[c],Rc[d])));}
 return {L,C,S,W,R,Wct};
}

function check(){
const assert=(x,m)=>{if(!x)throw Error(m);};
const x=build(5), y=build(6), N=y.S.length;
assert(x.S.length===32&&x.Wct.join()==="36,0,0","span 5 count");
for(let s=0;s<x.S.length;s++){
 const todo=[s], seen=new Set(todo);
 for(let t=0;t<todo.length;t++)for(const [v]of x.W[todo[t]])if(!seen.has(v)){seen.add(v);todo.push(v);}
 assert(!seen.has(x.R[s]),"nonexistence under span 5");
}
assert(N===1248&&y.Wct.join()==="3320,64,0","span 6 count");
const phi=Array(N).fill(0);
for(let rounds=0;rounds<3;rounds++)for(let u=0;u<N;u++)for(const [v,w]of y.W[u])phi[v]=Math.min(phi[v],phi[u]+2-3*w);
const F=Array.from({length:3*N},()=>[]);
for(let u=0;u<N;u++)for(const[v,w]of y.W[u]){
 const c=2-3*w+phi[u]-phi[v];assert(c>=0,"nonnegative reduced cost");
 for(let j=0;j<3;j++)F[3*u+j].push([3*v+(j+1)%3,c]);
}
let ct=0, minima=[Infinity,Infinity,Infinity];
for(let s=0;s<N;s++)if(y.W[s].some(e=>e[1]===1)){
 ct++;
 const d=Array(3*N).fill(Infinity), B=[[3*s]];d[3*s]=0;
 for(let a=0;a<B.length;a++)if(B[a])for(const u of B[a])if(d[u]===a)for(const[v,c]of F[u]){
   const b=a+c;
   if(b<d[v]){d[v]=b;(B[b]??=[]).push(v);}
 }
 assert(d[3*s]===0,"source feasibility");
 for(let u=0;u<3*N;u++)for(const[v,c]of F[u])assert(d[v]<=d[u]+c,"triangle certificate");
 for(let j=0;j<3;j++)minima[j]=Math.min(minima[j],d[3*y.R[s]+j]+phi[y.R[s]]-phi[s]);
}
assert(ct===40&&minima.join()==="9,14,7","exact modular lower bounds");
const key=(a)=>a.join(",");
const cols=new Map(y.C.map(([a,b],i)=>[10*a+b,i]));
const stat=new Map(y.S.map((s,i)=>[key(s),i]));
const flip=x=>Math.floor(x/10)+10*(x%10);
for(const [word,target,insertable]of [
 [[4,52,30,14,62],1,false],[[14,36,52,14,60,25],1,true],
 [[14,36,52,14,30,62,5],0,true],[[3,25,41,3,25,40,62,14],3,true]
]){
  const n=word.length, two=word.concat(word.map(flip)), s=[];
  for(let i=0;i<=n;i++){s.push(stat.get(key(two.slice(i,i+4).map(x=>cols.get(x)))));assert(s.at(-1)!==undefined,"valid witness state");}
  assert(s[n]===y.R[s[0]],"twisted boundary");
  const w=(p,q)=>{const a=y.W[p].find(([v])=>v===q);assert(a!==undefined,"legal step");return a[1];};
  assert(s.slice(1).reduce((a,v,i)=>a+w(s[i],v),0)===target,"witness utility");
  if(insertable){
    const triple=word.slice(0,3), p=triple.concat(triple,[triple[0]]), z=[];
    for(let i=0;i<=3;i++)z.push(stat.get(key(p.slice(i,i+4).map(x=>cols.get(x)))));
    assert(z[0]===s[0]&&z[3]===s[0],"insertable 3-loop");
    assert(z.slice(1).reduce((a,v,i)=>a+w(z[i],v),0)===2,"3-loop utility");
  }
}
return {span5:x.S.length,span6:N,span6ArcWeights:y.Wct,positiveStarts:ct,minimumDefects:minima,fourWitnesses:true,threeLoops:true};
}
console.log(JSON.stringify(check()));
