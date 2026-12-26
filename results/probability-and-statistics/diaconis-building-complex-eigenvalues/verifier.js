"use strict";
const assert = (x, msg) => {if (!x) throw Error(msg)};
function span(vs) {
  let a = [0];
  for (const v of vs) if (!a.includes(v)) a = a.concat(a.map(x => x ^ v));
  return a.reduce((s,x) => s | (1 << x),0);
}
function size(mask) {let k=0; for(let i=0;i<16;i++) k+=(mask>>i)&1; return k}
const subs=[new Set(),new Set(),new Set()];
for(let a=1;a<16;a++){
  subs[0].add(span([a]));
  for(let b=1;b<16;b++){
    let p=span([a,b]); if(size(p)===4)subs[1].add(p);
    for(let c=1;c<16;c++){
      let h=span([a,b,c]); if(size(h)===8)subs[2].add(h);
    }
  }
}
const U=subs.map(s=>[...s].sort((a,b)=>a-b));
assert(U.map(a=>a.length).join(",")==="15,35,15","subspace counts");
const flags=[];
for(const l of U[0]) for(const p of U[1])if((l&p)===l)
 for(const h of U[2])if((p&h)===p)flags.push([l,p,h]);
assert(flags.length===315,"flag count");
const adj=flags.map(f=>flags.map((g,j)=>f.filter((x,t)=>x===g[t]).length===2?j:-1).filter(j=>j>=0));
const D=flags.map((_,i)=>{
  let d=Array(flags.length).fill(999), Q=[i];d[i]=0;
  for(let k=0;k<Q.length;k++) for(const j of adj[Q[k]])if(d[j]===999){d[j]=d[Q[k]]+1;Q.push(j)}
  return d;
});
const faces=[[1,span([1,10])],[2,span([1,6,10])],[1,span([2,4])],[1,span([3,12])]];
assert(faces.map(x=>x[1]).join(",")==="3075,15555,85,36873","chosen masks");
const residues=faces.map(([t,u])=>flags.flatMap((f,i)=>f[t]===u?[i]:[]));
const E=[...new Set(residues.flat())].sort((a,b)=>a-b);
assert(E.length===45,"restricted state count");
const pos=new Map(E.map((j,i)=>[j,i]));
const maps=residues.map(R=>E.map(i=>{
  let d=Math.min(...R.map(j=>D[i][j]));
  let J=R.filter(j=>D[i][j]===d);
  assert(J.length===1,"projection unique");
  return pos.get(J[0]);
}));
const plus=[[3,195,15555],[3,3075,3855],[3,3075,15555],[3,3075,52275],
 [3,12291,15555],[65,195,15555],[129,195,15555],[4097,12291,15555],[8193,12291,15555]];
const minus=[[5,85,255],[9,36873,61455],[17,85,255],[65,85,255],[4097,36873,61455],[32769,36873,61455]];
const A=new Set(plus.map(x=>x.join(","))), B=new Set(minus.map(x=>x.join(",")));
const v=E.map(i=>A.has(flags[i].join(","))?1n:B.has(flags[i].join(","))?-1n:0n);
assert(v.filter(x=>x===1n).length===9&&v.filter(x=>x===-1n).length===6,"v support");
function mv(x){return E.map((_,i)=>maps.reduce((s,m)=>s+x[m[i]],0n))}
const K=[v];for(let j=1;j<=5;j++)K.push(mv(K[j-1]));
assert(E.every((_,i)=>K[5][i]-6n*K[4][i]+8n*K[3][i]+4n*K[2][i]-7n*K[1][i]+2n*K[0][i]===0n),"quintic relation");
const rows=[0,1,5,6,17];
const minor=rows.map(i=>K.slice(0,5).map(x=>x[i]));
function det(A){
 if(A.length===1)return A[0][0];
 return A[0].reduce((s,x,i)=>s+(i%2?-1n:1n)*x*det(A.slice(1).map(r=>r.filter((_,k)=>k!==i))),0n);
}
assert(det(minor)===76n,"Krylov determinant");
console.log("315 full flags; 45 support flags; exact quintic relation; determinant 76; PASS");
