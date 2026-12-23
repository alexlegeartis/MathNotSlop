"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs");
function finish(n,input){
const a=input.trim().split(/\s+/).map(Number), all=new Set(), hex=new Map(), perf=new Set(), sixperms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
let hcount=0,groups=0,bad=0,solves=0,mx=-1,hmax=[];
for(let p=0;p<a.length;){
 const [R,C,S]=a.slice(p,p+=3),parts=[];
 for(let k=0;k<2;k++){
  if(a[p++]!==n)throw Error('size');
  parts.push(Array.from({length:n},()=>{const [r,c,s]=a.slice(p,p+=3);return [r,c+R,s+R+C];}));
 }
 groups++;
 for(let rev=0;rev<2;rev++)for(let rt=0;rt<n;rt++){
  const b=parts[rev],B=parts[1-rev], [r0,c0,s0]=b[rt], NN=n-1, ix=Array.from({length:n+2},(_,i)=>i).filter(i=>i!==r0&&i!==c0&&i!==s0);
  const mat=b.filter((_,i)=>i!==rt).map(([r,c,s])=>[...ix.map(j=>j===r||j===c?1n:j===s?-1n:0n),s===s0?1n:0n]);
  let old=1n;
  for(let k=0;k<NN;k++){
   let l=k;while(l<NN&&mat[l][k]===0n)l++;
   if(l===NN)throw Error('zero piv');
   [mat[k],mat[l]]=[mat[l],mat[k]];
   const v=mat[k][k];for(let i=k+1;i<NN;i++){for(let j=k+1;j<=NN;j++){const d=v*mat[i][j]-mat[i][k]*mat[k][j];if(d%old)throw Error('exact');mat[i][j]=d/old;}mat[i][k]=0n;}old=v;
  }
  const D=old>0n?old:-old;let z=Array(n+2).fill(0n);z[s0]=D;solves++;
  for(let i=NN-1;i>=0;i--){let q=D*mat[i][NN];for(let j=i+1;j<NN;j++)q-=z[ix[j]]*mat[i][j];if(q%mat[i][i])throw Error('back');z[ix[i]]=q/mat[i][i];}
  let triangles=B.map(([r,c,s])=>[z[r],z[c],z[s]]).filter(([r,c,s])=>s!==r+c);
  if(triangles.length!==n)continue;
  if(triangles.some(([r,c,s])=>r<0n||c<0n||s-r<0n||s-c<0n||s>D||r+c>D)){bad++;continue;}
  if(triangles.reduce((a,[r,c,s])=>a+(s-r-c)**2n,0n)!==D*D)throw Error('area');
  // Barycentric minimum corner per tile, plus signed side.
  const tg=triangles.map(([r,c,s])=>{const h=s-r-c,b=[r,c,D-s], t=h<0n?b.map(x=>x+h):b;return [...t,h];});
  const g=tg.flat().reduce(gcd,D);
  const can=tt=>sixperms.map(j=>tt.map(([a,b,c,h])=>{const q=[a,b,c];return [...j.map(i=>q[i]/g),h/g].join(',');}).sort().join(';')).sort()[0];
  const key=can(tg);if(all.has(key))continue;all.add(key);
  if(new Set(tg.map(t=>String(t[3]))).size===n)perf.add(key);
  const caps=[tg.findIndex(t=>t[3]>0n&&t[0]===0n&&t[1]===0n),tg.findIndex(t=>t[3]>0n&&t[0]===0n&&t[2]===0n),tg.findIndex(t=>t[3]>0n&&t[1]===0n&&t[2]===0n)];
  if(caps.includes(-1)||new Set(caps).size!==3)throw Error('three cap');
  if(caps.some((i,k)=>tg[i][3]<=0n||tg[i][3]+tg[caps[(k+1)%3]][3]>=D))continue;
  hcount++;
  const H=tg.filter((_,i)=>!caps.includes(i));let ss=new Set(H.map(t=>String(t[3]>0n?t[3]:-t[3]))).size;
  if(ss>mx){mx=ss;hmax=[];}if(ss===mx)hmax.push({n,D:String(D/g),tg:tg.map(t=>t.map(x=>String(x/g))),caps,sizes:H.map(t=>String((t[3]>0n?t[3]:-t[3])/g)).sort((a,b)=>Number(a)-Number(b))});
  if(new Set(H.map(t=>String(t[3]))).size===n-3)hex.set(key,{D:String(D/g),triangles:triangles.map(t=>t.map(x=>String(x/g))),caps,tg:tg.map(t=>t.map(x=>String(x/g)))});
 }
}
function hexKey(T){
 const keys=[];
 for(const sign of [1n,-1n]){
  const U=T.map(q=>q.map(BigInt)).map(([a,b,c,h])=>{
   const L=h<0n?-h:h;
   return sign===1n?[a,b,c,h]:[-a-L,-b-L,-c-L,-h];
  });
  const lo=[0,1,2].map(i=>U.reduce((m,t)=>t[i]<m?t[i]:m,U[0][i]));
  const V=U.map(t=>[t[0]-lo[0],t[1]-lo[1],t[2]-lo[2],t[3]]);
  const g=V.flat().reduce(gcd,0n);
  for(const p of sixperms)
   keys.push(V.map(t=>[...p.map(i=>t[i]/g),t[3]/g].join(',')).sort().join(';'));
 }
 return keys.sort()[0];
}
const classes=new Map();
for(const r of hmax){
 const k=hexKey(r.tg.filter((_,i)=>!r.caps.includes(i)));
 if(classes.has(k)&&String(classes.get(k).sizes)!==String(r.sizes)) throw Error('size scale');
 classes.set(k,r);
}
return {n,groups,solves,bad,all:all.size,perfect:perf.size,hcount,tPerfectHex:hex.size,mx,extremalCompletions:hmax.length,extremalHex:classes.size,sizes:[...classes.values()].map(r=>r.sizes)};
}
assert.equal(process.argv.length,4,"node verify.js bitrades15 bitrades16");
const expectations=[[466,13980,5953,887,8,4,2],[1543,49376,19665,3044,9,8,4]];
for (const n of [15,16]) {
 const r=finish(n,fs.readFileSync(process.argv[n-13],"utf8"));
 assert.deepEqual([r.groups,r.solves,r.all,r.hcount,r.mx,r.extremalCompletions,r.extremalHex],expectations[n-15]);
 assert.equal(r.bad,0);
 assert.equal(r.perfect,2);
 assert.equal(r.tPerfectHex,0);
 console.log(JSON.stringify(r));
}
