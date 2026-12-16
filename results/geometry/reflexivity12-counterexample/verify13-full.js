#!/usr/bin/env node
"use strict";
/* Independent exact replay for the thirteen-point reflexivity witness.
 * Exhausts all 12! orders with point 0 first, whether CW or CCW.
 * Node.js 18+, no dependencies. */
const p = [
  [-15,-15],[15,15],[-3,-2],[-5,6],[-5,14],[-12,-5],
  [-13,6],[-14,1],[-15,15],[15,-15],[-7,-8],[9,8],[-18,-14]
].map(x => x.map(BigInt));
const n=p.length, n2=n*n;
const sig = new Int8Array(n*n2);
let minDet;
function determinant(i,j,k){
  const [x,y]=p[i],[u,v]=p[j],[w,z]=p[k];
  return (u-x)*(z-y)-(v-y)*(w-x);
}
for(let i=0;i<n;i++) for(let j=i+1;j<n;j++) for(let k=j+1;k<n;k++) {
  const d=determinant(i,j,k);
  if(!d) throw Error("not in general position");
  const a=d>0n?d:-d;
  if(minDet===undefined||a<minDet) minDet=a;
  const s=d>0n?1:-1;
  sig[i*n2+j*n+k]=sig[j*n2+k*n+i]=sig[k*n2+i*n+j]=s;
  sig[i*n2+k*n+j]=sig[k*n2+j*n+i]=sig[j*n2+i*n+k]=-s;
}
function side(a,b,c){return sig[a*n2+b*n+c];}
const crossing=new Uint8Array(n2*n2);
for(let a=0;a<n;a++) for(let b=0;b<n;b++)
  for(let c=0;c<n;c++) for(let d=0;d<n;d++) {
    if(side(a,b,c)*side(a,b,d)<0 && side(c,d,a)*side(c,d,b)<0)
      crossing[(a*n+b)*n2+c*n+d]=1;
  }
let hullNeighbor=[];
for(let b=1;b<n;b++) {
  if(!Array.from({length:n},(_,c)=>side(0,b,c)).some(x=>x<0))hullNeighbor.push(b);
}
if(hullNeighbor.length!==1)throw Error("point 0 not certified on hull");
const A=Array.from({length:n},(_,i)=>i);
let permutations=0,simple=0,ccw=0,minReflex=n,example;
const counts=Array(n).fill(0);
function inspect(){
  permutations++;
  for(let i=0;i<n;i++) {
    const j=i+1===n?0:i+1;
    const idx=(A[i]*n+A[j])*n2;
    for(let k=i+2;k<n;k++) {
      const l=k+1===n?0:k+1;
      if(crossing[idx+A[k]*n+A[l]])return;
    }
  }
  simple++;
  if(side(A[n-1],A[0],A[1])<0)return;
  ccw++;
  let r=0;
  for(let i=0;i<n;i++) r+=side(A[i],A[(i+1)%n],A[(i+2)%n])<0;
  counts[r]++;
  if(r<minReflex){minReflex=r;example=A.slice();}
}
function permute(i) {
  if(i===n){inspect();return;}
  for(let j=i;j<n;j++) {
    const t=A[i];A[i]=A[j];A[j]=t;
    permute(i+1);
    A[j]=A[i];A[i]=t;
  }
}
permute(1);
if(permutations!==479001600 || simple!==2*ccw || minReflex!==4)throw Error("unexpected enumeration");
console.log(JSON.stringify({minAbsDeterminant:String(minDet),permutations,simple,ccw,minReflex,counts,example}));
