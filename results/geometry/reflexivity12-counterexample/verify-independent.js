/* Independent complete-cycle verifier for a 12-point reflexivity counterexample.
 * Run: node reflexivity12-four-reflex-full-permutations.js
 * All 11! orders fixing point 0 are visited; no hull-order pruning.
 * Uses BigInt for determinant signs and exact small integers for signed areas.
 */
"use strict";

const P=[[-15,-15],[15,15],[-3,-2],[-5,6],[-5,14],[-12,-5],[-13,6],[-14,1],[-15,15],[15,-15],[-7,-8],[9,8]];
const n=P.length,A=new Int8Array(n**3),Cr=new Uint8Array(n**4),id=(a,b,c)=>(a*n+b)*n+c;
let minAbs=null;
const B=P.map(([x,y])=>[BigInt(x),BigInt(y)]);
for(let a=0;a<n;a++)for(let b=0;b<n;b++)for(let c=0;c<n;c++)if(a!==b&&b!==c&&c!==a){
 const d=(B[b][0]-B[a][0])*(B[c][1]-B[a][1])-(B[b][1]-B[a][1])*(B[c][0]-B[a][0]);
 if(!d)throw Error("collinear triple");
 const d0=d<0n?-d:d;if(minAbs===null||d0<minAbs)minAbs=d0;
 A[id(a,b,c)]=d>0n?1:-1;
}
for(let a=0;a<n;a++)for(let b=0;b<n;b++)for(let u=0;u<n;u++)for(let v=0;v<n;v++)
 if(a!==u&&a!==v&&b!==u&&b!==v&&a!==b&&u!==v)
 Cr[((a*n+b)*n+u)*n+v]=(A[id(a,b,u)]*A[id(a,b,v)]===-1&&A[id(u,v,a)]*A[id(u,v,b)]===-1)?1:0;
const c=new Int8Array(n),counts=Array(n).fill(0),witness=Array(n).fill(null),All=(1<<n)-1;
let total=0,simple=0,ccw=0;
function leaf(){
 total++;
 for(let i=0;i<n;i++){
  const a=c[i],b=c[(i+1)%n],q=(a*n+b)*n*n;
  for(let j=i+2;j<n;j++){
   if(i===0&&j===n-1)continue;
   if(Cr[q+c[j]*n+c[(j+1)%n]])return;
  }
 }
 simple++;
 let area=0,rho=0;
 for(let i=0;i<n;i++){
   const a=c[i],b=c[(i+1)%n],k=c[(i+2)%n];
   area+=P[a][0]*P[b][1]-P[a][1]*P[b][0];
   rho+=A[id(a,b,k)]<0;
 }
 if(!area)throw Error("zero simple area");
 if(area<0)return;
 ccw++;counts[rho]++;
 if(witness[rho]===null)witness[rho]=Array.from(c);
}
function rec(i,U){
 if(!U){leaf();return;}
 for(let X=U;X;X&=X-1){const bit=X&-X,k=31-Math.clz32(bit);c[i]=k;rec(i+1,U^bit);}
}
rec(1,All^1);
if(total!==39916800||simple!==2*ccw||counts.slice(0,4).some(Boolean)||!counts[4])throw Error("unexpected result");
const hull=[];
for(let a=0;a<n;a++)for(let b=0;b<n;b++)if(a!==b&&Array.from({length:n},(_,c)=>c).every(c=>c===a||c===b||A[id(a,b,c)]===1))hull.push([a,b]);
console.log(JSON.stringify({P,minAbsDeterminant:Number(minAbs),total,simple,ccw,counts,witness:witness[4],hull}));
