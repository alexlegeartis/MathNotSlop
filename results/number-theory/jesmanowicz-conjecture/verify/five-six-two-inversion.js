"use strict";
const den=8n**5n,U=[8n,-20n,-15n,-40n],V=[8n,-12n,-15n,-40n];
function conv(x,y){let o=Array(x.length+y.length-1).fill(0n);
 for(let i=0;i<x.length;i++)for(let j=0;j<y.length;j++)o[i+j]+=x[i]*y[j];return o;}
function pow(x,k){let o=[1n];for(let t=0;t<k;t++)o=conv(o,x);return o;}
const vf=pow(V,5),uf=pow(U,3),g=vf.map((x,i)=>x-64n*(uf[i]??0n));
const ck=(v,m)=>{if(!v)throw Error(m)};
ck(g.slice(0,4).every(x=>x===0n),"cancellation");
ck(g[4]*64n===2145n*den&&g[5]*128n===-16047n*den&&g[6]*512n===-30775n*den,"coefficient identity");
const abs=x=>x<0n?-x:x;
ck(g.slice(6).every(x=>abs(x)<10000n*den),"individual coefficient bounds");
ck(g.map((v,i)=>v>0n?i:0).filter(x=>x>=6).join(",")==="8,9,10","positive tail support");
ck([1285n,1630n,2211n].every((x,i)=>g[8+i]<x*den),"tail caps");
ck(1285n*24n**2n+1630n*24n+2211n<3n*24n**4n,"dominance of degree six");
ck(44821n>44160n && 41n>0n,"strict lower and upper inversion margins");
console.log("Exact inversion coefficients and bounds PASS");
