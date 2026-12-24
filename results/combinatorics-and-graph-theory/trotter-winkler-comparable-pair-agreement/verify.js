"use strict";
const assert = require("node:assert/strict");
const histogram = [96,234,404,612,792,764,792,612,404,234,96];
function popcounts(n) {
  const p = new Uint8Array(1<<n);
  for (let s=1; s<p.length; ++s) p[s]=p[s>>1]+(s&1);
  return p;
}
function count(R,n,k,p,vec,e) {
  const d=k+1, full=(1<<n)-1;
  vec.fill(0,0,(full+1)*d); vec[0]=1; e[0]=0;
  for (let s=1; s<=full; ++s) {
    const low=s&-s, i=31-Math.clz32(low);
    e[s]=e[s^low]+p[R[i]&s];
    for (let u=s; u; u&=u-1) {
      const b=u&-u, x=31-Math.clz32(b), t=s^b;
      const from=t*d, to=s*d+p[R[x]&s];
      for (let r=0; r<=e[t]; ++r) vec[to+r]+=vec[from+r];
    }
  }
  return vec.subarray(full*d,(full+1)*d);
}
const example=[112,104,88,0,0,64,0];
assert.deepEqual(Array.from(count(example,7,10,popcounts(7),
  new Uint32Array(128*11),new Uint8Array(128))),histogram);
let receipts=[];
for(let n=1;n<=7;++n) {
  const V=1<<n, p=popcounts(n), R=new Uint8Array(n), e=new Uint8Array(V);
  const rows=[], cols=[];
  for(let i=0;i<n;++i) for(let j=i+1;j<n;++j){rows.push(i); cols.push(1<<j);}
  const kMax=rows.length, vec=new Uint32Array(V*(kMax+1));
  let tested=0, violating=0;
  for(let mask=0;mask<(1<<kMax);++mask){
    R.fill(0);
    for(let u=mask;u;u&=u-1){const l=31-Math.clz32(u&-u);R[rows[l]]|=cols[l];}
    let good=true, k=0;
    for(let i=0;i<n && good;++i){
      k+=p[R[i]];
      for(let u=R[i];u;u&=u-1){
        const j=31-Math.clz32(u&-u);
        if(R[j]&~R[i]){good=false;break;}
      }
    }
    if(!good)continue;
    ++tested;
    const h=count(R,n,k,p,vec,e);
    let unimodal=true;
    for(let r=0;r<Math.floor(k/2);++r)
      if(h[r]>h[r+1]){unimodal=false;break;}
    if(!unimodal){
      ++violating;
      assert.equal(n,7); assert.equal(k,10);
      assert.deepEqual(Array.from(h),histogram);
    }
  }
  receipts.push([tested,violating]);
}
assert.deepEqual(receipts,[[1,0],[2,0],[7,0],[40,0],[357,0],[4824,0],[96428,96]]);
console.log(JSON.stringify({histogram,receipts}));
