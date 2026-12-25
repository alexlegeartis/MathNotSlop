# Exact verification

Original key: zwiers-von-storch-1995-appendix-ar1-effective-df-variance-monotonicity
Attempt: probability-2026-12-25-part23:12
Independent review: root mathematical/source/Node replay PASS, 25 December 2026.
Priority: complete live official LTS 88,933 solved rows (exact zero); actual main b06efd263d22840746224fdaf13dc124cda39472 713,025 characters, exact title/source/semantic search zero. Targeted modern exact searches identified original and related references but no direct later closure. No firstness assertion.

The proof is in note.tex. Save the code below as verify-zwiers.js and run Node. No packages or input; integer arithmetic for all certificate entries. The standalone replay reports:
`{"count1":80,"count2":16,"coeffs1":1360,"coeffs2":4624,"minConstant":"54240","cache":6331,"terms":227,"maxG":292,"smallN":14}`
All-difference tables have entries ≥0 and positive constants. Their exact bounded-degree polynomial Newton identities give the infinite-size conclusion. Independent direct construction of the covariance sum polynomials for 2≤n≤64 also matched each of 8064 coefficients, an auxiliary non-proof check.

```js
"use strict";
console.log((()=>{

const assert=(x,m)=>{if(!x)throw Error(m)};
const key=(a,b,c)=>[a,b,c].join(',');
const poly=(a,b,c,v=1n)=>new Map([[key(a,b,c),BigInt(v)]]);
const one=poly(0,0,0),r=poly(1,0,0),y=poly(0,1,0),n=poly(0,0,1);
function add(...ps){let z=new Map;for(let p of ps)for(let [k,v] of p)z.set(k,(z.get(k)||0n)+v);return new Map([...z].filter(([k,v])=>v!==0n))}
function scl(p,c){return new Map([...p].map(([k,v])=>[k,v*BigInt(c)]))}
function sub(a,b){return add(a,scl(b,-1))}
function mul(...ps){return ps.reduce((a,b)=>{let z=new Map;for(let [u,c]of a)for(let[v,d]of b){let x=u.split(',').map(Number),w=v.split(',').map(Number),k=key(...x.map((a,i)=>a+w[i]));z.set(k,(z.get(k)||0n)+c*d)}return new Map([...z].filter(([k,v])=>v!==0n))},one)}
function pow(p,j){return mul(...Array(j).fill(p))}
function diff(p){let out=[];for(let [k,v]of p){let [a,b,c]=k.split(',').map(Number);if(a)out.push(poly(a-1,b,c,v*BigInt(a)));if(b)out.push(poly(a-1,b,c+1,v*BigInt(b)));}return add(...out)}
const D=sub(one,r),E=add(one,r);
const S0=add(mul(n,D,E),scl(r,-2),scl(mul(r,y),2));
const T0=add(mul(n,sub(one,pow(r,4))),scl(pow(r,2),-2),scl(mul(pow(r,2),pow(y,2)),2));
const U0=add(mul(add(mul(n,pow(E,2)),scl(mul(n,r,y),2)),D,E),scl(mul(pow(E,2),r,sub(one,y)),-4),scl(mul(pow(r,2),sub(one,pow(y,2))),2));
const V0=add(mul(pow(n,2),T0,pow(D,2)),scl(mul(n,U0,D,E),-2),mul(pow(S0,2),pow(E,2)));
const A0=mul(sub(mul(pow(n,2),pow(D,2)),S0),V0);
const B=add(mul(D,E,sub(mul(diff(A0),S0),mul(A0,diff(S0)))),mul(add(scl(one,2),scl(r,6)),A0,S0));
const terms=[...B].map(([k,v])=>[...k.split(',').map(Number),v]);
assert(terms.length===227,'term count');
assert(terms.every(([a,b,c])=>a>=0&&a<=10&&b>=0&&b<=4&&c>=0&&c<=6),'degree');
const C=(a,b)=>{let x=1n;for(let j=1;j<=b;j++)x=x*BigInt(a-j+1)/BigInt(j);return x};
let G=[1n],h=1n;
// Coefficients of (1-r)^(-8) (1-r^2)^(-3).
function g(m){if(m<0)return 0n;while(G.length<=m){let j=G.length,z=0n;for(let t=0;t<=j/2;t++)z+=C(t+2,2)*C(j-2*t+7,7);G.push(z)}return G[m]}
let cache=new Map;
function q(n,k){let key=n+','+k;if(cache.has(key))return cache.get(key);let N=BigInt(n),v=0n,pp=Array.from({length:7},(_,i)=>N**BigInt(i));for(let[a,b,c,w]of terms)v+=w*pp[c]*g(k-b*n-a);cache.set(key,v);return v}
function delta(a){return a.slice(1).map((v,i)=>v-a[i])}
function newton(a){let d=[];while(a.length){d.push(a[0]);a=delta(a)}return d}
const d=16;let count1=0,count2=0,coeffs1=0,coeffs2=0,min=null;
function minA(v){if(min===null||v<min)min=v}
function check1(f,name){let V=newton(Array.from({length:d+1},(_,i)=>f(i)));assert(V[0]>0n,name+' zero');assert(V.every(v=>v>=0n),name+' negative coefficient');count1++;coeffs1+=V.length;minA(V[0]);}
function check2(f,name){let V=Array.from({length:d+1},(_,i)=>newton(Array.from({length:d+1},(_,j)=>f(i,j))));let coeff=Array.from({length:d+1},(_,j)=>newton(V.map(row=>row[j])));assert(coeff[0][0]>0n,name+' zero');assert(coeff.flat().every(v=>v>=0n),name+' negative coefficient');count2++;coeffs2+=(d+1)**2;minA(coeff[0][0]);}

for(let J=0;J<4;J++)for(let p=0;p<2;p++)for(let z=0;z<2;z++){
check2((i,j)=>{let off=10+2*i+p,N=off+(J===3?7:1)+2*j+z;return -q(N,J*N+off)},'D'+[J,p,z]);
}
for(let J=0;J<4;J++)for(let off=0;off<10;off++)for(let p=0;p<2;p++)check1(i=>{let N=16+2*i+p;return -q(N,J*N+off)},'D boundary '+[J,off,p]);
for(let N=2;N<16;N++){
let V=Array.from({length:4*N-6},(_,k)=>q(N,k));
assert(V.every(v=>v<0n),'small N='+N);
}
// degree <=4N-7 and compact certificate support.
return {count1,count2,coeffs1,coeffs2,minConstant:String(min),cache:cache.size,terms:terms.length,maxG:G.length-1,smallN:14};
})());

```

