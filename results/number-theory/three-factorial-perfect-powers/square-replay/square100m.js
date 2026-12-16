'use strict';
// Exact square sieve; optional incremental factorial tables for m <= 1e8.
const vu=x=>{const r=[];do{const q=x&127;x>>>=7;r.push(q|(x?128:0));}while(x);return r;};
const sec=(i,a)=>[i,...vu(a.length),...a];
const ww=[0,97,115,109,1,0,0,0,...sec(1,[1,0x60,3,0x7f,0x7f,0x7f,1,0x7f]),...sec(3,[1,0]),...sec(7,[1,1,109,0,0]),...sec(10,[1,14,0,0x20,0,0xad,0x20,1,0xad,0x7e,0x20,2,0xad,0x82,0xa7,0x0b])];
const mul=new WebAssembly.Instance(new WebAssembly.Module(Uint8Array.from(ww))).exports.m;
for(let i=0;i<100;i++){const p=100004123+i, a=p-1-i, b=p-20+i; if(BigInt(mul(a,b,p))!==(BigInt(a)*BigInt(b))%BigInt(p))throw Error('machine multiplier');}
// Independent square sieve for n!+m!+1 with LOW <= m <= HIGH, no prior upper n.
// Defaults: do not duplicate m <= 1,000,000.
const argv=process.argv.slice(2).map(Number);
const LOW=argv[0]||10000001, HIGH=argv[1]||100000000, W=4096, SL=argv[2]||10000000;
if(!Number.isSafeInteger(LOW)||!Number.isSafeInteger(HIGH)||LOW<8||LOW>HIGH||HIGH>100000000 || SL>10000000 || SL<1)throw Error("bad bounds");
const PBOUND=HIGH+W+10000;
if(PBOUND>0x7fffffff)throw Error("unsafe residue products");
function primesThrough(B){
  const mark=new Uint8Array((B>>1)+1);
  for(let p=3;p*p<=B;p+=2)if(!mark[p>>1])
    for(let q=p*p;q<=B;q+=2*p)mark[q>>1]=1;
  const primes=[2];
  for(let p=3;p<=B;p+=2)if(!mark[p>>1])primes.push(p);
  return primes;
}
const primes=primesThrough(PBOUND);
function upper(x){let a=0,b=primes.length;while(a<b){let j=(a+b)>>1;if(primes[j]<=x)a=j+1;else b=j;}return a;}
function jacobi(a, b){
  let sign=1;
  a%=b;if(a<0)a+=b;
  while(a!==0){
    while((a&1)===0){a>>=1;let q=b&7;if(q===3||q===5)sign=-sign;}
    if((a&3)===3&&(b&3)===3)sign=-sign;
    const r=b%a;b=a;a=r;
  }
  return b===1?sign:0;
}
for(const p of primes){
  if(p===2)continue; if(p>997)break;
  const table=new Uint8Array(p);for(let a=0;a<p;a++)table[(a*a)%p]=1;
  for(let a=0;a<p;a++)if(jacobi(a,p)!==(a===0?0:table[a]?1:-1))throw Error("Jacobi self-test");
}
const M=256, maxD=W+1;
const caches=Array.from({length:M},()=>new Uint32Array(maxD));
const ids=new Int32Array(M);ids.fill(-1);
const tops=new Uint16Array(M);

function fixedResidue(j,d){
  const slot=j&(M-1), p=primes[j], f=caches[slot];
  if(ids[slot]!==j){ids[slot]=j;tops[slot]=0;f[0]=1;}
  for(let k=tops[slot]+1;k<d;k++)f[k]=(f[k-1]*k)%p;
  if(d-1>tops[slot])tops[slot]=d-1;
  const a=f[d-1], sign=d&1?-1:1;
  return p<=94900000 ? jacobi(a*(a+sign),p) : jacobi(a,p)*jacobi(a+sign,p); // chi(1+ sign/a) = chi((a+sign)a)
}
function slowPow(a,b,p){let v=1n;while(b){if(b&1n)v=v*a%p;a=a*a%p;b>>=1n;}return v;}
for(let m=8;m<=300;m++){
  const t=upper(m);for(let j=t;j<t+4;j++){
    const p=BigInt(primes[j]);let f=1n;for(let k=2n;k<=BigInt(m);k++)f=f*k%p;
    const r=slowPow((1n+f)%p,(p-1n)/2n,p);
    const s=r===0n?0:r===1n?1:-1;
    if(s!==fixedResidue(j,Number(p)-m))throw Error("Wilson/reciprocity self-test");
  }
}

function isPrime(p){if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true;}
const Pidx=upper(HIGH+W), states=[];
function filterTables(which,lo,hi){
  let state=states[which];
  if(!state){
    const p=primes[Pidx+which];
    if(!(p>HIGH+W&&isPrime(p)))throw Error("Invalid filter prime");
    const qr=new Uint8Array((p+7)>>3);qr[0]=1;
    let a=0;
    for(let x=0;x<(p-1)/2;x++){
      a+=2*x+1;if(a>=p)a-=p;
      qr[a>>3]|=1<<(a&7);
    }
    state={p,qr,last:0,val:1};states[which]=state;
  }
  if(state.last>=lo)throw Error("invalid state reuse");
  const {p,qr}=state, f=new Uint32Array(hi+W-lo+1);
  let v=state.val,j=state.last;
  // Advance the exact recurrence from the saved factorial, not from zero or one in every shard.
  if(p<=94900000){
    for(j++;j<=hi;j++){v=(v*j)%p;if(j>=lo)f[j-lo]=v;}
    state.last=hi;state.val=v;
    for(;j<=hi+W;j++){v=(v*j)%p;f[j-lo]=v;}
  }else{
    for(j++;j<=hi;j++){v=mul(v,j,p);if(j>=lo)f[j-lo]=v;}
    state.last=hi;state.val=v;
    for(;j<=hi+W;j++){v=mul(v,j,p);f[j-lo]=v;}
  }
  return {p,qr,f};
}
function allows(tab,i,j){
  const {p,qr,f}=tab;let a=f[i]+f[j]+1;if(a>=p)a-=p;if(a>=p)a-=p;
  return (qr[a>>3]>>(a&7))&1;
}
const all=[];let cumulativePairs=0, cumulativeChecks=0, maxg=0, totalM=0, maxPrime=0;
for(let lo=LOW;lo<=HIGH;lo+=SL){
  const hi=Math.min(HIGH,lo+SL-1), countM=hi-lo+1, window=new Uint16Array(countM);
  let next=upper(lo), maxgap=0, argmax=-1, checks=0, pairs=0;
  for(let m=lo;m<=hi;m++){
    while(primes[next]<=m)next++;
    let found=false;
    for(let j=next;j<primes.length;j++){
      const d=primes[j]-m;if(d>W)break;checks++;
      if(fixedResidue(j,d)!==-1)continue;
      found=true;window[m-lo]=d;pairs+=d-1;
      if(d>maxgap){maxgap=d;argmax=m;}break;
    }
    if(!found)throw Error("No upper-bound witness at m="+m);
  }
  cumulativePairs+=pairs; cumulativeChecks+=checks;totalM+=countM;maxg=Math.max(maxg,maxgap);
  console.log(JSON.stringify({phase:"widths",lo,hi,maxgap,argmax,checks,pairs}));
  let tables=Array.from({length:5},(_,k)=>filterTables(k,lo,hi));
  const counts=[0,0,0,0,0], BS=1<<20, KEY=8192, survivors=[];
  let N=0;
  for(let i=0;i<countM;i++){
    const end=i+window[i];
    for(let j=i+1;j<end;j++){
      let k=0;for(;k<5;k++){if(!allows(tables[k],i,j))break;counts[k]++;}
      if(k!==5)continue;
      const q=Math.floor(N/BS), t=N&(BS-1);
      if(t===0)survivors.push(new Float64Array(BS));
      survivors[q][t]=i*KEY+j-i;N++;
    }
  }
  const mods=tables.map(x=>x.p);tables=null;const stages=counts.slice();let endprime=mods[4];
  for(let k=5;N>0&&k<75;k++){
    const t=filterTables(k,lo,hi);endprime=t.p;let R=0;
    for(let j=0;j<N;j++){
      const a=survivors[Math.floor(j/BS)][j&(BS-1)], i=Math.floor(a/KEY), delta=a%KEY;
      if(!allows(t,i,i+delta))continue;
      survivors[Math.floor(R/BS)][R&(BS-1)]=a;R++;
    }
    N=R;stages.push(N);survivors.length=Math.ceil(N/BS);
  }
  if(N>0)throw Error("Unresolved after 75 primes on ["+lo+","+hi+"]; surviving "+N);
  maxPrime=Math.max(maxPrime,endprime);
  console.log(JSON.stringify({phase:"verified shard",lo,hi,mods,endprime,stages}));
}
if(totalM!==HIGH-LOW+1)throw Error("coverage");
console.log(JSON.stringify({result:"PASS all n>m",LOW,HIGH,totalM,cumulativePairs,cumulativeChecks,maxg,maxPrime}));
