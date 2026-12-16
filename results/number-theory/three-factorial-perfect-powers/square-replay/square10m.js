'use strict';
// Independent square sieve for n!+m!+1 with LOW <= m <= HIGH, no prior upper n.
// Defaults: do not duplicate m <= 1,000,000.
const argv=process.argv.slice(2).map(Number);
const LOW=argv[0]||1000001, HIGH=argv[1]||10000000, W=4096;
if(!Number.isSafeInteger(LOW)||!Number.isSafeInteger(HIGH)||LOW<8||LOW>HIGH||HIGH>90000000)throw Error("bad bounds");
const PBOUND=HIGH+W+10000;
if(PBOUND*PBOUND>Number.MAX_SAFE_INTEGER)throw Error("unsafe residue products");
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
const window=new Uint16Array(HIGH-LOW+1);
function fixedResidue(j,d){
  const slot=j&(M-1), p=primes[j], f=caches[slot];
  if(ids[slot]!==j){ids[slot]=j;tops[slot]=0;f[0]=1;}
  for(let k=tops[slot]+1;k<d;k++)f[k]=(f[k-1]*k)%p;
  if(d-1>tops[slot])tops[slot]=d-1;
  const a=f[d-1], sign=d&1?-1:1;
  return jacobi(a*(a+sign),p); // chi(1+ sign/a) = chi((a+sign)a)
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
let next=upper(LOW), maxgap=0, argmax=-1, checks=0, pairs=0;
for(let m=LOW;m<=HIGH;m++){
  while(primes[next]<=m)next++;
  let found=false;
  for(let j=next;j<primes.length;j++){
    const d=primes[j]-m;
    if(d>W)break;
    checks++;
    if(fixedResidue(j,d)!==-1)continue;
    found=true; window[m-LOW]=d; pairs+=d-1;
    if(d>maxgap){maxgap=d;argmax=m;}
    break;
  }
  if(!found) throw Error("No valid upper-bound witness through offset W at m="+m);
}
console.log(JSON.stringify({phase:"widths",LOW,HIGH,W,maxgap,argmax,checks,pairs}));
// Recompute each large-prime factorial table independently, and accept 0 as a square.
const UPPER=HIGH+maxgap;
function isPrime(p){
  if(p<2)return false;
  for(let d=2;d*d<=p;d++)if(p%d===0)return false;
  return true;
}
let filterIndex=upper(UPPER);
function filterTables(){
  const p=primes[filterIndex++];
  if(!(p>UPPER&&isPrime(p)))throw Error("Invalid large filter prime");
  const qr=new Uint8Array((p+7)>>3);qr[0]=1;
  let a=0;
  for(let x=0;x<(p-1)/2;x++){
    a+=2*x+1;if(a>=p)a-=p;
    qr[a>>3]|=1<<(a&7);
  }
  const f=new Uint32Array(UPPER-LOW+1);
  let v=1;
  for(let j=1;j<=UPPER;j++){v=(v*j)%p;if(j>=LOW)f[j-LOW]=v;}
  return {p,qr,f};
}
function allows(tab,m,n){
  const {p,qr,f}=tab;let a=f[m-LOW]+f[n-LOW]+1;if(a>=p)a-=p;if(a>=p)a-=p;
  return (qr[a>>3]>>(a&7))&1;
}
let tabs=Array.from({length:5},filterTables);
const counts=[0,0,0,0,0];
const BS=1<<20;
const survivors=[];
let N=0;
const KEY=8192;
function record(m,n){
  const j=Math.floor(N/BS), i=N&(BS-1);if(i===0)survivors.push(new Float64Array(BS));
  survivors[j][i]=m*KEY+n-m;N++;
}
for(let m=LOW;m<=HIGH;m++){
  const stop=m+window[m-LOW];
  for(let n=m+1;n<stop;n++){
    let j=0;for(;j<tabs.length;j++){
      if(!allows(tabs[j],m,n))break;counts[j]++;
    }
    if(j===tabs.length)record(m,n);
  }
}
console.log(JSON.stringify({phase:"initial filters",mods:tabs.map(x=>x.p),counts}));
tabs=null;
for(let pass=0;N>0&&pass<70;pass++){
  const t=filterTables();let R=0;
  for(let j=0;j<N;j++){
    const a=survivors[Math.floor(j/BS)][j&(BS-1)], m=Math.floor(a/KEY), n=m+(a%KEY);
    if(!allows(t,m,n))continue;
    survivors[Math.floor(R/BS)][R&(BS-1)]=a;R++;
  }
  N=R;survivors.length=Math.ceil(N/BS);
  console.log(JSON.stringify({phase:"filter",p:t.p,left:N}));
}
if(N>0){let preview=[];for(let j=0;j<Math.min(N,200);j++){
  let a=survivors[Math.floor(j/BS)][j&(BS-1)],m=Math.floor(a/KEY);preview.push([m,m+a%KEY]);
}
throw Error("Unresolved after 75 primes; count="+N+", subset="+JSON.stringify(preview));}
console.log("PASS: all n>m excluded for "+LOW+" <= m <= "+HIGH);
