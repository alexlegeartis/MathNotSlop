/* Replays the signed diagonal p=5,7 certificate using only Node.js and BigInt. */
"use strict";
const fs = require("node:fs"), path = require("node:path");
function verify(tables){
"use strict";
const req=(x,m)=>{if(!x) throw Error(m)};
const mod=(a,p)=>(a%p+p)%p,abs=a=>a<0n?-a:a;
const gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a};
const prime=n=>{if(!Number.isSafeInteger(n)||n<2)return false;for(let i=2;i*i<=n;i++)if(n%i===0)return false;return true;};
function ring(p) {
 const d=p-1;
 function poly(){return Array(d).fill(0n)}
 function plus(a,b){return a.map((x,k)=>x+b[k]);}
 function scale(a,b){return a.map(x=>x*b);}
 function zpow(k){let r=poly();k=mod(k,p);if(k===d)r.fill(-1n);else r[k]=1n;return r;}
 function mul(a,b){let r=poly();for(let i=0;i<d;i++)for(let j=0;j<d;j++)if(a[i]&&b[j])r=plus(r,scale(zpow(i+j),a[i]*b[j]));return r;}
 function det(A) {if(A.length===1)return A[0][0];let z=0n;for(let i=0;i<A.length;i++)if(A[0][i])z+=(i%2?-1n:1n)*A[0][i]*det(A.slice(1).map(row=>row.filter((x,j)=>i!==j)));return z}
 function norm(a){return abs(det(Array.from({length:d},(_,i)=>Array.from({length:d},(_,j)=>mul(a,zpow(j))[i]))));}
 function zero(a){return a.every(x=>x===0n)}
 return {poly,plus,scale,zpow,mul,norm,zero};
}
const stats={};
for(const p of [5,7]) {
 const d=(p-1)/2,{poly,plus,scale,zpow,mul,norm,zero}=ring(p);
 const phs=new Set(),gs={}; let maxM=0n,maxL=0n,maxW=0;
 for(const row of tables[p]){
  const {t,a,der,ph}=row,c=row.c.map(v=>v.map(BigInt));
  req(t.length===d&&ph.length===d&&ph[0]===0&&ph.every(x=>Number.isInteger(x)&&x>=0&&x<p),"bad phase");
  const key=ph.join(","); req(!phs.has(key),"duplicate phase");phs.add(key);
  req(t.every(x=>Number.isInteger(x)&&x>=0)&&a.length===c.length&&c.every(v=>v.length===p-1),"bad length");
  const w=t.reduce((s,x)=>s+x,0);maxW=Math.max(maxW,w);req(w>0&&w<=8,"bad weight");
  const a0=a[0],sector=a0.reduce((s,x,i)=>s+(i+1)*x,0);
  req(a.every(v=>v.length===d&&v.every((x,i)=>Number.isInteger(x)&&0<=x&&x<=t[i])&&mod(v.reduce((s,x,i)=>s+(i+1)*x,0)-sector,p)===0),"bad exponents");
  req(new Set(a.map(v=>v.join(","))).size===a.length,"duplicate monomial");
  req(der.every(m=>Number.isInteger(m)&&1<=m&&m<=d)&&new Set(der).size===der.length,"bad derivative set");
  const inds=c.map((v,l)=>zero(v)?-1:l).filter(l=>l>=0);req(inds.length>=2,"too little support");
  const J=a.map(v=>v.reduce((s,x,i)=>plus(plus(s,scale(zpow(i+1),BigInt(x))),scale(zpow(-i-1),BigInt(t[i]-x))),poly()));
  for(let m=1;m<=d;m++){
   let iM=1;while(mod(iM*m,p)!==1)iM++;
   let z0=poly(),z1=poly();
   for(const l of inds) {
    let idx=0, lin=0;
    for(let i=0;i<d;i++){
     let j=mod(m*(i+1)+d,p)-d, delta=a[l][i]-a0[i], k=ph[Math.abs(j)-1]*Math.sign(j);
     idx+=2*k*delta; lin+=j*delta;
    }
    req(lin%p===0,"bad jet phase");
    const z=mul(c[l],zpow(iM*(idx-lin/p)));
    z0=plus(z0,z);z1=plus(z1,mul(z,J[l]));
   }
   req(zero(z0),"nonzero leading jet p="+p+" ph="+key+" m="+m);
   if(der.includes(m))req(zero(z1),"nonzero derivative jet");
  }
  let g=0n;
  for(let i=0;i<d;i++)for(const s of [-1,1]){
   const e=l=>s===1?a[l][i]:t[i]-a[l][i],mn=Math.min(...inds.map(e)),uniq=inds.filter(l=>e(l)===mn);
   if(uniq.length===1)g=gcd(g,norm(c[uniq[0]]));
  }
  req(g>0n,"no nonzero norm gcd"); const gk=String(g);gs[gk]=(gs[gk]||0)+1;
  while(g%BigInt(p)===0n)g/=BigInt(p);req(g===1n,"norm gcd has extraneous prime");
  const L=c.flat().reduce((s,x)=>s+abs(x),0n),e=p*(d+der.length)-d*w;req(e>0,"nonnegative asymptotic growth");
  const R=(12n*L)**BigInt(d*p);
  let low=4n,hi=4n;while(hi**BigInt(e)<=R)hi*=2n;
  while(low<hi){const m=(low+hi)>>1n;if(m**BigInt(e)>R)hi=m;else low=m+1n}
  if(low>maxM)maxM=low;if(L>maxL)maxL=L;
 }
 req(phs.size===p**(d-1),"incomplete phases");
 let product=BigInt(p*p),mods=[];
 for(let ell=p+1;product<=maxM;ell+=p){
  if(!prime(ell))continue;
  const pow=(x,k)=>{let a=1;while(k-->0)a=a*x%ell;return a;};
  let z=2;while(z<ell&&pow(z,p)!==1)z++;
  req(z<ell,"no primitive root");
  const powers=new Set(Array.from({length:ell},(_,x)=>pow(x,p))),valid=[];
  for(let X=0;X<ell;X++)if(Array.from({length:p-1},(_,j)=>pow(z,j+1)).every(v=>powers.has((X+v)*pow(1+v,ell-2)%ell)))valid.push(X);
  if(valid.length===1&&valid[0]===1){ mods.push([ell,z,valid]);product*=BigInt(ell); }
  req(ell<5000,"finite sieve not closed");
 }
 stats[p]={rows:phs.size,normGCDCounts:gs,maxW,maxL:String(maxL),maxM:String(maxM),mods,product:String(product)};
}
return stats;
}
const data = JSON.parse(fs.readFileSync(process.argv[2] || path.join(__dirname, "diagonal-certificate.json"), "utf8"));
const checked = verify(data);
const expected = {"5":{"rows":5,"normGCDCounts":{"1":5},"maxW":8,"maxL":"52","maxM":"26163607","mods":[[11,3,[1]],[31,2,[1]],[41,10,[1]],[61,9,[1]],[71,5,[1]]],"product":"1513792775"},"7":{"rows":49,"normGCDCounts":{"1":25,"7":18,"343":6},"maxW":8,"maxL":"3126","maxM":"12513275","mods":[[29,7,[1]],[43,4,[1]],[71,20,[1]],[113,16,[1]]],"product":"490229369"}};
if (JSON.stringify(checked) !== JSON.stringify(expected)) throw new Error("Unexpected certificate summary");
for (const p of [5,7]) if (BigInt(checked[p].product) <= BigInt(checked[p].maxM) + 1n) throw new Error("CRT product below cutoff");
console.log(JSON.stringify(checked,null,2));
console.log("PASS: signed diagonal p=5,7");

