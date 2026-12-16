#!/usr/bin/env node
"use strict";

const k = 20;
const D = 10_000_000n;
const A = 1_717_000n;                         // 0.1717, times D
const aa = 4_809_317n;                        // 2.801 * 0.1717
const r = [0n, 3_092_317n, 6_184_634n, 3_971_421n];
const Y = 8_454_000n, K = 20_208_000n;
const C2 = [156_250_000n, 142_243_100n, 131_952_000n, 133_491_000n];
const Q = r[1] + Y + 2n*K;                    // largest one-prime charge
const slope = BigInt(k-2)*aa-Q;
const sl = 17_320_508n, sh = 17_320_509n;     // scaled square-root bounds
function check(x, msg) { if (!x) throw new Error(msg); }
check(sl*sl < 3n*D*D && 3n*D*D < sh*sh, "sqrt3");
check(6n*sl*(2n*D-A)>19n*D*D, "A below");
check(sh*(2n*D-Y)<2n*D*D, "Y above");
check(2n*sl*K>7n*D*D, "K above");
check(1000n*aa===2801n*A, "a");
check(1000n*r[1]===1801n*A && 1000n*r[2]===3602n*A && 1000n*r[3]===2313n*A, "r");
check(Q>=r[2] && Q>=r[3] && slope>0n, "global charge/slope");

function prime(n) {
  if (n<2) return false;
  for (let d=2;d*d<=n;d++) if(n%d===0) return false;
  return true;
}
const ps = [];
for (let n=2; ps.length<k; n++) if (prime(n)) ps.push(n);
const small = ps.filter(p=>p<=k);
check(small.length===8 && ps.at(-1)===71, "prime range");
const mul = (a,b)=>a*b;
const T = ps.map((_,j)=>ps.slice(0,j+1).map(BigInt).reduce(mul,1n));
const fact = Array.from({length:k-1},(_,j)=>BigInt(j+1)).reduce(mul,1n);
let omega=small.length;
const bootstrap=[omega];
while (omega<k && T[omega-1]**BigInt(k-omega)>=fact) bootstrap.push(++omega);
check(omega===k, "exact prime-count bootstrap");

function gcd(a,b) { while (b) { [a,b]=[b,a%b]; } return a; }
function add(a,b) {
  const u=a[0]*b[1]+b[0]*a[1], v=a[1]*b[1], g=gcd(u,v);
  return [u/g,v/g];
}
const S = 1_000_000_000n;
function series(n,d) {           // scaled interval for log(n/d), with 1<=n/d<=2
  check(d<=n && n<=2n*d, "series range");
  const u=n-d, v=n+d;
  let q=[0n,1n];
  for(let j=0;j<16;j++) {
    const w=BigInt(2*j+1); q=add(q,[2n*u**w,w*v**w]);
  }
  const lo=S*q[0]/q[1];
  const upper=add(q,[2n*u**33n,33n*v**31n*(v*v-u*u)]);
  const hi=(S*upper[0]+upper[1]-1n)/upper[1];
  return [lo,hi];
}
const log2=series(2n,1n);
function logp(n) {
  let j=0n,d=1n,x=BigInt(n);
  while(2n*d<=x){d*=2n;j++;}
  const a=series(x,d);
  return [a[0]+j*log2[0],a[1]+j*log2[1]];
}

function local(p,n) {
  const p2=p*p,p3=p2*p;
  let q=0n, c=0n, mask=0;
  for(let i=0;i<k;i++) {
    const x=n+i;
    const m=x%p!==0?0:x%p2!==0?1:x%p3!==0?2:3;
    if(m>=2) mask |= 1 << i;
    if(0<i && i<k-1) {
      q+=r[m]+(m===1?Y:0n);
      if(p===2)c+=C2[m];
    }
    if(p>2 && m===1) q+=BigInt(+((i-1)>=1 && (i-1)<=k-2)
                                      + +((i+1)>=1 && (i+1)<=k-2))*K;
  }
  return [q,c,mask];
}

const evidence=[];
const extend=(m,key,value)=>{
  const old=m.get(key);
  if(old===undefined || value>old) m.set(key,value);
};
let joint=new Map([[0,0n]]);
for(const p of small) {
  const loc=new Map(), upperLog=logp(p)[1];
  for(let b=0;b<p**3;b++){
    const [q,c,mask]=local(p,b);
    extend(loc,mask,q*upperLog+c*S);
  }
  const next=new Map();
  for(const [m,w] of joint)
    for(const [j,l] of loc) extend(next,m|j,w+l);
  joint=next;
  evidence.push([p,p**3,loc.size,joint.size]);
}
function bits(m){
  let n=0;
  for(; m; m&=m-1) n++;
  return n;
}
const deduction=[0n],cut=Q-r[2];
check(r[2]>=r[3] && cut>0n,"repeated prime deduction");
for(let p=k+1;deduction.length<=k;p++) if(prime(p))
  deduction.push(deduction.at(-1)+cut*logp(p)[0]);
let rhs, peakMask;
for(const [m,upper] of joint){
  const obj=upper-deduction[k-bits(m)];
  if(rhs===undefined || obj>rhs) [rhs,peakMask]=[obj,m];
}
const thetaSmall=small.reduce((z,p)=>z+logp(p)[0],0n);
const thetaK=ps.reduce((z,p)=>z+logp(p)[0],0n);
const gap=slope*thetaK+Q*thetaSmall-rhs;
const out=(n)=>n.toString();
console.log("K",k,"input primes",ps.join(","));
console.log("BOOTSTRAP",bootstrap.join(","),"19!",out(fact),"P20",out(T[k-1]));
evidence.forEach(([p,b,l,j])=>console.log("ROW",p,b,l,j));
console.log("MAX MASK",peakMask.toString(16),"SIZE",bits(peakMask));
console.log("SCALED MARGINS",out(thetaSmall),out(thetaK),out(slope),out(Q),out(rhs),out(gap));
check(100n*gap>957n*D*S,"strict height contradiction margin above 9.57");
console.log("PASS");
