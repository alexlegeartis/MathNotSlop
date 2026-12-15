#!/usr/bin/env node
'use strict';
// Exactly checks the Catalan expansion and both finite replays for t=4.
const assert=(x)=>{if(!x)throw Error('assertion failed');};
assert.equal=(a,b)=>assert(a===b);
const abs = x => x >= 0n ? x : -x;
const gcd=(a,b)=>b?gcd(b,a%b):abs(a);
const limit = 12;
const C=[1n];
for(let j=0;j<limit;j++){
  const b=C[j]*2n*BigInt(2*j+1), d=BigInt(j+2);
  assert.equal(b%d,0n);
  C.push(b/d);
}
const P=(a,b)=>a.map((_,i)=>a.slice(0,i+1)
  .reduce((sum,x,j)=>sum+x*b[i-j],0n));
const CatPowers=[[1n,...Array(limit).fill(0n)]];
for(let k=1;k<=4;k++)CatPowers.push(P(CatPowers[k-1],C));
// Coefficient of z^j in H(z)=sum Catalan(j) z^j/4^j, z=y^2.
const terms=[
  [1013n,6,0],[-1240n,4,0],[-27008n,3,2],[-54528n,2,0],
  [169984n,1,2],[-135168n,1,0],[-34816n,0,4],[34816n,0,0],
];
const expected=[
  [0n,1n],[0n,1n],[0n,1n],[0n,1n],[0n,1n],[0n,1n],[0n,1n],
  [-3311n,2n],[-32473n,16n],[-71343n,32n],[-296885n,128n],
  [-299591n,128n],[-18997245n,8192n],
];
for(let j=0;j<=limit;j++){
  let c=0n;
  for(const [a,k,w] of terms){
    if(j>=k)c+=a*4n**BigInt(k)*CatPowers[w][j-k];
  }
  const [n,d]=expected[j];
  assert.equal(c*d,n*4n**BigInt(j));
}
console.log('Runge polynomial: all cancellations and six coefficients verified.');

function isqrt(n){
  if(n<2n)return n;
  let x=1n<<BigInt((n.toString(2).length+1)>>1);
  for(;;){const y=(x+n/x)>>1n;if(y>=x)return x;x=y;}
}
let count1=0,admissible1=0,hits1=0;
for(let x=1n;x<32n**4n;x++){
  const x5=x**5n, m=isqrt(isqrt(x5))+1n, j=m**4n-x5;
  assert((m-1n)**4n<=x5&&x5<m**4n);
  count1++;
  if(j>0n&&j<m){
    admissible1++;
    if(x*x+j*j===m*m)hits1++;
  }
}
assert.equal(count1,1048575);
assert.equal(admissible1,0);
assert.equal(hits1,0);
console.log('s=1:',count1,'exact integer fourth-root checks,',admissible1,'passing the size constraint,',hits1,'solutions.');

for(const odd of [false,true]){
  let pairs=0,tested=0,hits=0;
  const sigma=odd?2n:1n,rho=odd?1n:2n;
  for(let u=2n;u<256n;u++)for(let v=1n;v<u;v++){
    if(gcd(u,v)!==1n)continue;
    if(odd ? u%2n===0n||v%2n===0n : (u+v)%2n===0n) continue;
    pairs++;
    const a=rho*u*v,b=(u*u-v*v)/sigma,c=(u*u+v*v)/sigma;
    assert.equal(a*a+b*b,c*c);
    assert.equal(gcd(a,b),1n);
    const n=c**4n/a**5n;
    if(n<2n)continue;
    tested++;if((a*n)**5n+(b*n)**2n===(c*n)**4n)hits++;
  }
  assert.equal(pairs,odd?6615:13204);
  assert.equal(tested,odd?460:781);
  assert.equal(hits,0);
  console.log('s=2 with A',odd?'odd:':'even:',pairs,'primitive pairs,',tested,'scaled candidates,',hits,'solutions.');
}
