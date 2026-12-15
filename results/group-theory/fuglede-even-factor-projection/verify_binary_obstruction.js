'use strict';
function check(){
const q=3, r=5, Q=27, R=125, N=Q*R;
const a=[];
for(let i=0;i<2;i++) for(let h=0;h<q;h++) for(let x=0;x<q;x++) for(let k=0;k<r;k++)
  a.push([i+q*h+q*q*x, i+r*k]);
for(let h=0;h<q;h++) for(let k=0;k<r;k++) for(let y=0;y<r;y++)
  a.push([2+q*h,2+h+r*k+r*r*y]);
const mod=(x,m)=>((x%m)+m)%m;
const gcd=(x,y)=>y===0?Math.abs(x):gcd(y,x%y);
const crt=([u,v])=>v+R*mod(8*(u-v),Q); // 125*8 = 1 mod 27.
const values=a.map(crt);
if(new Set(values).size!==165) throw Error('cardinality or collision');
const orders=new Set();
for(let i=0;i<a.length;i++) for(let j=0;j<i;j++)
  orders.add(N/gcd(N,values[i]-values[j]));
const expected=[3,5,9,25,75,225,1125,3375];
const got=[...orders].sort((x,y)=>x-y);
if(got.join()!==expected.join()) throw Error('unexpected differences '+got);
const bit=e=>1n<<BigInt(e);
const degree=x=>x===0n?-1:x.toString(2).length-1;
function divide(f,g){
  let t=0n,d=degree(g);
  if(g===0n) throw Error('zero divisor');
  while(degree(f)>=d){
    const k=degree(f)-d, b=bit(k);
    t^=b; f^=g<<BigInt(k);
  }
  return [t,f];
}
const phi=new Map();
function cyclotomic(m){
  if(phi.has(m)) return phi.get(m);
  let f=bit(m)|1n;
  for(let d=1;d<m;d++) if(m%d===0){
    const [quot,rem]=divide(f,cyclotomic(d));
    if(rem!==0n) throw Error('internal arithmetic');
    f=quot;
  }
  phi.set(m,f); return f;
}
let f=0n;
for(const x of values) f^=bit(x);
for(const m of got){
  const [,rem]=divide(f,cyclotomic(m));
  if(rem!==0n) throw Error('nonzero characteristic-two coefficient at '+m);
}
const margins=[0,0,0];
for(const [u] of a) margins[u%q]++;
if(margins.join()!=='45,45,75') throw Error('wrong prime frequencies');
const visited=new Set([0]), stack=[0];
while(stack.length){
  const i=stack.pop();
  for(let j=0;j<a.length;j++) if(!visited.has(j)&&a[i][0]%q!==a[j][0]%q&&a[i][1]%r!==a[j][1]%r){
    visited.add(j);stack.push(j);
  }
}
if(visited.size!==165) throw Error('not connected');
return {size:a.length,differenceOrders:got,allGF2remaindersZero:true,ordinaryPrime3Margins:margins,topGraphComponent:visited.size};
}
console.log(JSON.stringify(check()));
