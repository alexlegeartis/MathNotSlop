"use strict";
const check=(x,msg)=>{if(!x)throw Error(msg)};
function series(a,d,n){
  let num=1n,den=1n,pow=1n;
  for(let i=1n;i<=BigInt(n);i++){pow*=a;den*=d*i;num=num*d*i+pow;}
  return [num,den,pow];
}
function expBound(a,d,n){
  const [s,D,p]=series(a,d,n);
  const u=BigInt(n)+1n, v=u+1n;
  check(0n<=a&&a<d*v,"valid tail ratio");
  const rn=p*a*v, rd=D*u*(d*v-a);
  return [[s,D],[s*rd+rn*D,D*rd]];
}
const gt=([a,b],[c,d])=>a*d>c*b;
// P(Gamma(k,k)>x) compared with e^-1 by comparing exp(k*x-1) with the Poisson sum.
function sign(k,u,d,n){
  const w=BigInt(k)*u;
  const [s,D]=series(w,d,k-1);
  const [lo,hi]=expBound(w-d,d,n);
  return gt(lo,[s,D])?-1:gt([s,D],hi)?1:0;
}
check(gt([11n,4n],expBound(1n,1n,12)[1]),"e<11/4");
const d=10000n,u=10879n;
check(4n*(d*d+227n*(u-d)**2n)>11n*d*d,"Cantelli cutoff");
for(let k=1;k<227;k++){
  const want=k===4?1:-1;
  check(sign(k,u,d,512)===want,"Poisson comparison k="+k);
}
check(sign(4,108799817n,100000000n,50)===1,"left bracket");
check(sign(4,108799818n,100000000n,50)===-1,"right bracket");
console.log("PASS: 226 comparisons, Cantelli cutoff, and both endpoints");
