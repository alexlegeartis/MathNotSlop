"use strict";
function verify() {

const assert=(x,m)=>{if(!x)throw Error(m)};
const S=10n**100n;
const down=(a,b)=>{if(b<0n)return down(-a,-b);return a/b-(a<0n&&a%b!==0n?1n:0n)};
const up=(a,b)=>-down(-a,b);
const rng=(a,b)=>[a,b], r=(a,b=1)=>[down(BigInt(a)*S,BigInt(b)),up(BigInt(a)*S,BigInt(b))];
const add=([a,b],[c,d])=>[a+c,b+d], neg=([a,b])=>[-b,-a],sub=(a,b)=>add(a,neg(b));
const min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b;
function mul([a,b],[c,d]){let w=a*c,x=a*d,y=b*c,z=b*d;return [down(min(min(w,x),min(y,z)),S),up(max(max(w,x),max(y,z)),S)]}
function sq([a,b]){let aa=a*a,bb=b*b;return [a<=0n&&b>=0n?0n:down(min(aa,bb),S),up(max(aa,bb),S)]}
function divpos(a,[b,c]){assert(b>0n,"denominator not positive");const [l,h]=a;return [down(l*S,l<0n?b:c),up(h*S,h>0n?b:c)]}
const scal=([a,b],n,m=1)=>{n=BigInt(n);m=BigInt(m);return n<0?scal(neg([a,b]),-n,m):[down(a*n,m),up(b*n,m)]};
const cap=([a,b])=>max(-a,b);
const widen=(a,t)=>add(a,[-t,t]);
function realBasis(x){const x3=mul(mul(x,x),x);let a=r(1),b=x,A=a,B=b;
  for(let k=1;k<=240;k++){a=scal(mul(a,x3),1,3*k*(3*k-1));b=scal(mul(b,x3),1,3*k*(3*k+1));A=add(A,a);B=add(B,b);}
  // Beyond k=240, every term decreases in modulus by a factor at most 1/2.
  return [widen(A,cap(a)),widen(B,cap(b))];}
const [a40,b40]=realBasis(r(40));
const qlo=divpos(neg(a40),b40)[0],qhi=divpos(sub(r(1),a40),b40)[1];
const Q=[qlo,qhi];
assert(qhi-qlo<=S/(10n**70n),"q width");
for(let s of [-1,1]){let [a,b]=realBasis(r(s));assert(add(a,mul(Q,b))[0]>S/10n,"M bound");}
function modes(j){ // returns interval real/imag of M(i*j/16)
  const t=r(j,16), t3=mul(mul(t,t),t);
  let a=r(1),b=mul(Q,t), R=a,I=b;
  for(let k=1;k<=240;k++){
    a=scal(mul(a,t3),1,3*k*(3*k-1)); b=scal(mul(b,t3),1,3*k*(3*k+1));
    switch(k%4){
      case 0: R=add(R,a); I=add(I,b);break;
      case 1: I=sub(I,a); R=add(R,b);break;
      case 2: R=sub(R,a); I=sub(I,b);break;
      case 3: I=add(I,a); R=sub(R,b);break;
    }
  }
  const tail=cap(a)+cap(b); R=widen(R,tail); I=widen(I,tail);
  const d=add(sq(R),sq(I)); return [divpos(R,d),divpos(neg(I),d)];
}
let tailN=1n, tailD=1n,n=1;
for(let j=1;j<=512;j++){while(n**3<j*j)n++; const un=41n*BigInt(n);
  tailN*=un*un;tailD*=un*un+400n**2n;}
assert(tailN*10n**36n<tailD,"upper bound at t=40");
let fac=1n;
for(let k=1;k<=181;k++)fac*=BigInt(k);
// Exponential Taylor degree 180, multiply by (T^5 + h*T^4) < 2*40^5.
assert(2n*40n**5n*48n**181n*10n**15n < fac,"analytic Taylor remainder");
let C=Array.from({length:185},()=>r(0));
// for D derivative polynomial of degree 180 at z, need moment through 180+D.
for(let j=0;j<=640;j++){
  const [a,b]=modes(j); let x=a,y=b;
  for(let k=0;k<=184;k++) {
    C[k]=add(C[k],scal(x,1,j===0?32:16));
    [x,y]=[scal(y,j,16*(k+1)),scal(x,-j,16*(k+1))];
  }
}
let polys=[];
for(let d=0;d<=4;d++)polys.push(C.slice(d,d+181).map((a,k)=>{let fact=1;for(let i=1;i<=d;i++)fact*=k+i;return scal(a,fact);}));

const L=64;
for(let d=0;d<=4;d++){
 let E=0n;for(let n=180;n>L;n--)E=up(6n*E,5n)+cap(polys[d][n]);
 E=up(E*6n**BigInt(L+1),5n**BigInt(L+1));
 assert(E<S/10n**13n,"polynomial prune");
 polys[d]=polys[d].slice(0,L+1);
}
const slopes=polys.map(p=>p.slice(1).map((a,n)=>scal(a,n+1)));
const Horner=(p,x)=>{let w=r(0);for(let n=p.length-1;n>=0;n--)w=add(p[n],mul(w,x));return w};
const mid=([l,h])=>[down(l+h,2n),up(l+h,2n)];
function curvature(x){
  const m=mid(x),u=sub(x,m);
  const [a,b,c,d,e]=polys.map((p,j)=>widen(add(Horner(p,m),mul(u,Horner(slopes[j],x))), S/10n**9n));
  if(a[0]<=0n)return null;
  const B=divpos(b,a), C=divpos(c,a), D=divpos(d,a), E=divpos(e,a), B2=sq(B);
  const K4=add(sub(sub(scal(mul(D,B),4),E),scal(mul(C,B2),12)),add(scal(sq(C),3),scal(sq(B2),6)));
  return [K4,sub(B2,C),a];
}
let lower=null, minG=null, done=0, splits=0, maxDepth=0;
function cover(a,b,depth){
  const x = [r(a,5*2**depth)[0],r(b,5*2**depth)[1]];
  const ans=curvature(x);
  if(ans && ans[0][0]>S/5n) {
    const [result,,g]=ans;
    if(lower===null||result[0]<lower)lower=result[0];
    if(minG===null||g[0]<minG)minG=g[0];
    done++;maxDepth=Math.max(maxDepth,depth);
    return;
  }
  assert(depth<18,"split cap");splits++;cover(a*2,a+b,depth+1);cover(a+b,b*2,depth+1);
}
cover(-6,6,0);
const at0=curvature(r(0))[1];
assert(at0[1]<11n*S/10n,"v(0) upper");
return {infVsecondLower:Number(lower)/Number(S), minJtimesPiLower:Number(minG)/Number(S), vAtZeroUpper:Number(at0[1])/Number(S), vAtZeroLower:Number(at0[0])/Number(S), cells:done, splits, maxDepth};

}
console.log(verify());
