
'use strict';
const assert=x=>{if(!x)throw Error('assert');};
const INPUT={
 367:[3,193,123120],557:[2,448,288657],809:[3,426,651375],
 811:[2,312,617706],941:[2,717,861030]
};
const p=+(process.argv[2]??367),want0=+(process.argv[3]??45);
const [d,theta,N]=INPUT[p], q=p*p,INF=q;
const mod=x=>((x%p)+p)%p;
let primary=1;while(N%(3*primary)===0)primary*=3;const nonp=N/primary,want=want0%primary;
let ip=[0];for(let i=1;i<p;i++){let a=1;while(a*i%p!==1)++a;ip[i]=a;}
const inv=x=>{assert(x);return ip[x];};
const ra=x=>x%p, rb=x=>(x/p)|0;
function a2(x,y){return (ra(x)+ra(y))%p+p*((rb(x)+rb(y))%p);}
function s2(x,y){return mod(ra(x)-ra(y))+p*mod(rb(x)-rb(y));}
function m2(x,y){let a=ra(x),b=rb(x),c=ra(y),e=rb(y);return (a*c+d*b*e)%p+p*((a*e+b*c)%p);}
function conj(x){return ra(x)+p*mod(-rb(x));}
function i2(x){assert(x);const a=ra(x),b=rb(x),r=inv(mod(a*a-d*b*b));return a*r%p + p*mod(-b*r);}
function ev2(a,x){let y=0;for(let i=a.length-1;i>=0;i--)y=a2(m2(y,x),mod(a[i]));return y;}
function ev(a,x){let y=0;for(let i=a.length-1;i>=0;i--)y=mod(y*x+a[i]);return y;}
const f=[1,6,5,22,22,8,1],
      A=[-9,-24,-95,-104,-46,-10,-1],
      B=[-9,3,6,1];
function parameter(x,y){
 if(x===INF)return y===1?mod(-2):INF;
 if(x===0)return y===1?INF:mod(-16*inv(9));
 if(x===p-3)return y===1?mod(-64*inv(9)):INF;
 const s=m2(x,a2(x,3));
 return m2(a2(ev2(A,x),m2(y,ev2(B,x))),i2(m2(8,m2(s,s))));
}
const roots=new Int32Array(q).fill(-1);
for(let z=0;z<q;z++)roots[m2(z,z)]=z;
const fibres=new Map(), pairs=[];
let C=0,C2=0;
function collect(x,y){
 C2++;
 const rat=x===INF||(x<p&&y<p);if(rat)C++;
 const c=parameter(x,y);
 if(c>=p&&c!==INF)return;
 if(rat){
  let a=fibres.get(c);if(!a){a=[];fibres.set(c,a);} a.push([x,y]);
 }else{
  const xx=conj(x),yy=conj(y);assert(parameter(xx,yy)===c);
  if(x<xx||(x===xx&&y<yy))pairs.push([c,[x,y],[xx,yy]]);
 }
}
collect(INF,1);collect(INF,p-1);
for(let x=0;x<q;x++){
 const y=roots[ev2(f,x)];if(y<0)continue;collect(x,y);if(y)collect(x,s2(0,y));
}
for(const [c,R] of fibres)for(let i=0;i<R.length;i++)for(let j=0;j<=i;j++)pairs.push([c,R[i],R[j]]);
const co=C-p-1;assert(1+p*p+(1+p)*co+(co*co+C2-q-1)/2===N);

// Cantor arithmetic on y_new^2 = u^6 f(theta+1/u), odd degree five.
function bin(a,k){let c=1;for(let i=0;i<k;i++)c=c*(a-i)/(i+1);return c;}
const fn=Array.from({length:6},(_,i)=>{let z=0;const k=6-i;for(let j=k;j<=6;j++)z=mod(z+f[j]*bin(j,k)*pp(theta,j-k));return z;});
assert(ev(f,theta)===0&&fn[5]!==0);
function pp(x,n){let r=1;for(;n;n>>=1,x=x*x%p)if(n&1)r=r*x%p;return r;}
function trim(x){while(x.length&&x.at(-1)===0)x.pop();return x;}
function a(a,b){const r=Array(Math.max(a.length,b.length));for(let i=0;i<r.length;i++)r[i]=((a[i]??0)+(b[i]??0))%p;return trim(r);}
function neg(a){return a.map(z=>mod(-z));}
function s(a,b){return aop(a,neg(b));}
const aop=a;
function m(a,b){if(!a.length||!b.length)return [];const c=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=(c[i+j]+a[i]*b[j])%p;return trim(c);}
function scale(a,k){return trim(a.map(x=>x*k%p));}
function qr(a,b){
 assert(b.length);a=a.slice();
 const c=Array(Math.max(a.length-b.length+1,0)).fill(0);
 const v=inv(b.at(-1));
 for(let i=c.length-1;i>=0;i--){const z=c[i]=a[i+b.length-1]*v%p;for(let j=0;j<b.length;j++)a[i+j]=mod(a[i+j]-z*b[j]);}
 return [trim(c),trim(a)];
}
function Q(a,b){const [q,r]=qr(a,b);assert(!r.length);return q;}
function R(a,b){return qr(a,b)[1];}
function xg(a,b){
 let x=[1],y=[], X=[],Y=[1];
 while(b.length){
  const [q,r]=qr(a,b);[a,b]=[b,r];
  [x,X]=[X,s(x,m(q,X))];[y,Y]=[Y,s(y,m(q,Y))];
 }
 const u=inv(a.at(-1));return [scale(a,u),scale(x,u),scale(y,u)];
}
function reduce(u,v){
 u=scale(u,inv(u.at(-1)));v=R(v,u);
 while(u.length>3){u=Q(s(fn,m(v,v)),u);u=scale(u,inv(u.at(-1)));v=R(neg(v),u);}
 assert(u.length&&R(s(fn,m(v,v)),u).length===0);return [u,v];
}
const O=[[1],[]];
function add([u,v],[U,V]){
 if(u.length===1)return [U,V];if(U.length===1)return [u,v];
 const [e,a,b]=xg(u,U), [d,j,k]=xg(e,aop(v,V));
 const z=Q(m(u,U),m(d,d));
 const w=Q(aop(aop(m(m(m(j,a),u),V),m(m(m(j,b),U),v)),m(k,aop(m(v,V),fn))),d);
 return reduce(z,w);
}
function mul(A,n){
 if(n<0){A=[A[0],neg(A[1])];n=-n;}
 let R=O;for(;n;n>>=1,A=add(A,A))if(n&1)R=add(R,A);return R;
}
function eq(A,B){return JSON.stringify(A)===JSON.stringify(B);}
function Npoint([x,y]){
 if(x===INF)return [0,y];
 if(x===theta){assert(y===0);return null;}
 const u=i2(s2(x,theta));return [u,m2(m2(m2(u,u),u),y)];
}
function mkp(P,Q){
 P=Npoint(P);Q=Npoint(Q);if(P===null)[P,Q]=[Q,P];
 if(P===null)return O;
 let [x,y]=P;
 if(Q===null){assert(x<p&&y<p);return [[mod(-x),1],trim([y])];}
 let [X,Y]=Q;
 if(x===X&&(y!==Y||y===0)){assert(a2(y,Y)===0);return O;}
 const u=[m2(x,X),s2(0,a2(x,X)),1];
 let sl;
 if(x!==X)sl=m2(s2(Y,y),i2(s2(X,x)));
 else{assert(x<p&&y<p);sl=ev(fn.slice(1).map((a,i)=>mod(a*(i+1))),x)*inv(2*y%p)%p;}
 const b=[s2(y,m2(sl,x)),sl];assert(u.every(x=>x<p)&&b.every(x=>x<p));
 assert(!R(s(fn,m(b,b)),u).length);
 return [u,trim(b)];
}
const D=mkp([INF,1],[INF,1]);
assert(eq(mul(D,N),O));
let order=primary;const g=mul(D,nonp);while(order>1&&eq(mul(g,order/3),O))order/=3;
const t=mul(g,want),hit=[];
let unique=0;const seen=new Set();
for(const [c,P,Q] of pairs){
 const A=mkp(P,Q),k=JSON.stringify(A);if(seen.has(k))continue;seen.add(k);unique++;
 if(eq(mul(A,nonp),t))hit.push([c,P,Q,A]);
}

function trace([x,y]){
 if(x===INF){assert(y===1);return p-1;}
 if(x===0){assert(y===p-1);return mod(-7*inv(3));}
 if(x===p-3){assert(y===1);return mod(10*inv(3));}
 const den=m2(4,m2(x,a2(x,3)));
 return m2(s2(m2(3,y),ev2([-3,19,16,3],x)),i2(den));
}
const traces=new Map();
function actual(c){
 if(traces.has(c))return traces.get(c);
 const T=new Set();
 for(let x=0;x<q;x++){
  const y=a2(m2(x,x),c);
  if(y===x){
   const a=m2(2,x);let b=1,t=1;
   for(let j=1;j<5;j++){b=m2(b,a);t=a2(t,b);}
   if(t===0)T.add(m2(5,x));
  }else{
   let u=y,t=a2(x,y);
   for(let j=2;j<=4;j++){u=a2(m2(u,u),c);t=a2(t,u);}
   if(a2(m2(u,u),c)===x)T.add(t);
  }
 }
 traces.set(c,T);return T;
}
const withQuadratic=hit.filter(([c,U,V])=>c===INF||[trace(U),trace(V)].every(t=>actual(c).has(t)));
function derivative(x,y){
 assert(0<x&&x<p&&x!==p-3&&0<y&&y<p);
 const dx=m2(8,m2(m2(x,x),m2(a2(x,3),a2(x,3))));
 const cd=[A,B,f].map(P=>ev(P.slice(1).map((a,i)=>mod(a*(i+1))),x));
 let N=mod(ev(A,x)+y*ev(B,x));
 let Np=mod(cd[0]+y*cd[1]+ev(B,x)*cd[2]*inv(2*y%p));
 const dp=mod(16*x*(x+3)*(2*x+3));
 return mod((Np*dx-N*dp)*inv(dx)*inv(dx));
}
assert(p===367&&order===81&&want===45&&C===334&&C2===135418);
assert(pairs.length===685&&hit.length===9&&withQuadratic.length===2);
assert(JSON.stringify(withQuadratic.map(([c,U,V])=>{
  assert(U[0]===V[0]&&U[1]===V[1]);return [c,U,derivative(...U)];
}))===JSON.stringify([[35,[136,157],174],[274,[355,48],281]]));
console.log(JSON.stringify({p,N,C,C2,primary,order,want,pairs:pairs.length,unique,hit,withQuadratic}));
console.log('Actual quadratic period-five specializations excluded in the sole residual class.');
