'use strict';
const assert=(x,msg='assertion')=>{if(!x)throw Error(msg);};
const CONFIG={23:[5,10,492],367:[3,193,123120],811:[2,312,617706]};
// Each finite-field element is a+p*b, with a,b in [0,p); b multiplies sqrt(d).
function check(p){
const [d,theta,N]=CONFIG[p],q=p*p,INF=q;
const mod=x=>((x%p)+p)%p;
for(let l=2;l*l<=p;l++)assert(p%l!==0);
assert(pp(d,(p-1)/2)===p-1);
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

assert(eq(xg(f.map(mod),f.slice(1).map((a,i)=>mod(a*(i+1))))[0],[1]));
const D=mkp([INF,1],[INF,1]);
assert(eq(mul(D,N),O));
function primeFactors(n){const out=[];for(let k=2;k*k<=n;k++)if(n%k===0){out.push(k);while(n%k===0)n/=k;}if(n>1)out.push(n);return out;}
let order=N;
for(const l of primeFactors(N))while(order%l===0&&eq(mul(D,order/l),O))order/=l;
assert(order===({23:82,367:30780,811:102951})[p]);
function projected(E,l){let h=1;while(N%(h*l)===0)h*=l;return mul(E,N/h);}
function index(E,l){const e=projected(E,l),g=projected(D,l);let A=O,j=0;do{if(eq(A,e))return j;A=add(A,g);++j;}while(!eq(A,O));return null;}
function critical(P,c){
 // This is only used to discard a repeated reduction of geometrically distinct points.
 if(c===INF)return true; // At a pole, no rejection.
 const [x,y]=P; assert(x===INF||(x<p&&y<p));
 if(x===INF||x===0||x===p-3)return true; // Do not prune exceptional coordinate charts.
 const den=mod(8*x*x*(x+3)*(x+3));
 assert(den);
 if(y===0){
  // y is the smooth local coordinate and the derivative is B(x)/den.
  return ev(B,x)===0;
 }
 const derivativeOf=R=>R.slice(1).map((a,i)=>mod(a*(i+1)));
 const num=mod(ev(A,x)+y*ev(B,x));
 const slope=mod(ev(derivativeOf(A),x)+y*ev(derivativeOf(B),x)+ev(B,x)*ev(derivativeOf(f),x)*inv(2*y%p));
 const dp=mod(16*x*(x+3)*(2*x+3));
 return mod(slope*den-num*dp)===0;
}
let raw3=0,raw23=0;const observed=[], prunedDiagonals=[], rejected2=[];
for(const [c,P,Q] of pairs){
 const E=mkp(P,Q),i3=index(E,3),i2=index(E,2);
 if(i3!==(p===23?0:45))continue;++raw3;
 if(i2===null||(p!==367&&i2!==0)){rejected2.push({c:c===INF?'infinity':c,P,Q});continue;}++raw23;
 if(eq(P,Q)&&!critical(P,c)){prunedDiagonals.push({c,P});continue;}
 const i41=p===367?null:index(E,41);
 if(p!==367)assert(i41!==null);
 observed.push({c:c===INF?'infinity':c,P,Q,i2,i3,i41});
}
const expected={
 23:[21,589,492,82,53,24,11,3],
 367:[334,135418,123120,30780,685,9,8,7],
 811:[761,657913,617706,102951,1513,3,3,1]
};
assert(eq([C,C2,N,order,pairs.length,raw3,raw23,prunedDiagonals.length],expected[p]));
console.log(JSON.stringify({p,C,C2,N,order,pairs:pairs.length,raw3,raw23,prunedDiagonals,rejected2,observed}));
return observed;
}
const p23=check(23),p367=check(367),p811=check(811);
assert(p367.length===1&&p367[0].c===246&&p367[0].i2===0);
const classes=P=>[...new Set(P.map(R=>R.i41))].sort((u,v)=>u-v);
console.log(JSON.stringify([classes(p23),classes(p811)]));
assert(JSON.stringify([classes(p23),classes(p811)])==='[[0,6,13,31,33,35,37,38],[15,28]]');
assert(classes(p23).every(i=>!classes(p811).includes(i)));
console.log('The three exact reductions rule out the 3-adic residual branch without a periodic-point lift test.');
