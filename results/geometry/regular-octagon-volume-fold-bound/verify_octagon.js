#!/usr/bin/env node
// Replay all exact interval certificates for n=8. Read chart tables from stdin.
"use strict";
const D=JSON.parse(require("node:fs").readFileSync(0,"utf8"));
const W=[[0.2673496344624522,1.3065869577025329,1.343414698647703,-0.33529357471074994,-2.407943162497701,-0.23013174124881608,-0.9010085453900207,-1.6845730649434998,-1.1050461366558917,-0.1201382691991082,-0.46573431198997883,-0.8277726674512564,1.3673145551260601,-1.2815550836270941,-0.22512945587434885,-2.455545722010979,1.8275034335514821,0.3405855108486122,-1.7386835069532847,2.338946472094475,0.5446231228248455,-0.1810837106491192,2.1686521364775224,-0.5604230329415172],[0.2850783482123107,-2.1158659480931212,1.8981056953936302,0.7529621735808986,0.9235378059897184,-0.3969275994428667,0.7930746467819285,-0.7233769739375707,0.3762396573987915,-1.9548209729000292,-0.28850539777021866,-0.2533894012609484,-2.0492338668994163,-1.102293632435029,-0.721273226629764,0.885288649908569,1.3254070499161255,-0.7613856998319692,-0.7702663561791037,2.1113984200656883,-0.34455071045052194,-2.0133040856714506,2.344951176728845,0.03168894695091407]];
const text=console.log;

const Q=1n<<100n,P=2**100;
const min=a=>a.reduce((x,y)=>x<y?x:y),max=a=>a.reduce((x,y)=>x>y?x:y);
const fl=(n,d)=>d<0n?fl(-n,-d):n>=0n?n/d:-((-n+d-1n)/d);
const ce=(n,d)=>-fl(-n,d);
function sqrt(n){if(n<0n)throw Error("sqrt"); if(!n)return 0n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2)),y;
 while((y=(x+n/x)>>1n)<x)x=y; return x;}
const zero=[0n,0n],one=[Q,Q],half=[Q/2n,Q/2n],I=n=>[BigInt(n)*Q,BigInt(n)*Q], rat=(n,d)=>[fl(BigInt(n)*Q,BigInt(d)),ce(BigInt(n)*Q,BigInt(d))];
const val=n=>Number(n)/P, mpt=a=>(val(a[0])+val(a[1]))/2,show=a=>a.map(val);
const int=(a,b=a)=>[BigInt(Math.floor(a*P)),BigInt(Math.ceil(b*P))];
const sgn=a=>a[0]>0n?1:a[1]<0n?-1:0;
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]],neg=a=>[-a[1],-a[0]],sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>{if(sgn(a)===1&&sgn(b)===1)return [fl(a[0]*b[0],Q),ce(a[1]*b[1],Q)];
 let v=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];return [fl(min(v),Q),ce(max(v),Q)];};
const sq=a=>{let a2=a[0]*a[0],b2=a[1]*a[1];return [a[0]*a[1]<=0n?0n:fl(a2<b2?a2:b2,Q),ce(a2>b2?a2:b2,Q)];};
const div=(a,b)=>{if(!sgn(b))throw Error("div");return mul(a,[fl(Q*Q,b[1]),ce(Q*Q,b[0])]);};
const rt=a=>{if(a[0]<=0n)throw Error("radicand "+show(a));return[sqrt(a[0]*Q),sqrt(a[1]*Q)+1n];};
const iv={z:zero,o:one,h:half,k:I,add,sub,mul,div,sq,rt,neg};
const f64={z:0,o:1,h:.5,k:x=>x,add:(a,b)=>a+b,sub:(a,b)=>a-b,mul:(a,b)=>a*b,div:(a,b)=>a/b,sq:a=>a*a,rt:Math.sqrt,neg:a=>-a};
function Dual(v){const {z,o,h,k,add,sub,mul,div,sq,rt,neg}=v,c=a=>[a,z];
 return {z:c(z),o:c(o),h:c(h),k:x=>c(k(x)),add:(a,b)=>[add(a[0],b[0]),add(a[1],b[1])],sub:(a,b)=>[sub(a[0],b[0]),sub(a[1],b[1])],
 mul:(a,b)=>[mul(a[0],b[0]),add(mul(a[1],b[0]),mul(a[0],b[1]))],div:(a,b)=>{let d=div(a[0],b[0]);return[d,div(sub(a[1],mul(d,b[1])),b[0])]},
 sq:a=>[sq(a[0]),mul(k(2),mul(a[0],a[1]))],rt:a=>{let d=rt(a[0]);return[d,div(a[1],mul(k(2),d))]},neg:a=>[neg(a[0]),neg(a[1])]};}
function vectors(r){const {add:A,sub:S,mul:M,neg:N}=r;
 return {dot:(a,b)=>A(M(a[0],b[0]),A(M(a[1],b[1]),M(a[2],b[2]))),
 cross:(a,b)=>[S(M(a[1],b[2]),M(a[2],b[1])),S(M(a[2],b[0]),M(a[0],b[2])),S(M(a[0],b[1]),M(a[1],b[0]))],
 plus:(a,b)=>a.map((a,i)=>A(a,b[i])),minus:(a,b)=>a.map((a,i)=>S(a,b[i])),mult:(a,t)=>a.map(a=>M(a,t)),minus0:a=>a.map(N)};
}

function chart(data,seed){

const n=24;
let lo=fl(9n*Q,10n), hi=ce(19n*Q,20n);
const cp=x=>8n*x*x*x*x-8n*x*x*Q*Q+Q*Q*Q*Q;
if(!(cp(lo)<0n&&cp(hi)>0n))throw Error("quartic isolator");
while(hi-lo>1n){
 const m=(lo+hi)/2n;
 if(cp(m)>0n)hi=m;else lo=m;
}
const c7=[lo,hi];
const ok=(b,m)=>{if(!b)throw Error(m??"assertion");};
const abs=x=>x<0n?-x:x;
const norm=a=>max(a.map(abs));
const field=(a,R=iv)=>{
 const cc=R===iv?c7:mpt(c7);
 const cf=x=>{let [u,v]=x.split("/").map(BigInt);v??=1n;
   return R===iv?rat(u,v):Number(u)/Number(v)};
 let z=R.z;for(let i=a.length-1;i>=0;i--)z=R.add(R.mul(z,cc),cf(a[i]));return z;
};
function prepare7(r){
 const {z,o,h,k,add:A,sub:S,mul:M,div:D,sq:Q,rt:R,neg:N}=r;
 const f=a=>field(a,r);
 const c=f(["0","1"]);
 const base=data.p0.map(v=>v.map(f)), gs=f(data.g), num=(r===f64);
 const make=p=>p.map(([a,b])=>[a,f(b)]);
 const eqq=data.eq.map(p=>p.map(make));
 const test=Object.entries(data.tests).map(([a,[...b]])=>[a,b.map(make)]);
 const vol=data.vt.map(b=>b.map(make));
 const pr=(p,u)=>{
   let z0=z;
   for(let [a,x]of p){
      let s=x;
      if(a.length===1)s=M(s,u[a[0]]);
      else if(a.length===2)s=M(s,a[0]===a[1]?Q(u[a[0]]):M(u[a[0]],u[a[1]]));
      else if(a.length===3)s=M(s,M(u[a[0]],M(u[a[1]],u[a[2]])));
      else if(a.length>3)throw Error("monomial degree");
      z0=A(z0,s);
   }
   return z0;
 };
 const der=(p,j)=>{let a=[];for(const [list,b]of p){
    let i=list.indexOf(j);if(i<0)continue;
    const c=list.filter(w=>w===j).length,z=list.slice(0,i).concat(list.slice(i+1));
    a.push([z,c===1?b:M(k(c),b)]);
 }return a;};
 const jac=eqq.map(p=>Array.from({length:n},(_,i)=>p.map(h=>der(h,i))));
 const evalt=(p,t,u)=>{let z0=z;for(let i=p.length-1;i>=0;i--)z0=A(M(z0,t),pr(p[i],u));return z0;};
 const hats=(t,u,g0=false)=>eqq.map(v=>g0?pr(v[1],u):evalt(v,t,u));
 const J=(t,u)=>jac.map(row=>row.map(p=>evalt(p,t,u)));
 const V=(t,u)=>vol.reduce((a,b)=>A(a,evalt(b,t,u)),z);
 const cert=(t,u)=>test.map(([key,p])=>[key,evalt(p,t,u)]);
 const gradTest=test.map(([key,p])=>[key,Array.from({length:n},(_,i)=>p.map(h=>der(h,i)))]);
 const dt=(p,t,u)=>{let z0=z;for(let i=p.length-1;i>=1;i--)z0=A(M(z0,t),M(k(i),pr(p[i],u))); return z0;};
 function grad(t,u,up,sel){
    const res=[];
    for(let i=0;i<test.length;i++){
      const [key,p]=test[i];if(!sel.has(key))continue;
      let v=dt(p,t,u);
      for(let j=0;j<n;j++)v=A(v,M(evalt(gradTest[i][1][j],t,u),up[j]));
      res.push([key,v]);
    }return res;
 }
 return {base,gs,hats,J,V,cert,grad};
}
const N=prepare7(f64),E=prepare7(iv);
function inv(M){
 let A=M.map((row,i)=>row.concat(Array.from({length:n},(_,j)=>i===j?1:0)));
 for(let j=0;j<n;j++){
   let k=j;for(let h=j+1;h<n;h++)if(Math.abs(A[h][j])>Math.abs(A[k][j]))k=h;
   let s=A[k][j];ok(Math.abs(s)>1e-12,"float pivot");
   [A[j],A[k]]=[A[k],A[j]];
   for(let a=j;a<2*n;a++)A[j][a]/=s;
   for(let i=0;i<n;i++)if(i!==j){let p=A[i][j];if(p!==0)for(let a=j;a<2*n;a++)A[i][a]-=p*A[j][a];}
 }
 return A.map(b=>b.slice(n));
}
const nf=A=>A.reduce((z,w)=>Math.max(z,Math.abs(w)),0);
const mv=(r,M,u)=>M.map(row=>row.reduce((a,c,j)=>r.add(a,r.mul(c,u[j])),r.z));
function product(r,A,B){
 return A.map(row=>B[0].map((_,j)=>row.reduce((a,c,i)=>r.add(a,r.mul(c,B[i][j])),r.z)));
}
function prop(t){
 let x=seed.slice();
 for(let i=0;i<15;i++){
   const F=N.hats(t,x);if(nf(F)<1e-13)return x; 
   const minus=mv(f64,inv(N.J(t,x)),F);
   x=x.map((s,j)=>s-minus[j]);
 }
 throw Error("float no proposal");
}
const IvV=x=>x.map(a=>int(a));
const IvM=A=>A.map(IvV);
function mats(A,J){
 let AJ=product(iv,A,J);
 return AJ.map((row,i)=>row.map((s,j)=>sub(i===j?one:zero,s)));
}
const qnorm=G=>max(G.map(row=>row.reduce((z,s)=>z+norm(s),0n)));
const disp=(a,x)=>a.map((s,j)=>sub(s,x[j]));
const adv=(a,b)=>a.map((s,j)=>add(s,b[j]));
const Scale=(v,a)=>v.map(s=>mul(s,a));
const ent=(a,b)=>a.every((x,i)=>x[0]>=b[i][0]&&x[1]<=b[i][1]);
const smaller=(a,b)=>a.every((x,i)=>x[0]>b[i][0]&&x[1]<b[i][1]);
const bad4=new Set(data.mode===0?["1324","1432","5760","0756"]:["1423","2431","0657","0765"]);
let maxvol=0;let acceptHist={count:0,taylor:0};
function certify(a,b,ignore=false,verbose=false,forced=null){
 const m=(a+b)/2, T=int(a,b), tm=int(m), dt=sub(T,tm);
 const u=forced?.u??prop(m),x=IvV(u);
 const C=inv(N.J(m,u)),A=IvM(C);
 const up0=mv(f64,C,N.hats(m,u,true)).map(x=>-x);
 const y=mv(iv,A,E.hats(tm,x));const vp=mv(iv,A,E.hats(tm,x,true));
 const res=adv(y,Scale(vp,dt));
 for(const f of [1.25,1.5,2,3,5,7,10]){
   const U=u.map((b,j)=>{let d=Math.max(1e-10, (Math.abs(up0[j])+.06)*f*(dt[1]>0n?val(dt[1]):0));return int(b-d,b+d);});
   try{
     const dU=disp(U,x);
     const J=E.J(T,U),Y=mats(A,J);
     let delta=disp(mv(iv,Y,dU),res);
     ok(smaller(adv(x,delta),U),"Krawczyk");
     const den=qnorm(Y);
     ok(den<Q,"norm");
     const sv=E.V(T,U);const raw=mul(mul(T,E.gs),sv);
     // abs(raw)/6 is actual circumradius-one volume; require max < 0.14.
     ok(norm(raw)<fl(84n*Q,100n),"volume");
     const tst=E.cert(T,U),bad=new Set(tst.filter(([name,v])=>(ignore&&bad4.has(name))||sgn(v)!==1).map(e=>e[0]));
     if(bad.size){
       const F=E.hats(T,U,true),v0=IvV(up0);
       // residual of the linear equation J h' + F_t=0 in the same preconditioned chart.
       const y0=mv(iv,Y,v0);
       const aw=mv(iv,A,F);
       const rez=disp(disp(y0,v0),aw);
       const hw=ce(max(rez.map(norm))*Q,Q-den);
       const UU=v0.map(v=>add(v,[-hw,hw]));
       const grad=E.grad(T,U,UU,bad);
       const r0=ce(max(y.map(norm))*Q,Q-den);
       const Um=x.map(v=>add(v,[-r0,r0]));
       ok(ent(Um,U),"midpoint");
       const hex=Object.fromEntries(E.cert(tm,Um));
       for(const [k,G]of grad){
         if(ignore&&bad4.has(k)){
          if(verbose)text(["end deriv",k,show(G)]);
          ok(sgn(G)===-1,"endpoint "+k+" "+show(G));
         }else ok(sgn(add(hex[k],mul(dt,G)))===1,"facet "+k);
       }
       acceptHist.taylor++;
     }
     maxvol=Math.max(maxvol,val(norm(raw))/6);
     acceptHist.count++;
     const rM=ce(max(y.map(norm))*Q,Q-den);
     const midU=x.map(v=>add(v,[-rM,rM]));
     ok(ent(midU,U),"midpoint root inside chart");
     return {U,T,midU,d:den,maxRaw:val(norm(raw))/6};
   }catch(err){if(verbose)text([a,b,f,err.message]);}
 }
 return false;
}

 const pos=(t,u)=>{let p=E.base.map(v=>v.slice());data.idx.forEach(([i,j],q)=>p[i][j]=add(p[i][j],mul(t,u[q])));return p;};
 return {certify,prop,point:(v,key)=>{
  const B=certify(v,v,true,false);ok(B,"point isolation");
  return Object.fromEntries(E.cert(int(v),B.midU))[key];},pos,ref:E.base,gs:E.gs,hist:()=>[maxvol,acceptHist]
 };
}
const L=chart({...D[0],mode:0},W[0]),R=chart({...D[1],mode:1},W[1]);

const ok=(b,m)=>{if(!b)throw Error(m??'assertion');};
const ent=(a,b)=>a.every((x,i)=>x[0]>=b[i][0]&&x[1]<=b[i][1]);
const center=111160461388/2**38,hL=2**-19,hR=2**-14;
const B_L=L.certify(center-hL,center+hL,true);
const B_R=R.certify(.5-center-hR,.5-center+hR,true);
ok(B_L&&B_R,"central derivative boxes");
const strict=L.certify(center-hL/2,center-hL/2);
ok(strict&&ent(strict.midU,B_L.U),"strict left sample on the same half-turn branch");
const da=center-2**-29,db=center+2**-29;
ok(sgn(L.point(da,"0756"))===1&&sgn(L.point(db,"0756"))===-1,"exact switch root bracket");
const BR=L.certify(da,db,true);
ok(BR&&ent(BR.U,B_L.U),"branch selection for the switch");
const vv=L.pos(BR.T,BR.U),TM=sub(half,BR.T);
ok(ent([TM],[B_R.T]),"root lies in both parameter intervals");
const hv=D[1].idx.map(([i,j])=>div(sub(vv[i][j],R.ref[i][j]),TM));
ok(ent(hv,B_R.U),"exact matched vertex coordinates inside right root box");
const V=vectors(iv);
for(let Q4 of [[0,7,6,5],[1,4,3,2]]){
 const vs=Q4.map(i=>vv[i]);
 function cross0(j){return V.cross(V.minus(vs[(j+1)%4],vs[j]),V.minus(vs[(j+2)%4],vs[j]));}
 const nn=cross0(0);
 for(let j=0;j<4;j++)ok(sgn(V.dot(nn,cross0(j)))===1,"convex flat quadrilateral");
}
for(const [i,Q4] of ["0567","1234"].entries()){
 const old=D[0].net[1].filter(ts=>ts.every(k=>Q4.includes(D[0].net[0][k][0])));
 const neo=D[1].net[1].filter(ts=>ts.every(k=>Q4.includes(D[1].net[0][k][0])));
 ok(old.length===2&&neo.length===2,"two source triangles per quad");
 const order=P=>[...new Set(P.flat())].sort((a,b)=>a-b).join(",");
 ok(order(old)===order(neo),"both cuts triangulate the same sheet quadrilateral");
}
text(["Switch anchored",da,db]);
function cover(C,b,label){
 const stack=[[0,b,0]];let leaves=0,depth=0,fail=0;
 while(stack.length){
  const [a,b,d]=stack.pop();
  ok(d<=30,"depth "+[label,a,b,d]);
  if(C.certify(a,b)){
     ++leaves;depth=Math.max(d,depth);
     if(leaves%400===0)text(["progress",label,leaves,fail,a,b,C.hist()]);
  }else{
     ++fail;const mid=(a+b)/2;ok(a<mid&&mid<b,"bisection");stack.push([mid,b,d+1],[a,mid,d+1]);
  }
 }
 text(["ordinary cover",label,leaves,fail,depth,C.hist()]);
}
cover(L,center-hL,"left");
cover(R,.5-center-hR,"right");
ok(sgn(sub(mul(sq(sq(rat(3,100))),I(512)),sq(sq(rat(14,100)))))===1,"volume normalization");
text("Certified n=8 whole interval, two exact crease flips at same parameter. Unit-area V<0.03.");
