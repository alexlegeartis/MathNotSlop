#!/usr/bin/env node
"use strict";
const D=JSON.parse(require("node:fs").readFileSync(0,"utf8")),W=[[0.09910635839088786,1.8285099996889516,0.7441055877970234,-0.3013085171451696,-2.0703679867868,-0.18067668019923686,-0.6387109656935355,-1.3959873883356089,-0.7887576042699793,-0.20403231481581763,-0.03154778726276631,-0.6941118692996344,1.0499011317498734,-0.25629793092698483,-0.3909024261293519,1.886554177543934,-0.5814252139654507,0.009512448926845885,-2.107359163114432,0.6640754499506479,0.34691489597534186,-1.4377655622736327,0.9540706446517286,0.4969615355568928,-0.2531305330052387,1.0896878470097866,0.4023158008093102,0.9943564219422907,1.0121535811147206,-0.29179606744429165],[0.1846841209040267,-2.0595091216478494,1.5416525272366968,0.5161193117057453,1.2855773823873768,-0.37147047775789466,0.6551207996714231,0.06748842059308705,0.5465739145293027,-1.1801607397387455,0.0037361382830255066,0.23193428243550873,-1.9807503838720995,-0.3665742214115365,-0.16862192001116946,-2.028421550332605,-0.9743704559367276,-0.5000571107755261,1.268374485043517,1.0208185708999193,-0.6390585982999023,0.0474865343599862,1.6188207482696977,-0.5305117129980138,-1.2044063640016762,1.9660170533090155,-0.21587208108706107,-2.009184250083552,1.9346753735453004,0.01606220063463116]],text=console.log;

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

const n=30;
let lo=fl(94n*Q,100n), hi=ce(99n*Q,100n);
const cp=x=>16n*x*x*x*x-20n*x*x*Q*Q+5n*Q*Q*Q*Q;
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
const groups=[[0,6,7,8,9],[1,2,3,4,5]];const bad4=new Set(Object.keys(data.tests).filter(k=>groups.some(G=>k.split(",").map(Number).every(j=>G.includes(j)))));
let maxvol=0;let acceptHist={count:0,taylor:0};
function certify(a,b,ignore=false,verbose=false,forced=null,bridge=false){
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
     let vb=null;
     if(bridge){
       const H=hybrid(T,U,A,tm,x);
       delta=disp(delta,H.err);
       vb=H.vol;
       if(verbose)text(["hybrid diag errors", show(H.rawE)]);
     }
     ok(smaller(adv(x,delta),U),bridge?"Brouwer":"Krawczyk");
     const den=qnorm(Y);
     ok(den<Q,"norm");
     const sv=E.V(T,U);const raw=mul(mul(T,E.gs),sv);
     // abs(raw)/6 is actual circumradius-one volume; require max < 0.20.
     ok(norm(raw)<fl(12n*Q,10n),"ordinary volume");
     if(bridge)ok(vb<fl(12n*Q,10n),"hybrid volume");
     const tst=E.cert(T,U),bad=new Set(tst.filter(([name,v])=>(ignore&&bad4.has(name))||sgn(v)!==1).map(e=>e[0]));
     if(bridge)ok(tst.every(([k,v])=>bad4.has(k)||sgn(v)===1),"hybrid uniform exterior supports");
     if(bad.size&&!bridge){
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
         if(bridge&&bad4.has(k))continue;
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
     return {U,T,midU,d:den,maxRaw:val(norm(raw))/6,bridgeV:vb?val(vb)/6:null};
   }catch(err){if(verbose)text([a,b,f,err.message]);}
 }
 return false;
}

 const pos=(t,u)=>{let p=E.base.map(v=>v.slice());data.idx.forEach(([i,j],q)=>p[i][j]=add(p[i][j],mul(t,u[q])));return p;};
 const change=data.change.map(r=>r.map(x=>field(x)));
 const badEdges=new Set(["6,8","6,9","1,3","1,4"]);
 function pentTriangles(P){
    if(P.length===2)return [[]];
    const R=[];
    for(let k=1;k<P.length-1;k++)
      for(const A of pentTriangles(P.slice(0,k+1)))for(const B of pentTriangles(P.slice(k)))
        R.push([[P[0],P[k],P.at(-1)],...A,...B]);
    return R;
 }
 const cyc=[[0,9,8,7,6],[1,5,4,3,2]];
 const pTri=cyc.map(pentTriangles);
 function hybrid(T,U,C,Tmid,Umid){
   ok(data.mode===0,"left reference");
   const V=vectors(iv),gg=rt(E.gs);
   const phys=(T,U)=>pos(T,U).map(([x,y,z])=>[x,mul(gg,y),mul(gg,z)]);
   const P=phys(T,U), Pc=phys(Tmid,Umid);
   const normSq=a=>add(add(sq(a[0]),sq(a[1])),sq(a[2]));
   const errs=[];
   for(const cyc0 of cyc){
     const a=Pc[cyc0[0]],b=Pc[cyc0[2]],c=Pc[cyc0[4]];
     const v=V.cross(V.minus(b,a),V.minus(c,a));
     const normal=v.map(w=>div(w,rt(normSq(v))));
     const hh=cyc0.map(j=>V.dot(normal,V.minus(P[j],a)));
     const height=[0n,max(hh.map(x=>x[1]))-min(hh.map(x=>x[0]))];
     let detLower=null,Dsq=0n;
     for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){
       const w=V.minus(P[cyc0[j]],P[cyc0[i]]);
       Dsq=max([Dsq,normSq(w)[1]]);
       for(let k=j+1;k<5;k++){
         const d=V.dot(normal,V.cross(w,V.minus(P[cyc0[k]],P[cyc0[i]])));
         ok(sgn(d)===1,"convex pentagon projection");
         detLower=detLower===null?d[0]:min([detLower,d[0]]);
       }
     }
     const diam2=[Dsq,Dsq], diam=rt(diam2), area=[detLower,detLower];
     const grad=div(mul(I(2),mul(diam,height)),area);
     ok(mul(I(6),grad)[1]<div(area,diam2)[0],"cap boundary turns");
     errs.push([0n,mul(sq(grad),diam2)[1]]);
   }
   const rawE=[0n,max(errs.map(v=>v[1]))];
   const corr=data.edges.map(([x,y])=>badEdges.has([x,y].join(","))?rawE:zero);
   const L=change.map((row,j)=>row.map(s=>div(s,j<data.rank?T:sq(T))));
   const err=mv(iv,product(iv,C,L),corr);
   const ext=data.oriented.filter(f=>!cyc.some(G=>f.every(j=>G.includes(j))));
   const sumD=F=>F.reduce((v,[i,j,k])=>add(v,V.dot(P[i],V.cross(P[j],P[k]))),zero);
   const v0=sumD(ext);
   let vol=0n;
   for(let F of pTri[0])for(let G of pTri[1])vol=max([vol,norm(add(add(v0,sumD(F)),sumD(G)))]);
   return {err,vol,rawE};
 }
 return {hybrid,certify,prop,num:(v)=>Object.fromEntries(N.cert(v,prop(v)).filter(([k])=>bad4.has(k))),bad4,point:(v,key)=>{
  const B=certify(v,v,true,false);ok(B,"point isolation");
  return Object.fromEntries(E.cert(int(v),B.midU))[key];},pos,ref:E.base,gs:E.gs,hist:()=>[maxvol,acceptHist]
 };
}

const L=chart({...D[0],mode:0},W[0]),R=chart({...D[1],mode:1},W[1]);
const ok=(b,m)=>{if(!b)throw Error(m??"assertion");};
const center=1769347857142/2**42;
const h=2**-21;
const bridge=L.certify(center-h,center+h,true,false,null,true);
ok(bridge,"continuous folded-cap Brouwer box");
text(["hybrid bridge",center-h,center+h,bridge.bridgeV]);
function cover(C,b,label){
 const stack=[[0,b,0]];let leaves=0,depth=0,fail=0;
 while(stack.length){
   const [a,b,d]=stack.pop();
   ok(d<=40,"depth exhausted "+[label,a,b,d,C.hist()]);
   if(C.certify(a,b)){
     ++leaves;depth=Math.max(d,depth);
     if(leaves%400===0)text(["progress",label,leaves,fail,a,b,C.hist()]);
   }else{
     ++fail;const mid=(a+b)/2;ok(a<mid&&mid<b,"bisection");stack.push([mid,b,d+1],[a,mid,d+1]);
   }
 }
 text(["ordinary cover",label,leaves,fail,depth,C.hist()]);
}
cover(L,center-h,"left");
cover(R,.5-center-h,"right");
const s2=mul(I(100),mul(sub(one,L.gs),L.gs));
ok(sgn(sub(mul(sq(sq(rat(4,100))),mul(s2,sq(s2))),sq(sq(rat(2,10)))))===1,"volume normalization");
text("Certified n=10 whole interval, unit-area V<0.04.");
