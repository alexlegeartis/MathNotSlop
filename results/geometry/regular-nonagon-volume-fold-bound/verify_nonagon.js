/* Reproducible exact certificate for the nonagon. First generate its tables with
 * python3 generate_nonagon_tables.py (SymPy), pipe JSON to this Node.js file.
 * Floating point is used solely to propose chart centers/preconditioners.
 * The acceptance path uses directed 100-bit fixed-point interval arithmetic.
 */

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
const q=rt(I(5)), iv={z:zero,o:one,h:half,k:I,add,sub,mul,div,sq,rt,neg};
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
const data=JSON.parse(require("node:fs").readFileSync(0,"utf8"));
const seedPoints=[[0.019151386191491346,-0.5113482117317747,-1.017242673412029],[0.028191708152689062,0.11985150814710069,-0.757345526151488],[0.026048457351124314,0.43727596827926085,-0.1517786623971649],[0.01293318428282989,0.2913003959605081,0.5160485830518124],[-0.004994380667362721,-0.24977211315277392,0.9336527618685614],[-0.004231694685708754,-0.2508527120396939,0.9340024196926018],[0.013696912810059483,0.2906859390737045,0.5170029445796588],[0.026825888616789022,0.4374071481853099,-0.15066061189994684],[0.02898909065462672,0.12065892788783093,-0.7565813933339338],[0.018709959752980742,-0.5118017971336102,-1.017502123014782],[-0.011900684682271885,-0.5918178707827927,0.9200638992760961]];
const text=console.log;

const n=27;
let lo=fl(3n*Q,4n), hi=ce(4n*Q,5n);
const cp=x=>8n*x*x*x-6n*x*Q*Q+Q*Q*Q;
if(!(cp(lo)<0n&&cp(hi)>0n))throw Error("cubic isolator");
while(hi-lo>1n){
 const m=(lo+hi)/2n;
 if(cp(m)>0n)hi=m;else lo=m;
}
const c9=[lo,hi];
const ok=(b,m)=>{if(!b)throw Error(m??"assertion");};
const abs=x=>x<0n?-x:x;
const norm=a=>max(a.map(abs));
const field=(a,R=iv)=>{
 const cc=R===iv?c9:mpt(c9);
 const cf=x=>{let [u,v]=x.split("/").map(BigInt);v??=1n;
   return R===iv?rat(u,v):Number(u)/Number(v)};
 let z=R.z;for(let i=a.length-1;i>=0;i--)z=R.add(R.mul(z,cc),cf(a[i]));return z;
};
function prepare9(r){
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
const N=prepare9(f64),E=prepare9(iv);
function seedGauge(S,flip=1){
 const {dot,cross,plus,minus,mult}=vectors(f64);
 const unit=v=>mult(v,1/Math.sqrt(dot(v,v)));
 const X=unit(minus(S[10],S[9])), W=unit(cross(X,minus(S[4],S[9]))), Y=cross(W,X);
 const st=Math.sqrt(N.gs);
 const gauge=v=>{const z=minus(v,S[9]);return [dot(X,z),dot(Y,z)/st,flip*dot(W,z)/st];};
 return S.map(gauge);
}
const seeds=[1,-1].map(f=>{const S=seedGauge(seedPoints,f);return data.idx.map(([a,b])=>(S[a][b]-N.base[a][b])*1000);});
const seed=seeds.find(u=>N.cert(.001,u).every(([_,x])=>x>0));
ok(seed?.length===n,"gauge")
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
const bad4=new Set(data.coplanar);
ok(bad4.size===12,"twelve exact endpoint incidences");
let maxvol=0;let acceptHist={count:0,taylor:0};
function certify(a,b,ignore=false,verbose=false){
 const m=(a+b)/2, T=int(a,b), tm=int(m), dt=sub(T,tm);
 const u=prop(m),x=IvV(u);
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
     // abs(raw)/6 is circumradius-one volume; certify < 0.109.
     ok(norm(raw)<fl(654n*Q,1000n),"volume");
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
     return {U,T,d:den,maxRaw:val(norm(raw))/6};
   }catch(err){if(verbose)text([a,b,f,err.message]);}
 }
 return false;
}


// An exact realization at t=1/4, in the reflection coordinates
// checked by the table generator. Both possible placements of E
// relative to AB and both handedness choices are generated; the
// contraction box selects the relevant anchored branch.
function endpoints(){
 const f=x=>field(x,iv),o=one,z=zero;
 const {dot,cross,plus,minus,mult}=vectors(iv);
 const [ad,r,bN,bY,cN,cY,ab,fE,eY,...HH]=data.ept.map(f);
 const d=rt(ad),bx=div(bN,d),by=rt(bY),cx=div(cN,d),cy=rt(cY),B=rt(ab);
 const xE=div(fE,B),yE=rt(eY);
 const H=HH.map((q,i)=>i===3?neg(rt(q)):rt(q));
 const rs=[];
 for(const sign of [1,-1]){
   const v=sign===1?yE:neg(yE);
   const ex=div(sub(mul(bx,xE),mul(by,v)),B);
   const ey=div(add(mul(by,xE),mul(bx,v)),B);
   const mid=[[z,z],[bx,by],[cx,cy],[d,z],[ex,ey]];
   const p=[];p[7]=[mul(r,d),z,z];
   for(const [i,[a,b]]of [[0,[0,5]],[1,[1,4]],[2,[2,3]],[3,[6,8]],[4,[9,10]]]){
      p[a]=[...mid[i],H[i]];p[b]=[...mid[i],neg(H[i])];
   }
   const uunit=v=>mult(v,div(o,rt(dot(v,v))));
   const X=uunit(minus(p[10],p[9])); const W=uunit(cross(X,minus(p[4],p[9]))); const Y=cross(W,X);
   const st=rt(E.gs);
   for(const w of [1,-1]){
     const pos=p.map(v=>{const q=minus(v,p[9]);return [dot(X,q),div(dot(Y,q),st),div(w===1?dot(W,q):neg(dot(W,q)),st)];});
     rs.push(data.idx.map(([i,j])=>mul(I(4),sub(pos[i][j],E.base[i][j]))));
   }
 }
 return rs;
}

const first=.25-2**-18;
const box=certify(first,.25,true,process.argv.includes("--debug"));
const ep=endpoints();
ok(box&&ep.some(u=>ent(u,box.U)),"exact endpoint anchor in Krawczyk strip");
text("Exact reflection endpoint included in its certified branch.");

const stack=[[0,first,0]];let leaves=0,maxDepth=0,fail=0;
while(stack.length){
 const [a,b,d]=stack.pop();ok(d<=29,"depth "+[a,b,d]);
 const v=certify(a,b);
 if(v){++leaves;maxDepth=Math.max(maxDepth,d);if(leaves%250===0)text(["progress",leaves,fail,a,b,maxvol]);}
 else{++fail;const mid=(a+b)/2;ok(a<mid&&mid<b,"bisection");stack.push([mid,b,d+1],[a,mid,d+1]);}
}
const lhs=rat(109,1000),TV=rat(222,10000),Ssq=mul(rat(81,4),E.gs);
ok(sgn(sub(mul(sq(sq(TV)),mul(sq(Ssq),Ssq)),sq(sq(lhs))))===1,"normalization");
text(["nonagon full",leaves,fail,maxDepth,acceptHist,maxvol]);
