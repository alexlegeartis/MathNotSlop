/* Node.js replay. No package dependencies. See pentagon-coverage.md for the proof and certificates. */
const text=console.log;

function lengths(t){
 let q=Math.sqrt(5),a=(q-1)/4,b=-(q+1)/4,cs=[1,a,b,b,a];
 let row=[t,2*t,0,2*t,0,2*t,0.5+t,0,2*t,0,2*t,0], id=[0,0,1,1,2,2,2,3,3,4,4,0];
 let d=(i,j)=>{let v1=id[i],v2=id[j],s=row[i],u=row[j],z=0;
  for(let e=0;e<2;e++)for(let f=0;f<2;f++)z+=(e?s:1-s)*(f?u:1-u)*cs[(v1+e-v2-f+10)%5];
  return (1-s)**2+s*s+2*a*s*(1-s)+(1-u)**2+u*u+2*a*u*(1-u)-2*z;};
 let pairs=[[1,5,0,3],[1,3,0,4],[11,0,0,5],[1,6,0,6],[10,8,1,2],[10,9,1,4],[10,0,1,5],[8,7,2,3],[8,9,2,4],[8,0,2,5],[8,6,2,6],[5,3,3,4],[7,6,3,6],[0,6,5,6],[11,10,0,1]];
 let l=Array.from({length:7},()=>Array(7).fill(0));
 for(let [i,j,m,n] of pairs)l[m][n]=l[n][m]=d(i,j);
 l[4][5]=l[5][4]=2*(1-a)*((1+(3*a-2)*t)**2+9*(1-a*a)*t*t);
 return l;
}
function calc(l,ring,x){
 let A=[],C=[],D=[],box=[],z=[],r=[];
 for(let i of ring){let s=(x+l[0][i]-l[2][i]);z.push(s/(2*Math.sqrt(x))); A.push(4*x*l[0][i]-s*s);}
 for(let i=0;i<ring.length;i++){let j=(i+1)%ring.length;C[i]=(A[i]+A[j]+((l[0][ring[i]]-l[2][ring[i]])-(l[0][ring[j]]-l[2][ring[j]]))**2-4*x*l[ring[i]][ring[j]])/2;D[i]=A[i]*A[j]-C[i]**2;box[i]=Math.atan2(Math.sqrt(D[i]),C[i]);}
 return {sum:box.reduce((a,b)=>a+b,0)-2*Math.PI,A,C,D,z,box};
}
function limits(l,ring){
 let lo=0,hi=100;
 for(let i of ring){let a=Math.sqrt(l[0][i]),b=Math.sqrt(l[2][i]);lo=Math.max(lo,(a-b)**2);hi=Math.min(hi,(a+b)**2);}
 for(let k=0;k<ring.length;k++){
 let i=ring[k],j=ring[(k+1)%ring.length],h2=l[i][j];
 let zp=(l[0][i]+h2-l[0][j])/(2*Math.sqrt(h2)),zq=(l[2][i]+h2-l[2][j])/(2*Math.sqrt(h2));
 let rp=Math.sqrt(l[0][i]-zp*zp),rq=Math.sqrt(l[2][i]-zq*zq);
 lo=Math.max(lo,(zp-zq)**2+(rp-rq)**2);hi=Math.min(hi,(zp-zq)**2+(rp+rq)**2);}
 return [lo,hi]
}
function solve(l,ring){
 let [lo,hi]=limits(l,ring);
 if(!(lo<hi))return [null,lo,hi];
 let a=lo+(hi-lo)*1e-5,fa=calc(l,ring,a).sum;
 for(let k=1;k<=64;k++){let b=lo+(hi-lo)*(k/64*(1-2e-5)+1e-5),fb=calc(l,ring,b).sum;
  if(fa*fb<0){for(let u=0;u<50;u++){let m=(a+b)/2,fm=calc(l,ring,m).sum;if(fm*fa>0){a=m;fa=fm}else b=m;}return [(a+b)/2,lo,hi];}
  a=b;fa=fb;
 }
 return [null,lo,hi];
}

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

function prepare(case0,r,qq){
 const {z,o,h,k,add:A,sub:S,mul:M,div:D,sq:Q,rt:R,neg:N}=r;
 const qcoe=(x)=>Number.isInteger(x)?k(x):M(k(x*2**20),D(o,k(2**20)));
 // qcoe only takes dyadic inputs; division here can be enclosed exactly.
 function tab(list){
  let vt=[];
  for(let [i,j,a,b] of list){while(vt.length<=i)vt.push([]);let row=vt[i];while(row.length<=j)row.push(z);row[j]=A(qcoe(a),M(qcoe(b),qq));}
  return vt;
 }
 const q=case0,B=q.B.map(tab),C=q.C.map(tab),Z=q.z.map(tab),X=tab(q.x),F=q.F.map(tab),E=q.rest.map(tab);
 const ho=(L,x)=>{let y=z;for(let j=L.length-1;j>=0;j--)y=A(M(y,x),L[j]);return y;};
 const pp=(P,t,u)=>ho(P.map(a=>ho(a,t)),u);
 const {ring,e}=q,{dot,cross,plus,minus,mult,minus0}=vectors(r);
 const faces4=[[0,4,3],[2,3,4],[0,3,6],[2,6,3],[0,6,5],[2,5,6],[0,5,4],[1,4,5],[1,5,2],[1,2,4]],
 faces5=[[0,1,4],[2,4,1],[0,4,3],[2,3,4],[0,3,6],[2,6,3],[0,6,5],[2,5,6],[0,5,1],[2,1,5]];
 function build(t,u,coords=true){
  const pe=p=>pp(p,t,u);
  let b=B.map(pe),c=C.map(pe),f=F.map(pe),g=f.map(R);
  let real=o,imag=z;
  for(let i=0;i<ring.length;i++) [real,imag]=[S(M(real,c[i]),M(imag,g[i])),A(M(real,g[i]),M(imag,c[i]))];
  if(!coords)return {b,c,f,g,real,imag};
  const x=pe(X), ps={0:[z,z,z],2:[z,z,M(k(2),x)]};
  const rel={};
  let rad=[[R(b[0]),z]], slots=ring.length;
  for(let i=1;2*i<=slots;i++){let [u,v]=rad[i-1],j=i-1;
    rad[i]=[D(S(M(c[j],u),M(g[j],v)),b[j]),D(A(M(g[j],u),M(c[j],v)),b[j])];}
  for(let i=slots-1;i*2>slots;i--){let j=(i+1)%slots,[u,v]=rad[j];
    rad[i]=[D(A(M(c[i],u),M(g[i],v)),b[j]),D(S(M(c[i],v),M(g[i],u)),b[j])];}
  for(let i=0;i<slots;i++){
   let j=ring[i],zz=pe(Z[i]),[u0,v0]=rad[i];
   if(e[i]===0)ps[j]=[u0,v0,zz];
   else{
     const b0=(j===3)?2:0, aux=(j===3)?E[0]:E[1];
     rel[j]=[b0,[u0,v0,pe(aux)]];
     ps[j]=plus(ps[b0],mult(rel[j][1],t));
   }
  }
  let side=null,extra=null;
  if(ring.length===4){
    let ea=minus(ps[2],ps[4]),eb=minus(ps[5],ps[4]),n=cross(ea,eb);
    let aa=dot(ea,ea),ab=dot(ea,eb),bb=dot(eb,eb);
    // use norm squared from cross; equals aa*bb-ab^2 
    const dd=dot(n,n),s0=M(k(4),x),ta=M(s0,pe(E[3])),tb=M(s0,pe(E[4]));
    let alpha=D(S(M(bb,ta),M(ab,tb)),dd),beta=D(S(M(aa,tb),M(ab,ta)),dd);
    let w=plus(mult(ea,alpha),mult(eb,beta));
    const hf=R(D(S(M(s0,pe(E[2])),dot(w,w)),dd));
    side=dot(n,minus(ps[0],ps[4]));
    // Numerical experiments determine the intended sign, verified below.
    let v=plus(w,mult(n,hf)); 
    rel[1]=[4,v]; ps[1]=plus(ps[4],mult(v,t));
    extra={dd,hf,w,h:hf,side};
  }
  return {b,c,f,g,real,imag,x,ps,rel,extra};
 }
 function dets(obj){
  const {ps,rel}=obj, faces=(ring.length===4)?faces4:faces5;
  const res=[];
  for(let face of faces)for(let e=0;e<7;e++)if(!face.includes(e)){
   const v=face.concat([e]), w=v.slice();
   let li=w.map(j=>ps[j]),del=[];
   for(let j=0;j<4;j++)if(rel[v[j]]&&v.includes(rel[v[j]][0]))del.push([j,v.indexOf(rel[v[j]][0]),rel[v[j]][1]]);
   let sign=1;
   for(const [a,b,x] of del){
     // swap the rows so paired difference is one of the last 3; any row has a partner not itself a relative row.
     if(a===0){[w[a],w[b]]=[w[b],w[a]];[li[a],li[b]]=[li[b],li[a]];sign=-sign;}
   }
   let out=li.slice(1).map(x=>minus(x,li[0]));
   for(const [a,b,x] of del){
      const pos=w.indexOf(v[a]),tar=w.indexOf(v[b]);
      out[pos-1]=x;
      if(tar!==0){
        // Row pos is delta t and subtract original at its partner removes its offset before factor t.
        // The stored x is exactly (p_rel-p_base)/t, so no further calculation.
      }
   }
   let d=dot(out[0],cross(out[1],out[2]));if(sign<0)d=N(d);
   res.push({v,d,pow:del.length});
  }
  return res;
 }
 return {build,dets,faces:ring.length===4?faces4:faces5};
}

function formPoly(){
 // coefficients in Q(sqrt(5)); powers t,u, where x=x0+tu in four-ring chart
 const mkey=(i,j)=>i+20*j;
 // Exact coefficients (a+b sqrt(5))/2^64.
 const R=2**64,H=1n<<64n,int=x=>BigInt(x*R);
 const de=x=>{if(x%H!==0n)throw Error("coefficient denominator exceeded");return x/H;};
 const P=(a,b=0)=>new Map([[0,[int(a),int(b)]]]);
 const z=P(0),one=P(1),t=new Map([[1,[H,0n]]]),u=new Map([[20,[H,0n]]]);
 const A=(a,b)=>{let c=new Map(a);for(let [i,[x,y]] of b){let [s,t]=c.get(i)||[0n,0n];x+=s;y+=t;if(!x&&!y)c.delete(i);else c.set(i,[x,y]);}return c;};
 const S=(a,b)=>A(a,K(b,-1)); const K=(a,n)=>new Map([...a].filter(([_,[x,y]])=>n!==0&&(x||y)).map(([i,[x,y]])=>[i,[de(int(n)*x),de(int(n)*y)]]));
 const M=(a,b)=>{let c=z;for(let [i,[x,y]] of a)for(let [j,[s,t]] of b)c=A(c,new Map([[i+j,[de(x*s+5n*y*t),de(x*t+y*s)]]]));return c;};
 const D=(a,n)=>{let out=new Map;for(let [i,e] of a){if(!e[0]&&!e[1])continue;if(i%20<n)throw Error("factor t^"+n+" fails at "+i+"="+e);
   out.set(i-n,e);}return out;};
 const V=P(-.25,.25),W=P(-.25,-.25),cs=[one,V,W,W,V];
 const row=[t,K(t,2),z,K(t,2),z,K(t,2),A(P(.5),t),z,K(t,2),z,K(t,2),z], id=[0,0,1,1,2,2,2,3,3,4,4,0];
 const d=(i,j)=>{let u=Array.from({length:5},()=>z),m=id[i],n=id[j];
   u[m]=S(one,row[i]);u[(m+1)%5]=row[i];u[n]=S(u[n],S(one,row[j])); u[(n+1)%5]=S(u[(n+1)%5],row[j]); 
   return u.reduce((s,v,i)=>u.reduce((s,w,j)=>A(s,M(M(v,w), cs[(i-j+5)%5])),s),z);};
 const pairs=[[1,5,0,3],[1,3,0,4],[11,0,0,5],[1,6,0,6],[10,8,1,2],[10,9,1,4],[10,0,1,5],[8,7,2,3],[8,9,2,4],[8,0,2,5],[8,6,2,6],[5,3,3,4],[7,6,3,6],[0,6,5,6],[11,10,0,1]];
 const L=Array.from({length:7},()=>Array(7).fill(z));
 for(const [i,j,m,n] of pairs)L[m][n]=L[n][m]=d(i,j);
 const E=A(one,M(S(K(V,3),P(2)),t));
 L[4][5]=L[5][4]=M(K(S(one,V),2),A(M(E,E),K(M(S(one,M(V,V)),M(t,t)),9)));
 const ring4=[4,3,6,5],ring5=[1,4,3,6,5], e4=[0,1,0,1],e5=[0,0,0,0,0],x4=A(P(2.5,.5),M(t,u)),x5=u;
 const safe=x=>{const a=Number(x)/R;if(int(a)!==x)throw Error("coefficient conversion loses information");return a;};
 const flatten = p=>[...p].filter(([k,[x,y]])=>x||y).map(([k,e])=>[Math.floor(k/20),k%20,...e.map(safe)]).sort((a,b)=>b[0]-a[0]||b[1]-a[1]);
 function table(ring,e,x){
  const B=[],C=[],F=[],z=[];
  for(let j=0;j<ring.length;j++){let i=ring[j],ai=L[0][i],bi=L[2][i],si=S(A(x,ai),bi);z.push(si);
   // Stable symbolic flattening with separated powers, no constants beyond Q(sqrt(5)).
   let raw=S(K(M(x,ai),4),M(si,si));B.push(D(raw,2*e[j]));}
  for(let j=0;j<ring.length;j++){let k=(j+1)%ring.length,i=ring[j],h=ring[k],dif=S(z[j],z[k]);
   let unscaled=S(A(A(M(B[j],new Map([[2*e[j],[H,0n]]])),M(B[k],new Map([[2*e[k],[H,0n]]]))),M(dif,dif)),K(M(x,L[i][h]),4));
   C.push(K(D(unscaled,e[j]+e[k]),.5));
   F.push(S(M(B[j],B[k]),M(C[j],C[j])));
  }
  let rest=ring.length===4?[
     D(S(z[1],K(x,2)),1),D(z[3],1),
     D(L[1][4],2),
     K(D(S(A(L[1][4],L[2][4]),L[1][2]),1),.5),
     K(D(S(A(L[1][4],L[4][5]),L[1][5]),1),.5)
  ]:[];
  return {ring,e,x:flatten(x),B:B.map(flatten),C:C.map(flatten),F:F.map(flatten),z:z.map(flatten),rest:rest.map(flatten)};
 }
 return {variants:{4:table(ring4,e4,x4),5:table(ring5,e5,x5)},L:L.map(row=>row.map(flatten))};
}
const coeff=formPoly().variants;

const exact=Object.fromEntries([4,5].map(k=>[k,prepare(coeff[k],iv,q)])),
dx=Dual(iv),
dexact=Object.fromEntries([4,5].map(k=>[k,prepare(coeff[k],dx,[q,zero])]));
const bad0=new Set(["0436","0364","0361","2561","2564","1526"]),
badf4=new Set(["0541","1450"]), badf5=new Set(["0145","0514"]),
bad1=new Set(["0653","0365","2156","2561"]);
const check=(b,label)=>{if(!b)throw Error(label);};
function centered(a,b,k){
 const t=(a+b)/2,ring=k===4?[4,3,6,5]:[1,4,3,6,5]; 
 const xn=solve(lengths(t),ring)[0];
 if(t>1e-4 && xn!==null)return (k===4)?(xn-(5+Math.sqrt(5))/2)/t:xn;
 const P=prepare(coeff[k],f64,Math.sqrt(5));
 let u=-11.05572809;
 for(let i=0;i<15;i++){
   const f=P.build(t,u,false).imag;
   const g=(P.build(t,u+1e-5,false).imag-P.build(t,u-1e-5,false).imag)/2e-5;
   u-=f/g;
 }return u;
}

function validateBox(k,a,b,ignore,direction,verbose){
 const m=(a+b)/2,T=int(a,b),M=int(m),Um=centered(a,b,k);
 if(!Number.isFinite(Um))throw Error("numerical proposal");
 const P=exact[k], DP=dexact[k],Y0=int(Um-2**-28),Y1=int(Um+2**-28);
 let UY=[Y0[0],Y1[1]], sg0=sgn(P.build(M,Y0,false).imag),sg1=sgn(P.build(M,Y1,false).imag);
 check(sg0*sg1===-1,"centre IVT");
 function refine(der){
   let V=UY.slice();
   for(let i=0;i<2;i++){
    let m=(V[0]+V[1])/2n;
    let C=[m,m],Y=sub(C,div(P.build(M,C,false).imag,der));
    V=[max([V[0],Y[0]]),min([V[1],Y[1]])];
    check(V[0]<=V[1],"interval Newton still encloses a root");
   }
   UY=V;return V;
 }
 // Verify sign on a wider whole-interval chart via mean-value.
 // Take a proposed radius based on endpoint implicits, never trusted as proof.
 const rho=Math.max(Math.abs(centered(a,a,k)-Um),Math.abs(centered(b,b,k)-Um),b-a,2**-36);
 if(!Number.isFinite(rho))throw Error("bad radius");
 for(let factor of [1.25,1.5,2,3,5,8,12,20,40]){
  const U=int(Um-factor*rho,Um+factor*rho);
  try{
   const V=P.build(T,U),n=DP.build([T,one],[U,zero],false).imag[1],
         d=DP.build([T,zero],[U,one],false).imag[1],
         eta=[T[0]-M[0],T[1]-M[0]];
   check(V.b.every(b=>sgn(b)===1)&&sgn(V.x)===1&&sgn(V.real)===1,"range");
   if(k===5)check(sgn(V.c[0])===1&&sgn(V.c[2])===1,"angle scope");
   check(sgn(d)!==0,"Fu");
   check(U[0]<=UY[0]&&UY[1]<=U[1],"Midpoint Newton enclosure lies inside certified chart");
   const FL=add(P.build(M,[U[0],U[0]],false).imag,mul(n,eta)),FU=add(P.build(M,[U[1],U[1]],false).imag,mul(n,eta));
   check(sgn(FL)*sgn(FU)===-1,"strip IVT");
   let raw=P.dets(V),mismatches=[];
   for(let i=0;i<raw.length;i++){
     const id=raw[i].v.join("");
     if(ignore.has(id)||sgn(raw[i].d)!==1)mismatches.push(i);
   }
   if(mismatches.length){
    const up=neg(div(n,d));
    const grad=DP.dets(DP.build([T,one],[U,up])); 
    const mid=P.dets(P.build(M,refine(d)));
    for(const i of mismatches){
     const id=raw[i].v.join(""), eg=grad[i].d[1];
     if(ignore.has(id))check(sgn(eg)===direction,"derivative "+id+" "+show(eg));
     else check(sgn(add(mid[i].d,mul(eg,eta)))===1,"Taylor facet "+id);
    }
   }
   if(verbose)text([a,b,k,Um,show(U),ignore.size,mismatches.length,show(n),show(d)]);
   return [T,U];
  }catch(e){if(verbose)text([a,b,k,factor,e.message??e]);}
 }
 return false;
}

const lab=[5,0,1,4,2,3,6,3,2,4,1,0,7,7],
common=[[1,5],[1,3],[11,0],[1,6],[10,8],[10,9],[10,0],[8,7],[8,9],[8,0],[8,6],[5,3],[7,6],[0,6]],
sedges=[[0,1],[1,2],[2,3],[3,4],[4,5],[5,6]];
function net(k){
 const outline=k===5?[0,1,2,3,4,5,6,7,8,9,10,11]:[0,1,12,2,3,4,5,6,7,8,9,10,13,11];
 const chords=common.concat(k===5?[[11,10]]:[[3,12],[0,13]]);
 const mat=k===5?sedges:[[0,1],[1,12],[12,2],[2,3],[3,4],[4,5],[5,6]];
 const idx=p=>outline.indexOf(p);
 const pairs=[];
 for(let i=0,j=outline.length-1;i<j;i++,j--){
   const e1=[outline[i],outline[i+1]],e2=[outline[j+1===outline.length?0:j+1],outline[j]];
   if(i+1===j+1)break;
   if(outline[i]===6)break;
   pairs.push([e1,e2]);
 }
 let polys=[outline];
 function has(a,b){return list=>list.includes(a)&&list.includes(b);}
 for(const [a,b] of chords){
   if((idx(a)-idx(b)+outline.length)%outline.length===1||(idx(b)-idx(a)+outline.length)%outline.length===1)continue;
   let v=polys.filter(has(a,b));
   if(v.length!==1)throw Error("cross"); const P=v[0];let i=P.indexOf(a),j=P.indexOf(b); if(i>j)[i,j]=[j,i];
   polys=polys.filter(p=>p!==P);polys.push(P.slice(i,j+1),P.slice(j).concat(P.slice(0,i+1)));
 }
 const no=pairs.filter(pair=>!pair.some(([a,b])=>chords.some(([u,v])=>(a===u&&b===v)||(a===v&&b===u))));
 const con=polys.map(()=>[]);
 for(const pair of no){const [a,b]=pair.map(([a,b])=>polys.findIndex(has(a,b)));con[a].push(b);con[b].push(a);}
 const marks=new Set;let comps=[];
 for(let i=0;i<polys.length;i++)if(!marks.has(i)){let s=[i],u=[];marks.add(i);while(s.length){let h=s.pop();u.push(h);
   for(let j of con[h])if(!marks.has(j)){s.push(j);marks.add(j)}}
  comps.push(u.map(i=>polys[i]));
 }
 return {pairs,no,polys,comps,facets:comps.map(c=>[...new Set(c.flat().map(i=>lab[i]))].filter(i=>i!==7).sort().join(""))};
}

/* Anchors: interval inclusions, not the algebraic anchor proofs.
 * At 0 and 1/4 run verify_pentagon_endpoints.py. At tc run verify_pentagon_flip.py.
 */
const near=5202156770/2**36,d0=2**-14,df=2**-26,d1=2**-22;
const TS=[d0,near-df,near+df,.25-d1];
const rootLo=rat(1932743282n,25531161955n),rootHi=rat(393736149n,5201177767n);
const tc=[rootLo[0],rootHi[1]],x0=mul(add(I(5),q),half);
const ufa=add(neg(mul(add(I(5),mul(I(7),q)),half)),mul(sub(mul(I(8),q),I(10)),tc));
const xfa=add(x0,mul(tc,ufa));
const Ts=[[0,TS[0],4,bad0,1,sub(mul(I(4),q),I(20)),zero],
   [TS[1],TS[2],4,badf4,-1,ufa,tc],
   [TS[1],TS[2],5,badf5,1,xfa,tc],
   [TS[3],.25,5,bad1,-1,mul(x0,half),int(.25)]];
const includes=(A,B)=>A[0]<=B[0]&&B[1]<=A[1];
for(const [a,b,k,ignore,direction,anchor,q0] of Ts){
 const v=validateBox(k,a,b,ignore,direction,false);
 check(v!==false && includes(v[1],anchor) && includes(v[0],q0),"Endpoint/crease flip anchor");
 console.log("Endpoint/crease flip accepted",k,a,b);
}
const nz=p=>p.split("").sort().join("");
for(let k of [4,5]){
 const got=net(k).facets.slice().sort().join(" ");
 const expected=exact[k].faces.map(v=>nz(v.join(""))).sort().join(" ");
 check(got===expected,"Face incidence matches exact creases");
}
function cover(a,b,k){
 let cells=0,maxdepth=0,reject=0;
 const stack=[[a,b,0]];
 while(stack.length){
   const [l,r,d]=stack.pop();
   check(l<r&&d<=38,"Exhaustion cap");
   if(validateBox(k,l,r,new Set(),0,false)){
     cells++;maxdepth=Math.max(maxdepth,d);
   }else{
     reject++;const m=(l+r)/2;check(l<m&&m<r,"No degenerate split");stack.push([m,r,d+1],[l,m,d+1]);
   }
 }
 console.log("Complete cover: ring, accepted, subdivided, max depth, interval:",
   k,cells,reject,maxdepth,a,b);
}
cover(TS[0],TS[1],4);cover(TS[2],TS[3],5);
console.log("All pentagon path parameters certified. Combine with separate exact path volumes and Y-bound.");
