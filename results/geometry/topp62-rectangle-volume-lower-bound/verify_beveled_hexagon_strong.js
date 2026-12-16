#!/usr/bin/env node
"use strict";
// Exact directed intervals for a perimeter-halved centrally symmetric hexagon.
const T=[[0,1,13],[1,2,13],[2,11,13],[2,10,11],[2,9,10],[2,3,9],[3,4,9],[4,6,9],[4,5,6],[6,8,9],[6,7,8],[11,12,13]], labels=[6,0,4,0,6,1,3,7,2,5,2,7,3,1],
      marks=[["v",5],["v",0],["p",0],["m",0],["m",5],["v",1],["m",4],["v",2],["v",3],["p",1],["m",3],["m",2],["v",4],["m",1]];
const X0=[0.1733338035439264,0.058017352753082,0.014019074454482833,0.21884250771065664,0.07418351606603936,0.22012156174278993,-0.1208954860576056,0.13846791677136056,-0.06427318922362389,0.14273471577233143];

const Q=1n<<104n, P=2**104, zero=[0n,0n], one=[Q,Q];
const I=k=>[BigInt(k)*Q,BigInt(k)*Q];
const min=x=>x.reduce((a,b)=>a<b?a:b),max=x=>x.reduce((a,b)=>a>b?a:b);
function fl(a,b){if(b<0n)return fl(-a,-b);return a>=0n?a/b:-((-a+b-1n)/b);}
const ce=(a,b)=>-fl(-a,b);
const r=(n,d)=>[fl(BigInt(n)*Q,BigInt(d)),ce(BigInt(n)*Q,BigInt(d))];
const iv=x=>[BigInt(Math.floor(x*P)),BigInt(Math.ceil(x*P))];
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]],neg=a=>[-a[1],-a[0]],sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>{const v=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];return [min(v)>>104n,-((-max(v))>>104n)];};
const sq=a=>{const x=a[0]*a[0],y=a[1]*a[1];return [(a[0]*a[1]<=0n?0n:min([x,y]))>>104n,-((-max([x,y]))>>104n)];};
const sg=a=>a[0]>0n?1:a[1]<0n?-1:0;
const div=(a,b)=>{ok(sg(b)!==0,"division");return mul(a,[fl(Q*Q,b[1]),ce(Q*Q,b[0])]);};
function isqrt(n){if(n===0n)return 0n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const y=(x+n/x)>>1n;if(y>=x)return x;x=y;}}
const rt=a=>{ok(a[0]>0n,"square root");return [isqrt(Q*a[0]),isqrt(Q*a[1])+1n];};
const nm=a=>max([a[1],-a[0]]),vv=x=>Number(x)/P,mid=a=>(vv(a[0])+vv(a[1]))/2;
const vadd=(a,b)=>a.map((x,i)=>add(x,b[i])),vsub=(a,b)=>a.map((x,i)=>sub(x,b[i])),smul=(x,a)=>a.map(s=>mul(x,s));
const cross=(a,b)=>[sub(mul(a[1],b[2]),mul(a[2],b[1])),sub(mul(a[2],b[0]),mul(a[0],b[2])),sub(mul(a[0],b[1]),mul(a[1],b[0]))];
const dot=(a,b)=>a.reduce((s,x,i)=>add(s,mul(x,b[i])),zero);
const nsq=a=>a.reduce((s,x)=>add(s,sq(x)),zero);
const dd=(a,b,c)=>dot(a,cross(b,c));
const ori2=(a,b,c)=>{b=vsub(b,a);c=vsub(c,a);return sub(mul(b[0],c[1]),mul(b[1],c[0]));};
function ok(b,m){if(!b)throw Error(m??"assertion");}
const dist=I(2),id=(a,b)=>a<b?[a,b].join(","):[b,a].join(",");
const ar=(a,b)=>[a,b].join(",");
const d=r(391,1000),co=r(441,1000),si=rt(sub(one,sq(co))),t=r(217,500),a=r(41,250),b=r(17,125);
const Dx=smul(d,[co,si]),B=[one,zero],C=vadd(B,Dx),Ap=[a,zero],Am=smul(b,[co,si]);
const V=[Ap,B,vsub(C,Am),vsub(C,Ap),Dx,Am];
const bevel=rt(sub(add(sq(a),sq(b)),mul(mul(I(2),mul(a,b)),co)));
const les=[sub(one,a),sub(d,b),bevel,sub(one,a),sub(d,b),bevel];
const S=[zero];for(const e of les)S.push(add(S.at(-1),e));
const peri=S.at(-1),pole=sub(t,a),phalf=div(peri,I(2));
function pos(s){
 for(let k=0;k<6;k++)if(sg(sub(s,S[k]))===1&&sg(sub(S[k+1],s))===1)
   return vadd(V[k],smul(div(sub(s,S[k]),les[k]),vsub(V[(k+1)%6],V[k])));
 throw Error("source side not isolated");
}
const Ms=marks.map(([ty,j])=>{
 if(ty==="v")return [S[j],V[j]];
 let s=ty==="p"?add(pole,j?phalf:zero):sub(mul(I(2),pole),S[j]);
 if(sg(s)<0)s=add(s,peri);
 return [s,pos(s)];
});
const si0=Ms.map(([s,_],i)=>i?add(s,peri):s);
ok(si0.every((s,i)=>i===0||sg(sub(s,si0[i-1]))===1)&&sg(sub(add(si0[0],peri),si0.at(-1)))===1,"boundary order");
const E0=new Map();
for(const f of T){
 ok(sg(ori2(...f.map(i=>Ms[i][1])))===1,"planar triangle");
 for(let k=0;k<3;k++){
   const i=f[k],j=f[(k+1)%3],e=id(i,j),s=i<j?1:-1;
   E0.set(e,[...(E0.get(e)??[]),s]);
 }
}
const bnd=(i,j)=>Math.abs(i-j)===1||Math.abs(i-j)===13;
const lin=[...E0.keys()].map(x=>x.split(",").map(Number));
for(const [i,j]of lin){
 const e=E0.get(id(i,j));
 ok(bnd(i,j)?e.length===1:(e.length===2&&e[0]+e[1]===0),"chord incidences");
 for(const [k,l]of lin)ok(!(i<k&&k<j&&j<l||k<i&&i<l&&l<j),"non-crossing chords");
}
ok(lin.filter(a=>bnd(...a)).length===14&&lin.length===25&&T.length===12,"whole planar triangulation");
const tf=T.map(x=>x.map(y=>(y+7)%14).sort((a,b)=>a-b).join(","));
ok(tf.every(x=>T.some(y=>y.join(",")===x)),"half-turn same triangulation");
const E=new Map();
for(const [i,j]of lin){
 const e=id(labels[i],labels[j]);
 ok(labels[i]!==labels[j],"non-loop");
 E.set(e,[...(E.get(e)??[]),[i,j]]);
}
ok(E.size===18,"all 18 quotient edges");
const halfLabels=[2,3,0,1,5,4,7,6];
ok(labels.every((a,j)=>labels[(j+7)%14]===halfLabels[a]),"half-turn on all marked labels");
for(const [i,j] of lin) if(!bnd(i,j)){
  const midpt=smul(r(1,2),vadd(Ms[i][1],Ms[j][1]));
  ok(V.every((p,k)=>sg(ori2(p,V[(k+1)%6],midpt))===1),"interior chord off boundary");
}
const n=10,move=[2,3,0,1,5,4,7,6],G=[];
for(const [e,rep]of E){
 const [i,j]=e.split(",").map(Number);
 ok(rep.length===1&& !bnd(...rep[0])||rep.length===2&&rep.every(x=>bnd(...x)),"quotient edge multiplicity");
 const e2=id(move[i],move[j]);
 ok(E.has(e2),"half-turn quotient symmetry");
 if(e>e2)continue;
 G.push([i,j,nsq(vsub(Ms[rep[0][0]][1],Ms[rep[0][1]][1]))]);
}
ok(G.length===n,"10 symmetry edge orbits");
const layout=[[1,0,0],[2,3,4],[-1,0,0],[-2,-3,4],[5,6,7],[-5,-6,7],[8,9,10],[-8,-9,10]];
const xyz=(x,i)=>layout[i].map(a=>!a?zero:a>0?x[a-1]:neg(x[-a-1]));
function system(x){
 const P=layout.map((_,i)=>xyz(x,i)),F=[],J=[];
 for(const [i,j,d2]of G){
   const e=vsub(P[i],P[j]),JJ=Array(n).fill(zero);
   F.push(sub(nsq(e),d2));
   for(let k=0;k<3;k++){
     const a=layout[i][k],b=layout[j][k];
     if(a)JJ[Math.abs(a)-1]=add(JJ[Math.abs(a)-1],mul(I(2*Math.sign(a)),e[k]));
     if(b)JJ[Math.abs(b)-1]=sub(JJ[Math.abs(b)-1],mul(I(2*Math.sign(b)),e[k]));
   }
   J.push(JJ);
 }
 return {P,F,J};
}
function inverse(A){
 let M=A.map((v,i)=>[...v,...A.map((_,j)=>i===j?1:0)]);
 for(let i=0;i<n;i++){
   let k=i;for(let j=i+1;j<n;j++)if(Math.abs(M[j][i])>Math.abs(M[k][i]))k=j;
   [M[k],M[i]]=[M[i],M[k]];
   let s=M[i][i];ok(Math.abs(s)>1e-10,"numerical inverse proposal");
   M[i]=M[i].map(x=>x/s);
   for(let j=0;j<n;j++)if(i!==j){let s=M[j][i];M[j]=M[j].map((x,k)=>x-s*M[i][k]);}
 }
 return M.map(x=>x.slice(n));
}
const U0=X0.map(iv),boxRad=2**-26,U=X0.map(x=>[iv(x-boxRad)[0],iv(x+boxRad)[1]]);
const center=system(U0),box=system(U),A=inverse(center.J.map(row=>row.map(mid))).map(row=>row.map(iv));
const Y=A.map((row,i)=>X0.map((_,j)=>sub(i===j?one:zero,dot(row,box.J.map(J=>J[j])))));
const den=max(Y.map(row=>row.reduce((s,x)=>s+nm(x),0n)));
const residual=A.map(row=>dot(row,center.F)), D0=vsub(U,U0);
const cand=U0.map((x,j)=>add(sub(x,residual[j]),dot(Y[j],D0)));
ok(den<Q&&cand.every((p,j)=>U[j][0]<p[0]&&p[1]<U[j][1]),"Krawczyk inclusion");
const centroid=smul(r(1,8),box.P.reduce(vadd,[zero,zero,zero]));
let volume=zero;
ok(new Set(T.map(f=>f.map(i=>labels[i]).sort((a,b)=>a-b).join(","))).size===12,
   "distinct hull facets");
for(const tri of T){
 const f=tri.map(i=>labels[i]);const [a,b,c]=f.map(i=>box.P[i]);
 const v=box.P.flatMap((p,i)=>f.includes(i)?[]:[dd(vsub(b,a),vsub(c,a),vsub(p,a))]);
 const s0=sg(v[0]);ok(s0!==0&&v.every(e=>sg(e)===s0),"strict hull supports");
 const V0=dd(...[a,b,c].map(i=>vsub(i,centroid)));
 ok(sg(V0)!==0,"centroid interior");
 volume=add(volume,sg(V0)===1?V0:neg(V0));
}
const area=mul(sub(d,mul(a,b)),si);
const Vunit=div(div(volume,I(6)),mul(area,rt(area)));
ok(sg(sub(Vunit,r(7004,100000)))===1,"strict lower bound");
ok(sg(sub(Vunit,r(7004898979,100000000000)))===1,"exact decimal lower endpoint");
ok(sg(sub(r(7004908942,100000000000),Vunit))===1,"exact decimal upper endpoint");
console.log("Certified 0.07004898979 < V(unit) < 0.07004908942");
