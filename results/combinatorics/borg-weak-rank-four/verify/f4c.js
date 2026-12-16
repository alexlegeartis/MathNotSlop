const state=new Map(),store=(k,v)=>state.set(k,v),load=k=>state.get(k);
{
const groupBy=(L,f)=>{let A={};for(let v of L)(A[f(v)]??=[]).push(v);return A;};
const combos=(L,k)=>k===0?[[]]:k>L.length?[]:L.flatMap((x,i)=>combos(L.slice(i+1),k-1).map(y=>[x,...y]));
const range=n=>Array.from({length:n},(_,i)=>i);
const allSubs=(D,m=D.length)=>range(m+1).flatMap(k=>combos(D,k));
const pc=x=>x?1+pc(x&(x-1)):0,num=a=>a.reduce((x,z)=>x|(1<<z),0),verts=x=>range(14).filter(v=>x>>v&1);
const sorted=t=>[...t].sort((a,b)=>a-b);
function perm(a){if(!a.length)return [[]]; return a.flatMap((x,i)=>perm(a.filter((_,j)=>i!==j)).map(p=>[x,...p]));}
function canon(E,marked){
 const g=E.reduce((x,m)=>x|m,0),V=verts(g); let W;
 if(marked){
    const st=(i,j)=>E.filter(e=>(e>>i&1)&&(e>>j&1)).length,
     marks=v=>[E.filter(e=>e>>v&1).length,st(0,v),st(1,v)];
    W=[...[0,1].map(v=>[v]),...Object.values(groupBy(V.filter(v=>v>=2),v=>marks(v).join())).sort((A,B)=>marks(A[0]).join().localeCompare(marks(B[0]).join()))];
 }else {
    let colors=new Map(V.map(v=>[v,0])); 
    const refine=()=>{const sig=new Map(V.map(v=>[v,colors.get(v)+':'+E.filter(e=>e>>v&1).map(e=>verts(e).filter(y=>y!==v).map(y=>colors.get(y)).sort((x,y)=>x-y).join('.')).sort().join(',')])); const val=Array.from(new Set(sig.values())).sort();return new Map(V.map(v=>[v,val.indexOf(sig.get(v))]));}
    while(true){const next=refine();const n=new Set(next.values()).size,old=new Set(colors.values()).size;colors=next;if(n===old)break;}
    W=Array.from({length:new Set(colors.values()).size},(_,c)=>V.filter(v=>colors.get(v)===c));
 }
 const PS=W.reduce((L,A)=>L.flatMap(p=>perm(A).map(l=>[...p,...l])),[[]]); 
 let best=null;for(const P of PS){const now=sorted(E.map(x=>num(P.map((v,i)=>(x>>v&1)?i:-1).filter(v=>v>=0)))).join('.'); if(best===null||now<best)best=now;}
 return V.length+'/'+best;
}
const markSets=new Map(),all=new Map();
function refine(A,B){
 if(!A.length||!B.length||A.some(a=>B.some(b=>!(a&b))))return;
 let L=[...new Set([...A,...B].flatMap(verts))];let n=Math.max(...L)+1;
 for(let oldZ of allSubs(L,3))for(let k=0;k+oldZ.length<=3;k++){
   const E=sorted([...A.map(x=>x|1),...B.map(x=>x|2),...[...oldZ,...range(k).map(i=>n+i)].map(x=>3|(1<<x))]);
   if(E.reduce((x,y)=>x&y))continue;
   const g=E.reduce((x,m)=>x|m,0),V=verts(g),s=V.length;
   if(s<5)continue;
   if(combos(V,2).some(p=>{const u=num(p),F=E.filter(e=>(e&u)===u);return F.length>=4 || F.length===3 && !E.includes(F.reduce((x,e)=>x|(e^u),0));}))continue;
   const S=canon(E,true); if(markSets.has(S))continue; markSets.set(S,E);
   const C=canon(E,false); if(!all.has(C))all.set(C,E);
 }
}
// Both nonintersecting implies supports are the same four labels (ab,cd in A):
for(const B of allSubs([num([2,4]),num([2,5]),num([3,4]),num([3,5])])){
 let Q=B.flatMap((b,i)=>B.slice(i+1).filter(c=>!(b&c)).map(c=>[b,c])); if(!Q.length)continue;
 let V=combos([2,3,4,5],2).map(num).filter(e=>B.every(b=>b&e));for(const A of allSubs(V))if(A.includes(num([2,3]))&&A.includes(num([4,5])))refine(A,B);
}
// At least one side is intersecting; mark it B. Its three possible shapes are a triangle and stars of 1,2,3 spokes.
const T=combos([2,3,4],2).map(num); for(const A of allSubs(T))refine(A,T);
for(let k=1;k<=3;k++){
 let B=range(k).map(i=>num([2,3+i]));const known=range(k+1).map(i=>2+i);
 if(k===1){
   // outside neighborhoods attach to endpoint 2, endpoint 3, or both. Counts at each endpoint bounded by 3.
   for(let q=0;q<=1;q++)for(let n=0;n<=3-q;n++)for(let m=0;m<=3-q;m++)for(let j=0;j<=Math.min(n,m);j++){
     let A=(q?[num([2,3])]:[]);
     A=A.concat(range(n).map(i=>num([2,4+i])));
     A=A.concat(range(m).map(i=>num([3,i<j?4+i:4+n+i-j])));
     refine(A,B);
   }
 }else{
   for(let q=0;q<=(k===2?1:0);q++) for(let R of allSubs(known.slice(1),3))for(let n=0;n+R.length<=3;n++){
     let A=q?[num([3,4])]:[];
     A=A.concat([...R,...range(n).map(i=>3+k+i)].map(i=>num([2,i])));
     refine(A,B);
   }
 }
}
function cats(M){let d={};for(let [k,E] of M){let s=k.split('/')[0],e=E.length;(d[s]??={})[e]=((d[s]??={})[e]??0)+1;}return d;}
store('tau2marked',[...markSets]);store('tau2unmarked',[...all]);if(markSets.size!==280||all.size!==119)throw 'count in triple-basis enumeration';
}
{
const full=load("tau2unmarked");
const pc=x=>x?1+pc(x&(x-1)):0;
const vs=x=>Array.from({length:14},(_,i)=>i).filter(i=>x>>i&1);
const combos=(a,k)=>k===0?[[]]:k>a.length?[]:a.flatMap((v,i)=>combos(a.slice(i+1),k-1).map(b=>[v,...b]));
const bits=a=>a.reduce((b,v)=>b|1<<v,0),cover=(x,T)=>T.every(t=>t&x);
const div=(a,b)=>a.reduce((x,v)=>x|(1<<v),0);
const p=65537,f=x=>((x%p)+p)%p,pow=(x,z)=>{let q=1;while(z){if(z&1)q=q*x%p;x=x*x%p;z>>=1;}return q;};
function det(A){
 A=A.map(a=>[...a]);let d=1;for(let i=0;i<A.length;i++){
  let j=A.findIndex((a,j)=>j>=i&&a[i]);if(j===-1)return 0;
  if(i!==j){[A[i],A[j]]=[A[j],A[i]];d=p-d}
  d=f(d*A[i][i]);const iv=pow(A[i][i],p-2);
  for(j=i+1;j<A.length;j++)if(A[j][i]){const c=f(A[j][i]*iv);for(let k=i+1;k<A.length;k++)A[j][k]=f(A[j][k]-c*A[i][k]);}
 }return d;
}
function rank(A){
 A=A.map(a=>[...a]);let r=0;
 for(let i=0;i<A[0]?.length;i++){
  let t=A.findIndex((row,j)=>j>=r&&row[i]!==0);if(t<0)continue;
  [A[r],A[t]]=[A[t],A[r]];
  const c=pow(A[r][i],p-2);
  for(let j=r+1;j<A.length;j++)if(A[j][i]){const m=f(A[j][i]*c);for(let k=i+1;k<A[j].length;k++)A[j][k]=f(A[j][k]-m*A[r][k]);}
  ++r;
 }return r;
}
function wedgeRank(C,k,d){
 let bs=combos(vs((1<<d)-1),k),s=new Set(C.flatMap(vs));
 let W=Array.from({length:14},(_,a)=>Array.from({length:d},(_,i)=>pow(a+2,i)));
 return rank(C.map(c=>bs.map(b=>det(vs(c).map(a=>b.map(i=>W[a][i]))))));
}
let out={};const uncovered=[];
for(let [key,T] of full){
 const g=T.reduce((u,t)=>u|t,0),V=vs(g),n=V.length;
 const Ps=combos(V,2).map(bits),Th=combos(V,3).map(bits);
 const stars=P=>T.filter(t=>(t&P)===P),leaves=P=>stars(P).reduce((s,t)=>s|(t^P),0);
 let tag=null;
 if(Ps.some(P=>![0,1,2,3,4].some(j=>combos(V.filter(v=>!(P>>v&1)),j).some(Q=>cover(bits(Q),T)))) )tag="infeasible-cover";
 // A disjoint shadow pair is doubly reciprocated among supported triples.
 if(!tag&&Ps.some(P=>Ps.some(Q=>!(P&Q)&&(leaves(P)&Q)===Q&&(leaves(Q)&P)===P)))tag="4-core";
 // Previous dense-triangle lemma.
 
 for(let P of Ps){
  if(tag)break;
  if(!stars(P).length||vs(P).some(v=>!T.some(t=>(t&P)===(1<<v))))continue;
  const L=leaves(P),k=4-pc(L),A=T.filter(t=>!(t&L)).map(t=>t&~P),adjV=vs(A.reduce((g,t)=>g|t,0));
  if(Array.from({length:k},(_,m)=>combos(adjV,m).some(Q=>cover(bits(Q),A))).some(Boolean))continue;
  const C=combos(adjV,k).map(bits).filter(Q=>cover(Q,A));
  if(!C.length)tag="infeasible-cover";
  else if(wedgeRank(C,k,k+2)===C.length)tag="all-tail-wedges";
 }
 if(!tag){tag="residual";uncovered.push([key,T]);}
 (out[n]??={})[tag]=(out[n][tag]??0)+1;
}
store("rank4-tau2_remaining",uncovered);
if(JSON.stringify(out)!==JSON.stringify({5:{residual:10,'4-core':2},6:{residual:47,'4-core':1},7:{residual:23,'all-tail-wedges':15},8:{'all-tail-wedges':13,'infeasible-cover':1,residual:2},9:{'all-tail-wedges':3,residual:1},10:{'all-tail-wedges':1}}))throw 'wrong filter counts';
}
{
const SZ=load("rank4-tau2_remaining");
const pc=x=>x?1+pc(x&(x-1)):0,R=n=>Array.from({length:n},(_,i)=>i),sub=(a,b)=>(a&b)===a;
const norm=T=>{let V=R(14).filter(v=>T.some(t=>t>>v&1));return T.map(t=>V.reduce((a,v,i)=>t>>v&1?a|1<<i:a,0));}
function peel(P,g,X,Y){
 const core=g^P, V=R(g+1).filter(v=>pc(v)===4&&sub(v,core)&&!Y.includes(v));
 let E=X.filter(t=>!(t&P));
 while(E.length){const u=V.map(v=>E.filter(e=>sub(e,v))).find(a=>a.length===1);if(!u)return false;E=E.filter(t=>t!==u[0]);}
 return true;
}
const out=[],bad=[]; 
for(const [key,T0]of SZ){if(!key.startsWith("7/"))continue;const T=norm(T0),g=127,C=R(128).filter(A=>T.every(t=>A&t)),P=C.filter(p=>pc(p)===2),sh=P.filter(p=>T.some(t=>sub(p,t)));
 let affected=0,b=0,total=0,now=[];
 for(let a=0;a<1<<P.length;a++){
  const A=P.filter((_,i)=>a>>i&1),B=P.filter(p=>(sh.includes(p)||A.includes(p))&&A.every(q=>q&p));
  if(!B.length){now.push({active:A,noEligible:true});b++;continue;}
  const RR=C.filter(p=>pc(p)===3&&B.some(q=>!(p&q))&&A.some(q=>!(p&q))),DD=C.filter(p=>pc(p)===4&&B.some(q=>!(p&q)));
  for(let d=0;d<1<<DD.length;d++){
   const D=DD.filter((_,i)=>d>>i&1);
   if(D.some((x,i)=>D.slice(i+1).some(y=>!(x&y))))continue;
   const E=RR.filter(r=>D.every(x=>x&r)&&A.some(p=>!(p&r)&&D.every(x=>x&p)));
   for(let t=0;t<1<<E.length;t++){
    const X=E.filter((_,i)=>t>>i&1);
    total++;
    if(B.some(p=>peel(p,g,X,D)))continue;
    b++;now.push({active:A,eligible:B,rep:X,core4:D});
   }
  }
 }
 if(b)bad.push({key,T,P,shadow:sh,total,b,now});
 out.push([key,b,total]);
}
if(out.length!==23||bad.length||out.reduce((q,[,b,c])=>q+c,0)!==63761)throw "peeling residual"; console.log("support-seven states",63761);

}
{
const S=load("rank4-tau2_remaining"), pc=x=>x?1+pc(x&(x-1)):0;
const sub=(a,b)=>(a&b)===a,r=n=>Array.from({length:n},(_,i)=>i),regular=[];
for(let [k,T]of S.filter(([k])=>k.startsWith("6/"))){
 let g=T.reduce((u,t)=>u|t,0),C=r(g+1).filter(A=>sub(A,g)&&T.every(t=>A&t)),P=C.filter(p=>pc(p)===2),sh=P.filter(p=>T.some(t=>sub(p,t)));
 if(sh.some(p=>P.every(q=>p&q)))continue;
 regular.push(k);
 if(P.length===2&&!(P[0]&P[1])){
  const p=3,q=36, a=1,b=2,c=4,de=24;
  if(!P.includes(p)||!P.includes(q)||!sh.includes(p))throw "unexpected support-six pair mask";
  if(C.some(t=>pc(t)===3&&!(t&p)&&!sub(q,t)&&t!==(c|de)))throw "bad P avoidance singleton";
  if(C.some(t=>pc(t)===3&&!(t&q)&&!sub(p,t)&&t!==(a|de)&&t!==(b|de)))throw "bad Q avoidance singleton";
 }
}
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const expect=["6/11.21.38.56","6/11.21.44.50.56","6/21.26.38.41.52.56","6/13.22.42.49.52.56","6/13.22.42.44.49.52.56","6/11.21.38.44.50.56","6/25.42.52","6/25.42.52.56"];
if(!eq(regular.sort(),expect.sort()))throw "unexpected residual support-six bases";
const typ=S.filter(([k])=>k.startsWith("8/")||k.startsWith("9/"));
if(typ.length!==3||!typ.some(([k,T])=>eq(T,[14,25,41,67,131])))throw "wrong eight/nine support count";
for(let [key,T] of typ){
 if(eq(T,[14,25,41,67,131]))continue;
 const g=T.reduce((u,t)=>u|t,0);
 if(!r(g+1).some(C=>{
   if(!sub(C,g)||pc(C)!==3||T.some(t=>pc(t&C)<2))return false;
   const pairs=r(C+1).filter(P=>sub(P,C)&&pc(P)===2);
   const leaf=pairs.map(P=>T.filter(t=>sub(P,t)).reduce((u,t)=>u|(t&~C),0));
   return leaf.every(L=>pc(L)===2)&&pc(leaf.reduce((u,L)=>u|L,0))>=5;
 }))throw "wrong large leaf union";
}
console.log("support 5–10 covered by structural filters and finite checks");
}
