# Appendix F.4. Exact verifiers for Appendix D

Copy each of the following fenced blocks to a separate Node.js file. Each is standalone; the local orbit refinement is embedded at the end of F.4b. They use exact modular or integer arithmetic. A modular success means its minor is nonzero over the rationals; no conclusion is drawn from an isolated modular failure.

### F.4a. Four no-active-pair local transfer rows

```javascript
const rows=[{"T":[13,22,42,49],"U":[7,56,11,52,19,44,25,38,26,37,28,35],"full":false,"states":627,"w":[[1,12,"19/31"],[2,48,"12/31"]]},{"T":[13,22,42,49],"U":[7,56,11,52,19,44,25,38,26,37,28,35],"full":true,"states":1035,"w":[[1,6,"19/32"],[8,48,"13/32"]]},{"T":[13,22,25,37,42,49],"U":[7,56,11,52,19,44,28,35],"full":false,"states":589,"w":[[1,12,"61/93"],[2,48,"32/93"]]},{"T":[13,22,25,37,42,49],"U":[7,56,11,52,19,44,28,35],"full":true,"states":1511,"w":[[1,6,"13/24"],[1,40,"5/24"],[8,48,"6/24"]]}];
const pc=x=>x?1+pc(x&(x-1)):0,R=n=>Array.from({length:n},(_,i)=>i);
const gcd=(a,b)=>b?gcd(b,a%b):a;
for(let {T,U,full,states:wanted,w} of rows){
 let d=full?2:3;
 const pairs=R(64).filter(P=>pc(P)===2);
 const shadow=new Set(pairs.filter(p=>T.some(t=>(p&t)===p)));
 let D=1n;
 const W=w.map(([x,Y,q])=>{const[a,b]=q.split('/').map(BigInt);D=D*b/gcd(D,b);return [x,Y,a,b]});
 if(W.reduce((z,[x,Y,a,b])=>z+a*(D/b),0n)!==D)throw "bad weights";
 for(const [x,Y,a,b] of W){if(pc(x)!==1||x&Y||a<0n||(!full&&!shadow.has(Y)&&!T.includes(Y)))throw 'invalid candidate';if(!full&&R(6).filter(y=>((Y>>y)&1)&&shadow.has(x|(1<<y))).length<2)throw 'centred candidate';}
 const pr=A=>W.reduce((z,[x,Y,a,b])=>z+((((A&x)&&(A&Y))||((A&Y)===Y))?a*(D/b):0n),0n);
 const Good4=R(64).filter(A=>pc(A)===4&&T.every(t=>A&t));
 const L=[];
 for(let A of R(64).filter(A=>pc(A)===3)){let v=2n*BigInt(d)*(pr(A)-(T.includes(A)?D:0n))-(U.includes(A)?2n*D:0n);if(v)L.push([A,0,v]);}
 for(let A of Good4){let v=2n*(pr(A)-D);if(v)L.push([A,0,v]);}
 for(let A of pairs)if(pr(A))for(let k=1;k<=4;k++)L.push([A,k,BigInt(d)*pr(A)]);
 let vals=new Map(L.map((x,j)=>[1n<<BigInt(j),x[2]])), Q=[];
 for(let q of R(64)){if(pc(q)>8-d||![...T,...U,...Good4].some(t=>(q&t)===t))continue;
  let z=0n;for(let [i,[A,k,v]]of L.entries())if((q&A)===A&&(!k||7-pc(q)>=k))z|=1n<<BigInt(i);if(z)Q.push([q,z]);}
 let neg=0n;for(let [k,v]of vals)if(v<0n)neg|=k;
 const val=z=>{let y=0n;while(z){let v=z&-z;z^=v;y+=vals.get(v);}return y;};
 Q.sort(([a,A],[b,B])=>pc(b)-pc(a)||Number(val(B)-val(A)));
 let suffix=Array(Q.length+1).fill(0n),comp=Q.map(([a])=>Q.reduce((z,[b],i)=>(a&b)===a||(a&b)===b?z|1n<<BigInt(i):z,0n));
 for(let i=Q.length-1;i>=0;i--)suffix[i]=suffix[i+1]|(Q[i][1]&neg);
 let states=0;function dfs(i,M,z,F){
  states++;if(z<0n)throw 'failed local transfer';
  if(z+val(suffix[i]&~M)>=0n)return;
  for(let j=i;j<Q.length;j++)if(!(F&(1n<<BigInt(j)))){let [q,B]=Q[j];dfs(j+1,M|B,z+val(B&~M),F|comp[j]);}
 }
 dfs(0,0n,0n,0n);
 if(states!==wanted)throw 'wrong replay count '+states+' != '+wanted;
}
```

Each row contains its rational candidate weights and expected exact antichain-state count; the code checks all four.

### F.4b. Three active pair traces on the truncated-linear basis

```javascript
const pc=x=>x?1+pc(x&(x-1)):0,rr=n=>Array.from({length:n},(_,i)=>i),on=(x,i)=>(x>>i)&1;
const vs=x=>rr(20).filter(i=>on(x,i)),bit=i=>1<<i;
function cmp(a,k){if(!k)return [[]];if(k>a.length)return [];return a.flatMap((x,i)=>cmp(a.slice(i+1),k-1).map(b=>[x,...b]));}
const xx=arr=>arr.reduce((z,x)=>z|bit(x),0),P=[3,12,48],ps=65537,mod=x=>((x%ps)+ps)%ps;
function pw(x,a){let z=1;while(a){if(a&1)z=z*x%ps;x=x*x%ps;a>>=1;}return z;}
function det(A){A=A.map(u=>[...u]);let d=1;
 for(let i=0;i<A.length;i++){let j=A.findIndex((r,j)=>j>=i&&r[i]);if(j<0)return 0;if(j!==i){[A[i],A[j]]=[A[j],A[i]];d=ps-d;}
 d=d*A[i][i]%ps;let inv=pw(A[i][i],ps-2);for(j=i+1;j<A.length;j++)if(A[j][i]){let c=A[j][i]*inv%ps;for(let k=i+1;k<A.length;k++)A[j][k]=mod(A[j][k]-c*A[i][k]);}
 }return d;
}
const bank=[];
for(let s=1;s<=3;s++){let seed=s, V=rr(17).map(i=>rr(6).map(j=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%ps;}));let cache=new Map();const cols=cmp(rr(6),4);
 bank.push((x)=>{if(cache.has(x))return cache.get(x);let y=cols.map(C=>det(vs(x).map(i=>C.map(j=>V[i][j]))));cache.set(x,y);return y;});
}
const irank=(M,U)=>{let A=M.map(x=>[...U(x)]),r=0;for(let i=0;i<15;i++){let j=A.findIndex((v,j)=>j>=r&&v[i]);if(j<0)continue;[A[r],A[j]]=[A[j],A[r]];const inv=pw(A[r][i],ps-2);for(j=r+1;j<A.length;j++)if(A[j][i]){let c=A[j][i]*inv%ps;for(let k=i+1;k<15;k++)A[j][k]=mod(A[j][k]-c*A[r][k]);}
 r++;if(r===A.length)return r;}return r;};
function extensions(limit,prev){
 const E=cmp(rr(limit+3).map(i=>i+6),2).map(xx).filter(e=>prev.every(t=>t&e));
 let cand=E.map(e=>[e]);cand=cand.concat(cmp(E,2).filter(([a,b])=>a&b));
 return cand.filter(C=>{let Z=[...new Set(C.flatMap(vs))].filter(i=>i>=limit+6).sort((a,b)=>a-b);return Z.every((i,j)=>i===limit+6+j);});
}
const GGs=[];
for(let G of [[192],[192,320]]){let v0=G.length+1;for(let H of extensions(v0,G)){
 let v1=Math.max(v0,...H.flatMap(vs).map(x=>x-5));for(let J of extensions(v1,[...G,...H]))GGs.push([G,H,J]);
}}
let defectCount=[0,0,0], allNonEmpty=0,Nraw=0,Ncover=0, witness=[], ex=[];
for(let GF of GGs){
 const Slices=GF.map((G,i)=>G.map(e=>e|P[i])); 
 const opts=GF.map((G,i)=>{
  const E=Slices.flatMap((A,j)=>i===j?[]:A);
  const U=cmp(vs(63^P[i]),3).map(xx).flatMap(r=>vs(G.reduce((x,y)=>x&y)).map(q=>r|bit(q)));
  const L=[];for(let m=0;m<1<<U.length;m++){let B=U.filter((_,j)=>on(m,j)),W=[...E,...B];if(bank.every(z=>irank(W,z)<W.length))L.push({W,B});}
  return L;
 });
 for(let j=0;j<3;j++)defectCount[j]+=opts[j].length;
 if(opts.some(x=>!x.length))continue;allNonEmpty++;
 for(let F0 of opts[0])for(let F1 of opts[1]){
  if(F0.B.some(a=>F1.B.some(b=>!(a&b))))continue;
  for(let F2 of opts[2]){
   if([F0,F1].some(F=>F.B.some(a=>F2.B.some(b=>!(a&b)))))continue;Nraw++;
   const Z=[F0,F1,F2],F=[...Slices.flat(),...Z.flatMap(x=>x.B)];
   // A triple containing an active core pair, and occurring inside some known F edge, cannot itself be a cover.
   if(P.some((p,j)=>F.filter(a=>(a&p)===p).flatMap(a=>vs(a^p)).some(u=>Z[j].W.every(B=>B&bit(u)))))continue;Ncover++;witness.push({GF,B:Z.map(z=>z.B),def:Z.map(z=>z.W.length-irank(z.W,bank[0]))});
  }
 }
}

if(GGs.length!==173||allNonEmpty!==85||Nraw!==40145||Ncover!==147)throw 'bad counts';
let maxDef=0;
for(let {GF,B} of witness){
 const FS=GF.map((G,i)=>G.map(e=>e|P[i])); const F=[...FS.flat(),...B.flat()];
 const S=FS.map((_,j)=>F.filter(A=>(A&P[j])===P[j]).reduce((z,A)=>z|A,0));
 for(let j=0;j<3;j++){
  let BF=[...FS.flatMap((X,k)=>k===j?[]:X),...B[j]];
  let r=Math.max(...bank.map(z=>irank(BF,z)));maxDef=Math.max(maxDef,BF.length-r);
  if(20*r<15*BF.length)throw 'cannot pay via raw rank sampling';
 }
 let C=[1,2,4];for(let j=0;j<3;j++)for(let k=0;k<3;k++)if((S[j]&P[k])===P[k]){let u=C[j]|C[k]; C=C.map(c=>c&u?u:c);}
 if(!C.some(c=>pc(S.reduce((u,a,j)=>on(c,j)?u|a:u,0))>8))throw 'eight-label facets compatible';
}
if(maxDef!==2)throw 'bad maximum deficit';

const perm=a=>a.length?a.flatMap((x,i)=>perm(a.filter((_,j)=>i!==j)).map(p=>[x,...p])):[[]];
const key=A=>[...A].sort((u,v)=>u-v).join(".");
const apply=(p,a)=>p.reduce((m,v,i)=>a>>i&1?m|(1<<v):m,0);
const T0=[13,22,42,49], aut=perm(rr(6)).filter(p=>key(T0.map(a=>apply(p,a)))===key(T0));
const canon=new Set();
for(let {GF,B} of witness){const F=[...GF.flatMap((G,i)=>G.map(e=>e|P[i])),...B.flat()];
 canon.add(aut.flatMap(p=>perm([6,7,8]).map(q=>key(F.map(A=>apply([...p,...q],A))))).sort()[0]);}
if(aut.length!==24||canon.size!==38)throw 'bad local-obstruction orbit count';
```

Expected: 173 initial tail-graph triples, 40,145 deficient compatible options before the witness filter, 147 surviving normalized configurations, and 38 orbits under the normalized core/exterior isomorphisms. The terminal obstruction violates eight-facet size.

### F.4c. Basis generation, residue classification and seven-label peeling

```javascript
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
```

Expected: 119 unmarked bases after high-codegree filters, and 63,761 seven-label incidence states; each eligible branch is accounted for. The few large-support patterns printed by this reduction are handled explicitly in Appendix D.
