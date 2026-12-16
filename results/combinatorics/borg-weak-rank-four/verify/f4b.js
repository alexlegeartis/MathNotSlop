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
