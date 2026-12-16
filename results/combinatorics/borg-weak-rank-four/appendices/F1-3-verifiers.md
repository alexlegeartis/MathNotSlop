# Appendix F.1–3. Exact verifiers for Appendices A–C

Copy each fenced block to its own file and run with Node.js. The scripts use no packages. A thrown exception indicates failure. Success summaries are given below; where a script is silent its final assertions are the check.

### F.1. Occupied-facet counts, mixed-bridge bound, and short cover counts

```javascript
const range=n=>Array.from({length:n},(_,i)=>i),pc=x=>x?1+pc(x&(x-1)):0;
function choose(n,k){if(k<0||k>n)return 0;let z=1;for(let i=1;i<=k;i++){z=z*(n+1-i)/i;}return z;}
function comb(V,k){if(!k)return [[]];if(k>V.length)return [];return V.flatMap((v,i)=>comb(V.slice(i+1),k-1).map(r=>[v,...r]));}
const bit=v=>1<<v, mask=V=>V.reduce((z,v)=>z|bit(v),0), lab=x=>range(16).filter(v=>x&bit(v));
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function host(F,k){return [...new Set(F.flatMap(W=>comb(lab(W),k).map(mask)))];}
function score(F,x,Y){
 const R=host(F,4).filter(A=>((A&x)&&(A&Y))||(A&Y)===Y);
 if(!R.length||R.reduce((a,A)=>a&A))return 0;
 return R.length;
}
function best(F){
 let V=F.reduce((a,b)=>a|b,0),H=host(F,4),b=0;
 for(let k of [2,3,4])for(let Y of host(F,k))for(let i of lab(V^Y)){
   let x=bit(i),r=0,s=V;
   for(let A of H)if(((A&x)&&(A&Y))||(A&Y)===Y){r++;s&=A}
   if(r&&!s)b=Math.max(b,r);
 }
 return b;
}
function two(a,b,s){
 const t=Math.min(4,s-1);
 return 1+choose(a-1,3)-choose(a-5,3)
         +choose(b-1,3)-choose(b-t-1,3)-choose(s-1,3)+choose(s-t-1,3);
}
for(let b of [8,9])for(let s=2;s<b;s++)if(two(9,b,s)<64)throw "9-facet gap";
let n9=[];for(let k=2;k<=9;k++){let V=511,F=range(k).map(i=>V^bit(i)); n9.push(best(F));}
if(!eq(n9,[49,53,53,53,53,53,53,53]))throw "wrong 9-support scores";
const core=mask(range(6)), P=[64,128,256,512], ten=1023, x=1,Y=30;
const om=[[0,1],[2,3]], cross=[[0,2],[0,3],[1,2],[1,3]];
for(let m=0;m<16;m++){
 const E=[...om,...cross.filter((_,i)=>m>>i&1)],F=E.map(([a,b])=>ten^(P[a]|P[b]));
 if(score(F,x,Y)!==51+4*E.length)throw "common-six count";
}
const star7=127,sp=[bit(7),bit(8),bit(9)],S7=sp.map(p=>star7|p);
if(score(S7,x,Y)!==63)throw "common-seven count";
for(let n of [11,12])for(let t=0;t<=3;t++){
 const c=n-6+t;if(c<5||c>7)continue;
 if(1+102-((3-t)*10+t*20)+choose(c-1,3)<73)throw "three-facet support bound";
}
let types=[0,0],lows=[500,500];
for(let q of comb(comb(range(6),2).map(mask),3)){
 let t=0;for(let [a,b]of comb(q,2))if(a&b)t++;
 if(t>=2)continue;const F=q.map(a=>1023^a),v=best(F);
 if(v<67)throw "two overlap-six pairs not settled";
 types[t]++;lows[t]=Math.min(lows[t],v);
}
const high7=[255,127|256];
const V=1|128|mask([9,10,11,12,13,14]);
if(score([...high7,V],1,128|2|4|8)!==62)throw "mixed bridge count";
const side9=high7.concat([V]), bridgeBest=best(side9);
if(bridgeBest<62)throw "mixed K not feasible";
console.log({n9,types,lows,bridgeBest});
let mx29=0,mx27=0;
for(let a=0;a<=12;a++)for(let b=0;b<=12;b++)for(let c=0;c<=12;c++){
 const A=[a,b,c],nz=A.filter(Boolean).length;if(!nz)continue;
 let B=A.map((_,i)=>Math.min(12,...A.filter((t,j)=>j!==i&&t>0).map(t=>Math.max(0,9-t))));
 for(let u=0;u<=B[0];u++)for(let v=0;v<=B[1];v++)for(let w=0;w<=B[2];w++){
  const nzB=[u,v,w].filter(Boolean).length;if(!nzB)continue;
  let sm=a+b+c+u+v+w;mx29=Math.max(mx29,sm);if(nz>=2&&nzB>=2)mx27=Math.max(mx27,sm);
 }
}
if(mx29!==29||mx27!==27)throw "singleton exclusive width";
let xmax=0;
for(let same of [0,1])for(let d=0;d<=9;d++)for(let a=1;a<=9;a++)for(let b=1;b<=9;b++)for(let p=0;p<=9;p++)for(let q=0;q<=9;q++){
 if(d&&(p+q))continue;
 if(!same&&a+b>7)continue;
 if(q&&a+q>7||p&&b+p>7)continue;
 let C=d?2:same?6:3;xmax=Math.max(xmax,32+C+d+a+b+p+q);
}
if(xmax!==61)throw "X=2 count";
let ymin=0;
for(let d=1;d<=9;d++)for(let m=0;m<=12;m++){
 let doubled=d===9?0:d>=7?3:12;
 ymin=Math.max(ymin,2+d+m+29+doubled);
}
if(ymin!==61)throw "X=3 ordinary count";
console.log({mx29,mx27,xmax,ymin});
// Independent check of the three-cover small graph lemma.
let Cmax=[0,0,0],states=[0,0,0];
for(let chosen of range(8)){
 let E=[],D=[0,0,0];
 for(let [i,[a,b]] of [[0,1],[0,2],[1,2]].entries())if(chosen>>i&1){E.push(bit(a)|bit(b));D[a]++;D[b]++;}
 function dfs(t,n){
  if(t===8){
   if(E.length<7)return;
   const Id=E.length-7;let ct=0,invalid=false;
   for(let a=0;a<1<<(n+3);a++){let k=pc(a);if((k===2||k===3)&&E.every(e=>e&a)){if(k===2){invalid=true;break;}ct++;}}
   if(!invalid){states[Id]++;Cmax[Id]=Math.max(Cmax[Id],ct);}
   return;
  }
  dfs(t+1,n);
  for(let i=0;i<3;i++)if((t>>i&1)&&D[i]>=3)return;
  for(let i=0;i<3;i++)if(t>>i&1){D[i]++;E.push(bit(i)|bit(n+3));}
  dfs(t,n+1);
  for(let i=0;i<3;i++)if(t>>i&1){D[i]--;E.pop();}
 }
 dfs(1,0);
}
if(!eq(Cmax,[3,2,2])||!eq(states,[231,135,39]))throw "3-cover graph verifier";
console.log({Cmax,states});
```

Expected: high-overlap bridge 62 versus possible competitor at most 61; cross-link exclusive count maxima 29 and 27; exact three-cover counts [3,2,2] at graph sizes 7,8,9.

### F.2. Number of three-covers for maximum degree three

```javascript
const ans=Array(10).fill(0), nn=Array(10).fill(0), ex={};
let nStates=0;
const base=[[0,1],[0,2],[1,2]];
for(let b=0;b<8;b++){
  const E=base.filter((_,i)=>b>>i&1);
  const evalG=()=>{
    nStates++;
    if(E.length<4||E.length>9)return;
    const V=Array.from(new Set(E.flat())).sort((a,b)=>a-b);
    const masks=E.map(([u,v])=>(1<<u)|(1<<v));
    const hits=(M)=>masks.every(e=>e&M);
    for(let j=0;j<V.length;j++)for(let k=j+1;k<V.length;k++)
      if(hits((1<<V[j])|(1<<V[k])))return;
    let covers=0;
    for(let i=0;i<V.length;i++)for(let j=i+1;j<V.length;j++)for(let k=j+1;k<V.length;k++)
      if(hits((1<<V[i])|(1<<V[j])|(1<<V[k])))covers++;
    if(covers>ans[E.length]) {ans[E.length]=covers; ex[E.length]=E.map(e=>e.slice());}
    nn[E.length]++;
  };
  const d=[0,0,0];for(let [u,v] of E){d[u]++;d[v]++;}
  const go=(mask,nb)=>{
    if(mask==8){evalG();return}
    const S=[0,1,2].filter(i=>mask>>i&1);
    const z=Math.min(...S.map(i=>3-d[i]));
    for(let q=0;q<=z;q++){
      go(mask+1,nb+q);
      if(q<z)for(let i of S){E.push([i,nb+q]);d[i]++;}
    }
    E.splice(E.length-z*S.length);
    for(let i of S)d[i]-=z;
  };
  go(1,3);
}
const table=ans.slice(4), expected=[6,5,4,3,2,2];
if(JSON.stringify(table)!==JSON.stringify(expected))throw Error(JSON.stringify(table));
console.log({nStates,nn:nn.slice(4),table,ex});
```

Every graph selects one labelled minimum three-cover (0,1,2). The graph is represented by its internal core edges and by the multiplicities of its seven possible nonempty outside neighborhoods. Degree three makes enumeration finite; isolated points do not occur in minimum covers. Expected: 1,066 unfiltered states; the maxima on 4,…,9 edges are [6,5,4,3,2,2].

### F.3a. Pair-wedge sanity check and the common-pair branch

```javascript
const mod=65537, par=[1,2,3,4,5,7,11,13,17,19,23,29], V=par.map(t=>[1,t,t*t%mod,t*t*t%mod]);
function rem(x){x%=mod;return x<0?x+mod:x;}
function pow(x,L){let d=1;while(L){if(L&1)d=d*x%mod;L>>=1;x=x*x%mod;}return d;}
const W=V.map(x=>V.map(y=>[0,1,2].flatMap(i=>[0,1,2,3].slice(i+1).map(j=>rem(x[i]*y[j]-x[j]*y[i])))));
function rank(A){
 let rows=A.map(x=>[...x]),r=0;
 for(let i=0;i<6;i++){
  let j=rows.findIndex((v,k)=>k>=r&&v[i]!==0);if(j<0)continue;
  [rows[r],rows[j]]=[rows[j],rows[r]];
  let iv=pow(rows[r][i],mod-2);
  for(let k=r+1;k<rows.length;k++){let a=rows[k][i]*iv%mod;for(let l=i;l<6;l++)rows[k][l]=rem(rows[k][l]-a*rows[r][l]);}
  r++;
 }
 return r
}
let E=[],deg=Array(12).fill(0),cnt={},bad=[];
function dfs(n,left){
 if(left===0){cnt[E.length]=(cnt[E.length]??0)+1;if(rank(E.map(([a,b])=>W[a][b]))<E.length)bad.push(E.map(x=>[...x]));return;}
 for(let a=0;a<=n;a++){
  if(deg[a]>=3)continue;
  let upper=n+(a===n?1:0);
  for(let b=a+1;b<=upper;b++){
    if(deg[b]>=3 || E.some(([c,d])=>a===c&&b===d))continue;
    deg[a]++;deg[b]++;E.push([a,b]);
    dfs(Math.max(n,b+1),left-1);
    deg[a]--;deg[b]--;E.pop();
  }
 }
}
for(let n=1;n<=5;n++)dfs(0,n);
if(bad.length) throw Error('rank obstruction');
if([1,2,3,4,5].some((n,i)=>cnt[n]!==[1,3,19,183,2385][i]))throw Error('wrong graph counts');
console.log('generic exterior ranks verified');


const pop=x=>x?1+pop(x&(x-1)):0;
const best=[];
function makeG(){
 let M=[[],[[0,1]],[[0,2]],[[1,2]],[[0,1],[0,2]],[[0,1],[1,2]],[[0,2],[1,2]],[[0,1],[0,2],[1,2]]];
 let out=new Map(), cnt={}; 
 for(const A of M){
  let d=[0,0,0];for(let [i,j] of A){d[i]++;d[j]++;}
  let be=A.map(([i,j])=>1<<i|1<<j),cc=[];
  function go(t,n,deg){
   if(t==8){
    if(be.length<7)return;
    let nV=n+3,N=1<<nV
    let C3=[],C2=[];for(let p=1;p<N;p++){let k=pop(p);if((k===2||k===3)&&be.every(e=>e&p))(k===2?C2:C3).push(p)}
    if(C2.length)return;
    let key=be.join(',');
    if(out.has(key))return;out.set(key,1);
    cnt[be.length]=(cnt[be.length]??0)+1;
    let max=0,opt;
    // A,B nonempty cross-intersecting subfamilies of the 3-covers.
    if(C3.length>20)throw Error("too much");
    for(let z=1;z<1<<C3.length;z++){
     let tr=C3.filter((_,j)=>z>>j&1),opp=C3.filter(C=>tr.every(T=>T&C));
     if(opp.length&&tr.length+opp.length>max){max=tr.length+opp.length;opt=[tr,opp]}
    }
    let b=best[be.length];
    if(!b||max>b.max)best[be.length]={nV,C3:[...C3],G:[...be],max,opt};
    return
   }
   go(t+1,n,deg);
   let v=deg.map((x,j)=>x+((t>>j)&1));
   if(v.some(x=>x>3))return;
   let q=[];for(let j=0;j<3;j++)if(t>>j&1)q.push(1<<j|1<<(n+3));
   be.push(...q);go(t,n+1,v);be.length-=q.length;
  }
  go(1,0,d)
 }
 return {best,cnt}
}
const result = makeG();
for(let n=7;n<=9;n++){if(result.cnt[n]!==[231,135,39][n-7]||result.best[n].max!==[6,2,2][n-7])throw Error('wrong cover counts');}
console.log('three-cover cross-intersection bounds verified');
```

The first check is redundant with the elementary small-graph wedge proof; after the degree and cross-cover filter the largest sums of two cross-intersecting three-cover slices are 6,2,2 for graph sizes 7,8,9.

### F.3b. Cube peeling in the three-disjoint-edge case

```javascript
const pc=x=>{let n=0;while(x){x&=x-1;n++}return n};
const E=[];for(let v=0;v<8;v++)for(let q=0;q<3;q++){const u=v^(1<<q);if(v<u)E.push([v,u])}
const Hs=[];for(let h=0;h<256;h++)if(!Array.from({length:4},(_,v)=>(h>>v&1)&&(h>>(7^v)&1)).some(Boolean))Hs.push(h);
const peel=(H,occ,D)=>{let q;do{q=-1;for(let v=0;v<8;v++)if(H>>v&1){let n=0;for(let i=0;i<12;i++)if(!(occ>>i&1)){const[a,b]=E[i];if((a===v&&!(H>>b&1))||(b===v&&!(H>>a&1)))n++}
if(n>=((D>>v&1)?2:1)){q=v;break}}
if(q>=0)H^=1<<q}while(q>=0);return H}
const fixed=h=>Array.from({length:3},(_,b)=>b).filter(b=>{let s=0;for(let v=0;v<8;v++)if(h>>v&1)s|=1<<(v>>b&1);return s===1||s===2})
let a=0,ab=0,b=0,bb=0;
for(const h of Hs){
for(let d=h;d;d=(d-1)&h){a++;const p=peel(h,0,d);if(p){ab++;if(p!==h||d!==h||pc(h)!==4||fixed(h).length!==1)throw["case3",h,d,p]}}
for(let occ=0;occ<4096;occ++){
 if(Array.from({length:8},(_,v)=>v).some(v=>(h>>v&1)&&E.reduce((n,[s,t],i)=>n+((occ>>i&1)&&[s,t].includes(v)?1:0),0)>1))continue;
 b++;const p=peel(h,occ,0);if(p){bb++;if(p!==h||pc(h)!==4||fixed(h).length!==1)throw["case2shape",h,occ,p];for(let i=0;i<12;i++){const[u,v]=E[i];const uu=h>>u&1,vv=h>>v&1;if(uu!==vv&&!(occ>>i&1))throw["case2exit",h,occ,p];if(uu&&vv&&(occ>>i&1))throw["case2inner",h,occ,p]}}
}}
if (Hs.length!==81 || a!==544 || ab!==6 || b!==77888 || bb!==96) throw 'bad totals';
```

Expected: 81 antipodal-free masks, 544 all-free defect demand states with 6 square failures, and 77,888 one-demand occupancy states with 96 square failures. The square obstructions are resolved algebraically in Appendix C.

### F.3c. Distinct-anchor arithmetic for two disjoint edges

```javascript
const maxWithTriple=Array(13).fill(-1);
const maxWithAllCoreOnly=Array(13).fill(-1);
const maxWithPairOnly=Array(13).fill(-1);
let cases=0,over=0;
function tuples(ranges, cb, a=[]){
  if(a.length===ranges.length){ cb(a); return; }
  const [u,v]=ranges[a.length];
  for(let i=u;i<=v;i++)tuples(ranges,cb,[...a,i]);
}
const S=(a)=>a.reduce((t,x)=>t+x,0);
const weight=(m,s)=>s>0 ? [0,5,3,3][s] : m===1 ? 7 : m===2 ? 5 : 4;
tuples(Array(4).fill([0,4]),(g)=>{
  if(g[0]+g[3]>6||g[1]+g[2]>6)return;
  const b=S(g);
  const ranges=[[0,1],[2,3],[0,2],[1,3]].map(([i,j])=>[Math.max(g[i],g[j]),g[i]+g[j]]);
  tuples(ranges,(m)=>{
    const sRanges=m.map(x=>[x===0?1:0,3]);
    if(m.every(x=>x>0)) {
      const Q=S(m.map(i=>weight(i,0)));
      const A=10+b+Q+1;
      const P=10+b+Q+(b===12?6:8);
      maxWithAllCoreOnly[b]=Math.max(maxWithAllCoreOnly[b],A);
      maxWithPairOnly[b]=Math.max(maxWithPairOnly[b],P);
      if(A>49)throw Error("All-core bound");
      if(P>49){
        if(P!==50||b!==4||m.some(k=>k!==1)||g.some(k=>k!==1))throw Error("Pair-only bound");
        over++;
      }
    }
    tuples(sRanges,(s)=>{
      if(S(s)===0)return;
      cases++;
      const T=10+b+S(m.map((k,i)=>weight(k,s[i])))+4+1;
      if(T>49)throw Error("Triple bound");
      maxWithTriple[b]=Math.max(maxWithTriple[b],T);
    });
  });
});
console.log({cases,over,maxWithTriple,maxWithAllCoreOnly,maxWithPairOnly});
```

Expected: 2,708,328 relaxed states with a positive three-core multiplicity (largest bound 47), and exactly one pure-pair count of 50. That state requires the same exterior pair in all four exact transversal graphs and is resolved by anchor overlap. This number counts relaxed states, not graph isomorphism classes.
