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
