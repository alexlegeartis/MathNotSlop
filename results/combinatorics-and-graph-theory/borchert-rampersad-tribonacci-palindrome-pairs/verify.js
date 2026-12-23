"use strict";
const tuple=(t,f)=>({t,f});
function minD(d) {
 let {t,f}=d,N=t.length,K=t[0].length;
 let c=f.map(o=>+!!o),old=-1;
 for(;;){let m=new Map(),a=[];
  for(let i=0;i<N;i++){let key=c[i];for(let j=0;j<K;j++)key+=","+c[t[i][j]];if(!m.has(key))m.set(key,m.size);a.push(m.get(key))}
  c=a;if(m.size===old)break;old=m.size;
 }
 let z=[],p=[];
 for(let i=0;i<N;i++)if(!z[c[i]]){z[c[i]]=Array.from(t[i],j=>c[j]);p[c[i]]=f[i]}
 return tuple(z,p);
}
function prod(n,inputs,f) {
 const K=1<<n, code=inputs.map(([d,which])=>Array.from({length:K},(_,i)=>which.reduce((s,j,b)=>s+(((i>>j)&1)<<b),0)));
 const states=[inputs.map(()=>0)],ids=new Map([[states[0].join(","),0]]),tt=[],ff=[];
 for(let i=0;i<states.length;i++) {
  const a=states[i];ff.push(+f(a.map((st,k)=>inputs[k][0].f[st])));
  const jj=[];
  for(let b=0;b<K;b++){const v=a.map((st,k)=>inputs[k][0].t[st][code[k][b]]),s=v.join(",");
   let j=ids.get(s);if(j===undefined){j=states.length;ids.set(s,j);states.push(v)}
   jj.push(j);
  }tt.push(jj);
 }
 return tuple(tt,ff);
}
function project(d,n,indices) {
 const K=1<<indices.length, map=Array.from({length:K},()=>[]);
 for(let i=0;i<1<<n;i++){const code=indices.reduce((s,j,b)=>s+(((i>>j)&1)<<b),0);map[code].push(i)}
 const init=[0],seen=new Set(init);
 for(let j=0;j<init.length;j++)for(const b of map[0]){const i=d.t[init[j]][b];if(!seen.has(i)){seen.add(i);init.push(i)}}
 init.sort((a,b)=>a-b);
 const states=[init], ids=new Map([[init.join(","),0]]),tt=[],ff=[];
 for(let i=0;i<states.length;i++){
  const a=states[i];ff.push(+a.some(x=>d.f[x]));
  const jj=[];
  for(let b=0;b<K;b++){
   let w=new Set();for(const q of a)for(const x of map[b])w.add(d.t[q][x]);
   const v=[...w].sort((a,b)=>a-b),s=v.join(",");
   let j=ids.get(s);if(j===undefined){j=states.length;ids.set(s,j);states.push(v)}
   jj.push(j);
  }tt.push(jj);
 }
 return tuple(tt,ff);
}
const cmp=tuple([[0,2,1,0],[1,1,1,1],[2,2,2,2]],[1,1,0]), 
valid3=tuple([[0,1],[0,2],[0,3],[3,3]],[1,1,1,0]),
one=tuple([[0,1],[2,2],[2,2]],[0,1,0]);
const product=(label,n,inputs,f)=>{const v=prod(n,inputs,f);const u=minD(v);console.log([label,v.t.length,u.t.length]);return u};
const exist=(label,d,n,which)=>{const v=project(d,n,which);const u=minD(v);console.log([label,v.t.length,u.t.length]);return u};
function run(d,...args){let q=0;for(let i=0;i<args[0].length;i++){const s=args.reduce((s,a,j)=>s+((+a[i])<<j),0);q=d.t[q][s]}return d.f[q]}

function independentAdder(B){
 const shifts=Array.from({length:8},(_,x)=>(x&1)+((x>>1)&1)-((x>>2)&1)),q=[[0,0,0]],ds=new Map([["0,0,0",0]]),t=[],f=[];
 for(let i=0;i<q.length;i++){
  const v=q[i];if(!v){t.push(Array(8).fill(i));f.push(0);continue}
  const [a,b,c]=v;f.push(+(a+2*b+4*c===0));let row=[];
  for(let d of shifts){const w=[d+c,a+c,b+c],u=w.some(x=>Math.abs(x)>B)?null:w,k=u?u.join(","):"x";
   let j=ds.get(k);if(j===undefined){j=q.length;q.push(u);ds.set(k,j)}row.push(j);
  }t.push(row);
 }
 console.log(["adder raw states",q.length]);return minD(tuple(t,f));
}
const intr=independentAdder(30);
const dA=product("valid add",3,[[intr,[0,1,2]],[valid3,[0]],[valid3,[1]],[valid3,[2]]],a=>a.every(Boolean));
const tr=tuple([[0,1],[0,2],[0,3],[3,3]],[0,1,2,3]);
const v=[valid3,[0]],v2=[valid3,[1]];
const Bx=product("rawBadLeftSum",4,[[cmp,[0,2]],[cmp,[2,3]],[dA,[2,3,1]],[tr,[2]],[tr,[3]],v,v2],([c,d,a,x,y,f,g])=>c&&d&&a&&x!==y&&f&&g);
const B=exist("badLeftSum",Bx,4,[0,1]);

const Id=product("succRel",3,[[dA,[0,2,1]],[one,[2]]],([a,b])=>a&&b);
const S=exist("succ",Id,3,[0,1]);
const C0=product("badPal4",4,[[dA,[0,1,2]],[S,[3,2]],[B,[0,3]]],([a,s,b])=>a&&s&&b);
const C=exist("badPal",C0,4,[0,1]);
const P=product("Pal",2,[[C,[0,1]],[cmp,[0,1]],v,v2],([c,a,f,g])=>!c&&a&&f&&g);


const PP0=product("PP3",3,[[P,[0,2]],[P,[2,1]]],([a,b])=>a&&b);
const PP=exist("PP",PP0,3,[0,1]);


const No0=product("NoPP3",3,[[dA,[0,1,2]],[PP,[0,2]]],([a,b])=>a&&!b);
const No=exist("NoPP",No0,3,[1]); 
const All=product("All",1,[[No,[0]],v],([a,b])=>!a&&b);

const expected=tuple([[0,1],[2,3],[4,3],[3,3],[3,3]],[1,1,1,0,1]);
const Check=product("symmetric difference",1,[[All,[0]],[expected,[0]]],([a,b])=>a!==b);
if(Check.f.some(Boolean))throw Error("nonempty symmetric difference");
console.log(JSON.stringify(All));
console.log("PASS: exactly 0*, 0*1, 0*10, 0*100");

