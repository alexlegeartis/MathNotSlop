
const trim=a=>{while(a.length&&a.at(-1)===0n)a.pop();return a}, Z=[], I=[1n], T=[0n,1n];
const add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n)));
const mul=(a,b)=>{if(!a.length||!b.length)return [];let c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return trim(c)};
const sc=(a,k)=>trim(a.map(x=>k*x)); const sub=(a,b)=>add(a,sc(b,-1n)); const sq=a=>mul(a,a);
const plus=(a,b)=>a.map((v,i)=>add(v,b[i]));const minus=(a,b)=>a.map((v,i)=>sub(v,b[i]));const scale=(a,k)=>a.map(v=>mul(v,k));const J=([x,y])=>[sc(y,-1n),x];
const p2=sq(T),p3=mul(p2,T),p6=sq(p3), A=add(I,p2), B=add(I,p6), D0=mul(A,B);
const U=scale([sub(I,p2),sc(T,2n)],B), V=[U[0],sc(U[1],-1n)];
const W=plus(scale([sub(I,p2),sc(T,-2n)],sub(I,p6)),scale(J([sub(I,p2),sc(T,-2n)]),sc(p3,2n)));
const O=[Z,Z],P1=[D0,D0],P2=minus(P1,J(U)),P3=plus(P2,V),P4=minus(P3,J(W));
const N=add(sq(P4[0]),sq(P4[1])), S=add(N,sq(D0)), E=sub(sc(mul(N,sq(D0)),8n),sq(S)), Den=sc(mul(N,D0),4n);
const pair=x=>[mul(x,sc(N,4n)),Z], L=x=>x.map(pair);
const jp=J(P4), Q=P4.map((x,j)=>[sc(mul(S,x),2n),sc(jp[j],-2n)]);
const qa=(x,y)=>[add(x[0],y[0]),add(x[1],y[1])], qs=(x,k)=>x.map(v=>sc(v,k)), qsub=(x,y)=>qa(x,qs(y,-1n));
const VecAdd=(x,y)=>x.map((v,i)=>qa(v,y[i])), Vs=(x,k)=>x.map(v=>qs(v,k)), VecSub=(x,y)=>x.map((v,i)=>qsub(v,y[i])), JQ=([x,y])=>[qs(y,-1n),x];
const TT=VecSub(L(P4),Q), SS=Vs(VecAdd(Q,JQ(Q)),1n).map(v=>v.map(p=>p.map(c=>{if(c%2n)throw Error("div") ;return c/2n})));
const tile=(p,u,v)=>[p,VecAdd(p,u),VecAdd(VecAdd(p,u),v),VecAdd(p,v)];
const TT0=tile(L(O),[[Den,Z],[Z,Z]],[[Z,Z],[Den,Z]]);
const tiles=[TT0,tile(L(P1),L(U),Vs(JQ(L(U)),-1n)),tile(L(P2),L(V),Vs(JQ(L(V)),-1n)),tile(L(P3),L(W),Vs(JQ(L(W)),-1n)),tile(L(P4),Vs(TT,-1n),Vs(JQ(TT),-1n)),tile(L(O),SS,Vs(JQ(SS),-1n))];
const vvMul=(a,b)=>[add(mul(a[0],b[0]),mul(mul(a[1],b[1]),E)),add(mul(a[0],b[1]),mul(a[1],b[0]))];
const dot=(a,b)=>qa(vvMul(a[0],b[0]),vvMul(a[1],b[1]));const cross=(a,b)=>dot(JQ(a),b);
const axis=(i,k)=>VecSub(tiles[i][k+1],tiles[i][k]);
const polys=[]; const pl=new Map();const getIdx=a=>{const key=a.join(",");if(!pl.has(key)){pl.set(key,polys.length);polys.push(a)}return pl.get(key)};
const index=([a,b])=>[getIdx(a),getIdx(b),getIdx(sub(sq(a),mul(E,sq(b))))];
const et=getIdx(E);
const hingeIndices=[[0,1,2,0],[1,2,3,0],[2,3,1,0],[3,4,3,0],[4,5,1,2],[0,5,0,0]];
// a side can contain another vertex of its own tile. Non-hinge vertices of one of the two opposite tiles all strictly separate.
const pairs=[];
for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){
 const h=hingeIndices.find(h=>h[0]===i&&h[1]===j);
 const opts=[];
 for(const a of [-1,i,j])for(let k=0;k<2;k++)for(let sign of [1n,-1n]){
  const n=Vs(axis(a<0?0:a,k),sign), diffs=[];
  for(let p=0;p<4;p++)for(let q=0;q<4;q++){
   diffs.push(index(dot(n,VecSub(tiles[j][q],tiles[i][p]))));
  }
  opts.push({a,k,sign,diffs});
 }
 pairs.push({i,j,h,opts});
}
const H=[L(O),L(P1),L(P2),L(P3),L(P4),Q],convex=[];
for(let i=0;i<6;i++)convex.push(index(qs(cross(VecSub(H[(i+1)%6],H[i]),VecSub(H[(i+2)%6],H[(i+1)%6])),-1n)));
const fact=[1n], maxDeg=Math.max(...polys.map(p=>p.length-1));
for(let d=1;d<=maxDeg;d++)fact.push(fact[d-1]*BigInt(d));
const bin=(n,k)=>fact[n]/(fact[k]*fact[n-k]);
const toBern=a=>{const d=a.length-1;if(d<0)return [0n];return Array.from({length:d+1},(_,i)=>{let b=0n;for(let j=0;j<=i;j++)b+=a[j]*5n**BigInt(j)*12n**BigInt(d-j)*bin(i,j)*(fact[j]*fact[d-j]);return b})};
const divBern=a=>{const d=a.length-1,left=[a[0]<<BigInt(d)],right=[a[d]<<BigInt(d)];let b=a;for(let p=1;p<=d;p++){b=b.slice(1).map((v,i)=>v+b[i]);left.push(b[0]<<BigInt(d-p));right.push(b.at(-1)<<BigInt(d-p));}return [left,right.reverse()]};
const getC=(a,p)=>{let c=a; for(const q of p)c=divBern(c)[q];return c};
const init=polys.map(toBern);
const sign=(a)=>{let p=a.some(x=>x>0n),n=a.some(x=>x<0n); if(p&&n)return null;return +p - +n};
function mp([u,v,s], sig, strict){
 const a=sig(u),b=sig(v);
 if(a===1&&sig(s)===1)return true; if(b===1&&sig(s)===-1)return true;
 if(!strict){
  if(a===0)return b!==null&&b>=0;
  if(b===0)return a!==null&&a>=0;
  if(a===1&&b===1)return true;
  if(a===1&&b===-1){const h=sig(s);return h!==null&&h>=0;}
  if(a===-1&&b===1){const h=sig(s);return h!==null&&h<=0;}
 } else{
  if(a===0)return b===1;
  if(b===0)return a===1;
  if(a===1&&b===1)return true;
  if(a===1&&b===-1)return sig(s)===1;
  if(a===-1&&b===1)return sig(s)===-1;
 }
 return false;
}
function findBest(box,pair){
 const sgn=new Map(), get=i=>{if(!sgn.has(i))sgn.set(i,sign(box[i]));return sgn.get(i)};
 if(get(et)!==1)return null;
 for(let op of pair.opts){
  if(!op.diffs.every(k=>mp(k,get,!pair.h)))continue;
  if(pair.h){
   const H0=pair.h[2],H1=pair.h[3];
   const pstr=[0,1,2,3].filter(u=>u!==H0).every(u=>mp(op.diffs[4*u+H1],get,true));
   const qstr=[0,1,2,3].filter(v=>v!==H1).every(v=>mp(op.diffs[4*H0+v],get,true));
   if(!pstr&&!qstr)continue;
  }
  return op;
 }return null;
}
function cert(p){
 const box=new Map();
 const getId=i=>{if(!box.has(i))box.set(i,getC(init[i],p));return box.get(i)};
 const B=new Proxy([],{get:(_,i)=>getId(i)});
 const selected=pairs.map(o=>findBest(B,o));
 return [selected,pairs.filter((_,i)=>!selected[i]).map(({i,j})=>[i,j])];
}

function assert(x,message){if(!x)throw Error(message);}
const axes=[[-1,0,1],[2,0,1],[-1,0,1],[-1,1,-1],[-1,1,-1],[-1,1,-1],[-1,1,-1],[-1,1,-1],[-1,0,-1],[2,0,1],[4,1,1],[-1,0,-1],[-1,0,-1],[-1,0,-1],[-1,1,1]];
const layout = o => [o.a,o.k,Number(o.sign)];
for(const p of ["00","01","1"]){
 const [chosen,bad]=cert(p);
 assert(bad.length===0,"failed an interval");
 assert(JSON.stringify(chosen.map(layout))===JSON.stringify(axes),"failed fixed-axis table");
 const endpoint=new Proxy([],{get:(_,i)=>getC(init[i],p).slice(-1)});
 assert(pairs.every(o=>findBest(endpoint,o)!==null),"failed positive right endpoint");
 console.log("box",p,"15 pairs, 15 endpoint pairs");
}
assert(convex.every(k=>mp(k,i=>sign(init[i].slice(-1)),true)),"failed strict clockwise endpoint turns");
console.log("six strict clockwise turns; exact polynomial maximum degree",maxDeg);


