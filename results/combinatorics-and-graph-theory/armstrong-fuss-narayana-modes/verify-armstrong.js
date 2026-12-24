// Run: node verify-armstrong.js ; exact integer polynomial arithmetic. No external dependencies.
(()=>{
const P=x=>(typeof x==="number"||typeof x==="bigint"?new Map([["0,0,0",BigInt(x)]]):x);
function add(...xs){const y=new Map();for(let x of xs)for(const [u,v]of P(x))y.set(u,(y.get(u)||0n)+v);return new Map([...y].filter(x=>x[1]));}
function neg(x){return new Map([...P(x)].map(([u,v])=>[u,-v]))}
function sub(a,b){return add(a,neg(b))}
function mul(...xs){let y=P(1);for(let x of xs){const z=new Map();for(const [u,v]of y)for(const [a,b]of P(x)){const k=u.split(",").map((e,i)=>+e+ +a.split(",")[i]).join(",");z.set(k,(z.get(k)||0n)+v*b)}y=z}return new Map([...y].filter(x=>x[1]));}
const v0=new Map([["1,0,0",1n]]),v1=new Map([["0,1,0",1n]]),v2=new Map([["0,0,1",1n]]);
function S(q,k,s){let n=add(mul(add(k,1),q),s),j=sub(n,q),M=add(mul(k,sub(n,1)),1),H=sub(M,j),nn=mul(n,sub(n,1));return sub(mul(j,j,add(mul(nn,add(H,1)),mul(M,sub(j,1),sub(j,2)))),mul(add(q,1),add(H,1),add(mul(nn,H),mul(M,j,sub(j,1)))));}
function go(desc,q,k,s,sign){let p=S(q,k,s),bad=[...p].filter(([u,c])=>BigInt(sign)*c<0n);return {desc,terms:p.size,bad:bad.map(([u,c])=>[u,c.toString()]),constant:(p.get("0,0,0")||0n).toString()}}

const K=[
["s=k,q>=1",add(v0,1),add(v1,2),add(v1,2),1],
["s=k,q=0",0,add(v1,4),add(v1,4),1],
["s=0,q>=1",add(v0,1),add(v1,2),0,-1],
["1<=s<k,q>=1",add(v0,1),add(v1,v2,2),add(v1,1),-1],
["1<=s<k,q=0",0,add(v1,v2,5),add(v1,4),-1]];
for(let [desc,q,k,s,sign] of K){let z=go(desc,q,k,s,sign);if(z.bad.length||BigInt(z.constant)*BigInt(sign)<=0n)throw Error(desc);console.log(desc,z.terms,z.constant);}
})();
(()=>{
function fact(list){let a=[1n];for(let b of list)a=mul(a,b.map(BigInt));return a}
function mul(a,b){let c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return c}
function add(a,b){let c=Array(Math.max(a.length,b.length)).fill(0n);for(let i=0;i<a.length;i++)c[i]+=a[i];for(let i=0;i<b.length;i++)c[i]+=b[i];return c}
function scl(a,b){return a.map(x=>x*BigInt(b))}
function pow(a,n){let b=[1n];while(n--)b=mul(b,a);return b}
const K=[0,1],L=6720n,fac=(a,b)=>[b,a];
const WR={
 H3:[[[[1]],1],[[K,[15]],1],[[K,[5],fac(5,-2)],1],[[K,fac(5,-2),fac(5,-4)],3]],
 H4:[[[[1]],1],[[K,[60]],1],[[K,fac(465,-149)],2],[[K,[15],fac(3,-1),fac(5,-3)],1],[[K,fac(3,-1),fac(5,-3),fac(15,-14)],4]],
 F4:[[[[1]],1],[[K,[24]],1],[[K,fac(78,-23)],1],[[K,[12],fac(3,-1),fac(2,-1)],1],[[K,fac(3,-1),fac(2,-1),fac(6,-5)],2]],
 E6:[[[[1]],1],[[K,[36]],1],[[K,[12],fac(21,-4)],1],[[K,[9],fac(4,-1),fac(18,-5)],1],[[K,[2],fac(4,-1),fac(3,-1),fac(30,-13)],1],[[K,[6],fac(4,-1),fac(3,-1),fac(2,-1),fac(12,-7)],5],[[K,fac(4,-1),fac(3,-1),fac(2,-1),fac(12,-7),fac(6,-5)],30]],
 E7:[[[[1]],1],[[K,[63]],1],[[K,[21],fac(63,-11)],2],[[K,[21],fac(9,-2),fac(27,-7)],2],[[K,[21],fac(9,-2),fac(3,-1),fac(63,-23)],8],[[K,[3],fac(9,-2),fac(3,-1),fac(9,-4),fac(207,-103)],40],[[K,[9],fac(9,-2),fac(3,-1),fac(9,-4),fac(9,-5),fac(3,-2)],40],[[K,fac(9,-2),fac(3,-1),fac(9,-4),fac(9,-5),fac(3,-2),fac(9,-8)],280]],
 E8:[[[[1]],1],[[K,[120]],1],[[K,[35],fac(105,-17)],2],[[K,[45],fac(5,-1),fac(45,-11)],1],[[K,fac(5,-1),[1084,-6675,10350]],2],[[K,[15],fac(5,-1),fac(3,-1),fac(5,-2),fac(30,-13)],1],[[K,[5],fac(5,-1),fac(3,-1),fac(5,-2),fac(15,-8),fac(195,-107)],48],[[K,[5],fac(5,-1),fac(3,-1),fac(5,-2),fac(15,-8),fac(5,-3),fac(15,-11)],56],[[K,fac(5,-1),fac(3,-1),fac(5,-2),fac(15,-8),fac(5,-3),fac(15,-11),fac(15,-14)],1344]]
};
const W=Object.fromEntries(Object.entries(WR).map(([w,c])=>[w,c.map(([f,d])=>{if(L%BigInt(d))throw Error("L");return scl(fact(f),L/BigInt(d))})]));
function h(a,u){let z=0n;for(let j=a.length-1;j>=0;j--)z=z*u+a[j];return z}
function shift(a,u){let z=[0n];for(let j=a.length-1;j>=0;j--)z=add(mul(z,[BigInt(u),1n]),[a[j]]);return z}
function F(w,a,b){let C=W[w],r=C.length-1,z=[0n];for(let j=0;j<=r;j++)z=add(z,scl(mul(C[j],pow([0n,1n],r-j)),BigInt(a)**BigInt(j)*BigInt(b)**BigInt(r-j)));return z}
const nodes={H3:[-150,-30],H4:[-200,-75,-10],F4:[-170,-70,-10],E6:[-210,-120,-70,-35,-10],E7:[-230,-135,-90,-50,-25,-8],E8:[-250,-160,-105,-70,-40,-20,-5]};
function check(K0){let B=[];for(let [w,ns] of Object.entries(nodes)){let r=W[w].length-1;for(let i=0;i<ns.length;i++){let sign=(-1)**(r-i-1);let c=shift(F(w,ns[i],100),K0);if(c.some(x=>x*BigInt(sign)<0n)||c[0]*BigInt(sign)<=0n)B.push([w,i,ns[i],c.map(String)])}}return B}

if(check(10).length)throw Error("exceptional tail signs");
let checked=0;
function exactVal(c,k,a,b){let v=0n,m=BigInt(b*k),x=BigInt(a);for(let j=c.length-1;j>=0;j--)v=v*x+c[j]*(m**BigInt(c.length-1-j));return v}
for(const [w,C]of Object.entries(W)){
 const r=C.length-1;
 for(let k=1;k<=9;k++){
  const c=C.map(a=>h(a,BigInt(k)));let wanted=(-1)**(r-1),ns=[];
  for(let a=-2000;a<0&&ns.length<r-1;a++){if(exactVal(c,k,a,100)*BigInt(wanted)>0n){ns.push(a);wanted=-wanted;checked++;}}
  if(ns.length!==r-1)throw Error("root signs "+w+","+k);
 }
 for(let k=2;k<=r;k++){
  const c=C.map(a=>h(a,BigInt(k))).reverse(),m=Math.floor((r+1)/(k+1)); 
  if(c.some((x,i)=>i!==m&&x>=c[m]))throw Error("mode "+w+","+k);
 }
 const p=shift(add(C[r],scl(C[r-1],-1)),r+1);
 if(p[0]<=0n||p.some(x=>x<0n))throw Error("tail mode "+w);
}
console.log("Exceptional finite sign samples",checked,"tail crossing polynomials",Object.values(nodes).reduce((s,x)=>s+x.length,0));
})();
