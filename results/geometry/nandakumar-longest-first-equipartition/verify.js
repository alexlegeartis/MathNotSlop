/* Exact certificate for Nandakumar's longest-first counterexample.
   Replay with: node verify.js (no packages). */
"use strict";

const abs = x => x < 0n ? -x : x;
function gcd(a,b) { while(b) [a,b]=[b,a%b]; return abs(a); }
function f(n,d=1n) {
  n=BigInt(n); d=BigInt(d);
  if(!d) throw new Error("zero denominator");
  if(d<0n) { n=-n; d=-d; }
  const g=gcd(n,d); return [n/g,d/g];
}
const add=(x,y)=>f(x[0]*y[1]+x[1]*y[0],x[1]*y[1]);
const sub=(x,y)=>f(x[0]*y[1]-x[1]*y[0],x[1]*y[1]);
const mul=(x,y)=>f(x[0]*y[0],x[1]*y[1]);
const div=(x,y)=>f(x[0]*y[1],x[1]*y[0]);
const lt=(x,y)=>x[0]*y[1]<x[1]*y[0];
const eq=(x,y)=>x[0]===y[0] && x[1]===y[1];
const vsub=(a,b)=>a.map((x,j)=>sub(x,b[j]));
const vadd=(a,b)=>a.map((x,j)=>add(x,b[j]));
const smul=(t,a)=>a.map(x=>mul(t,x));
const det=(u,v)=>sub(mul(u[0],v[1]),mul(u[1],v[0]));
const norm2=a=>a.reduce((s,x)=>add(s,mul(x,x)),f(0));
const area2=P=>P.reduce((s,p,i)=>add(s,det(p,P[(i+1)%P.length])),f(0));
const P=(x,y)=>[f(x),f(y)];
const assert=(a,msg)=>{ if(!a) throw new Error(msg); };

function table(poly,q) {
  const n=poly.length, target=mul(area2(poly),q);
  return poly.map((u,j)=>{
    const chain=Array.from({length:n},(_,i)=>poly[(i+j)%n]);
    let off=f(0);
    for(let i=1;i<n-1;i++) {
      const w=det(vsub(chain[i],u),vsub(chain[i+1],u));
      assert(lt(f(0),w),"bad convex cap order");
      if(!lt(add(off,w),target)) {
        const v=vadd(chain[i],smul(div(sub(target,off),w),vsub(chain[i+1],chain[i])));
        assert(eq(area2(chain.slice(0,i+1).concat([v])),target),"cap area");
        return {v,d2:norm2(vsub(u,v))};
      }
      off=add(off,w);
    }
    throw new Error("cap area not found");
  });
}

const A=P(-2,3), B=P(0,0), C=P(2,0), D=P(0,5), E=[f(2,3),f(0)];
const K=[A,B,C,D], R=[A,B,E,D];
function checkConvex(poly) {
  for(let i=0;i<poly.length;i++) {
    for(let j=0;j<poly.length;j++) {
      const k=(i+1)%poly.length;
      if(j!==i && j!==k)
        assert(lt(f(0),det(vsub(poly[k],poly[i]),vsub(poly[j],poly[i]))),"strict convexity");
    }
  }
}
checkConvex(K); checkConvex(R);
assert(eq(area2(K),f(20)) && eq(area2(R),f(40,3)),"host and remaining areas");
const rows=[
  table(K,f(1,3)),
  table(K,f(2,3)),
  table(R,f(1,2))
];
const expected=[
  [[40,21,5,21,10088,441],[2,3,10,3,104,9],[-20,21,85,21,11069,441],[-2,3,1,1,148,9]],
  [[20,21,55,21,3908,441],[-2,3,13,3,173,9],[-40,21,65,21,10949,441],[2,3,0,1,229,9]],
  [[20,51,35,17,17188,2601],[-2,3,13,3,173,9],[-20,17,65,17,46861,2601],[-2,3,1,1,148,9]]
];
for(let r=0;r<3;r++) for(let i=0;i<4;i++) {
  const {v,d2}=rows[r][i];
  const [xn,xd,yn,yd,dn,dd]=expected[r][i];
  assert(eq(v[0],f(xn,xd)) && eq(v[1],f(yn,yd)) && eq(d2,f(dn,dd)),"table entry");
}
const first=rows[1][3], second=rows[2][1];
for(let r=0;r<2;r++) for(let i=0;i<4;i++) if(r!==1 || i!==3)
  assert(lt(rows[r][i].d2,first.d2),"unique first cut");
for(let i=0;i<4;i++) if(i!==1)
  assert(lt(rows[2][i].d2,second.d2),"longest second cut");
assert(eq(first.v[0],E[0]) && eq(first.v[1],E[1]),"remaining polygon");
assert(lt(first.d2,mul(f(76,15),f(76,15))) &&
       lt(second.d2,mul(f(66,15),f(66,15))) &&
       lt(f(142,15),f(19,2)),"greedy total < 19/2");
const X=rows[0][2],Y=rows[1][2], thr=mul(f(49,10),f(49,10));
assert(eq(area2([C,D,X.v]),f(20,3)) && eq(area2([C,X.v,Y.v]),f(20,3)) &&
       eq(area2([C,Y.v,A,B]),f(20,3)),"three exact equal areas");
assert(lt(thr,X.d2) && lt(thr,Y.d2),"better total > 49/5");
console.log("PASS: 12 exact chords, unique greedy first cut, and a strictly better three-piece partition.");
