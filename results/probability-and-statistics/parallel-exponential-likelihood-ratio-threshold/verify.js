"use strict";
// Every interval endpoint is an integer times 10^-28.
const ONE = 10n**28n;
const I=(x)=>[x,x];
function fl(n,d) {
  if(d<0n) return fl(-n,-d);
  if(d===0n) throw Error("zero divisor");
  return n>=0n ? n/d : -((-n+d-1n)/d);
}
const ce=(n,d)=>-fl(-n,d);
const n=(x)=>I(BigInt(x)*ONE);
function decimal(s) {
  const p=String(s).split(".");
  if(p.length===1)return n(p[0]);
  const sign=p[0][0]==="-"?-1n:1n;
  return I(BigInt(p[0])*ONE+sign*BigInt(p[1])*10n**BigInt(28-p[1].length));
}
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]];
const neg=(a)=>[-a[1],-a[0]];
const sub=(a,b)=>add(a,neg(b));
function min(a) { return a.reduce((x,y)=>x<y?x:y); }
function max(a) { return a.reduce((x,y)=>x>y?x:y); }
function mul(a,b) {const t=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];
 return [fl(min(t),ONE),ce(max(t),ONE)];}
function div(a,b) { if(b[0]<=0n&&b[1]>=0n)throw Error("interval divisor can vanish");
 const t=[[a[0]*ONE,b[0]],[a[0]*ONE,b[1]],[a[1]*ONE,b[0]],[a[1]*ONE,b[1]]];
 return [min(t.map(p=>fl(...p))),max(t.map(p=>ce(...p)))];}
const one=n(1), two=n(2);
const scale=(a,k)=>mul(a,n(k));
const rec=(x)=>div(one,x);
const sq=(a)=>mul(a,a);
function expPos(z) {
  if(z<0n||z>128n*ONE)throw Error("exponential argument outside certified domain");
  const x=div(I(z),n(256));
  let p=one, sum=one;
  for(let j=1;j<=25;j++) {p=div(mul(p,x),n(j));sum=add(sum,p);}
  // At x<=1/2, the positive tail is < 2*(1/2)^26/26! < 10^-28.
  sum[1]+=1n;
  for(let j=0;j<8;j++) sum=sq(sum);
  return sum;
}
const E=(z)=>z>=0n?expPos(z):rec(expPos(-z));
const pCache=new Map();
function point(z) {
  let res=pCache.get(z);
  if(res) return res;
  const zz=I(z);
  if(z<=ONE) {
    // b^(m)(z) = sum z^j/(j!(j+m+1)), m=0,1. Tail < 2/32!.
    let p=one, b=one, bp=div(one,two);
    for(let j=1;j<=31;j++) {
      p=div(mul(p,zz),n(j));
      b=add(b,div(p,n(j+1)));
      bp=add(bp,div(p,n(j+2)));
    }
    b[1]+=1n;bp[1]+=1n;
    res=[b,div(bp,b)];
  } else {
    const ex=E(z);
    const b=div(sub(ex,one),zz);
    res=[b,sub(div(ex,sub(ex,one)),rec(zz))];
  }
  if(pCache.size>100000)throw Error("point cache overflow");
  pCache.set(z,res);
  return res;
}
const iv=(lo,hi)=>[lo[0],hi[1]];
function data(z,second=false) {
  const p=point(z[0]), P=point(z[1]);
  const v=iv(p[0],P[0]), a=iv(p[1],P[1]);
  const l=div(one,n(4))[1];
  let ap=[0n,l], app=null;
  if(z[0]>=ONE) {
    const ez=iv(E(-z[1]),E(-z[0])), h=sub(one,ez), w=rec(z), t=rec(h);
    const term=mul(ez,sq(t));
    const aP=sub(sq(w),term);
    ap=[max([0n,aP[0]]),min([l,aP[1]])];
    if(second) app=sub(mul(mul(term,add(one,ez)),t),scale(mul(sq(w),w),2));
  }
  if(second&&app===null) throw Error("second derivative outside certified interior");
  return {v,a,r:rec(v),ap,app};
}
function values(x,s,k,wantGrad=false,wantHessian=false) {
  const y=add(x,s), X=data(x,wantHessian), Y=data(y,wantHessian);
  const a=X.a,b=Y.a,p=X.r,q=Y.r,ap=X.ap,bp=Y.ap;
  // U is increasing in x and in s, from monotonicity of b'/b.
  const u=iv(div(point(x[0]+s[0])[0],point(x[0])[0]),
             div(point(x[1]+s[1])[0],point(x[1])[0]));
  const ku=div(k,u), eu=sub(u,ku), fu=add(u,ku), d=sub(b,a);
  const ab=mul(a,b), kk=scale(k,2);
  const c=sub(a,mul(k,b));
  const J=add(add(add(add(one,k),mul(s,c)),fu),
              add(scale(mul(a,q),2),mul(kk,mul(b,p))));
  if(!wantGrad&&!wantHessian)return J;
  const sb=mul(s,mul(k,bp));
  const x1=add(add(mul(s,sub(ap,mul(k,bp))),mul(eu,d)),
              add(scale(mul(q,sub(ap,ab)),2),mul(kk,mul(p,sub(bp,ab)))));
  const s1=add(add(sub(c,sb),mul(eu,b)),
              sub(mul(kk,mul(p,bp)),scale(mul(ab,q),2)));
  if(!wantHessian)return {J,x1,s1};
  const aa=sub(sq(a),ap),bb=sub(sq(b),bp);
  const app=X.app,bpp=Y.app, skbp=mul(s,mul(k,bpp));
  const xq=add(sub(app,scale(mul(ap,b),2)),mul(a,bb));
  const xp=add(sub(bpp,scale(mul(a,bp),2)),mul(b,aa));
  const xx=add(add(add(mul(s,sub(app,mul(k,bpp))),mul(fu,sq(d))),
                   mul(eu,sub(bp,ap))),
               add(scale(mul(q,xq),2),mul(kk,mul(p,xp))));
  const xs=add(add(add(sub(sub(ap,mul(k,bp)),skbp),mul(fu,mul(b,d))),
                   mul(eu,bp)),
               add(scale(mul(q,sub(mul(a,bb),mul(b,ap))),2),
                   mul(kk,mul(p,sub(bpp,mul(a,bp))))));
  const ss=add(add(add(neg(add(scale(mul(k,bp),2),skbp)),mul(fu,sq(b))),mul(eu,bp)),
               add(scale(mul(q,mul(a,bb)),2),mul(kk,mul(p,bpp))));
  return {xx,xs,ss};
}
const mid=(a)=>(a[0]+a[1])/2n, width=(a)=>a[1]-a[0];
function centered(x,s,k) {
 const z=values(x,s,k,true);
 if(z.J[0]>0n)return z.J[0];
 const X=I(mid(x)), S=I(mid(s)), center=values(X,S,k);
 return add(center,add(mul(sub(x,X),z.x1),mul(sub(s,S),z.s1)))[0];
}
function interval(lo,hi) {return [decimal(lo)[0],decimal(hi)[1]];}
function contained(a,b) {return a[0]>=b[0]&&a[1]<=b[1];}
function verifyBox(k,ex) {
 const todo=[[interval(0,100),interval(1,10),0]];
 let leaves=0,accept=0,depth=0,steps=0;
 while(todo.length) {
    const [x,s,j]=todo.pop();
    if(++steps>100000||j>50)throw Error("uncertified box");
    depth=Math.max(depth,j);
    if(ex&&contained(x,ex[0])&&contained(s,ex[1])){accept++;continue;}
    if(centered(x,s,k)>0n) {leaves++;continue;}
    if(width(x)*2n>=width(s)*10n) {
      const m=mid(x);
      todo.push([[x[0],m],s,j+1],[[m,x[1]],s,j+1]);
    } else {
      const m=mid(s);
      todo.push([x,[s[0],m],j+1],[x,[m,s[1]],j+1]);
    }
 }
 return {steps,leaves,accept,depth};
}
function pos(x) {if(x[0]<=0n)throw Error("failed strict positivity");}
function negCheck(x) {if(x[1]>=0n)throw Error("failed strict negativity");}
function verify() {
  const lo=decimal("10.66364827"),hi=decimal("10.66364829");
  const K=iv(lo,hi);
  const x=decimal("6.329766"),s=decimal("2.7654005");
  negCheck(values(x,s,hi));
  const a=decimal("0.99"),s0=decimal("2.4"),k0=decimal("10.67");
  const ep=E(mul(a,s0)[0]),em=E(-s0[0]);
  const f=sub(add(add(mul(a,s0),one),ep),mul(k0,sub(sub(s0,one),em)));
  const fp=sub(add(a,mul(a,ep)),mul(k0,add(one,em)));
  pos(sub(f,decimal("0.16")));
  pos(sub(decimal("0.01"),fp));
  pos(add(decimal("0.01"),fp));
  pos(sub(E(n(5)[0]),mul(n(9),k0)));
  const bx=interval("6.30","6.36"),bs=interval("2.76","2.77");
  const outside=verifyBox(hi,[bx,bs]);
  const {xx,xs,ss}=values(bx,bs,K,false,true);
  pos(xx);pos(sub(mul(xx,ss),sq(xs)));
  // A positive definite Hessian gives a supporting plane on the whole box.
  const t=values(x,s,lo,true);
  const tangent=add(t.J,add(mul(sub(bx,x),t.x1),mul(sub(bs,s),t.s1)));
  pos(tangent);
  return {outside,cache:pCache.size,tangent:tangent.map(String),
    at_upper:values(x,s,hi).map(String),
    hessian:[xx,xs,ss].map(q=>q.map(String))};
}

console.log(JSON.stringify(verify(), null, 2));
