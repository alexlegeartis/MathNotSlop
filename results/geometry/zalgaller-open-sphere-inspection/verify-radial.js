function replayRadialHorizon(print) {
  "use strict";
  const U = 10n**42n;
  const min = (...a)=>a.reduce((x,y)=>x<y?x:y);
  const max = (...a)=>a.reduce((x,y)=>x>y?x:y);
  const abs = x=>x<0n?-x:x;
  const fl = (a,b)=>{ if(b<0n)return fl(-a,-b);
    if(b===0n)throw Error("division by zero");
    return a/b-(a%b<0n?1n:0n); };
  const ce = (a,b)=>-fl(-a,b);
  const I = (n,d=1)=>[fl(BigInt(n)*U,BigInt(d)),ce(BigInt(n)*U,BigInt(d))];
  const add = (a,b)=>[a[0]+b[0],a[1]+b[1]];
  const neg = a=>[-a[1],-a[0]];
  const sub = (a,b)=>add(a,neg(b));
  const mul = (a,b)=>{
    const v=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];
    return [fl(min(...v),U),ce(max(...v),U)];
  };
  const div = (a,b)=>{
    if(b[0]<=0n&&b[1]>=0n)throw Error("interval denominator");
    return [
      min(...a.flatMap(x=>b.map(y=>fl(x*U,y)))),
      max(...a.flatMap(x=>b.map(y=>ce(x*U,y))))
    ];
  };
  const sq = a=>{
    const b=a.map(x=>x*x);
    return [a[0]<=0n&&a[1]>=0n?0n:fl(min(...b),U),ce(max(...b),U)];
  };
  const imax = a=>max(...a.map(abs));
  const isqrt = n=>{
    if(n<0n)throw Error("negative square root");
    if(n===0n)return n;
    let x=1n<<BigInt((n.toString(2).length+1)>>1);
    while(true){const y=(x+n/x)>>1n; if(y>=x)return x; x=y;}
  };
  const sqrt = a=>[isqrt(a[0]*U),isqrt(a[1]*U)+1n];
  const hypot=(a,b)=>sqrt(add(sq(a),sq(b)));
  const assert=(b,s)=>{if(!b)throw Error(s);};
  const less=(a,b)=>a[1]<b[0];
  const pad=(a,b)=>[a[0]-b,a[1]+b];
  const atan=x=>{
    assert(imax(x)<U,"atan outside radius of convergence");
    let out=I(0), term=x;
    const xx=neg(sq(x));
    for(let i=0;i<44;i++){out=add(out,div(term,I(2*i+1)));term=mul(term,xx);}
    return pad(out,imax(div(term,I(89))));
  };
  const trig=(x,sine)=>{
    assert(imax(x)<4n*U,"trig range");
    let out=I(0), term=sine?x:I(1);
    const xx=neg(sq(x)), k=sine?1:0;
    for(let i=0;i<32;i++){
      out=add(out,term);
      term=div(mul(term,xx),I((2*i+k+1)*(2*i+k+2)));
    }
    // Here terms have been decreasing for many steps, and the pointwise
    // alternating tail is bounded by its first omitted term.
    return pad(out,imax(term));
  };
  const sn=x=>trig(x,true), cs=x=>trig(x,false);
  const pi=sub(mul(I(16),atan(I(1,5))),mul(I(4),atan(I(1,239))));


  const point=x=>[x,x];
  const span=(l,h)=>[l[0],h[1]];
  const twoPi=mul(I(2),pi), fourPi=mul(I(4),pi);
  const STAR=I(946,100), rc=I(31,20), xc=sqrt(sub(sq(rc),I(1)));
  function f1(r) {return div(mul(twoPi,sqrt(sub(sq(r),I(1)))),mul(sq(r),r));}
  assert(less(f1(rc),I(2)),"high-radius cutoff");
  const Rlo=I(23887,10000),Rhi=I(23888,10000);
  const lowDeriv=r=>sub(div(mul(sq(r),r),sqrt(sub(sq(r),I(1)))),twoPi);
  assert(less(lowDeriv(Rlo),I(0))&&less(I(0),lowDeriv(Rhi)),"low case scalar root");
  const Fsmall=sub(add(sqrt(sub(sq(Rlo),I(1))),div(twoPi,Rhi)),add(xc,div(pi,rc)));
  assert(less(Fsmall,div(pi,rc)),"endpoints below cutoff no worse");
  const lowBound=add(twoPi,mul(I(2),Fsmall));
  assert(less(STAR,lowBound),"low case strict length");
  function lossOnPanel(M,Y) {
    const m0=point(M[0]),m1=point(M[1]),y0=point(Y[0]),y1=point(Y[1]);
    const r0=sqrt(add(I(1),add(sq(m0),sq(y0))));
    const t=div(y1,r0), z=div(t,m0);
    // atan is increasing; for 0≤z<1 the alternating series truncated at z^9/9 is an upper bound.
    const zz=sq(z);
    assert(less(z,I(1)),"atan polynomial outside alternating range");
    // Polynomial is increasing on nonnegative reals; direct interval evaluation also suffices.
    const A=mul(z,add(I(1),mul(zz,add(I(-1,3),mul(zz,add(I(1,5),mul(zz,add(I(-1,7),mul(zz,I(1,9))))))))));
    let Ubound=div(mul(I(4),add(m1,mul(t,A))),sq(r0));
    return max(0n,2n*U-Ubound[1]);
  }
  let middle=100n*U, cases=0, panels=0;
  const N=2048, MS=96, mcap=I(31,20), step=I(4,N);
  const maxR=I(43,5);
  for(let j=0;j<MS;j++){
    const ml=f=>add(mul(xc,sub(I(1),f)),mul(f,mcap));
    const M=span(ml(I(j,MS)),ml(I(j+1,MS)));
    let integrated=I(0), best=100n*U;
    for(let i=0;i<N;i++){
      const Y=span(mul(I(i),step),mul(I(i+1),step));
      const r1=sqrt(add(I(1),add(sq(point(M[1])),sq(point(Y[1])))));
      const bound=add(div(pi,r1),div(integrated,I(2)));
      best=min(best,bound[0]); panels++;
      integrated=add(integrated,mul(step,point(lossOnPanel(M,Y))));
    }
    // y>4: all missing integrands are nonnegative; R is bounded by 8.6.
    best=min(best,add(div(pi,maxR),div(integrated,I(2)))[0]);
    middle=min(middle,add(twoPi,mul(I(2),point(best)))[0]);
    cases++;
  }
  assert(less(STAR,point(middle)),"intermediate minimum lower bound");
  function ln(x) {
    const y=div(sub(x,I(1)),add(x,I(1))), Y=sq(y);
    assert(imax(y)<U,"log series");
    let a=I(0), t=y;
    for(let i=0;i<55;i++){a=add(a,div(t,I(2*i+1)));t=mul(t,Y);}
    const err=div(div([imax(t),imax(t)],I(111)),sub(I(1),Y));
    return mul(I(2),pad(a,err[1]));
  }
  const m=I(31,20),R0=sqrt(add(I(1),sq(m))), B=div(mul(I(4),m),sq(R0));
  const Q0=sub(mul(fourPi,add(I(1),div(I(1),maxR))),mul(I(8),ln(div(maxR,R0))));
  assert(less(I(0),Q0),"monotonic baseline extension");
  const lo=I(2960,1000),hi=I(2962,1000);
  const largeDeriv=x=>{
    const r=sqrt(add(I(1),sq(x)));
    return sub(sub(B,div(mul(I(4),x),sq(r))),div(mul(twoPi,x),mul(sq(r),r)));
  };
  assert(less(largeDeriv(lo),I(0))&&less(I(0),largeDeriv(hi)),"large case scalar root");
  const chi=sqrt(add(I(1),sq(hi)));
  const Flarge=sub(add(div(twoPi,chi),mul(B,sub(lo,m))),mul(I(4),ln(div(chi,R0))));
  const largeBound=div(add(fourPi,mul(I(2),Flarge)),B);
  assert(less(STAR,largeBound),"large case strict length");
  const nice=a=>a.map(x=>Number(x)/Number(U));
  print({lowBound:nice(lowBound),midBound:Number(middle)/Number(U),largeBound:nice(largeBound),Qc:nice(Q0),cases,panels});
}
replayRadialHorizon(x => console.log(JSON.stringify(x)));
