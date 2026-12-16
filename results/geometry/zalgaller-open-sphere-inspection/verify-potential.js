function replayFutureRadialPotential(print) {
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


  const point=x=>[x,x], twoPi=mul(I(2),pi), fourPi=mul(I(4),pi);
  const cut=I(1495,1000), maxR=I(43,5), target=I(9508,1000);
  const at=z=>{
    if(z[1]<U/2n)return atan(z);
    if(z[0]>2n*U)return sub(div(pi,I(2)),atan(div(I(1),z)));
    return add(div(pi,I(4)),atan(div(sub(z,I(1)),add(z,I(1)))));
  };
  const certPotential=(m,target)=>{
    const stack=[[[0n,5n*U],0]];
    let nodes=0, maxDepth=0;
    while(stack.length){
      const [Y,d]=stack.pop(); nodes++; maxDepth=max(maxDepth,d);
      const y0=point(Y[0]),y1=point(Y[1]);
      const r0=sqrt(add(I(1),add(sq(m),sq(y0))));
      const r1=sqrt(add(I(1),add(sq(m),sq(y1))));
      let value=add(twoPi,add(div(twoPi,r1),mul(I(2),y0)));
      value=sub(value,mul(I(4),at(div(y1,m))));
      value=add(value,div(mul(I(4),at(div(y0,mul(m,r0)))),r1));
      if(less(target,value))continue;
      assert(d<32,"potential recursion depth");
      const mid=(Y[0]+Y[1])/2n;
      stack.push([[Y[0],mid],d+1],[[mid,Y[1]],d+1]);
    }
    return {nodes,maxDepth};
  };
  const potentialCase=certPotential(cut,target);
  const clearanceCase=certPotential(I(1,4),I(957635,100000));
  function ln(x) {
    const y=div(sub(x,I(1)),add(x,I(1))), Y=sq(y);
    assert(imax(y)<U,"log series");
    let a=I(0), t=y;
    for(let i=0;i<55;i++){a=add(a,div(t,I(2*i+1)));t=mul(t,Y);}
    const err=div(div([imax(t),imax(t)],I(111)),sub(I(1),Y));
    return mul(I(2),pad(a,err[1]));
  }
  const m=cut, R0=sqrt(add(I(1),sq(m))), B=div(mul(I(4),m),sq(R0));
  assert(less(div(pi,I(2)),R0),"large baseline permitted");
  const Q0=sub(mul(fourPi,add(I(1),div(I(1),maxR))),mul(I(8),ln(div(maxR,R0))));
  assert(less(I(0),Q0),"monotonic baseline extension");
  const lo=I(29220,10000),hi=I(29225,10000);
  const largeDeriv=x=>{
    const r=sqrt(add(I(1),sq(x)));
    return sub(sub(B,div(mul(I(4),x),sq(r))),div(mul(twoPi,x),mul(sq(r),r)));
  };
  assert(less(largeDeriv(lo),I(0))&&less(I(0),largeDeriv(hi)),"large scalar root");
  const chi=sqrt(add(I(1),sq(hi)));
  const Flarge=sub(add(div(twoPi,chi),mul(B,sub(lo,m))),mul(I(4),ln(div(chi,R0))));
  const large=div(add(fourPi,mul(I(2),Flarge)),B);
  assert(less(target,large),"large case length");
  print({potentialCase,clearanceCase,large:large.map(x=>Number(x)/Number(U)),
    Q0:Q0.map(x=>Number(x)/Number(U))});
}
replayFutureRadialPotential(x=>console.log(JSON.stringify(x)));
