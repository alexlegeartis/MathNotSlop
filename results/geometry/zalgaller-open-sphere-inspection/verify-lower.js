function replayOpenSphereLowerBound(print) {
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
  const lim=I(8400,1000), S2=sq(lim);
  const stack=[[[0n,5n*U],[0n,5n*U],[0n,5n*U],0]];
  let n=0, leaves=0, depth=0, cuts=[0,0,0,0];
  while(stack.length){
    const [c,t,u,d]=stack.pop(); n++; depth=max(depth,d);
    const X=point(max(4n*U-2n*t[1],2n*u[0]+2n*U,2n*t[0]));
    let Y=mul(I(2),pi);
    if(c[0]>U){
      const z=sqrt(sub(sq(point(c[0])),I(1)));
      const at=mul(I(2),atan(div(z,add(I(1),point(c[0])))));
      Y=add(Y,mul(I(2),sub(z,at)));
    }
    if(less(S2,add(sq(X),sq(Y)))){leaves++;cuts[0]++;continue;}
    if(less(S2,add(I(16),add(sq(X),sq(mul(I(2),add(point(c[0]),I(1)))))))){leaves++;cuts[1]++;continue;}
    const R=hypot(point(c[1]),point(t[1]+u[1]));
    const S=hypot(point(c[1]),point(max(abs(t[0]-u[1]),abs(t[1]-u[0]))));
    if(R[1]<U||S[1]<U){leaves++;cuts[2]++;continue;}
    let overlap=I(0);
    if(c[0]>U){
      const a=point(c[0]), b=point(t[1]+u[1]), D=add(sq(a),sq(b));
      const cost=div(add(a,mul(b,sqrt(sub(D,I(1))))),D);
      overlap=point(max(0n,sub(I(1),cost)[0]));
    }
    const h=mul(pi,add(add(I(2),mul(I(2),overlap)),add(div(I(1),point(R[1])),div(I(1),point(S[1])))));
    if(less(lim,h)){leaves++;cuts[3]++;continue;}
    assert(d<55,"depth cap");
    const a=[c,t,u];
    let k=0; for(let j=1;j<3;j++)if(a[j][1]-a[j][0]>a[k][1]-a[k][0])k=j;
    const x=a[k], m=(x[0]+x[1])/2n, v=a.slice(), w=a.slice();
    v[k]=[x[0],m]; w[k]=[m,x[1]];
    stack.push([...v,d+1],[...w,d+1]);
  }
  print({bound:8.4,n,leaves,depth,cuts});
}
replayOpenSphereLowerBound(x => console.log(JSON.stringify(x)));
