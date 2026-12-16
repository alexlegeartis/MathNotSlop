function replayZalgaller(print) {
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
  const a=I(201,200), b=I(219,100), p=I(54313,50000);
  const R=hypot(a,b), m=sqrt(sub(sq(R),I(1)));
  const cp=div(b,mul(a,m)), sp=sqrt(sub(I(1),sq(cp)));
  const phi_m=div(atan(div(sp,cp)),R);
  const A=div(mul(I(2),sq(b)),m);
  const B=neg(div(mul(mul(mul(I(2),a),b),sp),R));
  const alpha0=add(phi_m,atan(div(B,A)));
  assert(less(alpha0,phi_m)&&less(phi_m,p), "correct order of rays");
  const rr=mul(I(2),b), beta=sub(p,alpha0), v=mul(R,p);
  assert(less(I(0),beta)&&less(beta,pi)&&less(v,pi),"sector aperture");
  const D=s=>add(mul(b,m),mul(a,cs(s)));
  const ell=s=>div(mul(b,sq(R)),D(s));
  const k=s=>div(mul(mul(a,R),sn(s)),D(s));
  const T=div(sub(div(ell(v),rr),cs(beta)),sn(beta));
  const gprime=sub(mul(D(v),T),mul(mul(a,R),sn(v)));
  assert(less(gprime,I(0)), "initial path is below required tangency derivative");
  const seg=hypot(sub(ell(v),mul(rr,cs(beta))),mul(rr,sn(beta)));
  assert(less(add(mul(mul(b,m),cs(v)),a),I(0)),"k decreases");
  assert(less(I(0),sub(mul(b,m),a)),"positive ellipse denominator");
  const N=4096, step=div(sub(pi,v),I(N));
  let left=v, lo=0n, hi=0n;
  let el=ell(left), kl=k(left);
  for(let j=1;j<=N;j++){
    const right=j===N?pi:add(v,mul(I(j),step));
    const er=ell(right), kr=j===N?I(0):k(right);
    lo+=mul(el,sqrt(add(I(1),sq(kr))))[0];
    hi+=mul(er,sqrt(add(I(1),sq(kl))))[1];
    left=right; el=er; kl=kr;
  }
  const arc=div(mul([lo,hi],step),R);
  const L=mul(I(2),add(seg,arc));
  assert(less(L,I(957635,100000)), "length upper bound");
  const nice=a=>a.map(x=>Number(x)/Number(U));
  print({L:nice(L), gprime:nice(gprime), phi_m:nice(phi_m), alpha0:nice(alpha0),
    segment:nice(seg), arc:nice(arc), panels:N});

  // Uniform first variation of the original touching-cap configuration.
  const hull=(s,t)=>[s[0],t[1]];
  const near=(x,sine)=>{
    const c=(x[0]+x[1])/2n;
    return pad(trig([c,c],sine),max(c-x[0],x[1]-c));
  };
  const co=x=>near(x,false), si=x=>near(x,true);
  const oldData=(b,psi)=>{
    const R=sqrt(add(I(1),sq(b))), s=si(psi), c=co(psi), D=add(sq(b),c);
    const ell=div(mul(b,sq(R)),D);
    const h=div(add(I(1),c),D);
    const W=sub(div(I(2),sq(R)),h);
    const ed=div(mul(ell,s),D);
    return {R,s,c,D,ell,h,W,ed};
  };
  const bracket=(b,psi)=>{
    const {R,s,D}=oldData(b,psi), p=div(psi,R);
    return sub(sub(div(sq(R),I(2)),mul(D,co(p))),mul(mul(R,s),si(p)));
  };
  const segmentDa=(b,psi)=>{
    const {R,ell,W}=oldData(b,psi), p=div(psi,R), radius=mul(I(2),b);
    const d=sub(ell,mul(radius,co(p))), v=mul(radius,si(p));
    return div(sub(mul(mul(d,ell),W),
               div(mul(mul(v,ell),psi),mul(sq(R),R))),hypot(d,v));
  };
  const arcDa=(b,psi)=>{
    const {R,ell,W,h,ed}=oldData(b,psi), v=div(ell,R);
    return div(add(mul(sq(ed),sub(add(I(1),W),h)),
                   mul(sq(v),sub(W,div(I(1),sq(R))))),hypot(ed,v));
  };
  let worst=-U;
  const variationN=128;
  for(let bi=0;bi<20;bi++){
    const b=hull(I(2180+bi,1000),I(2181+bi,1000));
    assert(less(bracket(b,I(260,100)),I(0))&&less(I(0),bracket(b,I(264,100))),
      "touching root bracket uniformly in b");
    for(let vi=0;vi<8;vi++){
      const u=hull(I(520+vi,200),I(521+vi,200));
      let K=0n;
      const lerp=t=>add(mul(sub(I(1),t),u),mul(t,pi));
      for(let k=0;k<variationN;k++){
        const panel=hull(lerp(I(k,variationN)),lerp(I(k+1,variationN)));
        K+=arcDa(b,panel)[1];
      }
      const upper=mul(I(2),add(segmentDa(b,u),mul(div(sub(pi,u),I(variationN)),[K,K])));
      worst=max(worst,upper[1]);
    }
  }
  assert(worst < I(-1,5)[0],"strictly negative right derivative");
  print({firstVariationUpper: Number(worst)/Number(U), uniformB: [2.18,2.2]});

}
replayZalgaller(x => console.log(JSON.stringify(x)));
