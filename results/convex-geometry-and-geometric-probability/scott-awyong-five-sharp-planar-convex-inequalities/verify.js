'use strict';
function verify() {
  const N = 1000000n;
  const max = (...a) => a.reduce((x,y) => x>y ? x:y);
  const min = (x,y) => x<y ? x:y;
  const ceil = (a,b) => (a+b-1n)/b;
  function isqrt(a) {
    let l=0n,h=2n*N+1n;
    while (h-l>1n) {
      let m=(h+l)/2n;
      if (m*m<=a) l=m; else h=m;
    }
    return l;
  }
  const Slo=1732050n, Shi=1732051n;
  if (!(Slo*Slo<3n*N*N && Shi*Shi>3n*N*N))
    throw Error("sqrt3 bounds");
  let gapmin=null,arg=null,boxes=0;
  for (let i=230;i<294;i++) {
    for (let j=0;j<50;j++) {
      let xl=BigInt(i)*N/100n,xh=xl+N/100n;
      let sl=BigInt(j)*N/100n,sh=sl+N/100n;
      let ul=2n*isqrt(N*N-sh*sh);
      let uh=2n*(isqrt(N*N-sl*sl)+1n);
      let k=max(xl*(4n*N-xh)*(xl-2n*N)/(2n*N*N),
                Slo*(xl-2n*N)*ul/(2n*N*N));
      let hm=ceil(uh*uh*sh,N*N),D=max(0n,k-hm);
      let cor=40n*D<=7n*uh ? 2n*D*D/uh
              : (560n*D-49n*uh)/800n;
      cor=min(cor,2n*k*k/(9n*uh));
      let p1=ul*(2n*N+2n*sl)/N+cor,q=k*N/uh;
      let p2=2n*ul+ul*q**2n/N**2n
             +ul*q**4n/(12n*N**4n)+ul*q**6n/(40n*N**6n)
             +5n*ul*q**8n/(448n*N**8n)
             +7n*ul*q**10n/(1152n*N**10n);
      let pp=max(4n*N,p1,p2);
      let gap=pp-ceil(Shi*xh,N);
      if (gapmin===null || gap<gapmin) {
        gapmin=gap; arg=[i,j];
      }
      if (gap<=0n) throw Error("failed "+i+","+j+" "+gap);
      boxes++;
    }
  }
  return {boxes,minimum_margin_units:String(gapmin),
          arg,scale:String(N)};
}
console.log(JSON.stringify(verify()));
