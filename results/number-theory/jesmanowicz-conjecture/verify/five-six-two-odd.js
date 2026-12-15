const Ps={2:[{"a":0,"b":0,"v":0,"c":"2806364506747","degree":0},{"a":0,"b":1,"v":0,"c":"-88140168576","degree":6},{"a":0,"b":0,"v":1,"c":"161203813184","degree":6},{"a":2,"b":0,"v":0,"c":"5589973004288","degree":10},{"a":0,"b":2,"v":0,"c":"7116120129536","degree":12},{"a":0,"b":1,"v":1,"c":"-5265448759296","degree":12},{"a":2,"b":1,"v":0,"c":"80333947305984","degree":16},{"a":2,"b":0,"v":1,"c":"-35572783218688","degree":16},{"a":0,"b":3,"v":0,"c":"100895946440704","degree":18},{"a":0,"b":2,"v":1,"c":"-103721896247296","degree":18},{"a":4,"b":0,"v":0,"c":"34469949997056","degree":20},{"a":2,"b":2,"v":0,"c":"207936804618240","degree":22},{"a":2,"b":1,"v":1,"c":"-115272201535488","degree":22},{"a":0,"b":4,"v":0,"c":"185329206165504","degree":24},{"a":0,"b":3,"v":1,"c":"-185329206165504","degree":24}]};
console.log(((function(Ps){
const gcdn=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){let c=a%b;a=b;b=c;}return a;};
function Q(n,d=1n){n=BigInt(n);d=BigInt(d);if(d<0n){n=-n;d=-d;}if(!d)throw Error("zero denominator");let g=gcdn(n,d);return[n/g,d/g];}
const A=([n,d],[a,b])=>Q(n*b+a*d,d*b),mul=([n,d],[a,b])=>Q(n*a,d*b),neg=([a,b])=>Q(-a,b),sub=(a,b)=>A(a,neg(b)),inv=([a,b])=>Q(b,a),div=(a,b)=>mul(a,inv(b)),pow=([a,b],p)=>Q(a**BigInt(p),b**BigInt(p)),abs=([a,b])=>Q(a<0n?-a:a,b),lt=(x,y)=>sub(x,y)[0]<0n;
const zz=Q(0),one=Q(1);
const low=mul(Q(6,4),pow(Q(3,4),5)), up=A(mul(Q(125,512),pow(Q(281,256),2)),pow(Q(1,4),18));if(!lt(up,low))throw Error("Rouchet failure");
const result=[];
for(const ss of [2]){
 const P=Ps[ss].map(t=>({...t,c:BigInt(t.c)})),degree=Math.max(...P.map(v=>v.degree)),J0=4,R=Q(1,4),rho=Q(1,1024);
 const E=48,n0=degree+E+1,h=2,L=6*(5-ss),C=12n;
 const v0=(n=n0)=>Array(n).fill(0n);
 const U=(n=n0)=>{const b=v0(n);b[0]=1n;return b;};
 const conv=(x,y,n=n0)=>{const z=v0(n);for(let i=0;i<n;i++)if(x[i])for(let j=0;j<n-i;j++)if(y[j])z[i+j]+=x[i]*y[j];return z};
 function Ppow(x,k,n=n0){let z=U(n);for(;k;k>>=1){if(k&1)z=conv(z,x,n);if(k>1)x=conv(x,x,n);}return z;}
 const f=U(),g=U(),Ch=C**2n,Cl=C**BigInt(L);
 for(let n=1;n<n0;n++){
   let a=Ppow(f,6,n+1),b=Ppow(f,2,n+1),d=U(n+1);
   if(n>=L)a[L]+=Cl;
   for(let k=h;k<=n;k++)d[k]=Ch*b[k-h];
   const rem=Ppow(d,5,n+1)[n]-Ppow(a,2,n+1)[n];
   if(rem%C)throw Error("series f denom");
   f[n]=rem/C;
 }
 const u=Ppow(f,2);
 for(let n=1;n<n0;n++){const rem=(n>=h?Ch*u[n-h]:0n)-conv(g,g,n+1)[n];if(rem%2n)throw Error("series g denom");g[n]=rem/2n;}
 const fg=Array.from({length:6},(_,a)=>{const b=Ppow(f,a);return[b,conv(b,g)];});
 function coeff(j){
  let d=0n;for(const v of P){if(j+v.degree<0)continue;d+=v.c*fg[v.a][v.v][j+v.degree]*C**BigInt(degree-v.degree);}
  return Q(d,C**BigInt(degree+j));
 }
 for(let j=-degree;j<J0;j++)if(coeff(j)[0]!==0n)throw Error("cancellation fails");
 const M0=P.reduce((acc,v)=>A(acc,mul(abs(Q(v.c)),mul(pow(R,degree-v.degree),pow(Q(5,4),v.a+v.v)))),zz);
 const remainder=div(mul(M0,div(pow(rho,E-J0),pow(R,degree+E))),sub(one,div(rho,R)));
 let lowc=coeff(J0),upc=abs(lowc);
 for(let j=J0+1;j<E;j++){
    const z=coeff(j),a=mul(z,pow(rho,j-J0));
    if(z[0]<0n)lowc=A(lowc,a);
    upc=A(upc,abs(a));
 }
 if(!lt(zz,sub(lowc,remainder)))throw Error("positive sign fails s="+ss);
 const cap=mul(A(upc,remainder),pow(rho,J0));
 if(!lt(cap,Q(1)))throw Error("small positive value fails");
 result.push({s:ss,tailUpper:Number(remainder[0])/Number(remainder[1]),lower:Number(lowc[0])/Number(lowc[1]),threshold:1024**6});
}
return result;}))(Ps));
console.log(
(()=>{
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function sqrt(a){if(a<2n)return a;let x=1n<<BigInt((a.toString(2).length+1)>>1);while(true){let y=(x+a/x)>>1n;if(y>=x)return x;x=y;}}
function ceildiv(a,b){return a>=0n?(a+b-1n)/b:a/b;}
function floordiv(a,b){return a>=0n?a/b:(a-b+1n)/b;}
const Jmax=1024n**6n,Tcap=2*1024**2,Q=10n**25n,p=sqrt(2n*Q*Q);
if(!(p*p<2n*Q*Q&&(p+1n)**2n>2n*Q*Q))throw Error("sqrt2 enclosure");
let wtested=0,small=0,pairs=0,intervals=0,squares=0,forced=0,solutions=[],uniqueIntervals=[];
function check(U,V,W){if(U<=V||U%2n===0n||V%2n===0n||gcd(U,V)!==1n)return;
  let u=U*U,v=V*V,A=U*V,B=(u-v)/2n,C=(u+v)/2n,D=W**3n,N=W*W;
  if(B%D||B*N>=Jmax)return;let B2=B/D;
  if(gcd(B2,W)!==1n)return;forced++;
  if(A**6n*N+B2*B2===C**5n)solutions.push([U,V,W].map(String));}
for(let w=2;BigInt(w)**5n<Jmax;w++){wtested++;const W=BigInt(w),D0=128n*W*W*Q;
 for(let v=1;w*v<Tcap;v+=2){
  let V=BigInt(v),t=BigInt(w*v);
  if(t<5n){small++;for(let u=3;u<=9;u+=2)check(BigInt(u),V,W);continue;}
  pairs++;
  // Interval for U², with exact √2 bounds and the analytic radius 23/(128 W³V).
  const b=256n*t*t*t-15n*t,c=160n*t*t+10n,z=2n*t,d=D0*t;
  const L=z*(p*b-Q*c)-23n*Q,H=z*((p+1n)*b-Q*c)+23n*Q;
  const ml=ceildiv(L,d),mh=floordiv(H,d);
  if(ml>mh)continue;intervals++; uniqueIntervals.push([w,v,String(ml)]);
  if(ml!==mh)throw Error("not a singleton");
  if(ml<=0n)continue;const U=sqrt(ml);if(U*U!==ml)continue;squares++;
  check(U,V,W);
 }
}
return {wtested,small,pairs,intervals,squares,forced,solutions,uniqueIntervals};})());
