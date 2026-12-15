const Ps={1:[{"a":0,"b":0,"v":0,"degree":0,"c":"789115"},{"a":0,"b":1,"v":0,"degree":6,"c":"15712896"},{"a":0,"b":0,"v":1,"degree":6,"c":"-33621184"},{"a":2,"b":0,"v":0,"degree":10,"c":"-3685027840"},{"a":0,"b":2,"v":0,"degree":12,"c":"-4398776320"},{"a":0,"b":1,"v":1,"degree":12,"c":"2865500160"},{"a":2,"b":1,"v":0,"degree":16,"c":"-196689494016"},{"a":2,"b":0,"v":1,"degree":16,"c":"169934618624"},{"a":0,"b":3,"v":0,"degree":18,"c":"-224763576320"},{"a":0,"b":2,"v":1,"degree":18,"c":"285031792640"},{"a":4,"b":0,"v":0,"degree":20,"c":"-164666277888"},{"a":2,"b":2,"v":0,"degree":22,"c":"129106968576"},{"a":2,"b":1,"v":1,"degree":22,"c":"176519380992"},{"a":0,"b":4,"v":0,"degree":24,"c":"611252699136"},{"a":0,"b":3,"v":1,"degree":24,"c":"-611252699136"}]};
console.log(((function(Ps){
const gcdn=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){let c=a%b;a=b;b=c;}return a;};
function Q(n,d=1n){n=BigInt(n);d=BigInt(d);if(d<0n){n=-n;d=-d;}if(!d)throw Error("zero denominator");let g=gcdn(n,d);return[n/g,d/g];}
const A=([n,d],[a,b])=>Q(n*b+a*d,d*b),mul=([n,d],[a,b])=>Q(n*a,d*b),neg=([a,b])=>Q(-a,b),sub=(a,b)=>A(a,neg(b)),inv=([a,b])=>Q(b,a),div=(a,b)=>mul(a,inv(b)),pow=([a,b],p)=>Q(a**BigInt(p),b**BigInt(p)),abs=([a,b])=>Q(a<0n?-a:a,b),lt=(x,y)=>sub(x,y)[0]<0n;
const zz=Q(0),one=Q(1);
const low=mul(Q(6,4),pow(Q(3,4),5)), up=A(mul(Q(125,512),pow(Q(281,256),2)),pow(Q(1,4),24));if(!lt(up,low))throw Error("Rouchet failure");
const result=[];
for(const ss of [1]){
 const P=Ps[ss].map(t=>({...t,c:BigInt(t.c)})),degree=Math.max(...P.map(v=>v.degree)),J0=4,R=Q(1,4),rho=Q(1,64);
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
 result.push({s:ss,tailUpper:Number(remainder[0])/Number(remainder[1]),lower:Number(lowc[0])/Number(lowc[1]),threshold:64**6});
}
return result;}))(Ps));
console.log((()=>{
const T=64**6;function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function primePowers(n){let a=[];for(let p=2;p*p<=n;p++)if(n%p===0){let e=0;while(n%p===0){n/=p;e++;}a.push([p,e]);}if(n>1)a.push([n,1]);return a;}
function inv(a,p){let b=p,x=1n,y=0n;while(b){let q=a/b;[a,b]=[b,a%b];[x,y]=[y,x-q*y];}if(a!==1n)throw Error("nonunit");return (x%p+p)%p;}
function roots(W,sigma){
  let P=primePowers(W).map(([p,k])=>[p,4*k]);
  if(sigma===2){ if(P.length&&P[0][0]===2)P[0][1]++;else P.unshift([2,1]);}
  let L=[0n],D=1n;
  for(let [p,e] of P){
   const q=BigInt(p)**BigInt(e),z=(p!==2||e===2)?[1n,q-1n]:e===1?[1n]:[1n,q-1n,q/2n+1n,q/2n-1n];
   const V=inv(D%q,q), nn=[];
   for(let a of L)for(let b of z){let k=(((b-a)%q+q)%q*V)%q;nn.push(a+D*k);}
   L=nn;D*=q;
  }
  if(D!==BigInt(sigma)*BigInt(W)**4n)throw Error("bad CRT modulus");
  return L.map(Number);
}
const mods=[5,7,11,13,17,19,23,29,31,37,41,43].map(p=>[p,Array.from({length:p},(_,i)=>i**6%p),Array.from({length:p},(_,i)=>i**5%p)]);
let steps=0,eligible=0,afterMods=0,fullTests=0,Nmax=0,solutions=[];
for(let N=2;N**5<T;N++){
 Nmax=N;const B1=N**4;
 for(let sigma of [1,2]){
  if(sigma===1&&N%2===0)continue;const rho=sigma===1?2:1;
  const ceilingNumer=4n*BigInt(sigma)*BigInt(T),ceilingDenom=3n*BigInt(N);
  let lU=1n,hU=1n;while(hU*hU*ceilingDenom<ceilingNumer)hU*=2n;
  while(lU<hU){const m=(lU+hU)>>1n;if(m*m*ceilingDenom<ceilingNumer)lU=m+1n;else hU=m;}
  const Umax=Number(lU), vcheck=32n*lU**4n, co=BigInt(N*rho**6*sigma**5);
  let lo=1,hi=Umax;
  while(lo<hi){let m=Math.ceil((lo+hi)/2);if(co*BigInt(m)**6n<=vcheck)lo=m;else hi=m-1;}
  const Vmax=lo,D=sigma*B1,R=roots(N,sigma);
  if(Umax**2+Vmax**2>=2**53||D*Vmax>=2**53)throw Error("unsafe integral JS");
  for(let v=sigma===1?1:1;v<=Vmax;v+=sigma===1?1:2){
   if(gcd(v,N)!==1)continue;
   const vv=v*v;
   for(const a of R){
    let u=(a*v)%D;if(u<=v)u+=D*(1+Math.floor((v-u)/D));
    for(;u<=Umax;u+=D){
     steps++;
     if(sigma===2?u%2===0:(u-v)%2===0)continue;
     const uu=u*u,B=(uu-vv)/sigma;if(B*N>=T)break;
     const A=rho*u*v,C=(uu+vv)/sigma,B2=B/B1;
     if(!Number.isInteger(B2))throw Error("inexact CRT");
     eligible++;
     let ok=true;
     for(const [p,d,e] of mods){if((d[A%p]*(N%p)+(B2%p)-e[C%p])%p!==0){ok=false;break;}}
     if(!ok)continue;afterMods++;
     if(gcd(u,v)>1||gcd(N,B2)>1)continue;
     fullTests++;
     if(BigInt(A)**6n*BigInt(N)+BigInt(B2)===BigInt(C)**5n)solutions.push([u,v,N,sigma,A,B,C]);
    }
   }
  }
 }
}
return {T,Nmax,steps,eligible,afterMods,fullTests,solutions};})());
