const Ps={"1":[{"a":0,"b":1,"v":0,"degree":7,"c":"-675"},{"a":0,"b":0,"v":1,"degree":7,"c":"1255"},{"a":3,"b":0,"v":0,"degree":15,"c":"55168"},{"a":1,"b":2,"v":0,"degree":19,"c":"68800"},{"a":1,"b":1,"v":1,"degree":19,"c":"-48960"},{"a":4,"b":1,"v":0,"degree":27,"c":"-168960"},{"a":4,"b":0,"v":1,"degree":27,"c":"-29696"},{"a":2,"b":3,"v":0,"degree":31,"c":"-1945600"},{"a":2,"b":2,"v":1,"degree":31,"c":"913408"},{"a":0,"b":5,"v":0,"degree":35,"c":"-2064384"},{"a":0,"b":4,"v":1,"degree":35,"c":"2064384"}],"2":[{"a":0,"b":1,"v":0,"degree":7,"c":"45"},{"a":0,"b":0,"v":1,"degree":7,"c":"-65"},{"a":3,"b":0,"v":0,"degree":15,"c":"-512"},{"a":1,"b":2,"v":0,"degree":19,"c":"-704"},{"a":1,"b":1,"v":1,"degree":19,"c":"576"},{"a":4,"b":1,"v":0,"degree":27,"c":"-3072"},{"a":4,"b":0,"v":1,"degree":27,"c":"1024"},{"a":2,"b":3,"v":0,"degree":31,"c":"-4096"},{"a":2,"b":2,"v":1,"degree":31,"c":"4096"}]};
console.log(((function(Ps){
const gcdn=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){let c=a%b;a=b;b=c;}return a;};
function Q(n,d=1n){n=BigInt(n);d=BigInt(d);if(d<0n){n=-n;d=-d;}if(!d)throw Error("zero denominator");let g=gcdn(n,d);return[n/g,d/g];}
const A=([n,d],[a,b])=>Q(n*b+a*d,d*b),mul=([n,d],[a,b])=>Q(n*a,d*b),neg=([a,b])=>Q(-a,b),sub=(a,b)=>A(a,neg(b)),inv=([a,b])=>Q(b,a),div=(a,b)=>mul(a,inv(b)),pow=([a,b],p)=>Q(a**BigInt(p),b**BigInt(p)),abs=([a,b])=>Q(a<0n?-a:a,b),lt=(x,y)=>sub(x,y)[0]<0n;
const zz=Q(0),one=Q(1);
const low=mul(Q(7,4),pow(Q(11,16),6)), up=A(mul(Q(1,10),pow(Q(26,25),2)),pow(Q(2,5),21));if(!lt(up,low))throw Error("Rouchet failure");
const result=[];
for(const ss of [1,2]){
 const P=Ps[ss].map(t=>({...t,c:BigInt(t.c)})),degree=Math.max(...P.map(v=>v.degree)),J0=ss===1?5:1,R=Q(2,5),rho=ss===1?Q(1,5):Q(1,10);
 const E=ss===1?108:65,n0=degree+E+1,h=4,L=7*(5-ss),C=14n;
 const v0=(n=n0)=>Array(n).fill(0n);
 const U=(n=n0)=>{const b=v0(n);b[0]=1n;return b;};
 const conv=(x,y,n=n0)=>{const z=v0(n);for(let i=0;i<n;i++)if(x[i])for(let j=0;j<n-i;j++)if(y[j])z[i+j]+=x[i]*y[j];return z};
 function Ppow(x,k,n=n0){let z=U(n);for(;k;k>>=1){if(k&1)z=conv(z,x,n);if(k>1)x=conv(x,x,n);}return z;}
 const f=U(),g=U(),Ch=C**4n,Cl=C**BigInt(L);
 for(let n=1;n<n0;n++){
   let a=Ppow(f,7,n+1),b=Ppow(f,2,n+1),d=U(n+1);
   if(n>=L)a[L]+=Cl;
   for(let k=h;k<=n;k++)d[k]=Ch*b[k-h];
   const rem=Ppow(d,5,n+1)[n]-Ppow(a,2,n+1)[n];
   if(rem%C)throw Error("series f denom");
   f[n]=rem/C;
 }
 const u=Ppow(f,2);
 for(let n=1;n<n0;n++){const rem=(n>=h?Ch*u[n-h]:0n)-conv(g,g,n+1)[n];if(rem%2n)throw Error("series g denom");g[n]=rem/2n;}
 const fg=Array.from({length:7},(_,a)=>{const b=Ppow(f,a);return[b,conv(b,g)];});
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
 if(!lt(cap,Q(ss===1?2:4)))throw Error("small positive value fails");
 result.push({s:ss,tailUpper:Number(remainder[0])/Number(remainder[1]),lower:Number(lowc[0])/Number(lowc[1]),threshold:(ss===1?5:10)**7});
}
return result;}))(Ps));
console.log((()=>{
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
const reports=[];
for(const s of [1,2]){
 const T=(s===1?5:10)**7,l=5-s, k=s,Cmax=Math.ceil(4*T/(3*2**s));
 const sp=new Int32Array(Cmax+1);
 for(let p=2;p<=Cmax;p++)if(!sp[p])for(let v=p;v<=Cmax;v+=p)if(!sp[v])sp[v]=p;
 const Wlist=B=>{let n=B,ds=[1];while(n>1){let p=sp[n],e=0;do{n/=p;e++;}while(n%p===0);if(e%l===0){let a=1;for(let c=0;c<e/l;c++)a*=p;ds=ds.concat(ds.map(d=>d*a));}}return ds.slice(1);};
 if(65536n**7n<=BigInt(Cmax)**5n)throw Error("wrong orientation cutoff");
 let primitive=0,orientations=0,splits=0,checks=0;let sol=[];
 for(let u=2;u*u+1<=Cmax;u++)for(let v=(u%2===0?1:2);v<u;v+=2){
   const C=u*u+v*v;if(C>Cmax||gcd(u,v)>1)continue;primitive++;
   const e=2*u*v,o=u*u-v*v;
   for(const [A,B] of [[e,o],[o,e]]){
    if(A>65536)continue;orientations++;
    const Ct=BigInt(C)**5n, Ar=BigInt(A)**7n;
    if(Ar>=Ct)continue;
    for(const W of Wlist(B)){splits++;const N=W**k,B1=W**l,B2=B/B1;
      if(B*N>=T)continue;
      checks++;if(Ar*BigInt(N)**2n+BigInt(B2)**BigInt(s)===Ct)sol.push([u,v,A,B,C,N,s]);
    }
   }
 }
 reports.push({s,Cmax,primitive,orientations,splits,checks,sol});
}
return reports;})());
