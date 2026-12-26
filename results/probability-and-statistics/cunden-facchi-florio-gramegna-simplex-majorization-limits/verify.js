// All decisions use integer interval bounds; the floating-point angle is merely a proposed integer.
// Verify the rational upper bound on pi by Machin's identity using alternating arctan series.
{
 const Q=10n**25n; function atanBounds(q){let lo=0n,hi=0n;for(let k=0;k<14;k++){let den=BigInt(2*k+1)*q**BigInt(2*k+1);let a=Q/den,b=(Q+den-1n)/den;if(k%2===0){lo+=a;hi+=b}else{lo-=b;hi-=a}}let den=29n*q**29n;hi+=(Q+den-1n)/den;return [lo,hi]}
 const a=atanBounds(5n),b=atanBounds(239n),pHi=16n*a[1]-4n*b[0];if(pHi*10n**15n>=3141592653589794n*Q)throw Error("pi bound not certified");
}
function verify(n=10000,M=100000){
const Q=10n**30n,HH=48;
const floorLog=(a,b)=>{if(a===b)return 0n;let p=a-b,q=a+b,p2=p*p,q2=q*q,S=0n,P=p,R=q;for(let k=0;k<HH;k++){S+=Q*P/(BigInt(2*k+1)*R);P*=p2;R*=q2}return 2n*S};
const log2=floorLog(2n,1n),logerr=BigInt(2*HH+1);
const Llo=[],Lhi=[],Alo=[],Blo=[],Bhi=[],Bd=[],Ad=[],Ld=[];
for(let j=1;j<n;j++){let v=BigInt(j),m=0n,u=BigInt(n);while(2n*v<=u){v*=2n;m++}let l=m*log2+floorLog(u,v),h=l+(m+1n)*logerr;Llo[j]=l;Lhi[j]=h;let ulo=Q*BigInt(n-j)/BigInt(j),uhi=ulo+1n;Alo[j]=ulo-h;let ahi=uhi-l;Blo[j]=2n*Alo[j]-(h*h+Q-1n)/Q;Bhi[j]=2n*ahi-l*l/Q;if(!(Alo[j]>0n&&Blo[j]>0n))throw Error("interval not positive "+j);Bd[j]=Number(Blo[j])/Number(Q);Ad[j]=Number(Alo[j])/Number(Q);Ld[j]=Number(Llo[j])/Number(Q)}
const sine2=[0n],fac=[1n]; for(let i=1;i<=13;i++)fac[i]=fac[i-1]*BigInt(i);
const q=2n*BigInt(M)*10n**15n,den=q**13n*fac[13],coef=[];
for(let r=0;r<=6;r++)coef[r]=(r%2?-1n:1n)*(fac[13]/fac[2*r+1])*q**BigInt(12-2*r);
for(let k=1;k<M;k++){let p=3141592653589794n*BigInt(k),p2=p*p,h=coef[6];for(let r=5;r>=0;r--)h=coef[r]+p2*h;let z=(Q*p*h+den-1n)/den;if(z>Q)z=Q;sine2[k]=z*z} sine2[M]=Q*Q;
let total=0,corrections=0,start=Date.now();
for(let i=2;i<n;i++){let bq=Blo[i]*Q,bhi=Bhi[i],alo=Alo[i],lhi=Lhi[i],b=Bd[i],a=Ad[i],l=Ld[i];
 for(let j=1;j<i;j++){
 let rho=(b+(Ld[j]-l)*a)/Math.sqrt(b*Bd[j]);
 let k=Math.min(M,Math.max(0,Math.floor(Math.asin(Math.min(1,Math.max(0,rho)))*2*M/Math.PI)));
 if(Llo[j]<lhi)throw Error("negative log-difference");let C=bq+(Llo[j]-lhi)*alo;if(C<0n)throw Error("negative C");
 let c2=C*C,prod=bhi*Bhi[j];
 while(k>0&&c2<prod*sine2[k]){k--;corrections++}
 total+=(j===i-1?1:2)*k;
 }
}
let threshold=M*n*n/2;
return {n,M,total,threshold,margin:total-threshold,varLower:total/4/M/n/n,corrections,elapsed:(Date.now()-start)/1000}
}
const res=verify(); console.log(res); if (!(res.total>res.threshold)) throw Error("not certified");
