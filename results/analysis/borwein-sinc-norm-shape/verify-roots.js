
const N=16384, PI=3.141592653589793, NS=48*N, h=PI/N, ln2=.6931471805599453;
const f64=new Float64Array(1), ui=new Uint32Array(f64.buffer);
if(new Uint8Array(new Uint16Array([1]).buffer)[0]!==1)throw Error('little endian required');
function log(a){
 if(!(a>1e-10 && a<1e6)) throw Error('log range');
 f64[0]=a;
 const e=(ui[1]>>>20)-1023;
 ui[1]=(ui[1]&1048575)|1072693248;
 const z=(f64[0]-1)/(f64[0]+1), z2=z*z;
 let v=0;
 for(let j=35;j>=1;j-=2) v=1/j+z2*v;
 return 2*z*v+e*ln2;
}
const E=[1];for(let j=1;j<=16;j++)E.push(E[j-1]/j);
const F=[1];for(let j=1;j<=12;j++)F.push(-F[j-1]/((2*j)*(2*j+1)));
const D=[1];for(let q=1;q<1024;q++)D.push(D[q-1]/2);
function pow(a,n){let r=1;for(let i=0;i<n;i++)r*=a;return r;}
function ex(a){
 const q=Math.floor(a/ln2);
 if(q<0||q>=D.length) throw Error('range');
 const r=q*ln2-a;
 let v=E[16];
 for(let j=15;j>=0;j--)v=E[j]+r*v;
 return v*D[q];
}
const xS=new Float64Array(NS), kS=new Float64Array(48);
for(let k=1;k<48;k++)kS[k]=log(k*PI);
for(let k=0;k<48;k++) for(let i=0;i<N;i++){
 const t=(i+.5)/N, a=Math.min(t,1-t), z=pow(PI*a,2);
 let v=F[12];
 for(let j=11;j>=0;j--) v=F[j]+z*v;
 xS[k*N+i]=-log(a*v/(k+t));
 if(!(xS[k*N+i]>0 && xS[k*N+i]<20)) throw Error('s');
}
function moments(p,K){
 const M=[0,0,0,0,0], L=[],U=[];
 for(let i=0;i<K*N;i++){
  const s=xS[i]; let w=ex(p*s);
  for(let m=0;m<5;m++){M[m]+=w;w*=s;}
 }
 const pad=1e-7;
 for(let m=0;m<5;m++){
  const t=m/p;
  let v=m?pow(t,m)*ex(m):1, tv=(m?2:1)*v;
  for(let k=1;k<K;k++){
   const a=Math.max(t,kS[k]-1e-11);
   tv+=4*(m?pow(a,m):1)*ex(p*a);
  }
  L[m]=M[m]*h-h*tv/2-pad;
  U[m]=M[m]*h+h*tv/2+pad;
 }
 return [L,U];
}
function attempt(a,b,mode){
 const K=mode===2?8:4,p=(a+b)/2;
 const [L,U]=moments(p,K);
 // |d M_i / dp| bound using local computed moment at a >= actual midpoint moment,
 // and s^m e^{-a s} <= exp((p-a)*20) times midpoint moment is not a bound for unbounded s:
 // control with split s<=20 and s>20, using finite segment length and decreasing s^m e^{-as} beyond 20.
 const H=U.map((v,m)=>(v/ex((p-a)*20)+K*PI*(pow(20,m))*ex(a*20))*(1+1e-9)+1e-7);
 const d=(b-a)/2;
 if(mode===0){
  const J=L[2]-U[1]/p-U[0]/(4*p*p);
  const deriv=H[3]+H[2]/a+1.25*H[1]/pow(a,2)+.5*H[0]/pow(a,3);
  return J-d*deriv*(1+1e-9)-1e-7;
 }
 if(mode===1){
  const J=-L[3]+1.5*U[2]/p+.75*U[1]/pow(p,2)+.375*U[0]/pow(p,3);
  const deriv=H[4]+1.5*H[3]/a+2.25*H[2]/pow(a,2)+1.875*H[1]/pow(a,3)+1.125*H[0]/pow(a,4);
  return -J-d*deriv*(1+1e-9)-1e-7;
 }
 const X=K*PI, logX=log(X), u=a-1;
 const tail=ex(u*logX)/u*(pow(logX,2)+2*logX/u+2/pow(u,2));
 const J=U[2]-L[1]/p-L[0]/(4*p*p);
 const deriv=H[3]+H[2]/a+1.25*H[1]/pow(a,2)+.5*H[0]/pow(a,3);
 return -J-d*deriv*(1+1e-9)-tail*(1+1e-9)-1e-7;
}
function run(a,b,mode){
 let st=[[a,b,0]],n=0,min=Infinity,depth=0,fail=null;
 while(st.length){
  const [x,y,j]=st.pop(), z=(x+y)/2, m=attempt(x,y,mode);
  if(m>0){n++;min=Math.min(min,m);depth=Math.max(depth,j);continue}
  if(j===15){fail=[x,y,m];break}
  st.push([x,z,j+1],[z,y,j+1]);
 }
 return {mode,n,min,depth,fail,remaining:st.length};
}

function bracket(p,mode,K){
 const [L,U]=moments(p,K), X=K*PI, g=log(X), u=p-1, factor=ex(u*g)/u;
 if(mode===1){
  const lo=L[0]/(2*p)-U[1]-factor*(g+1/u)*(1+1e-9)-1e-7;
  const hi=U[0]/(2*p)-L[1]+1e-7;
  return [p,mode,lo,hi];
 }
 const lo=L[2]-U[1]/p-U[0]/(4*p*p)-1e-7;
 const hi=U[2]-L[1]/p-L[0]/(4*p*p)+factor*(g*g+2*g/u+2/(u*u))*(1+1e-9)+1e-7;
 return [p,mode,lo,hi];
}
for(const [p,m,k] of [[429/128,1,48],[431/128,1,48],[571/128,2,24],[573/128,2,24]]) console.log(JSON.stringify(bracket(p,m,k)));
