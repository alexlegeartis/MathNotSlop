
'use strict';
const BIN=Array.from({length:10},(_,j)=>{let a=[1];for(let i=1;i<=j;i++)a[i]=a[i-1]*(j-i+1)/i;return a});
const D=2**26, BD=BigInt(D), Z=32*D, EPS=2**-42;
const abs=x=>x<0n?-x:x;
function gcd(a,b){a=abs(a);b=abs(b);for(;b;){let c=a%b;a=b;b=c;}return a;}
function prim(A){let g=0n;for(const x of A)g=gcd(g,x);return g>1n?A.map(x=>x/g):A;}
function trim(A){let i=0;while(i<A.length&&A[i]===0n)i++;return i===0?A:A.slice(i);}
function deriv(A){return A.slice(0,-1).map((x,i)=> x*BigInt(A.length-i-1));}
function prem(A,B){
 let R=A,L=abs(B[0]),S=B[0]<0n?-1n:1n;
 while(R.length>=B.length){
  let C=R[0]*S;let T=R.map((x,i)=>L*x-(i<B.length?C*B[i]:0n));R=prim(trim(T));
 }
 return R;
}
function gcdf(A,B){A=prim(A);B=prim(B);while(B.length){let R=prem(A,B);A=B;B=R;}if(A[0]<0n)A=A.map(x=>-x);return prim(A);}
function idiv(A,B){
 let R=A.slice(),Q=[];
 for(let i=0;i<=A.length-B.length;i++){
   if(R[i]%B[0]!==0n)throw Error('noninteger quotient');let a=R[i]/B[0];Q.push(a);for(let k=0;k<B.length;k++)R[i+k]-=a*B[k];
 }
 if(R.some(x=>x!==0n))throw Error('nonzero remainder');return Q;
}
const BIGN=[1n];for(let j=1;j<=15;j++)BIGN[j]=BIGN[j-1]*BD;
function sigB(A,U,Q=BD){
 let r=A[0],w=1n;
 for(let k=1;k<A.length;k++){w*=Q;r=r*U+A[k]*w;}
 return r<0n?-1:r>0n?1:0;
}
function sign(A,t){
 let x=t/D,u=A[0],b=Math.abs(u);for(let i=1;i<A.length;i++){u=u*x+A[i];b=b*x+Math.abs(A[i]);}
 if(u>EPS*(b+1))return 1;if(u< -EPS*(b+1))return -1;
 // All input coefficients are exactly represented integers. Use exact dyadic evaluation on ties.
 return sigB(Array.from(A,BigInt),BigInt(t));
}
function ball(A,t0,t1){
 // Interval enclosure using an exact dyadic center, Horner error, and absolute derivative bound at upper end.
 const h=Math.floor((t0+t1)/2),x=h/D,X=t1/D,
       W=Math.max(h-t0,t1-h)/D;
 let v=A[0],b=Math.abs(v),w=0;
 for(let i=1;i<A.length;i++){
   v=v*x+A[i];w=w*X+b;b=b*X+Math.abs(A[i]);
 }
 const e=W*w*(1+EPS)+EPS*(b+Math.abs(v)+1); return [v-e,v+e];
}
function sturm(A){
 let L=[prim(A),prim(deriv(A))];if(!L.at(-1).length){L.pop();return L}
 for(;;){let R=prem(L.at(-2),L.at(-1));if(!R.length)break;L.push(R.map(x=>-x));}return L;
}
function varAt(L,t,Q=BD){
 let s0=0,v=0;for(const A of L){let s=sigB(A,t,Q);if(s){if(s0&&s!==s0)v++;s0=s;}}
 return v;
}
function sturmRoots(A, l=0, r=Z, want4=true){
 let F=Array.from(A,BigInt),out=[],distinct=0,lt4=0;
 while(F.length>1){
  const G=gcdf(F,deriv(F)), S=G.length===1?F:idiv(F,G);
  const L=sturm(S), memo=new Map(), V=t=>{if(memo.has(t))return memo.get(t);const a=varAt(L,BigInt(t));memo.set(t,a);return a;};
  const vl=V(l),vr=V(r);if(vl-vr!==S.length-1)return null;
  if(want4){const nn=V(4*D)-vr;lt4+=nn;if(lt4>1)return null;}
  distinct+=S.length-1;
  function rec(a,b,va,vb){if(va===vb)return;if(b-a<=1){const at=sigB(S,BigInt(b))===0;for(let i=vb;i<va;i++)out.push(at&&va-vb===1?[b,b]:[a,b]);return;}
   const c=Math.floor((a+b)/2),vc=V(c);rec(a,c,va,vc);rec(c,b,vc,vb);
  }
  rec(l,r,vl,vr);
  if(G.length<=1)break;F=G;
 }
 out.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);return out;
}
function shortRoots(A,crit,stats){
 const j=A.length-1,out=[];
 let start=0;
 for(let i=0;i<j;i++){
   let a=start,b=(i===j-1?Z:crit[i][0]);start=(i===j-1?Z:crit[i][1]);
   if(a>=b){stats.sturm++;return sturmRoots(A)}
   const sa=sign(A,a),sb=sign(A,b);
   if(!sa||!sb||sa===sb){stats.sturm++;return sturmRoots(A)}
   while(b-a>1){
    let c=Math.floor((a+b)/2),s=sign(A,c);
    if(!s){a=b=c;break;}if(s===sa)a=c;else b=c;
   }
   if(a===b)out.push([a,a]);else out.push([a,b]);
 }
 if(j>=2){
  if(out[j-2][0]>4*D)return null;
  if(out[j-2][1]>4*D){stats.sturm++;return sturmRoots(A);}
 }
 return out;
}
function enumR(m,leaf,{mint=m,maxt=2*m+1,budget=1e9,trace=-1,allowed=null}={}){
 let c=new Array(m).fill(0),D0=BIN[m],A0=[null,...Array.from({length:m},(_,i)=>new Float64Array(i+2))],stat={nodes:0,sturm:0,trees:Array(m+1).fill(0),valid:0};
 function go(j,crit){
  const A=A0[j];A[0]=D0[j];for(let k=1;k<j;k++)A[k]=c[k-1]*BIN[m-k][j-k];A[j]=0;
  const M=j===1?18:Math.min(4+14*j/m,-c[0]*j/m);
  const Mp=Math.floor(M*D),around=ball(A,Mp-1,Mp+2);
  let lo=-around[1],hi=1e10;
  if(j&1)hi=-1;else lo=Math.max(lo,1);
  for(let i=0;i+1<j;i++){const B=ball(A,crit[i][0],crit[i][1]);if((j-i-1)&1)hi=Math.min(hi,-B[0]);else lo=Math.max(lo,-B[1]);}
  if(j>1&&crit[j-2][0]>4*D){const B=ball(A,4*D,4*D);hi=Math.min(hi,-B[0]);}
  let ll=Math.ceil(lo),uu=Math.floor(hi);
  if(j===1){ll=Math.max(ll,-maxt);uu=Math.min(uu,-mint);if(trace!==-1)ll=Math.max(ll,-trace),uu=Math.min(uu,-trace);}
  for(let a=ll;a<=uu;a++){
   c[j-1]=a;A[j]=a;if(!Number.isSafeInteger(a))throw Error('coefficient width');
   if(allowed){let z=0;for(let i=0;i<j;i++)if(c[i]%2)z|=1<<i;if(!allowed[-c[0]]?.[j].has(z))continue;}
   if(++stat.nodes>budget)throw 'budget';stat.trees[j]++;
   const R=shortRoots(A,crit,stat);if(!R)continue;
   if(j===m){stat.valid++;leaf(c,R);continue;}
   go(j+1,R);
  }
 }
 try{go(1,[])}catch(e){if(e!=='budget')throw e;stat.capped=true;}
 return stat;
}
function polySignAtRoot(P,R,box){
 const max=ball(R,box[0],box[1]);if(max[0]>0)return 1;if(max[1]<0)return -1;
 const A=Array.from(P,BigInt),B=Array.from(R,BigInt);
 if(gcdf(A,B).length>1)return 0; // A common root (even exterior) is impossible for a minimal Pisot polynomial of degree >=3.
 let l=BigInt(box[0]),h=BigInt(box[1]),q=BD,sl=sigB(A,l,q);
 if(l===h)return sigB(B,l,q);if(!sl)sl=sigB(deriv(A),l,q);if(!sigB(A,h,q))return sigB(B,h,q);
 const W=[...R].map(Math.abs);
 // Bisect Q's simple root. Use exact Lipschitz bounds for R on [0,32].
 const bnd=W.reduce((s,a,i)=>i===W.length-1?s:s+BigInt(a)*BigInt(W.length-i-1)*32n**BigInt(W.length-i-2),0n);
 let K=B.length-1;
 for(let i=0;i<300;i++){
  const mid=l+h; l*=2n;h*=2n;q*=2n;
  let f=A[0];for(let j=1,w=q;j<A.length;j++,w*=q)f=f*mid+A[j]*w;
  const v=f<0n?-1:f>0n?1:0;
  let g=B[0];for(let j=1,w=q;j<B.length;j++,w*=q)g=g*mid+B[j]*w;
  if(!v)return g<0n?-1:g>0n?1:0;
  const er=(h-l)*bnd*q**BigInt(K-1);if(g>er)return 1;if(g< -er)return -1;
  if(v===sl)l=mid;else h=mid;
 }
 throw Error('unresolved sign');
}
function maskOf(c){let mask=0;for(let j=0;j<c.length;j++)if(c[j]%2)mask|=1<<j;return mask;}
function pairSearch(A,n){
 const m=(n+1)>>1,e=n%2,mn=m-e,plus=A[m].plus,defs=A[mn].buckets;let visits=0,calls=0,retain=0,hit=[];
 for(const {p,c1,mask,rs} of plus){
   if(e&&(mask&(1<<(m-1))))continue;
   let keyMask=e? mask%(1<<(m-1)):mask;
   for(let d1=2-c1;d1<=3;d1+=2){if(d1< -1)continue;
    let an=(c1-d1)/2+1-e;if(an===0||Math.abs(an)>=8)continue;
    const items=defs.get((d1+32)*256+keyMask);if(!items)continue;
    outer:for(const q of items){
     visits++;if(!e&&q.at(-1)*p.at(-1)<=0)continue;
     for(let j=0;j<rs.length;j++){
       let v=polySignAtRoot(p,q,rs[j]);calls++;
       if(v!==(((m-j-1)&1)?-1:1))continue outer;
     }
     retain++;if(retain<=100)hit.push({Hplus:p,Hminus:q,an,a1:(c1+d1)/2});
    }
   }
 }
 return {n,visits,calls,retain,hit};
}
const A=[null];
function gen(m,opt={}){
 const buckets=new Map(),plus=[];let clusteredDistinct=0;
 const stat=enumR(m,(c,R)=>{
  const p=[1,...c],c1=c[0]+2*m,mask=maskOf(c),key=(c1+32)*256+mask;if(c1< -1||c1>3)throw Error('trace range');
  // Only the '+' list is used for m=8. It has no root at 0 or 4.
  if(m<=7){let a=buckets.get(key);if(!a){a=[];buckets.set(key,a);}a.push(p);}
  // Cplus is square-free on the circle; a nonsimple root necessarily shares/collides in the enclosures.
  if(sign(p,4*D)>=0)return;
  if(R.some((box,i)=>i>0&&box[0]<R[i-1][1])){
   const B=Array.from(p,BigInt);if(gcdf(B,deriv(B)).length===1)clusteredDistinct++;return;
  }
  if(sturmCountSimpleMaybe(p,R))plus.push({p,c1,mask,rs:R.slice(0,-1)});
 },opt);
 A[m]={plus,buckets};
 return {m,...stat,plus:plus.length,keys:buckets.size,clusteredDistinct};
}
function sturmCountSimpleMaybe(P,R){
 // Interior boxes with shared endpoint can be distinct; if there is any touching, certify using gcd.
 if(R.some((b,i)=>i>0&&b[0]===R[i-1][1])){
  const Q=Array.from(P,BigInt);return gcdf(Q,deriv(Q)).length===1;
 }
 return true;
}

function possiblePrefixes(B){
 const allowed={};
 for(let t=13;t<=17;t++){
  let c=16-t, P=Array.from({length:9},()=>new Set());
  for(let d=2-c;d<=3;d+=2){
   if(d< -1||c===d||Math.abs((c-d)/2)>=8)continue;
   for(let mask=0;mask<128;mask++){
    if(!B.has((d+32)*256+mask))continue;
    for(let j=1;j<=8;j++)P[j].add(mask&((1<<j)-1));
   }
  }
  allowed[t]=P;
 }
 return allowed;
}
function smaller(){
 for(let m=1;m<=7;m++){
  console.log(JSON.stringify(gen(m,{mint:Math.max(m,2*m-3)})));
  if(m>=2){
   if(m>2)console.log(JSON.stringify(pairSearch(A,2*m-2)));
   console.log(JSON.stringify(pairSearch(A,2*m-1)));
  }
 }
}

/* Optional argv[2], argv[3]: inclusive m=8 total traces, default 13..17.
   All other n≤14 streams are replayed no matter what m=8 slice is requested. */
smaller();console.log(JSON.stringify(pairSearch(A,14)));
const PFX=possiblePrefixes(A[7].buckets);
console.log(JSON.stringify({prefixes:Object.fromEntries(Object.entries(PFX).map(([t,v])=>[t,v.map(s=>s.size)]))}));
for(let tt=Number(process.argv[2]??13);tt<=Number(process.argv[3]??17);tt++){
 if(tt<13||tt>17||!Number.isInteger(tt))throw Error('bad trace argument');
 console.log(JSON.stringify({trace:tt,...gen(8,{trace:tt,mint:tt,maxt:tt,allowed:PFX})}));
 console.log(JSON.stringify({trace:tt,...pairSearch(A,15)}));
}

const P=[1,1,-1,-4,-6,-7,-7,-7,-6,-4,-2,-1,0,1,2,2,1];
function wtrans(P,s){
 let n=P.length-1,m=n/2,C=[...P,0];for(let i=0;i<=n;i++)C[i+1]+=s*P[n-i];
 const D=[C[0]];for(let j=1;j<C.length-1;j++)D[j]=C[j]-s*D[j-1];
 if(C.at(-1)!==s*D.at(-1)||D.some((a,i)=>a!==D[D.length-1-i]))throw Error('trace transform');
 let T=[2],U=[-2,1],H=Array(m+1).fill(0);H[0]=D[m];
 for(let j=1;j<=m;j++){
  for(let i=0;i<U.length;i++)H[i]+=D[m-j]*U[i];
  let W=Array(U.length+1).fill(0);for(let i=0;i<U.length;i++){W[i]-=2*U[i];W[i+1]+=U[i];}
  for(let i=0;i<T.length;i++)W[i]-=T[i];T=U;U=W;
 }
 return H.reverse();
}
const wp=wtrans(P,1),wm=wtrans(P,-1),rr=sturmRoots(wp);
const SS=rr.slice(0,-1).map(r=>polySignAtRoot(wp,wm,r));
console.log(JSON.stringify({P,wp,wm,rr,SS,boundary: sign(wp,0)*sign(wm,0),P1:P.reduce((a,b)=>a+b,0)}));
