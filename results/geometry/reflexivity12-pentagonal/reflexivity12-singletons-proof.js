/* Exact replay for the singleton-ear pentagonal cases of 12-point reflexivity.
   No dependencies. Node.js >= 18.
   node reflexivity12-singletons-proof.js --both        (default)
   node reflexivity12-singletons-proof.js --two-single
   node reflexivity12-singletons-proof.js --one-three
   This source does not rerun or replace the separate two-point-ear proof.
*/
"use strict";
const check=(x,m)=>{if(!x)throw Error(m);};
const flag=s=>(globalThis.process?.argv??[]).includes(s);
function put(A,n,i,j,k,s){A[(i*n+j)*n+k]=A[(j*n+k)*n+i]=A[(k*n+i)*n+j]=s;A[(i*n+k)*n+j]=A[(k*n+j)*n+i]=A[(j*n+i)*n+k]=-s}
function fromPoints(P){let n=P.length,A=new Int8Array(n**3);for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){let [x,y]=P[i],[p,q]=P[j],[s,t]=P[k],z=Math.sign((p-x)*(t-y)-(q-y)*(s-x));if(!z)throw Error("collinear");put(A,n,i,j,k,z)}return A}
function hull(A,n,mask=(1<<n)-1){let N=[],m=0,last;for(let i=0;i<n;i++)if(mask>>i&1)for(let j=0;j<n;j++)if(i!==j&&(mask>>j&1)){let b=true;for(let k=0;k<n;k++)if(k!==i&&k!==j&&(mask>>k&1)&&A[(i*n+j)*n+k]<0){b=false;break} if(b){if(N[i]!==undefined)return null;N[i]=j;m++;last=i}}if(m<3)return null;let H=[],k=last;do{H.push(k);k=N[k];if(k===undefined||H.length>m)return null}while(k!==last);return H.length===m?H:null}
function test(A,n,P,K=3){
 let r=0,O=(i,j,k)=>A[(i*n+j)*n+k];
 for(let i=0;i<n;i++){let a=P[i],b=P[(i+1)%n];r+=+(O(a,b,P[(i+2)%n])<0);if(r>K)return false;
 for(let j=i+2;j<n;j++)if(i||j!==n-1){let u=P[j],v=P[(j+1)%n];if(O(a,b,u)!==O(a,b,v)&&O(u,v,a)!==O(u,v,b))return false}}
 return true;
}
function oracle(A,n,K=3,mark=null,cap=1){
 let H=hull(A,n),calls=0,cnt=0,first=null;if(!H)return {first,cnt,calls};
 if(mark){let j=H.findIndex((x,i)=>x===mark[0]&&H[(i+1)%H.length]===mark[1]||x===mark[1]&&H[(i+1)%H.length]===mark[0]);if(j<0)throw Error("mark not on hull");H=H.slice(j).concat(H.slice(0,j))}
 let P=new Int8Array(n),L=new Int8Array(n),x=H[0],all=(1<<n)-1;L.fill(-1);H.forEach((v,j)=>L[v]=j);P[0]=x;
 const O=(i,j,k)=>A[(i*n+j)*n+k],C=(a,b,u,v)=>O(a,b,u)!==O(a,b,v)&&O(u,v,a)!==O(u,v,b);
 function rec(i,U,h,r){
  calls++;let v=P[i-1],a=i>1?P[i-2]:x;
  if(i===n){if(r+ +(O(a,v,x)<0)+ +(O(v,x,P[1])<0)>K)return;for(let j=1;j<n-2;j++)if(C(v,x,P[j],P[j+1]))return;if(!cnt)first=Array.from(P);cnt++;return}
  for(let M=all^U;M;M&=M-1){const bit=M&-M,b=31-Math.clz32(bit),l=L[b];if(l>=0&&l!==h)continue;const q=r+ +(i>1&&O(a,v,b)<0);if(q>K)continue;let ok=true;for(let j=0;j+2<i;j++)if(C(v,b,P[j],P[j+1])){ok=false;break}if(!ok)continue;P[i]=b;rec(i+1,U|bit,h+ +(l===h),q);if(cnt>=cap)return}
 }
 if(mark){P[1]=H[1];rec(2,(1<<x)|(1<<P[1]),2,0)}else rec(1,1<<x,1,0);
 return {first,cnt,calls};
}
function extend(A,n,cb,filter=true,req=[],early=null) {
 const B=new Int8Array((n+1)**3),N=n+1,all=(1<<n)-1,dom=[],t=[];
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)put(B,N,i,j,k,A[(i*n+j)*n+k]);
 for(let i=0;i<n;i++){
  let D=[],S=new Int32Array(n),mask=all^(1<<i);
  for(let j=0;j<n;j++)if(i!==j){let x=1<<j;for(let k=0;k<n;k++)if(k!==i&&k!==j&&A[(i*n+k)*n+j]>0)x|=1<<k;D.push(x,mask^x);}
  if(new Set(D).size!==D.length)throw Error("invalid ray rotation");
  for(let l=0;l<D.length;l++)for(let j=0;j<n;j++)if(D[l]>>j&1)S[j]|=1<<l;
  dom.push(D);t.push(S);
 }
 const choice=new Int32Array(n);let leaves=0,pass=0,nodes=0;
 const pc=s=>{s-=s>>>1&0x55555555;s=(s&0x33333333)+(s>>>2&0x33333333);return ((s+(s>>>4)&0x0f0f0f0f)*0x1010101)>>>24};
 const s=(i,j)=>(choice[i]>>j&1)?1:-1;
 function final(){
  // Acyclic on the new four-element subsets and the rank-two relations at the new pivot.
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)if(s(i,j)===s(j,k)&&s(j,k)===-s(i,k)&&s(i,j)===-A[(i*n+j)*n+k])return false;
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)for(let l=k+1;l<n;l++){const x=s(i,j)*s(k,l);if(x===-s(i,k)*s(j,l)&&x===s(i,l)*s(j,k))return false}
  return true;
 }
 function rec(M,V){
  nodes++;
  if(early&&M!==all&&early(M,V,choice,t))return;
  if(M===all){leaves++;if(filter&&!final())return;pass++;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)put(B,N,i,j,n,s(i,j));return cb(B,N);}
  let i=-1,z=99;
  for(let j=0;j<n;j++)if(!(M>>j&1)){let c=pc(V[j]);if(c<z){i=j;z=c}}
  for(let d=V[i];d;d&=d-1){let row=dom[i][31-Math.clz32(d&-d)],m=M|(1<<i),W=V.slice(),ok=true;for(let j=0;j<n;j++)if(!(m>>j&1)){W[j]&=(row>>j&1)?~t[j][i]:t[j][i];if(!W[j]){ok=false;break}}if(!ok)continue;
   choice[i]=row;if(rec(m,W)===true)return true;
  }
 }
 const W=new Int32Array(n).fill((1<<(2*n-2))-1);for(const [i,j,s] of req){W[i]&=s>0?t[i][j]:~t[i][j];W[j]&=s<0?t[j][i]:~t[j][i];}rec(0,W);
 return {leaves,pass,nodes};
}
function normal(A,n,mirror=true){const H=hull(A,n);if(!H)return null;let best=null;
 for(const a of H)for(let d=1;d>=(mirror?-1:1);d-=2){let p=[];for(let b=0;b<n;b++)if(b!==a)p.push(b);
 p.sort((b,c)=>-d*A[(a*n+b)*n+c]);p.unshift(a);
 let key='';
 for(let i=1;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)key+= A[(p[i]*n+p[j])*n+p[k]]*d>0?'1':'0';
 if(best===null||key<best)best=key;}
 return best;
}
function fromNormal(key,n){let A=new Int8Array(n**3),z=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)put(A,n,i,j,k,i===0?1:key[z++]==='1'?1:-1);return A;}
function verifyCapMode(key,kCap=2,maxReflex) {
 const [e,ss]=key.split(':'),n0=+e+1;let init=new Int8Array(n0**3),idx=0;
 const a=0,b=n0-1,q=n0,req=[];
 for(let i=0;i<n0;i++) for(let j=i+1;j<n0;j++)for(let k=j+1;k<n0;k++)put(init,n0,i,j,k,ss[idx++]==='1'?1:-1);
 const old=[...Array(n0).keys()],R=old.concat(q),N=n0+1+kCap;
 const oldCost=old.slice(1,-1).reduce((r,v)=>r+(init[((v-1)*n0+v)*n0+v+1]<0),0);
 if(maxReflex===undefined)maxReflex=oldCost+1;
 // q is right of the lid and Aq, qB are hull edges.
 req.push([a,b,-1]);for(let z=1;z<b;z++)req.push([z,a,1],[b,z,1]);
 const cap=[[a,q,1],[q,b,1],[b,a,1]];
 let parsed=0,results=[],bad=0,branch=new Map();
 function smallWitness(B,n) {
   const O=(u,v,w)=>B[(u*n+v)*n+w];
   const cross=(u,v,w,z)=>O(u,v,w)*O(u,v,z)<0&&O(w,z,u)*O(w,z,v)<0;
   const links=new Uint8Array(n*n);
   const rad=(s,t)=>{const i=R.indexOf(s);if(i<0)return true;
     const prev=R[(i+R.length-1)%R.length],next=R[(i+1)%R.length];
     if(t===prev||t===next)return true;
     const l=O(prev,s,t)<0,r=O(s,next,t)<0;
     return O(prev,s,next)<0?l&&r:l||r;};
   for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
      if(!rad(i,j)||!rad(j,i))continue;
      if(R.some((w,z)=>cross(i,j,w,R[(z+1)%R.length])))continue;
      links[i*n+j]=links[j*n+i]=1;
   }
   const P=[a],nM=(1<<n)-1;let sol=null;
   function rec(M,r){
      const x=P[P.length-1],y=P[P.length-2];
      for(let j=0;j<n;j++){
        if(M>>j&1|| !links[x*n+j] || j===b&&(M|1<<j)!==nM)continue;
        const nr=r+(y!==undefined&&O(y,x,j)<0);if(nr>maxReflex)continue;
        let miss=false;for(let k=0;k<P.length-2;k++)if(cross(x,j,P[k],P[k+1])){miss=true;break}
        if(miss)continue;
        P.push(j);if(j===b){sol=P.slice();return true}if(rec(M|1<<j,nr))return true;P.pop();
      }
   }
   rec(1,0);return sol;
 }
 function cc(A,n){
   if(n===N) {
     const x=smallWitness(A,n);
     parsed++;
     if(!x){
       let signature='';for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)signature+=A[(i*n+j)*n+k]>0?'1':'0';
       bad++; results.push({signature,n});
     }else branch.set(x.join(','),1+(branch.get(x.join(','))||0));
     return;
   }
   const C=cap.slice();
   if(n>n0+1&&kCap===2)C.push([a,n0+1,1]);
   extend(A,n,cc,true,C);
 }
 extend(init,n0,cc,true,req);
 return {key,oldCost,maxReflex,parsed,bad,witnessCount:branch.size,detail:results};
}



function localPocketTypes(upTo=6) {
 let types=new Set([""]),result=[];
 for(let n=3;n<=upTo;n++){
   const keys=new Map();
   for(const k of types){
     const A=fromNormal(k,n),H=hull(A,n), P=[];
     const gen=(a,b,U,cur=0)=>{
       if(U===(1<<n)-1){
         const L=[a,...P,b];if(!test(A,n,L,100))return;
         const f=[],fbar=[];let j=0;
         for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)for(let w=v+1;w<n;w++){
           f.push(+ (A[(L[u]*n+L[v])*n+L[w]]>0));
           fbar.push(+ (A[(L[n-1-u]*n+L[n-1-v])*n+L[n-1-w]]<0));
         }
         let x=f.join(""),y=fbar.join("");if(y<x)x=y;
         const mode=(n-1)+":"+x;
         if(!keys.has(mode))keys.set(mode,cur+(P.length&&A[((P[P.length-2]??a)*n+P[P.length-1])*n+b]<0));
         return;
       }
       for(let z=0;z<n;z++)if(!(U>>z&1)){
         const prev=P[P.length-1]??a,pp=P[P.length-2]??a;
         P.push(z);gen(a,b,U|1<<z,cur+(P.length>1&&A[(pp*n+prev)*n+z]<0));P.pop();
       }
     };
     for(let i=0;i<H.length;i++){
       const a=H[i],b=H[(i+1)%H.length];
       gen(a,b,(1<<a)|(1<<b));
     }
   }
   result.push([n,[...keys]]);
   if(n===upTo)break;
   const t=new Set();
   for(const k of types)extend(fromNormal(k,n),n,(B,N)=>t.add(normal(B,N))&&undefined);
   types=t;
 }
 return result;
}

function twoOneCore(){
 let types=new Set([""]);const trace=[1];
 for(let n=3;n<8;n++){
   const t=new Set();
   for(const z of types){const A=fromNormal(z,n);extend(A,n,(B,N)=>t.add(normal(B,N))&&undefined);}
   types=t;trace.push(t.size);
 }
 const n=8,ways=[0,0,0],miss=[],cnt4=[0,0,0,0],shortWays=[0,0,0,0,0,0,0,0],sm=new Map();
 for(const k of types) {
   const A=fromNormal(k,n),H=hull(A,n);if(H.length!==3)continue;shortWays[0]++;
   for(let d=0;d<3;d++){
     const a=H[d], c=H[(d+1)%3], b=H[(d+2)%3],P=[a],all=(1<<n)-1;
     const O=(u,v,w)=>A[(u*n+v)*n+w],C=(i,j,u,v)=>O(i,j,u)!==O(i,j,v)&&O(u,v,i)!==O(u,v,j);
     const get=(P,i,j)=>P.slice(i,j+1);
     let flag=0,allTours=[];
     function walk(U,step,s1,s2,s3,ref){
       const l=P.length,prev=P[l-1],pr=P[l-2]??a;
       if(U===all){
         if(ref+(O(pr,prev,a)<0)+(O(prev,a,P[1])<0)>3)return;
         for(let i=1;i<l-2;i++)if(C(prev,a,P[i],P[i+1]))return;
         const t=ref+(O(pr,prev,a)<0)+(O(prev,a,P[1])<0);
         if((t<=1&&s1<=4&&s2<=4)||(t<=2&&(s1===1||s2===1))||(t<=3&&s1===1&&s2===1)){flag=1;return;}
         allTours.push({t,s1,s2,s3,L:P.slice()});
         return;
       }
       for(let x=0;x<n;x++){
         if(U>>x&1||x===c&&step!==0||x===b&&step!==1)continue;
         const w=ref+(l>=2&&O(pr,prev,x)<0);if(w>3)continue;
         let ok=true;for(let q=0;q+2<l;q++)if(C(prev,x,P[q],P[q+1])){ok=false;break}
         if(!ok)continue;
         P.push(x);
         if(x===b||x===c)walk(U|1<<x,step+1,s1,s2,s3,w);
         else walk(U|1<<x,step,s1+(step===0),s2+(step===1),s3+(step===2),w);
         P.pop();if(flag)return;
       }
     }
     walk(1<<a,0,0,0,0,0);
     shortWays[1+flag]++;
     if(!flag)miss.push({k,d,st:allTours});
   }
 }
 return {trace,shortWays,miss};
}

function pocketOracle(A,n,a,b,k,K,extra=null,cap=1){
 const HH=hull(A,n),ai=HH.indexOf(a),H=HH.slice(ai).concat(HH.slice(0,ai));
 check(H[1]===b,"bad mark");
 const P=new Int8Array(n),L=new Int8Array(n),all=(1<<n)-1; L.fill(-1);H.forEach((v,j)=>L[v]=j);P[0]=a;
 const O=(i,j,k)=>A[(i*n+j)*n+k],C=(x,y,u,v)=>O(x,y,u)!==O(x,y,v)&&O(u,v,x)!==O(u,v,y);
 let calls=0,first=null,cnt=0;
 function rec(i,U,h,r){
   calls++;
   const v=P[i-1],w=i>1?P[i-2]:a;
   if(i===n){
     if(r+(O(w,v,a)<0)+(O(v,a,P[1])<0)>K)return;
     for(let j=1;j<n-2;j++)if(C(v,a,P[j],P[j+1]))return;
     const list=Array.from(P);if(extra&&!extra(list))return;
     if(!cnt)first=list;cnt++;return;
   }
   for(let M=all^U;M;M&=M-1){
      const bit=M&-M,x=31-Math.clz32(bit),l=L[x];
      if(l>=0&&l!==h)continue;
      if(k!==null && ((i===k+1)!==(x===b)))continue;
      const s=r+(i>1&&O(w,v,x)<0);if(s>K)continue;
      let ok=true;for(let j=0;j+2<i;j++)if(C(v,x,P[j],P[j+1])){ok=false;break}
      if(!ok)continue;
      P[i]=x;rec(i+1,U|bit,h+(l===h),s);if(cnt>=cap)return;
   }
 }
 rec(1,1<<a,1,0);return {first,calls,cnt};
}

function driverCap(d,opts={}) {
 const n=8,A=fromNormal(d.k,n),H=hull(A,n),E=[H[d.d],H[(d.d+1)%3]],F=[H[(d.d+1)%3],H[(d.d+2)%3]];
 const [a,b]=E,[u,v]=F,R=H.map((x,i)=>[x,H[(i+1)%3],x===a?-1:1]);
 const w={d:d.d,k:d.k,n9:0,n10:0,plain:0,one:0,robust:0,more:0,n11:0,n12:0,hit:0,oracle:0,fail:0,first:null};
 let Tcache=[], C=opts.modes, obs=[],p0=[],p1=[];
 const use=(U,T,K)=>{for(let i=0;i<T.length;i++)if(test(U,10,T[i],K)){const p=T[i];for(let j=i;j>0;j--)T[j]=T[j-1];T[0]=p;return true;}return false;};
 const add=(T,p)=>{T.unshift(p);if(T.length>96)T.pop();};
 function mode(U,m,P) {
   const p=P.indexOf(v),L=P.slice(0,p+1);if(L.length>6)return false;
   const f=localKey(U,m,L);
   const cost=C.get(f);
   if(cost===undefined)throw Error("missing local state "+f);
   const O=(i,j,k)=>U[(i*m+j)*m+k];
   let total=0,old=0;
   for(let i=0;i<m;i++)total+=O(P[i],P[(i+1)%m],P[(i+2)%m])<0;
   for(let i=1;i<L.length-1;i++)old+=O(L[i-1],L[i],L[i+1])<0;
   return total-old+cost<=3;
 }
 const repair=(B,n)=>{
   for(let i=0;i<Tcache.length;i++)if(test(B,n,Tcache[i])){
     const t=Tcache[i];for(let k=i;k>0;k--)Tcache[k]=Tcache[k-1];Tcache[0]=t;w.hit++;return;
   }
   const o=oracle(B,n,3);w.oracle++;
   if(!o.cnt){w.fail++;if(!w.first)w.first=okey(B,n);return;}
   Tcache.unshift(o.first);if(Tcache.length>128)Tcache.pop();
 };
 extend(A,8,B=>{
   w.n9++;
   extend(B,9,U=>{
     w.n10++;
     if(use(U,p0,2)){w.plain++;return;}
     if(use(U,p1,3)){w.one++;return;}
     const x=pocketOracle(U,10,u,v,0,2);if(x.cnt){w.plain++;add(p0,x.first);return;}
     const y=pocketOracle(U,10,u,v,1,3);if(y.cnt){w.one++;add(p1,y.first);return;}
     if(C&&pocketOracle(U,10,u,v,null,3,P=>mode(U,10,P)).cnt){w.robust++;return;}
     w.more++;obs.push(markedKey(U,10,u,v));
     if(opts.noTail)return;
     const HH=hull(U,10),r=HH.map((x,j)=>[x,HH[(j+1)%HH.length],x===u?-1:1]);
     extend(U,10,W=>{
       w.n11++;
       extend(W,11,(X,m)=>{w.n12++;repair(X,m);},true,[[u,10,1],[10,v,1],[v,u,1]]);
     },true,r);
   },true,[[a,8,1],[8,b,1],[b,a,1]]);
 },true,R);
 return {...w,obs};
}
function localKey(A,n,L) {
 const m=L.length,x=[],y=[];for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)for(let k=j+1;k<m;k++){
 x.push(+ (A[(L[i]*n+L[j])*n+L[k]]>0));
 y.push(+ (A[(L[m-1-i]*n+L[m-1-j])*n+L[m-1-k]]<0));
 }
 const f=x.join(""),g=y.join("");return (m-1)+":"+(f<g?f:g);
}

function okey(A,n){
 let s="";for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)for(let w=v+1;w<n;w++)s+=A[(u*n+v)*n+w]>0?"1":"0";
 return s;
}

function fromOKey(k,n){
 const A=new Int8Array(n**3);let i=0;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)put(A,n,a,b,c,k[i++]==="1"?1:-1);
 return A;
}

function smallCoreTypes(n) {
 let S=new Set([""]);
 for(let k=3;k<n;k++){const T=new Set();for(const z of S)extend(fromNormal(z,k),k,(B,N)=>T.add(normal(B,N))&&undefined);S=T;}
 return [...S];
}
function allBadSixEdges() {
 const n=6, S=smallCoreTypes(n), output = new Set(), shown=[];
 for(const x of S) {
   const A=fromNormal(x,n), H=hull(A,n);if(H.length!==3)continue;
   for(let i=0;i<3;i++){
     const a=H[i],b=H[(i+1)%3],q=H[(i+2)%3];
     if(oracle(A,n,1,[a,b]).cnt)continue;
     shown.push([x,i]);
     for(const dir of [1,-1]){
       const a0=dir>0?b:a,b0=dir>0?a:b;
       const I=[0,1,2,3,4,5].filter(j=>!H.includes(j)).sort((u,v)=>-dir*A[(a0*n+u)*n+v]);
       const L=[a0,b0,q,...I];let k="";
       for(let a1=0;a1<n;a1++)for(let b1=a1+1;b1<n;b1++)for(let c1=b1+1;c1<n;c1++)k+=dir*A[(L[a1]*n+L[b1])*n+L[c1]]>0?"1":"0";
       output.add(k);
     }
   }
 }
 return {keys:[...output].sort(),shown};
}
function bigExt(A,ns,H,a,b,bad,cb){
 const L=[a,b,ns,ns+1,ns+2,ns+3];
 const R=H.map((s,j)=>[s,H[(j+1)%3],s===a?-1:1]);
 let counts=[0,0,0,0,0];
 const qs=bad.map(k=>fromOKey(k,6));
 function go(B,i,types) {
   counts[i-2]++;
   if(i===6){cb(B,ns+4);return;}
   const forms=new Map();
   for(const k of types){
     let w="",rr=[];
     for(let j=0;j<i;j++)for(let m=j+1;m<i;m++){const s=k[(j*6+m)*6+i];rr.push([L[j],L[m],s]);w+=s>0?"1":"0";}
     if(!forms.has(w))forms.set(w,{rr,ls:[]});forms.get(w).ls.push(k);
   }
   for(const {rr,ls} of forms.values())
      extend(B,ns+i-2,(T)=>go(T,i+1,ls),true,rr);
 }
 extend(A,ns,(U)=>go(U,3,qs),true,R);
 return counts;
}

function markedKey(A,n,a,b) {
 const K=[];
 for(const [u,d] of [[a,1],[b,-1]]){
   const L=Array.from({length:n},(_,j)=>j).filter(j=>j!==u).sort((v,w)=>-d*A[(u*n+v)*n+w]);
   L.unshift(u);
   
   let sign="";
   for(let i=1;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)sign+=d*A[(L[i]*n+L[j])*n+L[k]]>0?"1":"0";
   K.push(sign);
 }
 return K[0]<K[1]?K[0]:K[1];
}
function managerCap(A,n,a,b,tab) {
 const p0=[],p1=[], used=[0,0,0,0];
 function use(U,T,K){for(let i=0;i<T.length;i++)if(test(U,n,T[i],K)){
   const p=T[i];for(let j=i;j>0;j--)T[j]=T[j-1];T[0]=p;return true;
 }return false;}
 function add(T,p){T.unshift(p);if(T.length>128)T.pop();}
 function mode(U,P){
   const p=P.indexOf(b),L=P.slice(0,p+1);if(L.length>6)return false;
   const q=tab.get(localKey(U,n,L));if(q===undefined)throw Error("missing local cost");
   const O=(i,j,k)=>U[(i*n+j)*n+k];
   let all=0,old=0;
   for(let i=0;i<n;i++)all+=O(P[i],P[(i+1)%n],P[(i+2)%n])<0;
   for(let i=1;i<L.length-1;i++)old+=O(L[i-1],L[i],L[i+1])<0;
   return all-old+q<=3;
 }
 function cert(U){
   if(use(U,p0,2)){used[0]++;return true;}
   if(use(U,p1,3)){used[1]++;return true;}
   const x=pocketOracle(U,n,a,b,0,2);if(x.cnt){used[0]++;add(p0,x.first);return true;}
   const y=pocketOracle(U,n,a,b,1,3);if(y.cnt){used[1]++;add(p1,y.first);return true;}
   if(pocketOracle(U,n,a,b,null,3,P=>mode(U,P)).cnt){used[2]++;return true;}
   used[3]++;return false;
 }
 return {cert,used};
}
function driveLargeCaps(k,tab,flags={}) {
 const n=6,N=10,X=fromNormal(k,n),H=hull(X,n),bad=allBadSixEdges().keys,out=[], missing=new Map();
 for(let edge=0;edge<3;edge++){
   const a=H[edge], b=H[(edge+1)%3], t=H[(edge+2)%3], T=Date.now();
   const choices=[{a0:b,b0:t,takeA:true,C:managerCap(null,N,b,t,tab),all:0},
                  {a0:t,b0:a,takeA:false,C:managerCap(null,N,t,a,tab),all:0}];
   const totals=bigExt(X,n,H,a,b,bad,(U)=>{
     let r=0;
     for(let p=0;p<N;p++)if(p!==n&&!H.includes(p))r+=U[(n*N+t)*N+p]>0;
     for(const h of choices) {
       const e=h.takeA?r:6-r;
       if(e!==3&&e!==4&&e!==6)continue;
       h.all++;
       if(h.C.cert(U))continue;
       const id=markedKey(U,N,h.a0,h.b0);
       if(!missing.has(id))missing.set(id,{e,o:okey(U,N),edge,u:h.a0,v:h.b0,count:0});
       missing.get(id).count++;
     }
   });
   out.push({edge,totals,ms:Date.now()-T,c:choices.map(t=>[t.all,t.C.used])});
 }
 return {k,out,miss:[...missing]};
}
function proveMarkedTen(key,prune=true) {
 const n=10,G=fromNormal(key,n),H=hull(G,n),a=0,b=1;
 if(H===null||H.length!==4||H[(H.indexOf(a)+1)%4]!==b)throw Error("bad normalized marked core");
 const req=H.map((x,j)=>[x,H[(j+1)%4],x===a?-1:1]); 
 let qn=0,pn=0,nw=0,cn=0,fl=0,first=null,ts=[],dp=0,prep=0;
 const K=Date.now();
 extend(G,n,(D)=>{
   qn++;const prepared=new Map();
   const easy=(M,V,ch,T)=>{
     for(let j=0;j<Math.min(8,ts.length);j++){
        const P=ts[j];if(!prepared.has(P)){prepared.set(P,prepareTail(D,P,n+1));prep++;}
        const pl=prepared.get(P);
        if(pl&&everyTail(pl,M,V,ch,T)){dp++;return true;}
     }return false;
   };
   extend(D,n+1,(B,m)=>{
     pn++;
     for(let j=0;j<ts.length;j++)if(test(B,m,ts[j],3)){
       const p=ts[j];for(let i=j;i>0;i--)ts[i]=ts[i-1];ts[0]=p;cn++;return;
     }
     const z=oracle(B,m,3);
     if(!z.cnt){fl++;if(!first)first=okey(B,m);return;}
     nw++;ts.unshift(z.first);if(ts.length>96)ts.pop();
   },true,[[a,n,1],[n,b,1],[b,a,1]],prune?easy:null);
 },true,req);
 return {key,qn,pn,nw,cn,fl,first,dp,prep,ms:Date.now()-K};
}
 function prepareTail(A,P,nR) {
   const N=nR+1,G=hull(A,nR);if(!G)return null;
   const J=P.filter(x=>G.includes(x)),j=G.indexOf(J[0]);
   if(!G||G.length!==5||J.length!==5||J.some((x,i)=>G[(j+i)%G.length]!==x))return null;
   const O=(i,j,k)=>A[(i*nR+j)*nR+k];
   const hit=(u,v,w,z)=>O(u,v,w)*O(u,v,z)<0&&O(w,z,u)*O(w,z,v)<0;
   const U=[],crosses=[],Cst=[];
   let fixed=0;
   for(let i=0;i<N;i++){
      const u=P[i],v=P[(i+1)%N],w=P[(i+2)%N];
      if(u===nR)U.push([v,w]);
      else if(v===nR)U.push([w,u]);
      else if(w===nR)U.push([u,v]);
      else fixed+=O(u,v,w)<0;
      if(u!==nR&&v!==nR)Cst.push([u,v]);
      for(let j=i+2;j<N;j++) {
         if(i===0&&j===N-1)continue;
         const y=P[j],z=P[(j+1)%N];
         if(u!==nR&&v!==nR&&y!==nR&&z!==nR){
           if(hit(u,v,y,z))return null;
         }else{
           if(y===nR||z===nR)crosses.push([y===nR?z:y,u,v]);
           else crosses.push([u===nR?v:u,y,z]);
         }
      }
   }
   if(fixed>3)return null;
   // Cross (r,t) with (u,v) requires orient(t,u,r) and orient(t,v,r)
   // opposite; and orient(u,v,r) opposite orient(u,v,t).
   return {fixed,U,crosses:crosses.map(([t,u,v])=>[t,u,v,O(u,v,t)>0?1:2])};
 }
 function everyTail(plan,M,V,ch,T) {
   const signs=(i,j)=>{
     if(M>>i&1)return ch[i]>>j&1?2:1;
     if(M>>j&1)return ch[j]>>i&1?1:2;
     const p=V[i]&T[i][j],m=V[i]&~T[i][j];return (p?2:0)+(m?1:0);
   };
   let count=plan.fixed;
   for(const [u,v] of plan.U)if(signs(u,v)&1)count++;
   if(count>3)return false;
   for(const [t,u,v,side] of plan.crosses) {
     if(!(signs(u,v)&side))continue;
     const s=signs(t,u),z=signs(t,v);
     if(((s&1)&&(z&2))||((s&2)&&(z&1)))return false;
   }
   return true;
 }

function buildModes() {
  const C=new Map([["1:",1]]), reports=[];
  const types=localPocketTypes(6);
  for(const [n,L] of types){
    let q=0,lower=0,upper=0;
    for(const [k,r] of L){
      const a=verifyCapMode(k,1,r),b=verifyCapMode(k,1,r+1);
      check(a.oldCost===r&&b.oldCost===r&&a.parsed===b.parsed&&!b.bad,"local degree failed");
      C.set(k,r+(a.bad>0));q+=a.parsed;lower+=a.bad;
    }
    reports.push({n,modes:L.length,leaves:q,rhoExtraNeeded:lower});
  }
  check(reports.map(x=>x.modes).join(",")==="1,2,15,253","missing pocket types");
  return {C,reports};
}
function replay() {
 const t0=Date.now(), {C,reports}=buildModes(), missing=new Set(), log=x=>console.log(JSON.stringify(x));
 log({stage:"local",reports});
 const specified=flag("--two-single")||flag("--one-three");
 const two=!specified||flag("--two-single")||flag("--both");
 const three=!specified||flag("--one-three")||flag("--both");
 if(two) {
   const z=twoOneCore();
   check(z.trace.join(",")==="1,2,3,16,135,3315"&&z.shortWays.slice(0,3).join(",")==="1178,221,3313","core eight census mismatch");
   const sum={n9:0,n10:0,plain:0,one:0,robust:0,more:0};let i=0;
   for(const d of z.miss){
     const r=driverCap(d,{modes:C,noTail:true});
     for(const k in sum)sum[k]+=r[k];
     for(const k of r.obs)missing.add(k);
     if(flag("--verbose")&&(++i%20===0))log({stage:"two-single checkpoint",i,...sum,distinct:missing.size});
   }
   check(sum.n10===302617&&sum.more===174&&missing.size===168,"driver one census mismatch");
   log({stage:"two-single",coreCounts:z.shortWays.slice(0,3),...sum,distinct:missing.size});
 }
 if(three) {
   const keys=smallCoreTypes(6).filter(k=>hull(fromNormal(k,6),6).length===3);
   check(keys.length===6&&allBadSixEdges().keys.length===3,"core six census mismatch");
   const sum={states10:0,markedAfterFilter:0,remaining:0}, local=new Set();
   for(const k of keys){
      const r=driveLargeCaps(k,C);
      for(const q of r.out){sum.states10+=q.totals[4];for(const [v,d] of q.c){sum.markedAfterFilter+=v;sum.remaining+=d[3];}}
      for(const [q] of r.miss){missing.add(q);local.add(q);}
      if(flag("--verbose"))log({stage:"one-three checkpoint",core:k,...sum,distinct:local.size,union:missing.size});
   }
   check(sum.states10===980682&&sum.markedAfterFilter===814134&&sum.remaining===70&&local.size===28,"large cap census mismatch");
   log({stage:"one-three",...sum,distinct:local.size,union:missing.size});
 }
 if(flag("--init")){log({stage:"init only; no final tails",keys:[...missing].sort()});return;}
 if(two&&three)check(missing.size===196,"normalized union census mismatch");
 const sums={marked:missing.size,q:0,p:0,pruned:0,witnesses:0,cached:0,failed:0};
 let i=0;
 for(const k of missing){
   const q=proveMarkedTen(k,!flag("--no-prune"));
   sums.q+=q.qn;sums.p+=q.pn;sums.pruned+=q.dp;sums.witnesses+=q.nw;sums.cached+=q.cn;sums.failed+=q.fl;
   if(q.fl)throw Error("candidate failure "+JSON.stringify(q));
   if(flag("--verbose")&&(++i%20===0))log({stage:"tail checkpoint",i,...sums});
 }
 const P=[[0,0],[100,0],[129,89],[49,145],[-31,89],[49,1],[113,43],[88,115],[8,115],[-14,45],[13,57],[28,28]], B=fromPoints(P);
 const q=oracle(B,12,2),w=[4,0,1,2,6,7,3,5,11,9,10,8];
 check(hull(B,12).length===5&&!q.cnt&&q.calls===36007&&test(B,12,w,3),"wrong sharp example");
 log({stage:"sharp",hull:5,rho:3,checkedTwoReflexNodes:q.calls,witness:w});
 log({stage:"complete",...sums,ms:Date.now()-t0});
}
if(!globalThis.reflexivitySkipMain)replay();
