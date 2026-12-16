/* Exact small-certificate replay for the pentagonal two-interior-ear
   case of the 12-point reflexivity question. No dependencies.
   node reflexivity12-two-point-ear-proof.js                  full proof replay
   Set --atlas=PATH if the companion reflexivity12-n9-marks.json is elsewhere.
   node reflexivity12-two-point-ear-proof.js --quick          skip the 16 filtered tails
   node reflexivity12-two-point-ear-proof.js --rebuild-atlas  also regenerate the atlas
   node reflexivity12-two-point-ear-proof.js --quad           replay one concrete interior seam
   node reflexivity12-two-point-ear-proof.js --quad-stress    rerun bounded quadrilateral experiment
 */
"use strict";
const RAM = Object.create(null);
function store(k,v){RAM[k]=v;}
function load(k){return RAM[k];}
const check=(x,m)=>{if(!x)throw Error(m);};
const flag=x=>(globalThis.process?.argv??[]).includes(x);
const atlasOption=(globalThis.process?.argv??[]).find(x=>x.startsWith("--atlas="));
store("ref12-resource-1",{text:globalThis.reflexivityAtlasText??
  require("node:fs").readFileSync(atlasOption?atlasOption.slice(8):
    require("node:path").join(__dirname,"reflexivity12-n9-marks.json"),"utf8")});
const quadExample={"P":[[-5000,-5000],[5000,-5000],[5000,5000],[-5000,5000],[3291,1153],[1045,1492],[-817,3612],[-2924,2535],[-4900,-1036],[-1257,-1852],[1250,-4900],[1822,-1161]],"nj":32,"diag":[{"u":3,"v":1,"nL":7,"nR":7,"mark":[2,2],"min":4},{"u":0,"v":2,"nL":7,"nR":7,"mark":[2,2],"min":4}],"seam":{"u":3,"v":4,"nL":4,"nR":10,"mark":[1,2],"min":3,"witness":[3,9,10,8,0,1,11,7,5,4,2,6]},"oracle3":{"first":[3,0,1,2,4,10,8,7,9,11,5,6],"cnt":1,"calls":1021}};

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
const benchSet=[[10368,1248],[3090,9511],[-8090,5878],[-8090,-5878],[3090,-9511],[5817,5556],[-3285,5962],[-7931,2659],[-3744,-6641],[7168,-1931],[1047,1527],[-3732,2498]];


function countMarkRows() {
 let types=new Set([""]),trace=[];
 for(let n=3;n<9;n++){
  const N=new Set();let valid=0;
  for(const x of types){const A=fromNormal(x,n);valid+=extend(A,n,(B,m)=>{const f=normal(B,m);if(f===null)throw Error("hull");N.add(f)}).pass}
  types=N;trace.push([n+1,N.size,valid]);
 }
 let marks=[],un=0;
 for(const x of types){const A=fromNormal(x,9),h=hull(A,9);if(h.length!==4)continue;const badEdges=[];
  for(let j=0;j<4;j++)if(!oracle(A,9,2,[h[j],h[(j+1)%4]]).cnt)badEdges.push(j);
  if(badEdges.length){const bad=!oracle(A,9,2).cnt;un+=bad;marks.push({x,h,marks:badEdges,bad});}}
 marks.sort((a,b)=>a.x.localeCompare(b.x));
 return {trace,marks,un};
}
function verifyEar(row, markedIndex=row.marks[0]) {
 const [a,b]=[row.h[markedIndex],row.h[(markedIndex+1)%4]], T9=fromNormal(row.x,9);
 const Req=row.h.map((u,i)=>[u,row.h[(i+1)%4],i===markedIndex?-1:1]);
 const Cap=[[a,9,1],[9,b,1],[b,a,1]], corner=row.h[0];
 let s1=0,s2=0,s3=0,over=0,pass=0,cache=0,or=0,tours=[],counterexample=null;
 function cornerTest(B,n,P) {const j=P.indexOf(corner),u=P[(j+n-1)%n],v=P[(j+1)%n];return B[(u*n+corner)*n+v]===1&&test(B,n,P);}
 extend(T9,9,T10=>{
  s1++;
  extend(T10,10,T11=>{
   s2++;
   extend(T11,11,(B,n)=>{
    s3++;
    for(let j=0;j<tours.length;j++)if(cornerTest(B,n,tours[j])){const t=tours[j];for(let l=j;l>0;l--)tours[l]=tours[l-1];tours[0]=t;cache++;return;}
    const z=oracle(B,n,3);or+=z.calls;
    if(!z.cnt){if(!counterexample)counterexample=normal(B,n);over++;return;}
    if(!cornerTest(B,n,z.first))throw Error("bad witness");
    pass++;tours.unshift(z.first);if(tours.length>96)tours.pop();
   },true,[...Cap,[a,10,1]]);
  },true,Cap);
 },true,Req);
 return {s1,s2,s3,over,pass,cache,or,counterexample};
}
function verifySmallBlockers(){
 const Q=[[200,0],[-11,27],[-100,300],[-8,-30],[-100,-300],[19,3],[0,0]], G=fromPoints(Q),O=(a,b,c)=>G[(a*7+b)*7+c];
 const R=(a,b,c,d)=>O(a,b,c)!==O(a,b,d)&&O(c,d,a)!==O(c,d,b);
 for(let i=0;i<6;i++)for(let j=i+2;j<6;j++)if(i||j!==5)if(R(i,(i+1)%6,j,(j+1)%6))throw Error("pinwheel crossing");
 for(let i=0;i<6;i+=2){const j=(i+4)%6;if(!R(6,i,j,j+1))throw Error("no shadow");}
 const T=[[0,0],[100,0],[50,100],[20,1],[25,27],[80,6]], S=[...T,[50,-40]],H=fromPoints(S);
 if(!oracle(fromPoints(T),6,1).cnt || oracle(fromPoints(T),6,0).cnt || oracle(H,7,1).cnt || !oracle(H,7,2).cnt)throw Error("failed +1 example");
 return {T,S,pinwheel:Q};
}


function getPocketModes(marks){
 const signature=(A,n,L)=>{let z='';for(let i=0;i<L.length;i++)for(let j=i+1;j<L.length;j++)for(let k=j+1;k<L.length;k++)z+=A[(L[i]*n+L[j])*n+L[k]]>0?'1':'0';return z};
 const unique=new Map(),counts={};
 const recs=[];
 for(const row of marks)for(const mark of row.marks){
   const n=9,A=fromNormal(row.x,n),h=row.h,a=h[mark],b=h[(mark+1)%4],idx=h.indexOf(a);let modes=new Set(),modeWitnesses=[];
   const H=h.slice(idx).concat(h.slice(0,idx)),L=new Int8Array(n).fill(-1);H.forEach((v,k)=>L[v]=k);
   const all=(1<<n)-1,P=[a];
   const O=(i,j,k)=>A[(i*n+j)*n+k],C=(u,v,w,z)=>O(u,v,w)!==O(u,v,z)&&O(w,z,u)!==O(w,z,v);
   function rec(U,i,r){
      const s=P.length,v=P[s-1],u=P[s-2];
      if(U===all){
        if(r+(O(u,v,a)<0)+(O(v,a,P[1])<0)>2)return;
        for(let j=1;j<s-2;j++)if(C(v,a,P[j],P[j+1]))return;
        const e=P.indexOf(b),S=P.slice(0,e+1),key=e+':'+signature(A,n,S);
        if(!unique.has(key))unique.set(key,{key,L:e+1,witness:S});
        modeWitnesses.push({key,vertices:S,P:P.slice()});modes.add(key);return;
      }
      for(let x=0;x<n;x++){
        if((U>>x&1)||(L[x]>=0&&L[x]!==i))continue;
        const nr=r+(s>=2&&O(u,v,x)<0);if(nr>2)continue;
        let b=false;for(let j=0;j<s-2;j++)if(C(v,x,P[j],P[j+1])){b=true;break}
        if(b)continue;
        P.push(x);rec(U|1<<x,i+(L[x]===i),nr);P.pop();
      }
   }
   rec(1<<a,1,0);
   const count=modes.size===0?0:Math.min(...Array.from(modes,x=>+x.split(':')[0]-1));
   counts[count]=(counts[count]||0)+1;
   recs.push({x:row.x,mark,a,b,keys:[...modes],modeWitnesses});
 }
 return {counts,unique:[...unique.values()],recs};
}

function reflexLocal(key){
 const [s,f]=key.split(':'),n=+s+1,A=new Int8Array(n**3);let z=0,r=0;
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)put(A,n,i,j,k,f[z++]==='1'?1:-1);
 for(let i=1;i<n-1;i++)r+=A[((i-1)*n+i)*n+i+1]<0;
 const H=hull(A,n);return [n-2,r,H.length];
}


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


function failuresPrefix(mode) {
 let ct=new Map();
 const n=8,data=load("ref12-cap-local-L5").find(x=>x.key===mode.key);
 const roster=mode.vertices.concat(9,10,11);
 for(const {signature} of data.detail) {
   const f=new Int8Array(n**3);
   let k=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let l=j+1;l<n;l++)put(f,n,i,j,l,signature[k++]==='1'?1:-1);
   let node=ct;
   for(let p=5;p<8;p++){
      const loc=[];for(let i=0;i<p;i++)for(let j=i+1;j<p;j++)loc.push([roster[i],roster[j],f[(i*n+j)*n+p]]);
      const id=loc.map(v=>v[2]>0?1:0).join('');
      if(!node.has(id))node.set(id,{loc,has:new Map()});
      node=node.get(id).has;
   }
 }
 return ct;
}
function narrowCap(r,controls={}){
 const init=fromNormal(r.x,9),h=hull(init,9),marks=JSON.parse(load("ref12-resource-1").text).find(x=>x.x===r.x),idx=marks.h.indexOf(r.a);
 if(idx<0||marks.h[(idx+1)%4]!==r.b)throw Error("bad mark");
 const baseReq=marks.h.map((u,i)=>[u,marks.h[(i+1)%4],i===idx?-1:1]),
       cap=[[r.a,9,1],[9,r.b,1],[r.b,r.a,1]],corner=marks.h[0];
 const known=load("ref12-cap-local-L5"),bad={};
 const mo=r.modeWitnesses.filter(k=>k.vertices.length===5);
 const seen=new Set(),modes=mo.filter(k=>{const s=k.key+'/'+k.vertices.join(',');if(seen.has(s))return false;seen.add(s);return true;});
 if(!modes.length)throw Error("no three-point template");
 const seed=failuresPrefix(modes[0]);
 // In every candidate being enumerated, the given replacement fails. Further
 // successful local replacements can reject candidates but are not required.
 let s1=0,s2=0,s3=0,pass=0,cache=0,or=0,tours=[],counterexample=null;
 function cacheOk(B,n){for(let j=0;j<tours.length;j++){
   let P=tours[j],z=P.indexOf(corner);if(B[(P[(z+n-1)%n]*n+corner)*n+P[(z+1)%n]]===1&&test(B,n,P)){
     for(let l=j;l>0;l--)tours[l]=tours[l-1];tours[0]=P;return true;
   }}return false;}
 for(const Q of seed.values()) {
  extend(init,9,T10=>{
   s1++;
   for(const P of Q.has.values()) {
    extend(T10,10,T11=>{
     s2++;
     for(const R of P.has.values()) {
      extend(T11,11,(B,n)=>{
        s3++;
        if(cacheOk(B,n)){cache++;return;}
        const o=oracle(B,n,3);or+=o.calls;
        if(!o.cnt){if(!counterexample){counterexample=normal(B,n);}return;}
        pass++;tours.unshift(o.first);if(tours.length>96)tours.pop();
      },true,[...cap,[r.a,10,1],...R.loc]);
     }
    },true,[...cap,...P.loc]);
   }
  },true,[...baseReq,...Q.loc]);
 }
 return {x:r.x,mark:r.mark,seedPrefix:seed.size,modes:modes.length,s1,s2,s3,pass,cache,or,counterexample};
}
function no2MarkOrbits(){
 const x=load("ref12-cap-scout").recs.filter(v=>!v.keys.length);
 const groups=new Map();for(const r of x){if(!groups.has(r.x))groups.set(r.x,[]);groups.get(r.x).push(r);}
 const out=[];
 for(const [key,recs] of groups){
   const n=9,A=fromNormal(key,n),H=hull(A,n),is=[...Array(n).keys()].filter(x=>!H.includes(x)),
         E=(u,v,w)=>A[(u*n+v)*n+w],auto=[],orbits=[...Array(H.length).keys()].map(x=>new Set([x]));
   function rec(p){
     let j=p.length-4;
     if(j===is.length) {
        const W=[];H.concat(is).forEach((x,i)=>W[x]=p[i]);
        const sign=E(W[0],W[1],W[2])/E(0,1,2);
        for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)if(E(W[a],W[b],W[c])!==sign*E(a,b,c))return;
        auto.push(W);
        for(let i=0;i<H.length;i++){const u=W[H[i]],v=W[H[(i+1)%H.length]],q=H.findIndex((x,j)=>x===u&&H[(j+1)%H.length]===v||x===v&&H[(j+1)%H.length]===u);orbits[i].add(q);}
        return;
     }
     for(const x of is)if(!p.includes(x))rec(p.concat(x));
   }
   for(let i=0;i<H.length;i++)for(const s of [1,-1])rec(H.map((_,j)=>H[(4+i+s*j)%4]));
   out.push({key,recs:recs.map(r=>r.mark),auto:auto.length,orbits:orbits.map(z=>[...z].sort())});
 }
 return out;
}


function compareReducedCores() {
 const rows=load("ref12-badcore-ear"),D=new Set(rows.map(r=>r.x)),opts=[];
 function signature(A,n,a,b,skip){
   const K=[...Array(n).keys()].filter(x=>x!==a&&!skip.includes(x));
   const O=(i,j,k)=>A[(i*n+j)*n+k];K.sort((x,y)=>-O(a,x,y));K.unshift(a);
   if(K[1]!==b)throw Error("not directed hull lid");
   let s='';for(let i=0;i<K.length;i++)for(let j=i+1;j<K.length;j++)for(let k=j+1;k<K.length;k++)s+=O(K[i],K[j],K[k])===1?'1':'0';
   return s;
 }
 function trim(A,h,j){
   const n=9,v=h[j],u=h[(j+3)%4],w=h[(j+1)%4],O=(a,b,c)=>A[(a*n+b)*n+c];
   const skip=[v];for(let p=0;p<n;p++)if(!h.includes(p)&&O(u,v,p)>0&&O(v,w,p)>0&&O(w,u,p)>0)skip.push(p);
   return {v,u,w,skip};
 }
 for(const x of D)for(let mir=0;mir<2;mir++){
   const A=fromNormal(x,9);if(mir)for(let i=0;i<A.length;i++)A[i]*=-1;
   const h=hull(A,9);
   for(let j=0;j<4;j++){
    const z=trim(A,h,j);if(z.skip.length!==3)continue;
    const f=signature(A,9,z.u,z.w,z.skip);
    opts.push({x,mir,j,...z,f});
   }
 }
 const ret=[];
 for(const d of rows) {
   const A=fromNormal(d.x,9),h=d.h;
   const all=[];
   for(const [v,c] of Object.entries(d.independentEarCounts)){
      if(c!==2)continue;
      const j=h.indexOf(+v),z=trim(A,h,j);
      const f=signature(A,9,d.a,d.b,z.skip);
      all.push({v:+v,skip:z.skip,f,compatible:opts.filter(o=>o.f===f)});
   }
   ret.push({x:d.x,mark:d.mark,a:d.a,b:d.b,all});
 }
 return {opts,ret}
}


function fixedSecondEarOverlay(d){
 const Oal=(A,n,u,v,w)=>A[(u*n+v)*n+w],T=fromNormal(d.x,9),H=hull(T,9);
 const opt=d.all[0],oldSkip=opt.skip,a=d.a,b=d.b,oldPts=[...Array(9).keys()].filter(i=>i!==a&&!oldSkip.includes(i));
 if(opt.compatible.length===0)return {s3:0};
 oldPts.sort((x,y)=>-Oal(T,9,a,x,y));oldPts.unshift(a);
 if(oldPts[1]!==b)throw Error("mark correspondence");
 const hInd=H.indexOf(a),req=H.map((u,i)=>[u,H[(i+1)%4],i===hInd?-1:1]);
 const cap=[[a,9,1],[9,b,1],[b,a,1]],anchor=H[0];
 let done=new Set(),s1=0,s2=0,s3=0,cache=0,miss=0,it=0,tours=[];
 for(const z of opt.compatible){
   const U=fromNormal(z.x,9);
   if(z.mir)for(let i=0;i<U.length;i++)U[i]*=-1;
   const P=[...Array(9).keys()].filter(i=>i!==z.u&&!z.skip.includes(i));
   P.sort((x,y)=>-Oal(U,9,z.u,x,y));P.unshift(z.u);
   if(P[1]!==z.w)throw Error("new mark correspondence");
   const zz=z.skip.filter(i=>i!==z.v);
   for(const W of [zz,zz.slice().reverse()]){
     if(Oal(U,9,z.u,W[0],W[1])<0)continue;
     const old=oldPts.concat(9,10,11),other=P.concat(z.v,...W),rs=[];
     for(let k=6;k<9;k++){
       const Q=[];for(let i=0;i<k;i++)for(let j=i+1;j<k;j++){
          Q.push([old[i],old[j],Oal(U,9,other[i],other[j],other[k])]);
       }
       rs.push(Q);
     }
     const id=rs.flat(1).map(l=>l[2]>0?1:0).join('');
     if(done.has(id))continue;done.add(id);
     extend(T,9,T10=>{
       s1++;
       extend(T10,10,T11=>{
         s2++;
         extend(T11,11,(B,n)=>{
           s3++;
           for(let j=0;j<tours.length;j++){
              let p=tours[j],z=p.indexOf(anchor);
              if(B[(p[(z+n-1)%n]*n+anchor)*n+p[(z+1)%n]]===1&&test(B,n,p)){
                for(let l=j;l>0;l--)tours[l]=tours[l-1];tours[0]=p;cache++;return;
              }
           }
           const w=oracle(B,n,3);it+=w.calls;
           if(!w.cnt){miss++;return;}
           tours.unshift(w.first);if(tours.length>96)tours.pop();
         },true,[...cap,...rs[2]]);
       },true,[...cap,...rs[1]]);
     },true,[...req,...rs[0]]);
   }
 }
 return {mark:d.mark,x:d.x,numberOverlays:done.size,s1,s2,s3,cache,miss,it};
}


function universalCapPrune(d,onlyQ=Infinity){
 const T=fromNormal(d.x,9),H=d.h,mark=d.mark,
       a=H[mark],b=H[(mark+1)%4],anchor=H[0];
 const qReq=H.map((u,i)=>[u,H[(i+1)%4],i===mark?-1:1]),
       cap=[[a,9,1],[9,b,1],[b,a,1]];
 let s1=0,s2=0,s3=0,skips=0,pass=0,cached=0,miss=0,calls=0,plans=0,tours=[];
 let firstMiss=null;
 function prepare(A,P,nR) {
   const N=nR+1,G=hull(A,nR);
   const J=P.filter(x=>G.includes(x)),j=G.indexOf(J[0]);
   if(J.length!==5||J.some((x,i)=>G[(j+i)%G.length]!==x))throw Error("unexpected fixed hull order");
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
 function every(plan,M,V,ch,T) {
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
 extend(T,9,T10=>{
   if(s1>=onlyQ)return true;
   s1++;
   extend(T10,10,T11=>{
     s2++;
     const oldT11=T11.slice(),prepped=new Map();
     function prune(M,V,ch,T){
       for(let j=0;j<Math.min(16,tours.length);j++){
         const P=tours[j];let R;
         if(prepped.has(P))R=prepped.get(P);
         else{R=prepare(oldT11,P,11);plans++;prepped.set(P,R);}
         if(R&&every(R,M,V,ch,T)){skips++;return true;}
       }
       return false;
     }
     extend(T11,11,(B,n)=>{
       s3++;
       for(let j=0;j<tours.length;j++){
         const P=tours[j],z=P.indexOf(anchor);
         if(B[(P[(z+n-1)%n]*n+anchor)*n+P[(z+1)%n]]===1&&test(B,n,P)){
           for(let l=j;l>0;l--)tours[l]=tours[l-1];tours[0]=P;cached++;return;
         }
       }
       const z=oracle(B,n,3);calls+=z.calls;
       if(!z.cnt){miss++;if(!firstMiss)firstMiss=normal(B,n);return;}
       pass++;tours.unshift(z.first);if(tours.length>96)tours.pop();
     },true,[...cap,[a,10,1]],prune);
   },true,cap);
 },true,qReq);
 return {x:d.x,mark:d.mark,s1,s2,s3,skips,pass,cached,miss,calls,plans,firstMiss};
}


function seamModes(A,n,mask,u,v,K=3){
 const h=hull(A,n,mask),j=h.indexOf(u);
 if(j<0||h[(j+1)%h.length]!==v)throw Error("bad oriented seam");
 const H=h.slice(j).concat(h.slice(0,j)), L=new Int8Array(n).fill(-1);
 H.forEach((x,i)=>L[x]=i);
 const P=[u,v],O=(x,y,z)=>A[(x*n+y)*n+z],
       X=(a,b,c,d)=>O(a,b,c)*O(a,b,d)<0&&O(c,d,a)*O(c,d,b)<0;
 const M=new Map();
 function rec(W,k,r){
   const z=P[P.length-1],y=P[P.length-2];
   if(W===mask){
     const rt=r+(O(y,z,u)<0)+(O(z,u,v)<0);if(rt>K)return;
     for(let j=1;j<P.length-2;j++)if(X(z,u,P[j],P[j+1]))return;
     const i=P[2],last=z,key=i*n+last;
     if(!M.has(key)||M.get(key).r>rt)M.set(key,{i,last,r:rt,P:P.slice()});
     return;
   }
   for(let F=mask^W;F;F&=F-1){
     const b=F&-F,x=31-Math.clz32(b),j=L[x];
     if(j>=0&&j!==k)continue;
     const rt=r+(O(y,z,x)<0);if(rt>K)continue;
     let bad=false;
     for(let l=0;l+2<P.length;l++)if(X(z,x,P[l],P[l+1])){bad=true;break}
     if(bad)continue;
     P.push(x);rec(W|b,k+(j===k),rt);P.pop();
   }
 }
 rec((1<<u)|(1<<v),2,0);return [...M.values()];
}
function runSeams(A,n,flags={}) {
 const H=hull(A,n),h=H.length,I=[...Array(n).keys()].filter(x=>!H.includes(x));
 const O=(x,y,z)=>A[(x*n+y)*n+z],all=(1<<n)-1;
 function test(u,v,bound,sep) {
   let L=1<<u|1<<v,R=L;
   for(let k=0;k<n;k++)if(k!==u&&k!==v){if(O(u,v,k)>0)L|=1<<k;else R|=1<<k;}
   const lm=seamModes(A,n,L,u,v,bound),rm=seamModes(A,n,R,v,u,bound);
   const mark=[Math.min(...lm.map(x=>x.r)),Math.min(...rm.map(x=>x.r))];
   let min=Infinity,pair=null;
   for(const l of lm)for(const r of rm){
       const cost=l.r+r.r+(sep?+(O(r.last,v,l.i)<0):0);
       if(cost<min){min=cost;pair=[l,r];}
   }
   const out={u,v,nL:lm[0]?.P.length??-1,nR:rm[0]?.P.length??-1,mark,min};
   if(min<=3&&pair)out.witness=[u,...pair[1].P.slice(2),v,...pair[0].P.slice(2)];
   return out;
 }
 const diag=[],seam=[];
 if(h!==4)throw Error("quad needed");
 for(let a=0;a<2;a++){const z=test(H[a],H[a+2],3,false);diag.push(z);if(!flags.complete && z.min<=3)return {H,diag,seam};}
 for(const u of H)for(const v of I){const z=test(u,v,3,true);seam.push(z);if(!flags.complete&&z.min<=3)return {H,diag,seam};}
 return {H,diag,seam};
}
function boundedQuadScout(N=20000,seed=61352421,opt=0){
 let state=seed>>>0;
 const ran=()=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state/4294967296};
 const R=(a,b)=>a+Math.floor(ran()*(b-a+1));
 function gen(t){
   const F=[[-5000,-5000],[5000,-5000],[5000,5000],[-5000,5000]],P=F.slice();
   if(opt===0) {
    if(t%3===0)for(let i=0;i<8;i++)P.push([R(-4800,4800),R(-4800,4800)]);
    if(t%3===1)for(let i=0;i<4;i++){let f=()=>[R(1,4600),R(1,4600)];for(let j=0;j<2;j++){let [x,y]=f();P.push([x*(i%2?-1:1),y*(i<2?1:-1)]);}}
    if(t%3===2){
      for(let i=0;i<8;i++){
       let theta=(i+.45*ran())*Math.PI/4,r=1800+3500*ran();
       P.push([Math.round(Math.min(4900,Math.max(-4900,r*Math.cos(theta)))),Math.round(Math.min(4900,Math.max(-4900,r*Math.sin(theta))))]);
      }
    }
   } else {
    const block=[[[0,-4400],[0,-3200]],[[4400,0],[3200,0]],[[0,4400],[0,3200]],[[-4400,0],[-3200,0]]];
    for(const a of block)for(const [x,y] of a)P.push([x+R(-400,400),y+R(-400,400)]);
   }
   return P;
 }
 let balanced=0,missDiag=0,threeLayer=0,missJoint=0,counts={};
 for(let t=0;t<N;t++){
  const P=gen(t);let A;try{A=fromPoints(P)}catch{continue}
  const hs=hull(A,12,(1<<12)-16);
  if(hs.length===8)continue;threeLayer++;
  const o=(x,y,z)=>A[(x*12+y)*12+z];
  const c0=P.slice(4).filter((_,i)=>o(0,2,i+4)>0).length,c1=P.slice(4).filter((_,i)=>o(1,3,i+4)>0).length;
  if(c0<3||c0>5||c1<3||c1>5)continue;
  balanced++;
  const d=runSeams(A,12),f=[c0,c1].join(',');
  counts[f]=(counts[f]||0)+1;
  if(d.diag.some(x=>x.min<=3))continue;missDiag++;
  if(d.seam.some(x=>x.min<=3))continue;missJoint++;
  const oracle3=oracle(A,12,3),complete=runSeams(A,12,{complete:true});
  return {t,balanced,missDiag,threeLayer,missJoint,counts,P,oracle3,complete};
 }
 return {exhausted:N,balanced,missDiag,threeLayer,missJoint,counts};
}


function oldBadRows(atlas){
 return atlas.recs.filter(v=>!v.keys.length).map(r=>{
   const A=fromNormal(r.x,9),h=hull(A,9),[a,b]=[r.a,r.b],j=h.indexOf(a),O=(x,y,z)=>A[(x*9+y)*9+z];
   const independentEarCounts={};
   for(const k of [2,3]){
      const i=(j+k)%4,u=h[(i+3)%4],v=h[i],w=h[(i+1)%4];
      let cnt=0;for(let p=0;p<9;p++)if(!h.includes(p)&&O(u,v,p)>0&&O(v,w,p)>0&&O(w,u,p)>0)cnt++;
      independentEarCounts[v]=cnt;
   }
   return {x:r.x,mark:r.mark,a,b,h,independentEarCounts};
 });
}

function reproduce(){
 const embedded=JSON.parse(load("ref12-resource-1").text);
 if(flag("--rebuild-atlas")){
   const v=countMarkRows(),from=v.marks;
   check(JSON.stringify(from)===JSON.stringify(embedded),"regenerated marked atlas");
   console.log({atlasLevels:v.trace,markedRows:from.length,unmarkedFailures:v.un});
 }
 const A=getPocketModes(embedded);store("ref12-cap-scout",A);
 check(JSON.stringify(A.counts)==='{"0":8,"3":289}',"short pocket coverage");
 const local=A.unique.filter(x=>x.L===5).map(x=>verifyCapMode(x.key));
 store("ref12-cap-local-L5",local);
 check(local.length===4&&local.every(x=>x.parsed===588),"local extension coverage");
 const passKeys=new Set(local.filter(x=>x.bad===0).map(x=>x.key));
 check(passKeys.size===2&&local.filter(x=>x.bad>0).every(x=>x.bad===34),"local classification");
 const remaining=A.recs.filter(x=>x.keys.length&&!x.keys.some(k=>passKeys.has(k)));
 check(remaining.length===16,"split among good and end-loaded templates");
 console.log({markedTotal:A.recs.length,coveredUniform:273,local:local.map(({key,parsed,bad})=>({key,parsed,bad}))});

 if(!flag("--quick")){
   let n=0;
   for(const row of remaining){
     const r=narrowCap(row);check(r.counterexample===null,"filtered tail");n+=r.s3;
   }
   check(n===1088082,"all 16 filtered tails");
   console.log({filteredTailMarks:remaining.length,filteredTailExtensions:n});
 }else console.log("Quick mode: the 16 filtered tails are not replayed.");

 const bad=oldBadRows(A);
 store("ref12-badcore-ear",bad);
 check(bad.length===8,"two unmarked bad cores");
 const O=compareReducedCores(), overlays=O.ret.filter(d=>d.all.length).map(fixedSecondEarOverlay);
 check(overlays.length===6&&overlays.every(x=>x.miss===0)&&overlays.reduce((s,t)=>s+t.s3,0)===4880,"two-ear overlays");
 console.log({overlayMarks:overlays.length,overlayExtensions:overlays.map(x=>x.s3)});
 const t0=new Map(O.ret.map(d=>[d.x+':'+d.mark,d]));
 const universal=bad.filter(x=>t0.get(x.x+':'+x.mark).all.length===0).map(d=>universalCapPrune(d));
 check(universal.length===2&&universal.every(x=>x.miss===0&&x.mark===2&&x.s3===162),"two universal subtree checks");
 check(universal.reduce((s,x)=>s+x.skips,0)===121722,"universal subtree count");
 console.log({universal:universal.map(({x,mark,s3,skips,miss})=>({x,mark,s3,skips,miss}))});

 if(flag("--quad")||flag("--quad-stress")){
   const f=runSeams(fromPoints(quadExample.P),12,{complete:true});
   check(f.diag.every(x=>x.min===4),"both diagonal splits need four");
   check(test(fromPoints(quadExample.P),12,quadExample.seam.witness,3),"given three-reflex witness");
   const q=f.seam.find(u=>u.u===quadExample.seam.u&&u.v===quadExample.seam.v);
   check(q.min===3&&JSON.stringify(q.witness)===JSON.stringify(quadExample.seam.witness),"exact interior-seam witness");
   console.log({explicitQuad:quadExample});
 }
 if(flag("--quad-stress"))console.log({boundedQuadExperiment:boundedQuadScout(12000)});
}
reproduce();
