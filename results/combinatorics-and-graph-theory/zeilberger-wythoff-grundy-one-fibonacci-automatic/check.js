// Exact independent finite-state verifier; Node.js or any ordinary JS runtime.
// Each row: [100*Aoffset+Doffset, next0, next1], state 0 after initial 1.
const TABLE=[[99,1,-1],[1,3,2],[-102,4,-1],[1,6,5],[1,8,7],[100,9,-1],[100,11,10],[-99,12,-1],[1,14,13],[-100,16,15],[-102,17,-1],[1,19,18],[-3,21,20],[1,6,-1],[-99,23,22],[1,24,-1],[99,25,13],[1,27,26],[100,28,-1],[98,30,29],[1,31,-1],[100,9,32],[-1,4,-1],[1,34,33],[-102,21,20],[1,35,2],[-103,36,-1],[1,38,37],[-99,40,39],[1,41,-1],[100,43,42],[-99,3,44],[1,14,-1],[98,45,-1],[-99,47,46],[1,48,5],[1,50,49],[100,51,-1],[100,53,52],[99,54,-1],[1,56,55],[-103,58,57],[1,59,-1],[-99,61,60],[-3,62,-1],[-4,63,15],[101,64,-1],[1,66,65],[100,67,10],[-100,68,-1],[-3,70,69],[-99,72,71],[-99,73,-1],[1,74,13],[-3,76,75],[1,77,-1],[-99,79,78],[1,80,-1],[100,28,81],[96,30,29],[101,82,-1],[1,66,83],[1,85,84],[99,86,13],[1,88,87],[100,89,-1],[-100,91,90],[1,93,92],[1,95,94],[99,96,-1],[1,97,84],[100,66,-1],[200,99,98],[-3,21,75],[-99,3,100],[1,74,-1],[100,66,101],[100,103,102],[-1,104,-1],[1,106,105],[-103,108,107],[1,38,-1],[-1,109,20],[1,110,-1],[-99,111,-1],[1,112,107],[1,114,113],[-103,17,-1],[1,115,92],[-99,95,116],[1,117,-1],[99,96,118],[100,119,-1],[98,58,57],[-99,120,-1],[1,122,121],[-2,123,78],[1,124,107],[-102,125,-1],[-99,127,126],[-3,4,-1],[1,128,-1],[-102,70,-1],[1,129,71],[1,11,10],[98,130,-1],[-99,132,131],[1,66,-1],[100,51,133],[98,134,32],[-99,136,135],[102,138,137],[-99,23,139],[-102,140,-1],[1,141,71],[96,58,57],[101,120,-1],[-99,142,78],[1,122,-1],[-99,143,131],[-1,145,144],[1,146,-1],[-100,63,147],[96,28,105],[-99,148,133],[1,149,84],[100,150,-1],[198,104,151],[-99,148,152],[100,114,102],[1,53,7],[99,73,-1],[1,128,13],[-3,70,-1],[-4,16,15],[101,17,-1],[1,122,153],[1,154,-1],[100,89,155],[-1,62,-1],[1,132,7],[100,35,156],[1,146,105],[1,157,13],[1,158,-1],[98,130,159],[-99,53,131],[1,160,-1],[1,77,71],[1,31,107],[-102,76,75],[1,129,-1],[-3,140,-1],[100,146,-1],[-103,161,57],[1,115,-1],[-102,62,-1],[-99,162,22],[-102,58,57],[1,19,-1],[-102,21,75],[100,119,81],[1,110,163],[98,134,-1]];
const dfa={start:0,states:TABLE.map(([out,a,b])=>({out,tr:[a,b]}))};
function assert(x,msg){if(!x)throw Error(msg);}
assert(TABLE.length===164,'table length');
for(const [v,a,b] of TABLE){let A=Math.round(v/100),D=v-100*A;assert(-1<=A&&A<=2&&-4<=D&&D<=2,'offset bound');assert(a>=0&&a<164&&b>=-1&&b<164,'transition bound');}
let seen=new Set(),work=[[dfa.start,1]];for(let i=0;i<work.length;i++){let [q,last]=work[i],key=q+','+last;if(seen.has(key))continue;seen.add(key);assert(dfa.states[q].tr[0]>=0,'zero transition');assert(last||dfa.states[q].tr[1]>=0,'legal one transition');work.push([dfa.states[q].tr[0],0]);if(!last)work.push([dfa.states[q].tr[1],1]);}
function codeOf(s){if(!s||!s.includes('1'))return 1;let q=dfa.start;for(let b of s.replace(/^0+/,'').slice(1))q=dfa.states[q].tr[+b];return dfa.states[q].out;}
assert(codeOf('1')===99,'n=1');assert(codeOf('10')===1,'n=2');assert(codeOf('100')===1,'n=3');

let phi=(1+Math.sqrt(5))/2,psi=1-phi;

function le(c,d,t){let u=t-c;if(d>=0)return u>=0&&5*d*d<=u*u;return u>=0||5*d*d>=u*u;}
function absLe(a,b,L,conj){let c=2*a+b,d=conj?-b:b;return le(c,d,2*L)&&le(-c,-d,2*L);}
function carry(A,B,c,d,M,Cp,K){let a=B+c,b=A+B+d,real=K===0?4:K===3?5:8;return absLe(a,b,real,false)&&absLe(a,b,6,true)?[a,b]:null;}

function build(start, alpha, next, accept, cap=1000000){let s=[start],ids=new Map([[JSON.stringify(start),0]]),tr=[],acc=[];for(let i=0;i<s.length;i++){if(s.length>cap)throw Error('cap '+s.length);let q=s[i];acc.push(!!accept(q));let row=[];for(let a=0;a<alpha;a++){let n=next(q,a);if(n===null){row.push(-1);continue}let k=JSON.stringify(n),j=ids.get(k);if(j===undefined){j=s.length;ids.set(k,j);s.push(n)}row.push(j);}tr.push(row)}return{tr,acc,start:0,alpha};}
function trim(d){let rev=Array.from({length:d.tr.length},()=>[]);for(let i=0;i<d.tr.length;i++)for(let j of d.tr[i])if(j>=0)rev[j].push(i);let good=new Uint8Array(d.tr.length),work=[];for(let i=0;i<d.acc.length;i++)if(d.acc[i]){good[i]=1;work.push(i)}for(let i=0;i<work.length;i++)for(let j of rev[work[i]])if(!good[j]){good[j]=1;work.push(j)}let mp=new Int32Array(good.length).fill(-1);let count=0;for(let i=0;i<good.length;i++)if(good[i])mp[i]=count++;if(!good[d.start])return{tr:[new Array(d.alpha).fill(-1)],acc:[false],start:0,alpha:d.alpha};return{tr:d.tr.flatMap((r,i)=>good[i]?[r.map(j=>j<0?-1:mp[j])]:[]),acc:d.acc.filter((q,i)=>good[i]),start:mp[d.start],alpha:d.alpha};}
function min(d){d=trim(d);let n=d.tr.length,part=Int32Array.from(d.acc.map(x=>+x)),cnt=-1;
while(true){let m=new Map,np=new Int32Array(n);for(let i=0;i<n;i++){let k=(d.acc[i]?1:0)+':'+d.tr[i].map(j=>j<0?-1:part[j]).join(',');if(!m.has(k))m.set(k,m.size);np[i]=m.get(k)}part=np;if(m.size===cnt)break;cnt=m.size;}let tr=new Array(cnt),acc=new Array(cnt);for(let i=0;i<n;i++){tr[part[i]]=d.tr[i].map(j=>j<0?-1:part[j]);acc[part[i]]=d.acc[i]}return{tr,acc,start:part[d.start],alpha:d.alpha};}
function proj(d,keep,extra){let alpha=1<<keep,skipAlpha=1<<extra;return min(build([d.start],alpha,(s,a)=>{let ns=new Set;for(let q of s)for(let b=0;b<skipAlpha;b++){let j=d.tr[q][(a<<extra)|b];if(j>=0)ns.add(j)}return ns.size?[...ns].sort((a,b)=>a-b):null},s=>s.some(q=>d.acc[q])));}
function pair(g,dfa){let start=dfa?.start??0,off=g?dfa.states.map(z=>z.out):[0];let nzero=g?dfa.states.length:1;
function st(q,nb){if(q===nzero)return nb?start:nzero;if(!g)return 0;let j=dfa.states[q].tr[nb];return j}
 // n,x,y triple bits read x,y,n; q=(DFA n state,lastn,lastx,lasty,trailparity,carryA,B,carryC,D)
let triple=build([nzero,0,0,0,0,0,0,0,0],8,(q,s)=>{let x=(s>>2)&1,y=(s>>1)&1,n=s&1,[ds,ln,lx,ly,par,A,B,C,D]=q;if((ln&&n)||(lx&&x)||(ly&&y))return null;let j=st(ds,n);if(j<0)return null;let c1=carry(A,B,x,-n,phi+1,1+Math.abs(psi),3),c2=carry(C,D,y-x-n,0,2,2,8);if(!c1||!c2)return null;return[j,n,x,y,n?0:1-par,...c1,...c2]},q=>{let [ds,ln,lx,ly,par,A,B,C,D]=q;let code=ds===nzero?(g?1:0):off[ds],a=Math.round(code/100),d=code-100*a,eps=ds!==nzero&&par===0?1:0;return A+2*B===a-eps&&C+2*D===d;});
let tt=min(triple),pp=proj(tt,2,1);return{tt,pp,raw:triple.tr.length}}
function symmetric(p){return min(build([p.start,p.start],4,(s,a)=>{let b=((a&1)<<1)|(a>>1),u=s[0]<0?-1:p.tr[s[0]][a],v=s[1]<0?-1:p.tr[s[1]][b];return u<0&&v<0?null:[u,v]},s=>s.some(q=>q>=0&&p.acc[q])))}


function reachRow(p){let m=p.tr.length;return min(build([p.start*2],4,(s,a)=>{let x=a>>1,y=a&1,ns=new Set;for(let v of s){let q=v>>1,lt=v&1;for(let z=0;z<=1;z++){if(!lt&&z>y)continue;let j=p.tr[q][(x<<1)|z];if(j>=0)ns.add(j*2+(lt||z<y?1:0))}}return ns.size?[...ns].sort((a,b)=>a-b):null},s=>s.some(v=>(v&1)&&p.acc[v>>1]),200000));}
function flip(p){return{...p,tr:p.tr.map(r=>[r[0],r[2],r[1],r[3]])}}


function reachDiag(p){function pack(q,lt,a,b){return (((q*2+lt)*32+a+16)*32+b+16)}function un(v){let b=v%32-16;v=v>>5;let a=v%32-16;v=v>>5;return[v>>1,v&1,a,b]}
let raw=build([pack(p.start,0,0,0)],4,(s,a)=>{let x=a>>1,y=a&1,ns=new Set;for(let v of s){let [q,lt,A,B]=un(v);for(let z=0;z<=3;z++){let u=z>>1,w=z&1;if(!lt&&u>x)continue;let j=p.tr[q][z];if(j<0)continue;let cr=carry(A,B,x-y-u+w,0,2,2,0);if(cr)ns.add(pack(j,lt||u<x?1:0,...cr));}}return ns.size?[...ns].sort((a,b)=>a-b):null},s=>s.some(v=>{let[q,lt,a,b]=un(v);return lt&&a+2*b===0&&p.acc[q]}),350000);return{raw:raw.tr.length,d:min(raw)}}

const g0=pair(0,null),g1=pair(1,dfa),p0=symmetric(g0.pp),p1=symmetric(g1.pp),row=reachRow(p1),diag=reachDiag(p1);
const p={p0,p1,row,diag};

let ds=[p.p0,p.p1,p.row,flip(p.row),p.diag.d];
function check(ds){let s=[[...ds.map(d=>d.start),0]],pred=[null],ids=new Map([[s[0].join(','),0]]);let count=0;for(let i=0;i<s.length;i++){let q=s[i],acc=q.slice(0,5).map((j,k)=>j>=0&&ds[k].acc[j]);let [is0,is1,...earl]=acc;let expect=!is0&&!earl.some(Boolean);if(is1!==expect){let w=[],k=i;while(pred[k]){let [j,a]=pred[k];w.push(a);k=j;}return{success:false,count:s.length,w:w.reverse(),acc,expect};}for(let a=0;a<4;a++){if(a&q[5])continue;let ns=[...q.slice(0,5).map((j,k)=>j<0?-1:ds[k].tr[j][a]),a],key=ns.join(',');if(!ids.has(key)){ids.set(key,s.length);pred.push([i,a]);s.push(ns);}}if(s.length>1000000)throw Error('cap '+s.length)}return{success:true,count:s.length};}const product=check(ds);
const adjacent=(()=>{
let N=dfa.states.length;
function go(q,n){return q===N?(n?dfa.start:N):dfa.states[q].tr[n]}
function off(q,par){let code=q===N?1:dfa.states[q].out;return Math.round(code/100)-(q!==N&&par===0?1:0)}
let d=build([N,N,0,0,0,0,0,0,0,0],4,(s,a)=>{let n=a>>1,m=a&1,[q,r,ln,lm,p1,p2,A,B,C,D]=s;if(ln&&n||lm&&m)return null;let x=go(q,n),y=go(r,m);if(x<0||y<0)return null;let u=carry(A,B,m-n,0,1,1,3),v=carry(C,D,0,m-n,phi,1,3);if(!u||!v)return null;return[x,y,n,m,n?0:1-p1,m?0:1-p2,...u,...v]},s=>{let[q,r,ln,lm,p1,p2,A,B,C,D]=s;return A+2*B===1&&C+2*D+off(r,p2)-off(q,p1)<=0;});return {raw:d.tr.length,bad:d.acc.some(Boolean)};})();
const result={g0raw:g0.raw,g1raw:g1.raw,g0triple:g0.tt.tr.length,g1triple:g1.tt.tr.length,g0pair:p0.tr.length,g1pair:p1.tr.length,row:row.tr.length,diagRaw:diag.raw,diag:diag.d.tr.length,product,adjacent};
assert(product.success,'mex product violation');assert(!adjacent.bad,'ordering violation');
console.log(JSON.stringify(result));

