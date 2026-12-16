const mod=65537, par=[1,2,3,4,5,7,11,13,17,19,23,29], V=par.map(t=>[1,t,t*t%mod,t*t*t%mod]);
function rem(x){x%=mod;return x<0?x+mod:x;}
function pow(x,L){let d=1;while(L){if(L&1)d=d*x%mod;L>>=1;x=x*x%mod;}return d;}
const W=V.map(x=>V.map(y=>[0,1,2].flatMap(i=>[0,1,2,3].slice(i+1).map(j=>rem(x[i]*y[j]-x[j]*y[i])))));
function rank(A){
 let rows=A.map(x=>[...x]),r=0;
 for(let i=0;i<6;i++){
  let j=rows.findIndex((v,k)=>k>=r&&v[i]!==0);if(j<0)continue;
  [rows[r],rows[j]]=[rows[j],rows[r]];
  let iv=pow(rows[r][i],mod-2);
  for(let k=r+1;k<rows.length;k++){let a=rows[k][i]*iv%mod;for(let l=i;l<6;l++)rows[k][l]=rem(rows[k][l]-a*rows[r][l]);}
  r++;
 }
 return r
}
let E=[],deg=Array(12).fill(0),cnt={},bad=[];
function dfs(n,left){
 if(left===0){cnt[E.length]=(cnt[E.length]??0)+1;if(rank(E.map(([a,b])=>W[a][b]))<E.length)bad.push(E.map(x=>[...x]));return;}
 for(let a=0;a<=n;a++){
  if(deg[a]>=3)continue;
  let upper=n+(a===n?1:0);
  for(let b=a+1;b<=upper;b++){
    if(deg[b]>=3 || E.some(([c,d])=>a===c&&b===d))continue;
    deg[a]++;deg[b]++;E.push([a,b]);
    dfs(Math.max(n,b+1),left-1);
    deg[a]--;deg[b]--;E.pop();
  }
 }
}
for(let n=1;n<=5;n++)dfs(0,n);
if(bad.length) throw Error('rank obstruction');
if([1,2,3,4,5].some((n,i)=>cnt[n]!==[1,3,19,183,2385][i]))throw Error('wrong graph counts');
console.log('generic exterior ranks verified');


const pop=x=>x?1+pop(x&(x-1)):0;
const best=[];
function makeG(){
 let M=[[],[[0,1]],[[0,2]],[[1,2]],[[0,1],[0,2]],[[0,1],[1,2]],[[0,2],[1,2]],[[0,1],[0,2],[1,2]]];
 let out=new Map(), cnt={}; 
 for(const A of M){
  let d=[0,0,0];for(let [i,j] of A){d[i]++;d[j]++;}
  let be=A.map(([i,j])=>1<<i|1<<j),cc=[];
  function go(t,n,deg){
   if(t==8){
    if(be.length<7)return;
    let nV=n+3,N=1<<nV
    let C3=[],C2=[];for(let p=1;p<N;p++){let k=pop(p);if((k===2||k===3)&&be.every(e=>e&p))(k===2?C2:C3).push(p)}
    if(C2.length)return;
    let key=be.join(',');
    if(out.has(key))return;out.set(key,1);
    cnt[be.length]=(cnt[be.length]??0)+1;
    let max=0,opt;
    // A,B nonempty cross-intersecting subfamilies of the 3-covers.
    if(C3.length>20)throw Error("too much");
    for(let z=1;z<1<<C3.length;z++){
     let tr=C3.filter((_,j)=>z>>j&1),opp=C3.filter(C=>tr.every(T=>T&C));
     if(opp.length&&tr.length+opp.length>max){max=tr.length+opp.length;opt=[tr,opp]}
    }
    let b=best[be.length];
    if(!b||max>b.max)best[be.length]={nV,C3:[...C3],G:[...be],max,opt};
    return
   }
   go(t+1,n,deg);
   let v=deg.map((x,j)=>x+((t>>j)&1));
   if(v.some(x=>x>3))return;
   let q=[];for(let j=0;j<3;j++)if(t>>j&1)q.push(1<<j|1<<(n+3));
   be.push(...q);go(t,n+1,v);be.length-=q.length;
  }
  go(1,0,d)
 }
 return {best,cnt}
}
const result = makeG();
for(let n=7;n<=9;n++){if(result.cnt[n]!==[231,135,39][n-7]||result.best[n].max!==[6,2,2][n-7])throw Error('wrong cover counts');}
console.log('three-cover cross-intersection bounds verified');
