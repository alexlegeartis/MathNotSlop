"use strict";

function insist(test,message){ if(!test) throw new Error(message); }
const B=BigInt;
function gcd(a,b){ a=a<0n?-a:a; while(b){[a,b]=[b,a%b];} return a; }
function q(n,d=1n){ n=B(n);d=B(d);if(d<0n){n=-n;d=-d;}const g=gcd(n,d);return [n/g,d/g]; }
const plus=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
const minus=(a,b)=>plus(a,[-b[0],b[1]]);
const times=(a,b)=>q(a[0]*b[0],a[1]*b[1]);
const over=(a,b)=>q(a[0]*b[1],a[1]*b[0]);
const square=a=>times(a,a);
const sign=(a,b)=>a[0]*b[1]-b[0]*a[1];
function expNeg(x){
  let term=q(1),sum=q(1);
  for(let k=1;k<=48;k++){ term=over(times(term,x),q(k));sum=plus(sum,term); }
  const next=over(times(term,x),q(49));
  const tail=over(next,minus(q(1),over(x,q(50))));
  return [over(q(1),plus(sum,tail)),over(q(1),sum)];
}
const boundary=[
 [59,634,6,0],[52,603,6,0],[50,584,5,0],[45,569,5,0],
 [38,555,5,0],[30,542,5,0],[23,533,4,0],[17,526,4,583095],
 [13,518,4,509901],[10,511,4,447213],[8,504,4,400000],
 [7,498,4,374165],[6,491,4,346410],[5,485,4,316227],
 [4,479,4,282842],[4,473,4,282842]
];
let margin=q(1);
boundary.forEach(([s,e,T,root],j)=>{
 const sigma=q(s,50),eta=q(e,1000),lambda=q(401+j,400),lo=q(j,8),hi=q(j+1,8);
 const [left]=expNeg(times(eta,q(T))),[,right]=expNeg(times(lambda,q(T)));
 const rhs=plus(minus(q(1),over(q(1),square(lambda))),
  times(over(plus(q(1),times(lambda,q(T))),square(lambda)),right));
 insist(sign(left,rhs)>0n,"Low-mass truncation row "+j);
 let Gamma;
 if(sign(sigma,q(4,9))<=0n){
  Gamma=q(root,1000000);insist(sign(square(Gamma),sigma)<=0n,"Square-root lower bound row "+j);
 }else Gamma=plus(plus(q(1,4),times(q(9,8),sigma)),times(q(-27,64),square(sigma)));
 const endpoint=sign(sigma,q(1))<=0n?times(q(97,100),lo):hi;
 const lower=plus(plus(q(-3,2),times(minus(q(1),sigma),endpoint)),
  times(q(9899,10000),plus(eta,Gamma)));
 insist(sign(lower,q(0))>0n,"Low-mass sign row "+j);
 if(sign(lower,margin)<0n)margin=lower;
});
insist(sign(margin,q(3555027,320000000))===0n,"Unexpected low-mass minimum");

function choose(n,k){
 let v=1n;for(let i=1;i<=k;i++) v=v*B(n+1-i)/B(i);return v;
}
function mul(a,b){
 const r=Array(a.length+b.length-1).fill(0n);
 for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]+=a[i]*b[j];
 return r;
}
const add=(a,b)=>Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]??0n)+(b[i]??0n));
const sf=(a,x)=>a.map(v=>v*x);
function minBernstein(p,n){
 const d=p.length-1;let fact=1n,min=null;
 for(let j=1;j<=d;j++)fact*=B(j);
 for(let k=0n;k<B(n);k++){
  const a=Array.from({length:d+1},(_,j)=>p.slice(j).reduce((s,c,i)=>s+c*choose(j+i,j)*k**B(i)*B(n)**B(d-j-i),0n));
  for(let v=0;v<=d;v++){
   const x=a.slice(0,v+1).reduce((s,c,j)=>s+c*choose(v,j)*(fact/choose(d,j)),0n);
   if(min===null||x<min)min=x;
  }
 }
 return min;
}
function polynomial(L,D,g,b){
 const A=[0n,D,0n,-D],c=[1n,0n,-1n];
 const V=add(add(sf(mul(L,L),2n),sf(mul(A,L),2n)),sf(mul(A,A),-1n));
 return add(mul([-g,1000n-b],mul(V,V)),sf(mul(mul(mul(L,L),L),mul(c,c)),4000n*D));
}
const mins=[
 minBernstein([2n,-4n,-1n,4n],4),
 minBernstein(polynomial([1n],1n,748n,150n),8),
 minBernstein(polynomial([121n,0n,-50n],121n,773n,150n),4),
 minBernstein(polynomial([121n,0n,-50n],121n,850n,0n),8)
];
const expected=[8n,3308575402914318028800n,131326112809827367442841600n,1389539186116500488266874880000n];
mins.forEach((v,i)=>insist(v===expected[i],"Unexpected Bernstein minimum "+i));
console.log(JSON.stringify({lowMassMargin:margin.map(String).join("/"),bernstein:mins.map(String)}));
