const F=[1n];function fact(n){while(F.length<=n)F.push(F.at(-1)*BigInt(F.length));return F[n]}function binom(n,k){return fact(n)/fact(k)/fact(n-k)}
function *perms(n){const a=Array.from({length:n},(_,i)=>i);function* r(j){if(j===n){yield a.slice();return}for(let t=j;t<n;t++){[a[t],a[j]]=[a[j],a[t]];yield* r(j+1);[a[t],a[j]]=[a[j],a[t]]}}yield* r(0)}
function isBorder(p,m){const d=p.length-m;for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)if((p[i]<p[j])!==(p[i+d]<p[j+d]))return false;return true}
function ext(p){for(let m=p.length-1;m>=1;m--)if(isBorder(p,m))return m;return 0}
function split(p,d){const m=p.length,r=m-d;if(r<=0)throw Error("split nonoverlap");
  const o=Array.from({length:m},(_,i)=>i).sort((i,j)=>p[i]-p[j]);const shared=[],right=[],left=[];left.push([]);right.push([]);
  for(const i of o){if(i<d)left.at(-1).push(i);else{shared.push(i);left.push([])}}
  const s2=[];for(const i of o){if(i>=r)right.at(-1).push(i+d);else{s2.push(i+d);right.push([])}}
  if(shared.some((x,j)=>s2[j]!==x))return null;
  return {shared,left,right}
}
function *shuffle(a,b){const q=[];function*r(i,j){if(i===a.length&&j===b.length){yield q.slice();return}
if(i<a.length){q.push(a[i]);yield* r(i+1,j);q.pop()}if(j<b.length){q.push(b[j]);yield* r(i,j+1);q.pop()}}yield* r(0,0)}
function *lifts(p,d){const c=split(p,d);if(!c)return;const {shared,left,right}=c,order=[];
function *r(i){if(i===left.length){const pi=[];order.forEach((x,t)=>{pi[x]=t});yield pi;return}
 const z=order.length;for(const gap of shuffle(left[i],right[i])){order.push(...gap);if(i<shared.length)order.push(shared[i]);yield* r(i+1);order.length=z}}
 yield* r(0)
}
function *borderPerms(n,d){if(n<=2*d){for(const p of perms(n))if(isBorder(p,n-d))yield p;return}
 for(const p of borderPerms(n-d,d))yield* lifts(p,d)
}
function table(N){const T=[[],[1n]];for(let n=2;n<=N;n++){const a=Array(n).fill(0n),h=Math.floor(n/2);
 for(let k=1;k<=h;k++)a[k]=fact(n)/fact(k);
 for(let m=2;m<=h;m++)for(let k=1;k<m;k++)a[k]-=fact(n)*T[m][k]/(fact(m)**2n);
 for(let m=h+1;m<n;m++){const d=n-m;for(const p of borderPerms(m,d)){const s=split(p,d);if(!s)throw Error();let w=1n;for(let j=0;j<s.left.length;j++)w*=binom(s.left[j].length+s.right[j].length,s.left[j].length);
   a[m]+=w;a[ext(p)]-=w;
 }}
 if(a.reduce((x,y)=>x+y,0n)!==fact(n) || a.some(x=>x<0))throw Error("invalid table");
 T.push(a)
 }return T
}

function centralCounts(n){
 const m=n>>1, p=Array(n).fill(m); let col2=0, noCarrier=0;
 for(const order of perms(m)) for(let bits=0;bits<(1<<m);bits++){
   for(let i=0;i<m;i++){const a=order[i], v=(bits>>i&1)? n-1-a:a;
     p[i]=v;p[n-1-i]=n-1-v;}
   const k=ext(p);
   if(k===2) col2++;
   for(let h=1;h+k<n;h++){
     let hit=true;
     for(let i=0;i<k && hit;i++)for(let j=i+1;j<k;j++){
       if((p[i]<p[j])!==(p[h+i]<p[h+j])){hit=false;break}
     }
     if(hit){noCarrier++;break;}
   }
 }
 return {col2,noCarrier};
}
const T=table(14);
for(let n=2;n<=8;n++){
  const b=Array(n).fill(0n); for(const p of perms(n))b[ext(p)]++;
  if(String(b)!==String(T[n])) throw Error("direct replay mismatch "+n);
}
const C=Array.from({length:10},(_,i)=>centralCounts(i+3));
if(C.slice(0,-1).some(x=>x.col2%4!==2||x.noCarrier%4!==0))throw Error("first n");
if(C.at(-1).col2!==15312||C.at(-1).noCarrier!==19674)throw Error("central n12");
if(T[12][2]!==202310784n)throw Error("column n12");
const M=14,D=fact(M)**2n;
let E=0n;
for(let m=1;m<=M;m++){
  const f=fact(m); E+=BigInt(m)*D/f;
  for(let k=1;k<m;k++) E-=BigInt(k)*T[m][k]*D/(f*f);
}
const tailNumer=BigInt(M+1)*fact(M);
if(E*100000000000n<=191268947785n*D ||
   (BigInt(M)*E+tailNumer)*100000000000n>=191268947787n*BigInt(M)*D)
   throw Error("mean interval");
console.log("exact lower numerator and denominator:",String(E),String(D));
console.log("n=12, exterior two:",String(T[12][2]),"central counts:",C.at(-1));
for(let n=2;n<=14;n++)console.log(n,T[n].slice(1).map(String).join(","));
