// Exact BigInt reference implementation. Run: node count.mjs 10
function paired(n){
const ans1=n=>{if(n===0)return 1n;let tot=0n;for(let A=0;A<=n;A++)for(let k=0;k<=n;k++){let d=new Map([[0,1n]]);for(let j=0;j<n;j++){let nd=new Map;for(let [id,c] of d){let xx=Math.floor(id/(n+1)),yy=id%(n+1);for(let i=0;i<2;i++)for(let l=0;l<2;l++){let x=xx+i,y=yy+l;if(x>A||y>n-A||x+n-j-1<A||y+n-j-1<n-A)continue;if(i && (k<j+2-2*x || k>n+j+1-A-y-x))continue;if(l && (k<n+j+2-2*(A+y)||k>n+j-xx-A-y))continue;let z=x*(n+1)+y;nd.set(z,(nd.get(z)||0n)+c)}}d=nd}tot+=d.get(A*(n+1)+n-A)||0n}return tot};
let fac=[1n];for(let i=1;i<=n+2;i++)fac[i]=fac[i-1]*BigInt(i);
let B=(m,k)=>m<0||k<0||k>m?0n:fac[m]/(fac[k]*fac[m-k]);let fall=(j,m)=>m===0?1n:j<m?0n:fac[j]/fac[j-m];
let ans=fac[n];for(let u=1;u<n;u++)for(let v=1;u+v<=n;v++){let w=n-u-v;
const countGap=(dd,zz)=>dd===0?(zz===0?1n:0n):B(dd+zz-1,zz);
let memo=new Map;
function go(i,p,m,j,Q,z,h,phase){let key=[i,p,m,j,Q,z,h,phase].join('/');if(memo.has(key))return memo.get(key);let ans=0n;
if(phase===0){
for(let l=0;l<=w-h;l++){let f=fall(z-h,l);if(!f)continue;ans+=f*go(i,p,m,j,Q,z,h+l,1)}
}else if(phase===1){
if(i===u){ans=B(u-p+v-m-1,u-p)*go(u+1,p,v-1,j,Q,z,h,2)}
else for(let P=p;P<=i+1;P++)for(let M=m;M<=v-1;M++){let b=countGap(P-p,M-m);if(b)ans+=BigInt(P===p?i+1-p:1)*b*go(i+1,P,M,j,Q,z,h,2)}
}else if(j<m+1){
for(let q=Q;q<=j+1;q++)for(let zz=z;zz<=w;zz++){let b=countGap(q-Q,zz-z);if(b)ans+=BigInt(q===Q?j+1-Q:1)*b*go(i,p,m,j+1,q,zz,h,2)}
}else if(i===u+1){ans=B(v-Q+w-z,v-Q)*fac[w-h]}
else ans=go(i,p,m,j,Q,z,h,0);
memo.set(key,ans);return ans}
for(let z=0;z<=w;z++)ans+=go(1,1,0,1,1,z,0,0)}return [ans1(n),ans]}
const n=Number(process.argv[2]??10); if (!Number.isSafeInteger(n)||n<0) throw new Error("Specify a nonnegative integer"); console.log(paired(n).map(String).join(" "));
