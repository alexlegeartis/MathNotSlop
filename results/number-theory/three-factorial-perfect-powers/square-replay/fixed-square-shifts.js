/* Exact fixed-shift sieve for n!+m!+1 square, m=4,5,7, n<=10^8.
 * Node.js, no extensions. All stored residues and all products used are exact.
 * For n*r possibly beyond 2^53, use n=2*floor(n/2)+(n mod 2); both
 * half-product (<5.001e15) and recombination (<3.001e8) are exact. */
const B=100000000, shifts=[25,121,5041], ms=[4,5,7], cap=64;
function isprime(q){
  if(q%2===0)return q===2;
  for(let d=3;d*d<=q;d+=2)if(q%d===0)return false;
  return q>1;
}
const bit=(x)=>1<<(x&31);
const alive=shifts.map((_,i)=>{
  const a=new Uint32Array((B>>>5)+1);
  a.fill(0xffffffff);
  for(let n=0;n<=ms[i];n++)a[n>>>5]&=~bit(n);
  return a;
});
const remain=ms.map(m=>B-m), qs=[];
function apply(q,rs){
  const a0=alive[0],a1=alive[1],a2=alive[2],A0=shifts[0],A1=shifts[1],A2=shifts[2];
  let r=1,x=0,y=0,z=0, h=Math.floor(Number.MAX_SAFE_INTEGER/q)-1;
  for(let n=1;n<=B;n++){
    if(n<=h)r=r*n%q;
    else r=(((r*(n>>>1))%q)*2+(n&1)*r)%q;
    const k=n>>>5,b=1<<(n&31);
    if(a0[k]&b){ let t=r+A0; if(t>=q)t-=q; if(!(rs[t>>>5]&bit(t))){a0[k]&=~b;x++;} }
    if(a1[k]&b){ let t=r+A1; if(t>=q)t-=q; if(!(rs[t>>>5]&bit(t))){a1[k]&=~b;y++;} }
    if(a2[k]&b){ let t=r+A2; if(t>=q)t-=q; if(!(rs[t>>>5]&bit(t))){a2[k]&=~b;z++;} }
  }
  remain[0]-=x;remain[1]-=y;remain[2]-=z;
}
let q=B+1;
for(let j=0;j<cap;j++,q+=2){
  while(!isprime(q))q+=2;
  const rs=new Uint32Array((q>>>5)+1);
  let sq=0,add=1;
  for(let i=0;i<=((q-1)>>>1);i++){
    rs[sq>>>5]|=bit(sq);
    sq+=add;if(sq>=q)sq-=q;add+=2;
  }
  qs.push(q);apply(q,rs);
  if(remain[0]===0&&remain[1]===1&&remain[2]===0)break;
}
const surv=[];
for(let k=0;k<alive[0].length;k++)for(let t=0;t<3;t++){
  let v=alive[t][k]>>>0;
  while(v){
    const s=31-Math.clz32(v&-v),n=32*k+s;
    if(n<=B)surv.push([n,ms[t]]);
    v=(v&(v-1))>>>0;
  }
}
if(qs.length!==29 || qs[0]!==100000007 || qs.at(-1)!==100000543 ||
   JSON.stringify(surv)!=="[[6,5]]")throw Error(JSON.stringify({qs,remain,surv}));
console.log(JSON.stringify({B,qs,remain,surv}));
