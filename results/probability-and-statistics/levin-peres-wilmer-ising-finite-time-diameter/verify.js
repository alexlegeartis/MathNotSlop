const edges = [[0,1,5],[0,4,1],[1,2,4],[2,4,4],[3,5,7],[4,5,1]];
const n=6, N=1<<n, steps=3;
function check(condition,label) { if (!condition) throw Error(label); }
function gcd(a,b) { while(b!==0n) [a,b]=[b,a%b]; return a; }
function spin(s,i) { return ((s>>i)&1) ? 1 : -1; }
function overlap(extra) {
  const J = Array.from({length:n},()=>Array(n).fill(0));
  for (const [i,j,k] of [...edges,[3,4,extra]]) J[i][j]=J[j][i]=k;
  const fractions = Array.from({length:N},(_,s)=>J.map((row,i)=>{
    const H = spin(s,i)*row.reduce((h,k,j)=>h+k*spin(s,j),0);
    const a=1n<<BigInt(Math.abs(H));
    const u=H<0?a:1n, v=BigInt(n)*(1n+a), g=gcd(u,v);
    return [u/g,v/g];
  }));
  let D=1n;
  for (const row of fractions) for (const [u,v] of row) D=D/gcd(D,v)*v;
  const B=fractions.map(row=>row.map(([u,v])=>u*(D/v)));
  let Q=Array.from({length:N},(_,i)=>Array.from({length:N},(_,j)=>i===j?1n:0n));
  for (let k=0;k<steps;k++) Q=Q.map(row=>{
    const t=Array(N).fill(0n);
    for(let s=0;s<N;s++) {
      let stay=D;
      for(let i=0;i<n;i++) {
        stay-=B[s][i];
        t[s^(1<<i)]+=row[s]*B[s][i];
      }
      check(stay>=0n,"negative self-loop");
      t[s]+=row[s]*stay;
    }
    return t;
  });
  const denom=D**BigInt(steps);
  check(Q.every(row=>row.reduce((a,b)=>a+b,0n)===denom),"row sum");
  let lo=denom, pairs=[];
  for(let i=0;i<N;i++) for(let j=i+1;j<N;j++) {
    let v=0n;
    for(let s=0;s<N;s++) v+=Q[i][s]<Q[j][s]?Q[i][s]:Q[j][s];
    if(v<lo) {lo=v;pairs=[];}
    if(v===lo) pairs.push([i,j]);
  }
  check(pairs.length===1 && pairs[0][0]===0 && pairs[0][1]===63,"minimizing pair");
  return {lo,denom,D};
}
const x=overlap(0), y=overlap(4), z=overlap(1);
const S=10n**12n;
check(S*x.lo/x.denom===24197157n,"old overlap");
check(S*z.lo/z.denom===19906149n,"intermediate overlap");
check(S*y.lo/y.denom===24498748n,"new overlap");
check(y.lo*x.denom>x.lo*y.denom,"strict edge-addition direction");
check(y.lo*z.denom>z.lo*y.denom,"strict existing-strength direction");
for (const [label,p] of [["K34=0",x],["K34=1",z],["K34=4",y]])
  console.log(label,String(p.D),String(p.lo),String(p.denom),String(S*p.lo/p.denom));

