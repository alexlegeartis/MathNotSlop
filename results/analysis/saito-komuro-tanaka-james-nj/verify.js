const a=(x,y)=>[x[0]+y[0],x[1]+y[1]], b=(x,y)=>[x[0]-y[0],x[1]-y[1]];
const m=(x,y)=>[x[0]*y[0]+2n*x[1]*y[1],x[0]*y[1]+x[1]*y[0]], z=k=>[BigInt(k),0n];
const sc=(k,x)=>m(z(k),x), A=(x,y)=>[a(x[0],y[0]),a(x[1],y[1])], B=(x,y)=>[b(x[0],y[0]),b(x[1],y[1])];
const D=(x,y)=>b(m(x[0],y[1]),m(x[1],y[0]));
const neg=x=>x.map(i=>sc(-1,i)), f=(p,q)=>[p.map(BigInt),q.map(BigInt)];
function pos([p,q]){ if(!q)return p>0n;if(q>0n)return p>=0n||2n*q*q>p*p;return p>0n&&p*p>2n*q*q;}
const v=[f([2000,0],[0,0]),f([0,1000],[0,1000]),f([0,0],[2000,0]),f([0,-1000],[0,1000])];
v.push(...v.map(neg));
const w=v.map(([x,y])=>[a(sc(845,x),sc(-490,y)).map(i=>i/1000n),a(sc(607,x),sc(800,y)).map(i=>i/1000n)]);
const p=v.flatMap((v,i)=>[v,w[i]]);
function check(ok){if(!ok) throw Error("failed");}
for(let i=0;i<8;i++){let j=i+1,d=B(p[j],p[i]);for(let k=0;k<16;k++)if(k!==i&&k!==j)check(pos(D(d,B(p[k],p[i]))));}
const h=w[0].map(x=>x.map(i=>i/2n));const x=v[7];
for(const [i,y,c] of [[14,A(x,h),1295],[12,B(x,h),1125]]){
 const d=B(p[i+1],p[i]),den=D(p[i],p[i+1]);
 check(pos(den));check(pos(b(sc(1000,D(y,d)),sc(c,den))));
}
check(2n*(1295n**2n+1125n**2n)>5n*1172n*1000n);
check(2n*1414n**2n<4000000n);

console.log("All exact checks passed.");

