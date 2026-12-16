// Exact rational example for the circular assembly, without perturbation.
const k = 4, m = 55, n = 2*m*k;
const T = 1n << BigInt(k+3), Q = 1n << 60n, H = (1n << 25n)*BigInt(m*m);
const gammaInv = 1n << 14n, X = BigInt(2*m-2), B = BigInt(100*m*m);
const R = BigInt(2*m+1);
function abs(x) { return x < 0n ? -x : x; }
function sub(a,b) { return [a[0]-b[0], a[1]-b[1]]; }
function det(a,b) { return a[0]*b[1]-a[1]*b[0]; }
function orient(a,b,c) { return det(sub(b,a),sub(c,a)); }
function check(b,message) { if(!b) throw new Error(message); }
const C = Array.from({length:k}, (_,i) => {
  const t = 1n << BigInt(i+1);
  return [T*T-t*t, 2n*T*t, T*T+t*t];
});
const denom = C.reduce((z,c)=>z*c[2],1n);
const centers=C.map(([a,b,d])=>[a*(denom/d),b*(denom/d)]);
const chords=[];
for(let i=0;i<k;i++) for(let j=i+1;j<k;j++) {
  check(abs(det(centers[i],centers[j]))*gammaInv > 2n*denom*denom, "radial neighborhoods");
  chords.push(sub(centers[i],centers[j]));
}
for(let i=0;i<chords.length;i++) for(let j=0;j<i;j++)
  check(abs(det(chords[i],chords[j]))*Q > 8n*R*denom*denom, "chord neighborhoods");
check((B+X*X)*4n*gammaInv<H, "flattening");
const p = [], order = [];
for(let i=0;i<k;i++) {
  const [a,b,d] = C[i], scale = denom/d;
  function pt(x,y) {
    return [scale*(a*(Q-x)*H+b*y), scale*(b*(Q-x)*H-a*y)];
  }
  for(let j=0;j<m;j++) {
    const x=BigInt(2*j), z=x+BigInt(j===0||j===m-1?0:1);
    p.push(pt(x,-B-x*x),pt(z,B+z*z));
  }
  const v = 2*m*i;
  order.push(v+2*m-1);
  for(let j=0;j<m-1;j++) order.push(v+2*j+1);
  for(let j=m-2;j>=0;j--) order.push(v+2*j);
  order.push(v+2*m-2);
}
let triples=0;
for(let i=0;i<n;i++) for(let j=i+1;j<n;j++) for(let l=j+1;l<n;l++) {
  check(orient(p[i],p[j],p[l])!==0n,"collinear triple");
  triples++;
}
check(order.length===n && new Set(order).size===n,"not a permutation");
let area=0n, reflex=0, edgePairs=0;
const v=order.map(i=>p[i]); 
const sign=(x)=>x>0n?1:-1;
for(let i=0;i<n;i++){
  const a=v[i], b=v[(i+1)%n];
  area+=det(a,b);
  reflex+=orient(v[(i+n-1)%n],a,b)<0n;
  for(let j=i+2;j<n;j++){
    if(i===0&&j===n-1) continue;
    const c=v[j], d=v[(j+1)%n];
    const intersect=sign(orient(a,b,c))!==sign(orient(a,b,d))&&
      sign(orient(c,d,a))!==sign(orient(c,d,b));
    check(!intersect,"crossing edges");
    edgePairs++;
  }
}
check(area>0n&&reflex<=4*k,"orientation or reflex count failed");
console.log(JSON.stringify({k,m,n,triples,edgePairs,reflex,sameSetMonotoneLowerBound:Math.ceil((k-3)*((2*m-4)/3-4))}));
