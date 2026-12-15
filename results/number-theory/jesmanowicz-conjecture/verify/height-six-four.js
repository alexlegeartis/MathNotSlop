console.log((()=>{const abs=n=>n<0n?-n:n,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b];}return a};
function Q(n,d=1n){n=BigInt(n);d=BigInt(d);if(d===0n)throw Error("zero denominator");if(d<0n){n=-n;d=-d;}let g=gcd(n,d);return[n/g,d/g];}
const z=Q(0),one=Q(1),add=([a,b],[c,d])=>Q(a*d+b*c,b*d),neg=([a,b])=>Q(-a,b), sub=(a,b)=>add(a,neg(b)),mul=([a,b],[c,d])=>Q(a*c,b*d),div=([a,b],[c,d])=>Q(a*d,b*c),inv=a=>div(one,a),lt=(a,b)=>sub(a,b)[0]<0n,max=(a,b)=>lt(a,b)?b:a, scale=(a,n,d=1)=>mul(a,Q(n,d)),iszero=a=>a[0]===0n,neq=(a,b)=>!iszero(sub(a,b)),approx=([a,b])=>Number(a)/Number(b);
function log12(x){const t=div(sub(x,one),add(x,one));const z2=mul(t,t);let p=t,s=Q(0);for(let k=0;k<12;k++){s=add(s,scale(p,2,2*k+1));p=mul(p,z2);}return [s,add(s,div(scale(p,2,25),sub(one,z2)))];}
const ln2=log12(Q(2));
function ln(x){if(lt(x,one))return ln(inv(x)).map(neg).reverse();let k=0;while(lt(Q(2),x)){x=scale(x,1,2);k++;}return log12(x).map((v,i)=>add(v,scale(ln2[i],k)));}
const l3=ln(Q(3));const shUpper=sub(scale(ln2[1],1,2),scale(l3[0],1,4));
function intmin(l,h,f){if(!lt(l,h))return z;let pts=[l,h];for(let i=0;i<f.length;i++)for(let j=0;j<i;j++){let [a,b]=f[i],[c,d]=f[j];if(neq(a,c)){let t=div(sub(d,b),sub(a,c));if(lt(l,t)&&lt(t,h))pts.push(t);}}
pts.sort((a,b)=>sub(a,b)[0]<0n?-1:neq(a,b)?1:0);let v=z;
for(let j=1;j<pts.length;j++){let l=pts[j-1],h=pts[j];if(!lt(l,h))continue;
let m=scale(add(l,h),1,2);let val=([a,b])=>add(mul(a,m),b);
let [a,b]=f.reduce((x,y)=>lt(val(y),val(x))?y:x);let log=ln(div(h,l))[lt(a,z)?1:0];
v=add(v,add(mul(a,log),mul(b,sub(inv(l),inv(h)))));}
return v;}
const a=Q(8,5),b=Q(5,2),c=Q(57,10),d=Q(8),R=sub(add(inv(a),inv(b)),add(inv(c),inv(d))),K=div(sub(inv(b),inv(c)),R),eta=scale(K,2,3);
const longUpper=add(scale(ln2[1],1,2),scale(l3[1],1,4));
function G(w,c0,d0,S){let I1=[[scale(w,1,2),z],[scale(w,-1,2),c0]],I2=[[w,z],[z,d0],[neg(w),scale(c0,2)]];return div(sub(add(add(intmin(a,b,I1),intmin(b,c,I2)),intmin(c,d,I1)),mul(S,w)),R);}
const F=(s)=>iszero(s)?[z,z]:ln(s).map(y=>mul(s,y));
const plus=([l,h],[r,t])=>[add(l,r),add(h,t)],minus=([l,h],[r,t])=>[sub(l,t),sub(h,r)],muli=(p,x)=>lt(x,z)?p.map(y=>mul(y,x)).reverse():p.map(y=>mul(y,x));
const Gamma=[Q(241509272,100000000),Q(241509275,100000000)], bands=[[inv(d),inv(c),1],[inv(c),inv(b),2],[inv(b),inv(a),1]];
let CP=[z,z],DP=[z,z];for(let i=0;i<3;i++){const [l,h,j]=bands[i];CP=plus(CP,muli(minus(minus(minus(F(h),F(l)),F(sub(h,l))),muli(Gamma,sub(h,l))),Q(j*j,2)));
for(let n=0;n<3;n++){const [t,v,s]=bands[n];if(i<n)CP=plus(CP,muli(plus(minus(minus(F(sub(v,l)),F(sub(t,l))),F(sub(v,h))),F(sub(t,h))),Q(-j*s,2)));
DP=plus(DP,muli(plus(minus(minus(F(add(h,v)),F(add(h,t))),F(add(l,v))),F(add(l,t))),Q(j*s,4)));}}
const Aprof=z=>lt(z,a)||!lt(z,d)?0:lt(z,b)||!lt(z,c)?1:2;
let contacts=[z,z];
for(const p of [2,3]){let xs=[one,Q(p)];for(const e of [a,b,c,d])for(let q=1;!lt(scale(e,1,q),one);q*=p){let u=scale(e,1,q);if(lt(u,Q(p)))xs.push(u);}xs.sort((a,b)=>lt(a,b)?-1:neq(a,b)?1:0);
let alp=z;for(let i=1;i<xs.length;i++){let l=xs[i-1],h=xs[i],m=scale(add(l,h),1,2), arr=[];for(let q=1;lt(scale(m,q),d);q*=p)arr.push(Aprof(scale(m,q)));for(let s=0;s<arr.length;s++)for(let j=s+1;j<arr.length;j++)alp=add(alp,scale(sub(inv(l),inv(h)),arr[s]*arr[j],p**j));}
contacts=plus(contacts,muli(p===2?ln2:l3,alp));}
const phi=muli(plus(plus(CP,DP),contacts),inv(scale(R,2)));if(!lt(phi[1],Q(-2861,10000)))throw Error("phi");
const ck=(x,label)=>{if(!x)throw Error(label);};

const gam=Q(1081,10000),q=Q(1105,10000),e2=Q(1,10),e3=Q(117,1000);
const off2=sub(Q(1,4),scale(K,1,2)),off3=sub(Q(1,8),scale(K,1,4)),off3W=sub(Q(1,8),scale(K,5,12));
const M=(w0,c0,d0,w1,c1,d1)=>scale(add(G(w0,c0,d0,shUpper),G(w1,c1,d1,longUpper)),1,4);
const tests6X=[
 ["good-A", Q(1819,1000),Q(7),Q(6),Q(1361,1000),Q(7),Q(6),z,scale(gam,7)],
 ["good-W", Q(393,1000),Q(2),Q(1),Q(282,1000),Q(2),Q(1),scale(K,-1,6),sub(scale(gam,2),q)],
 ["2-A-base", Q(3139,1000),Q(12),Q(11),Q(2385,1000),Q(12),Q(11),off2,sub(scale(gam,14),e2)],
 ["2-W-base", Q(393,1000),Q(2),Q(1),Q(282,1000),Q(2),Q(1),off2,sub(scale(gam,4),scale(q,2))],
 ["3-A-base", Q(142,100),Q(11,2),Q(9,2),Q(1247,1000),Q(13,2),Q(11,2),off3,sub(scale(gam,7),e3)],
 ["3-W-order2", Q(86,1000),Q(1,2),Q(-1,2),Q(159,1000),Q(3,2),Q(1,2),off3W,sub(sub(scale(gam,2),q),e3)],
 ["3-W-base", Q(589,1000),Q(5,2),Q(3,2),Q(590,1000),Q(7,2),Q(5,2),off3,sub(scale(gam,4),scale(q,2))],
 ["slope", Q(21,80),one,one,Q(399,2000),one,one,z,gam]
];
const acc=[];
for(const [nm,w0,c0,d0,w1,c1,d1,off,tgt] of tests6X){
 ck(lt(tgt,add(M(w0,c0,d0,w1,c1,d1),off)),nm); acc.push(nm);
}
ck(lt(K,add(scale(q,2),e2)),"2-B2");
ck(lt(scale(K,1,2),add(q,e3)),"3-B2");
ck(lt(z,sub(gam,scale(q,1,2))),"positive W target");
ck(lt(add(scale(ln2[1],1,2),Q(1,240)),Q(3508,10000)),"arch correction");
const coef=sub(scale(sub(gam,Q(1,12)),6),q);
const bound=add(add(add(Q(647,10000),scale(l3[1],367,1000)),scale(ln2[1],1,10)),scale(gam,1,399));
ck(lt(z,coef)&&lt(bound,mul(coef,ln(Q(1500000))[0])),"1.5m cutoff");
return {tests:acc,cutoff:"1500000 PASS"};})());
