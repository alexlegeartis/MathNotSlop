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
const gd=Q(139,1000), gc=Q(575,10000), qb=Q(132,1000), b2=Q(6,100), b3=Q(3,10);
const tests6=[
["D7",Q(22,25),Q(7,2),Q(5,2),shUpper,z,scale(gd,7)],
["C6",Q(61,125),Q(3),Q(2),longUpper,z,scale(gc,6)],
["N1good",Q(43,500),Q(1,2),Q(-1,2),shUpper,z,sub(gd,scale(qb,2))],
["N1at2",Q(129,500),Q(3,2),Q(-1,2),shUpper,z,sub(add(gd,b2),scale(qb,2))],
["Aat2m14",Q(252,125),Q(8),Q(6),shUpper,z,add(scale(gd,14),b2)],
["Aat2slope",Q(18,125),Q(1,2),Q(1,2),shUpper,z,gd],
["Aat3m7",Q(231,500),Q(2),Q(1),shUpper,Q(1,2),sub(scale(gd,7),b3)],
["Aat3slope",Q(13,100),Q(1,2),Q(1,2),shUpper,z,gd]
];
const acc6=[];
for(const [name,w,c0,d0,S,ex,t] of tests6){
 const gain=add(G(w,c0,d0,S),ex); ck(lt(t,gain),name); acc6.push(name);
}
ck(lt(gd,scale(qb,2)) && lt(b2,scale(sub(scale(qb,2),gd),2)),"Nge2 at 2");
ck(lt(z,sub(Q(1,3),eta)) && lt(b2,qb),"B2 at 2");
ck(lt(scale(K,1,2),Q(1,2)),"Nge3 at 3");
for(const m of [1,2]) ck(lt(add(scale(gd,m),scale(K,9-m,6)),add(scale(qb,2*m),b3)),"wild3 N m="+m);
ck(lt(scale(K,5,6),add(qb,b3)),"B2 at 3");
ck(lt(scale(K,1,3),qb),"B2 good");
const alpha=Q(1,625), Z=Q(8,5), au=Q(14,1000);
ck(lt(mul(alpha,alpha),mul(mul(au,au),au)),"alpha^(2/3) upper");
ck(lt(Q(4),sub(mul(mul(Z,Z),Z),scale(mul(au,Z),3))),"Z upper");
ck(lt(scale(ln(Z)[1],1,2),Q(2351,10000)),"R upper");
const cc6=sub(scale(sub(add(gd,gc),Q(1,6)),6),qb);
const rr6=add(add(add(Q(-51,1000),scale(l3[1],55,100)),scale(ln2[0],-6,100)),scale(gd,1,624));
ck(lt(z,cc6)&&lt(rr6,mul(cc6,ln(Q(60000))[0])),"s2 cutoff");
return {tests6:acc6,cutoff:"60000 PASS"};})());
