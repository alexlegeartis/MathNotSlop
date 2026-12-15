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
const tests=[
["B8",one,Q(4),Q(3),shUpper,z,Q(1434*8,10000)],
["C7",Q(59,100),Q(7,2),Q(5,2),longUpper,z,Q(599*7,10000)],
["B9",Q(144,125),Q(9,2),Q(7,2),shUpper,z,Q(1459*9,10000)],
["C8",Q(691,1000),Q(4),Q(3),longUpper,z,Q(613*8,10000)],
["B/5,m1",Q(86,1000),Q(1,2),Q(-1,2),shUpper,z,sub(Q(1459,10000),Q(27,100))],
["B/2,m1",Q(258,1000),Q(3,2),Q(-1,2),shUpper,z,sub(Q(1459,10000),Q(27,100))],
["B/2,m16",Q(144*16,1000),Q(9),Q(7),shUpper,z,add(Q(1459*16,10000),Q(1,4))],
["B/2,slope",Q(144,1000),Q(1,2),Q(1,2),shUpper,z,Q(1459,10000)],
["B/3,m8",Q(74*8,1000),Q(5,2),Q(3,2),shUpper,Q(1,2),sub(Q(1459*8,10000),Q(16,100))],
["B/3,slope",Q(130,1000),Q(1,2),Q(1,2),shUpper,z,Q(1459,10000)]
];
const acc=[];
for(const [name,w,c0,d0,S,ex,t] of tests){let gain=add(G(w,c0,d0,S),ex);if(!lt(t,gain))throw Error(name);acc.push(name);}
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
const p3base=add(Q(2351,10000),Q(-2861,10000));
const gam7=Q(1434,10000),gam8=Q(1459,10000);
ck(lt(eta,Q(207,1000)),"eta upper");
ck(lt(Q(55,100),sub(scale(eta,6),Q(65,100))),"N budget at 3");
ck(lt(Q(55,100),sub(sub(scale(eta,6),Q(30,100)),Q(25,100))),"N budget at 2");
ck(lt(add(gam7,scale(K,1,2)),Q(30,100)),"N at 2/5");
for(const m of [1,2]){let o=sub(Q(3,2),Q(m,6));
ck(lt(add(scale(gam7,m),mul(K,o)),Q(65*m,100)),"wild 7");
ck(lt(add(scale(gam8,m),mul(K,o)),add(Q(27*m,100),Q(292,1000))),"wild 8");}
ck(lt(scale(K,1,2),Q(16,100)),"small term at 3");
let coeff7=sub(sub(add(gam7,Q(599,10000)),Q(1,6)),scale(eta,1,7));
ck(lt(z,coeff7),"positive final 7");
let const7=sub(add(add(p3base,scale(l3[1],41,100)),scale(gam7,1,3124)),scale(ln2[0],80,100));
ck(lt(const7,z),"negative RHS final 7");
let coeff8=sub(scale(sub(add(gam8,Q(613,10000)),Q(1,6)),8),Q(27,100));
let const8=add(add(p3base,scale(l3[1],542,1000)),scale(gam8,1,624));
ck(lt(const8,mul(coeff8,ln(Q(25000))[0])),"8/9/4 cutoff");
const oldC=(c2,c3,gpen,den)=>add(sub(add(Q(2351,10000),Q(-3742,10000)),mul(c2,ln2[0])),add(mul(add(Q(1,4),c3),l3[1]),scale(gpen,1,den)));
const oldCoef=sub(add(Q(153,1000),Q(602,10000)),Q(1,6));
ck(lt(oldC(Q(38,100),Q(184,1000),Q(153,1000),3124),mul(sub(scale(oldCoef,8),Q(31,100)),ln(Q(5))[0])),"8 small s");
ck(lt(oldC(z,Q(54,100),Q(153,1000),624),mul(sub(scale(oldCoef,8),Q(31,100)),ln(Q(130000))[0])),"8,10,4 cutoff");
ck(lt(oldC(Q(38,100),Q(184,1000),Q(153,1000),3124),mul(sub(scale(oldCoef,7),Q(31,100)),ln(Q(128))[0])),"7 high r");
ck(lt(oldC(Q(30,100),Q(184,1000),Q(150,1000),624),mul(sub(scale(sub(add(Q(150,1000),Q(602,10000)),Q(1,6)),7),Q(155,1000)),ln(Q(5))[0])),"7,8,2/3 cutoff");
return {tests:acc,allCutoffs:"PASS"};})());
