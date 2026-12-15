console.log((()=>{const abs=n=>n<0n?-n:n,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b];}return a};
function Q(n,d=1n){n=BigInt(n);d=BigInt(d);if(d===0n)throw Error("zero denominator");if(d<0n){n=-n;d=-d;}let g=gcd(n,d);return[n/g,d/g];}
const z=Q(0),one=Q(1),add=([a,b],[c,d])=>Q(a*d+b*c,b*d),neg=([a,b])=>Q(-a,b), sub=(a,b)=>add(a,neg(b)),mul=([a,b],[c,d])=>Q(a*c,b*d),div=([a,b],[c,d])=>Q(a*d,b*c),inv=a=>div(one,a),lt=(a,b)=>sub(a,b)[0]<0n,max=(a,b)=>lt(a,b)?b:a, scale=(a,n,d=1)=>mul(a,Q(n,d)),iszero=a=>a[0]===0n,neq=(a,b)=>!iszero(sub(a,b)),approx=([a,b])=>Number((a*10000n+(a>0n?b-1n:0n))/b)/10000;
function log12(x){const t=div(sub(x,one),add(x,one));const z2=mul(t,t);let p=t,s=Q(0);for(let k=0;k<12;k++){s=add(s,scale(p,2,2*k+1));p=mul(p,z2);}return [s,add(s,div(scale(p,2,25),sub(one,z2)))];}
const ln2=log12(Q(2));
function ln(x){if(lt(x,one))return ln(inv(x)).map(neg).reverse();let k=0;while(lt(Q(2),x)){x=scale(x,1,2);k++;}return log12(x).map((v,i)=>add(v,scale(ln2[i],k)));}
const l3=ln(Q(3));const shUpper=sub(scale(ln2[1],1,2),scale(l3[0],1,4));
const L=Q(11,4),U=Q(15,4),R=Q(226,165),target=Q(153,1000);
function intmin(l,h,f){if(!lt(l,h))return z;let pts=[l,h];for(let i=0;i<f.length;i++)for(let j=0;j<i;j++){let [a,b]=f[i],[c,d]=f[j];if(neq(a,c)){let t=div(sub(d,b),sub(a,c));if(lt(l,t)&&lt(t,h))pts.push(t);}}
pts.sort((a,b)=>sub(a,b)[0]<0n?-1:neq(a,b)?1:0);let v=z;
for(let j=1;j<pts.length;j++){let l=pts[j-1],h=pts[j];if(!lt(l,h))continue;
let m=scale(add(l,h),1,2);let val=([a,b])=>add(mul(a,m),b);
let [a,b]=f.reduce((x,y)=>lt(val(y),val(x))?y:x);let log=ln(div(h,l))[lt(a,z)?1:0];
v=add(v,add(mul(a,log),mul(b,sub(inv(l),inv(h)))));}
return v;}
function bound(w,c,d,p){if(lt(c,d))throw Error("d>c");
let I1=[[scale(w,1,2),z],[scale(w,-1,2),c]],I2=[[w,z],[z,d],[neg(w),scale(c,2)]],
J=[[scale(w,1,2),scale(c,1,p)],[scale(w,1,2),add(d,Q(1,p))],[scale(w,3,2),Q(2,p)],[scale(w,-1,2),add(d,scale(add(c,one),1,p))]];
let v, h=scale(U,1,p);if(p===2||p===3){if(lt(c,mul(w,h)))throw Error("inadmissible paired weight");}
if(p===2){let l=scale(L,1,2);v=add(add(intmin(one,l,I2),intmin(l,h,J)),intmin(h,L,I2));}
else if(p===3){v=add(add(intmin(one,h,J),intmin(h,L,I2)),intmin(L,Q(3),I1));}
else v=add(intmin(one,L,I2),intmin(L,U,I1));
return div(sub(v,mul(shUpper,w)),R);}
const cfg=[
[5,[0,0,460,790,1190,1520,1800,2080]],
[2,[0,0,720,930,1310,1700,2080,2460,2800,3120,3420,3730,4000,4260,4530,4800,5060]],
[3,[null,null,0,145,290,540,790,1190]]];
const res=[];
for(const [p,W] of cfg){let row=[];for(const [i,wp] of W.entries()){let m=i+1;if(wp===null)continue;let c=Q(m,2),d=sub(c,one);if(p===2)c=add(c,one);if(p===3){c=sub(c,Q(3,2));d=max(sub(c,one),Q(-1,2));}
let g=bound(Q(wp,1000),c,d,p);if(p===3)g=add(g,Q(1,2));let loss=sub(scale(target,m),g);
if(!lt(loss,Q(386,1000)))throw Error("uniform bound fails "+[p,m,approx(loss)]);
if(m>=2&&!lt(loss,Q(31,100)))throw Error("even bound fails "+[p,m,approx(loss)]);
if(p===5&&m===8&&!lt(loss,Q(24,1000)))throw Error("good order eight at target .150");
if(p===2&&m>=16&&!lt(loss,Q(-30,100)))throw Error("dyadic order sixteen and seventeen");
if(p===3&&m===8&&!lt(loss,Q(73,1000)))throw Error("ternary order eight");
row.push([m,approx(loss)]);}
res.push([p,row]);}
const K=Q(105,226);
for(let m=1;m<=2;m++){let loss=add(scale(target,m),mul(K,sub(Q(3,2),Q(m,6))));
if(!lt(loss,Q(856,1000))||!lt(loss,Q(85,100)))throw Error("wild bound");}
let coef=sub(add(target,Q(602,10000)),Q(1,6));
let upper=(c3)=>add(add(scale(ln2[1],1,2),Q(-3742,10000)),add(mul(add(Q(1,4),c3),l3[1]),mul(target,ln(Q(5,4))[1])));
if(!lt(upper(Q(47,100)),Q(798,1000))||!lt(upper(Q(54,100)),Q(875,1000)))throw Error("constant");
if(!lt(Q(798,1000),mul(sub(scale(coef,10),Q(386,1000)),ln(Q(25000))[0]))||
!lt(Q(798,1000),mul(sub(scale(coef,19),Q(386,1000)),ln(Q(5))[0]))||
!lt(Q(875,1000),mul(sub(scale(coef,9),Q(31,100)),ln(Q(3500))[0])))throw Error("cutoff");
return res;})());
