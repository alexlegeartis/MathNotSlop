#!/usr/bin/env node
// Exact rational interval and BigInt verifier for the primitive Jeśmanowicz proof.
// Number conversions below are only for displaying the verified enclosures.
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
class Q {
  constructor(n,d=1n){n=BigInt(n);d=BigInt(d);if(d<0n){n=-n;d=-d;}const g=gcd(n,d);this.n=n/g;this.d=d/g;}
  add(b){b=q(b);return new Q(this.n*b.d+this.d*b.n,this.d*b.d);}
  sub(b){return this.add(q(b).neg());}
  mul(b){b=q(b);return new Q(this.n*b.n,this.d*b.d);}
  div(b){b=q(b);return new Q(this.n*b.d,this.d*b.n);}
  neg(){return new Q(-this.n,this.d);}
  cmp(b){b=q(b);let z=this.n*b.d-this.d*b.n;return z>0n?1:z<0n?-1:0;}
  pow(n){return new Q(this.n**BigInt(n),this.d**BigInt(n));}
  num(){return Number(this.n*10000000000000000n/this.d)/1e16;}
}
const q=(a,b=1)=>a instanceof Q?a:new Q(a,b);
const i=(a,b=a)=>[q(a),q(b)];
const plus=(a,b)=>i(a[0].add(b[0]),a[1].add(b[1]));
const scale=(s,a)=>{s=q(s);return s.cmp(0)<0?i(s.mul(a[1]),s.mul(a[0])):i(s.mul(a[0]),s.mul(a[1]));};
const minus=(a,b)=>plus(a,scale(-1,b));
const min=(...a)=>a.map(x=>q(x)).reduce((x,y)=>x.cmp(y)<0?x:y);
const max=(...a)=>a.map(x=>q(x)).reduce((x,y)=>x.cmp(y)>0?x:y);
const recip=x=>q(1).div(x);
function reducedLog(x){const y=x.sub(1).div(x.add(1)), y2=y.pow(2);let a=q(0);for(let j=0;j<12;j++)a=a.add(y.pow(2*j+1).mul(2).div(2*j+1));return i(a,a.add(y.pow(25).mul(2).div(q(25).mul(q(1).sub(y2)))));}
const ln2=reducedLog(q(2));
function ln(x){x=q(x);let m=0;while(x.cmp(2)>0){x=x.div(2);m++;}while(x.cmp(1)<0){x=x.mul(2);m--;}return plus(reducedLog(x),scale(m,ln2));}
const s0=minus(scale(q(1,2),ln2),scale(q(1,4),ln(3)));
const s1=plus(scale(q(1,2),ln2),scale(q(1,4),ln(3)));
const L=q(11,4),U=q(15,4),R=q(2).sub(recip(L)).sub(recip(U));
const K=q(1).sub(recip(L)).div(R),Qloss=K.mul(q(2,3));
function integrate(forms,l,h){l=q(l);h=q(h);if(l.cmp(h)===0)return i(0);const pts=[l,h];for(let j=0;j<forms.length;j++)for(let k=0;k<j;k++){const [a,b]=forms[j],[c,d]=forms[k];if(a.cmp(c)!==0){let p=d.sub(b).div(a.sub(c));if(p.cmp(l)>0&&p.cmp(h)<0)pts.push(p);}}
pts.sort((x,y)=>x.cmp(y));let z=i(0);for(let k=1;k<pts.length;k++){const l=pts[k-1],h=pts[k];if(l.cmp(h)===0)continue;const m=l.add(h).div(2);let [a,b]=forms.reduce(([a,b],[c,d])=>a.mul(m).add(b).cmp(c.mul(m).add(d))<=0?[a,b]:[c,d]);z=plus(z,plus(scale(a,ln(h.div(l))),i(b.mul(recip(l).sub(recip(h))))));}return z;}
function gain(w,c,d,S,p=0,band=null,f=1){w=q(w);c=q(c);d=q(d);f=q(f);
 const F1=[[w.div(2),q(0)],[w.div(-2),c]],F2=[[w,q(0)],[q(0),d],[w.neg(),c.mul(2)]];let g=minus(plus(integrate(F2,1,L),integrate(F1,L,U)),scale(w,S));
 if(band){const [a,b]=band;const J=[[w.div(2),c.div(p)],[w.div(2),d.add(f.div(p))],[w.mul(q(3,2)),f.mul(2).div(p)],[w.div(-2),d.add(c.add(f).div(p))]];g=plus(g,minus(integrate(J,a,b),plus(integrate(F2,a,b),integrate(F1,a.mul(p),b.mul(p)))));}
return scale(recip(R),g);}
const B2=[q(11,8),q(11,6)],B3=[q(1),q(5,4)];
const g0=gain(q(59,25),q(9,2),q(7,2),s0);
const g1=gain(q(121,100),q(7,2),q(5,2),s1);
const g2=gain(q(136,25),10,8,s0,2,B2);
const g3=plus(gain(q(38,25),3,2,s0,3,B3),i(q(1,2)));
const slope2=gain(q(1,4),q(1,2),q(1,2),s0,2,B2,0), slope3=gain(q(1,4),q(1,2),q(1,2),s0,3,B3,0);
const F=x=>x.cmp(0)===0?i(0):scale(x,ln(x));
const intervals=[[q(4,15),q(4,11),1],[q(4,11),q(1),2]];
const gamma0=i(q(241509272,100000000),q(241509275,100000000));
let CP=i(0),DP=i(0),finite=i(0),terms={};
for(const [l,h,b] of intervals)CP=plus(CP,scale(q(b*b,2),minus(minus(minus(F(h),F(l)),F(h.sub(l))),scale(h.sub(l),gamma0))));
{const [l,h,b]=intervals[0],[j,k,a]=intervals[1];CP=minus(CP,scale(q(b*a,2),plus(minus(minus(F(k.sub(l)),F(j.sub(l))),F(k.sub(h))),F(j.sub(h)))));}
for(const [l,h,b] of intervals)for(const [j,k,a] of intervals)DP=plus(DP,scale(q(b*a,4),plus(minus(minus(F(h.add(k)),F(h.add(j))),F(l.add(k))),F(l.add(j)))));
for(const p of [2,3]){let ps=q(0);for(let j=1;q(p**j).cmp(U)<0;j++)for(let k=0;k<j;k++)for(const [l,h,b] of intervals)for(const [l2,h2,a] of intervals){const lo=max(q(1,p),l.mul(p**k),l2.mul(p**j)),hi=min(1,h.mul(p**k),h2.mul(p**j));if(hi.cmp(lo)>0)ps=ps.add(hi.sub(lo).mul(q(a*b,p**j)));}terms[p]=ps.n.toString()+'/'+ps.d.toString();finite=plus(finite,scale(ps,ln(p)));}
const fee=scale(recip(R.mul(2)),plus(plus(CP,DP),finite));
const delta=q(153,1000).add(q(602,10000)).sub(q(1,6)).sub(Qloss.div(7));
const p3A=K.div(2).sub(q(1,15).div(R));
const upper=minus(plus(i(q(2351,10000).sub(q(3742,10000)).add(q(153,1000).div(3124))),scale(q(434,1000),ln(3))),scale(q(38,100),ln2));
const verify=(x,lo,hi)=>{if(x[0].cmp(lo)<=0||x[1].cmp(hi)>=0)throw Error(x.map(y=>y.num())+' not in '+lo.num()+','+hi.num());};
verify(g0,q(13779,10000),q(13780,10000));
verify(g1,q(4215,10000),q(4217,10000));
verify(g2,q(31377,10000),q(31378,10000));
verify(g3,q(13427,10000),q(13428,10000));
verify(slope2,q(1619,10000),q(1620,10000));
verify(slope3,q(1619,10000),q(1620,10000));
verify(fee,q(-3743,10000),q(-3742,10000));
verify(upper,q(743,10000),q(744,10000));
if(delta.mul(33).cmp(upper[1])<=0||p3A.cmp(q(184,1000))>=0)throw Error('cutoff failed');
if(ln(q(8,5))[1].cmp(q(4702,10000))>=0)throw Error('arch small');
const details={R:R.num(),K:K.num(),Q:Qloss.num(),p3A:p3A.num(),delta:delta.num(),terms,fee:fee.map(a=>a.num()),upper:upper.map(a=>a.num()),gains:[g0,g1,g2,g3,slope2,slope3].map(x=>x.map(y=>y.num()))};
const hits=[];let ntr=0,ncheck=0;
for(let m=2;m*m+1<128;m++)for(let n=1;n<m;n++){
 if((m+n)%2===0||gcd(BigInt(m),BigInt(n))!==1n||m*m+n*n>=128)continue;
 ntr++;
 const a=BigInt(m*m-n*n),b=BigInt(2*m*n),c=BigInt(m*m+n*n);
 for(let z=1;z<=23;z++)for(let x=1;x<2*z;x++)for(let y=1;y<2*z;y++){
  ncheck++;
  if(a**BigInt(x)+b**BigInt(y)===c**BigInt(z))hits.push([m,n,x,y,z]);
 }
}
if(hits.length!==ntr||hits.some(([m,n,x,y,z])=>x!==2||y!==2||z!==2))throw Error('unexpected hit');
console.log("Rational interval checks passed.");
console.log(JSON.stringify(details, null, 2));
console.log(ntr + " primitive triples, " + ncheck
  + " exact power comparisons; " + hits.length + " standard solutions only.");
