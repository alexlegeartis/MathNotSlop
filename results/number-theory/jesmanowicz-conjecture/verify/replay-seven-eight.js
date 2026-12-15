console.log((()=>{let bound=130000; function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function unitary(b){let D=[1],n=b;for(let p=2;p*p<=n;p++)if(n%p===0){let q=1;while(n%p===0){q*=p;n/=p;}D=D.concat(D.map(a=>a*q));}if(n>1)D=D.concat(D.map(a=>a*n));return D.slice(1);}
function root(n,l){if(l===1)return n;let lo=1,hi=n;while(lo<=hi){let md=(lo+hi)>>1;let a=1;for(let k=0;k<l&&a<=n;k++)a*=md;
if(a===n)return md;if(a<n)lo=md+1;else hi=md-1;}return 0;}
let triples=0,smallTriples=0,splits=0,cases=0,muls=0;const solutions=[];
for(let u=2;u*u+1<bound;u++)for(let v=1;v<u;v++){let C=u*u+v*v;if(C>=bound||((u-v)%2===0)||gcd(u,v)>1)continue;triples++;if(C<25000)smallTriples++;
for(const [A,B] of [[2*u*v,u*u-v*v],[u*u-v*v,2*u*v]]){let ds=unitary(B);splits+=ds.length;
const a=BigInt(A), c=BigInt(C);
for(let t=C<128?7:8;t<=8;t++){let ct=c**BigInt(t), ap=a**BigInt(t+1);
for(let s=t===8?4:1;s<=(t===8?4:2);s++){let d=gcd(s,t),l=(t-s)/d,k=s/d;
for(let D of ds){let W=root(D,l);if(!W)continue;let N=BigInt(W)**BigInt(k), B2=BigInt(B/D), T=ct-B2**BigInt(s);cases++;
let Dp=ap*N,M=a*N;for(let r=t+1;r<2*t;r++){if((t===7&&r>=9)||(t===8&&(r===10||(r===9&&C<25000)))) {muls++;if(Dp>T)break;if(Dp===T)solutions.push([u,v,A,B,C,r,t,s,N.toString()]);}Dp*=M;}}}}}}
return{triples,smallTriples,splits,cases,muls,solutions};})());
