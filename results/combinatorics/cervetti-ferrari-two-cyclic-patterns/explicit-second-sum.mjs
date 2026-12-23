function masks(n,k){let r=[];function go(w,s,ones){if(s===n){if(ones===k)r.push(w);return}if(ones<k)go(w+(2**s),s+1,ones+1);if(ones+n-s-1>=k)go(w,s+1,ones)}go(0,0,0);return r}
function prof(d){if(!d)return [[[],1n]];let r=[];function go(i,p){if(i>d){let k=1n;for(let j=0;j<d-1;j++)if(p[j]===p[j+1])k*=BigInt(j+1+1-p[j]);r.push([p.slice(),k]);return}for(let a=p.at(-1)||1;a<=i;a++){p.push(a);go(i+1,p);p.pop()}}go(1,[]);return r}
function calc(n){let out=1n;for(let k=1;k<=n;k++)out*=BigInt(k);let profiles=Array.from({length:n+1},(_,i)=>prof(i));function parts(m,s){let a=[],b=[];for(let i=0;i<s;i++)((m&(2**i))?a:b).push(i);return [a,b]}
for(let u=1;u<n;u++)for(let v=1;u+v<=n;v++){let w=n-u-v;
for(let lm of masks(u+w,u)){let [L1,L2]=parts(lm,u+w);
for(let mm of masks(u+v,u)){if(!(mm&1)||(mm&(2**(u+v-1))))continue;let [B,C]=parts(mm,u+v);
for(let rm of masks(v+w,v)){let [D,D2]=parts(rm,v+w);
for(let [p,pu] of profiles[u])for(let [q,qv] of profiles[v]){let z=pu*qv;for(let a=0;a<w;a++){let i=L1.findIndex(e=>e>L2[a]);let m=i<0?Infinity:B[p[i]-1];let j=C.findIndex(e=>e>m),r=j<0?Infinity:D[q[j]-1];let c=D2.filter(e=>e<r).length;z*=BigInt(Math.max(0,c-a))}out+=z}
}}}}return out}

const n=Number(process.argv[2]??8); console.log(calc(n).toString());
