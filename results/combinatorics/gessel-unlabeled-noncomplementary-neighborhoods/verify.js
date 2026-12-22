
function* parts(n,i=0,b=[],r=[],signed=true){if(i===n){yield [b.map(x=>x.slice()),r.slice()];return;} for(let q of b.slice()){q.push(i);for(let t=0;t<(signed?2:1);t++){r[i]=t;yield*parts(n,i+1,b,r,signed);}q.pop();}r[i]=0;b.push([i]);yield*parts(n,i+1,b,r,signed);b.pop();}
function quo(p,e,b,r){let q=[],f=[],idx=[];b.forEach((B,j)=>B.forEach(i=>idx[i]=j));for(let B of b){let i=B[0],j=idx[p[i]],v=e[i]^r[p[i]];if(!B.every(s=>idx[p[s]]===j&&(e[s]^r[s]^r[p[s]])===v))return null;q.push(j);f.push(v);}return[q,f];}
function key(p,e){let s=new Set(),c=[];for(let i=0;i<p.length;i++)if(!s.has(i)){let k=i,d=0,b=0;do{s.add(k);d++;b^=e[k];k=p[k];}while(k!==i);c.push(2*d+b);}return c.sort((x,y)=>x-y).join(',');}
function full(p,e){let seen=new Set(),m=0,n=p.length;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){let a=i,b=j,c=0,id=a*n+b;if(seen.has(id))continue;do{seen.add(a*n+b);c^=e[a]^e[b];[a,b]=[Math.min(p[a],p[b]),Math.max(p[a],p[b])];}while(a!==i||b!==j);if(c)return 0n;m++;}return 1n<<BigInt(m);}
let cache=new Map();
function reduced(p,e){let k=key(p,e);if(cache.has(k))return cache.get(k);let f=full(p,e);if(f!==0n)for(let [b,r] of parts(p.length))if(b.length!==p.length){let v=quo(p,e,b,r);if(v)f-=reduced(...v);}cache.set(k,f);return f;}
function noncomp(p){let e=p.map(()=>0),f=0n;for(let [b,r] of parts(p.length,0,[],[],false)){let v=quo(p,e,b,r);if(v)f+=reduced(...v);}return f;}
function* ip(n,a=1,s=[]){if(!n){yield s.slice();return;}for(let j=a;j<=n;j++){s.push(j);yield*ip(n-j,j,s);s.pop();}}
let fact=(n)=>{let r=1n;for(let j=2;j<=n;j++)r*=BigInt(j);return r;};
function ans(n){let out=0n,fn=fact(n);for(let c of ip(n)){let p=[],z=1n,ct={};for(let d of c){let j=p.length;for(let k=0;k<d;k++)p.push(j+(k+1)%d);ct[d]=(ct[d]||0)+1;z*=BigInt(d)*BigInt(ct[d]);}out+=(fn/z)*noncomp(p);}if(out%fn)throw Error(n);return String(out/fn);}
const got=Array.from({length:10},(_,n)=>ans(n)).join(', ');
if(got!=='1, 1, 1, 3, 7, 24, 108, 788, 9930, 237561')throw Error(got);
console.log(got);