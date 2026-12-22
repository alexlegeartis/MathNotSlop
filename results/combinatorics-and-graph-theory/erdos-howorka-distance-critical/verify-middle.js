
const Q=1000000n,S=1n<<96n;
const cd=(n,d)=>(n+d-1n)/d;
function en(n,d){
 const N=128n;if(n>=130n*d){let f=n/d;return [0n,f>=96n?1n:cd(S,1n<<f)];}
 let lo=S,hi=S,L=S,U=S;
 for(let k=1n;k<=N;k++){lo=lo*n/(d*k);hi=cd(hi*n,d*k);L+=lo;U+=hi;}
 const nxt=cd(hi*n,d*(N+1n));U+=cd(nxt*d*(N+2n),d*(N+2n)-n);
 return [S*S/U,cd(S*S,L)];
}
function exactProof(i,v){
 let q=BigInt(v),r=BigInt(i);
 if(q<=Q||q*r<=1000n*Q)return [true,0];
 const d=96n*2000n**3n*8n*r, num=1000n*d/r+r*d/8000n-((5n*r**3n*d)/(96n*2000n**3n));
 if(3n*r*r<=2000n**2n && q*d<=Q*num)return [true,-1];
 for(const jj of [1,2,4,6,8,10,12,14,16,18,20,24,32,48,64,96,128]){
  const j=BigInt(jj);
  const a=en(q*j,2n*Q)[1],b=en(r*j,4000n)[0],c=en(500n*j,r)[0];
  const L=(S-cd(a*(2n*Q+q*j),2n*Q))*Q*Q/(q*q);
  const R=S-b*(S+r*j*c/4000n)/S;
  if(L>R)return [true,jj];
 }
 return [false,null];
}

let nodes=0,rejected=0, deepest=0, failed=null, cache=new Map(), types={}, ug=[.5,1,2,3,4,5,6,7,8,9,10,12,16,24,32,48,64];
const eps=2**-49,tiny=2**-1000;
function normal(x,y,z,divide){if (!(x>=0) || !(y>=0) || (divide&&y===0) || !Number.isFinite(z) || (z!==0&&z<tiny) || (z===0&&x!==0&&(divide||y!==0)))throw new Error('normal arithmetic assertion');return z;}
const  dn=x=>x-eps*Math.max(1,Math.abs(x)), up=x=>x+eps*Math.max(1,Math.abs(x)), ad=(x,y)=>dn(x+y), au=(x,y)=>up(x+y), md=(x,y)=>normal(x,y,x*y,false)*(1-eps), mu=(x,y)=>normal(x,y,x*y,false)*(1+eps), dd=(x,y)=>normal(x,y,x/y,true)*(1-eps), du=(x,y)=>normal(x,y,x/y,true)*(1+eps), nn=x=>Math.max(0,x);
function sd(x){if(x<=0)return 0;let z=nn(dn(Math.sqrt(x)));while(mu(z,z)>x&&z>0)z=nn(dn(z));return z;}
function su(x){if(x<=0)return 0;let z=up(Math.sqrt(x));while(md(z,z)<x)z=up(z);return z;}
function p32(x){return md(x,sd(x));}
function lm(r){
 let i=Math.min(2000,Math.ceil(up(r*2000)));if(i<=0)return 1;if(cache.has(i))return cache.get(i).f;
 let u=i/2000,l=Math.max(1,.5/u,u<.5773502691?.5/u+u/4-5*u**3/96:0);
 const ok=x=>ug.every(t=>(1-(1+x*t)*Math.exp(-x*t))/x**2<=1-Math.exp(-u*t)*(1+u*t*Math.exp(-t/(2*u)))+1e-13);
 if(!ok(l)){let b=l+.4;while(!ok(b))b+=.4;for(let j=0;j<20;j++){let v=(l+b)/2;if(ok(v))b=v;else l=v;}}
 let q=Math.floor(l*1e6)-4,pr=exactProof(i,q);
 for(let j=0;j<10&&!pr[0];j++){q-=10;pr=exactProof(i,q);}
 if(!pr[0]){q=1000000;pr=[true,0];}
 const f=Math.max(1,dn(q/1e6));cache.set(i,{q,t:pr[1],f});return f;
}
function minquad(k,d,al,ah){
 d=nn(d);const d4=md(.25,d);
 if(mu(mu(k,ah),ah)<d4)return ad(md(k,ah),dd(d4,ah));
 if(md(md(k,al),al)>mu(.25,d))return ad(md(k,al),dd(d4,al));
 return sd(md(k,d));
}
function mininv(s,k,lo,hi){
 if(lo>hi)return Infinity;k=nn(k);
 if(md(md(s,lo),lo)>k)return ad(md(s,lo),dd(k,lo));
 if(hi!==Infinity&&mu(mu(s,hi),hi)<k)return ad(md(s,hi),dd(k,hi));
 return md(2,sd(md(s,k)));
}
function check(B){
 let [[ml,mh],[zl,zh],[wl,wh],[al,ah],[rl,rh]]=B;
 zh=Math.min(zh,up(up(1-ml)-wl));wh=Math.min(wh,mu(ah,ah),up(up(1-ml)-zl));al=Math.max(al,sd(wl),md(.25,md(ml,ml)));
 if(zh<zl||wh<wl||al>ah)return "impossible";
 let yl=nn(dn(dn(dn(1-mh)-zh)-wh)),yh=nn(up(up(up(1-ml)-zl)-wl)),h=md(rl,sd(zl)),l=lm(rh),Zpow=p32(zl),P=md(Zpow,l);
 for(const t of [0,1/32,1/16,1/8,1/4,3/8,1/2]){
  const Z=dn(1-mh),uu=up(1-ml);
  const dul=md(8,md(Z,md(1+t,1+t))),duu=mu(8,mu(Z,mu(1+t,1+t)));
  const u=Math.max(0,Math.min(1,dn(dd(9,duu)-.5))),v=Math.max(0,Math.min(1,up(du(9,dul)-.5)));
  const G=ad(md(md(1+t,Z),md(u,u)),md(md(sd(Z),nn(dn(1-v))),sd(ad(1,md(2,u))))) ;
  const K=dn(ad(ad(al,md(1-t,h)),G)-1.5);
  const penalty=mu(wh,au(mu(2*t,su(uu)),mu(t*t,ah)));
  if(K>=0&&md(ml,K)>=penalty)return "threshold";
 }
 const X=nn(ad(dn(1-zh),wl)),dl=Math.max(0,dn(yl-wh),dn(wl-yh)),sum=ad(ml,md(2,wl));
 const k1=nn(dn(1-mu(1.25,wh))),k2=nn(dn(dn(1-wh)-mu(.5,yh))),k3=nn(dn(1-wh));
 const X2=md(X,X),A=Math.max(wh<=.79999999999999?ad(minquad(k1,ad(X2,md(dl,dl)),al,ah),md(ml,h)):-Infinity,ad(minquad(k2,ad(X2,md(yl,yl)),al,ah),md(ml,h)),ad(minquad(k3,md(sum,sum),al,ah),md(nn(dn(1-zh)),h)));
 if(ad(A,P)>=1)return "base";
 if(ad(dd(md(.75,md(ml,ml)),mu(4,ah)),p32(nn(dn(1-mu(.5,mh)))))>=1)return "weighted";
 const core=ad(minquad(k2,X2,al,ah),md(ml,h)),p1=md(md(.5,sd(zl)),yl),p2=dd(md(yl,yl),mu(4,ah));
 const K0=ad(md(dn(748/1000),p1),md(dn(150/1000),p2)),U=up(11/10),L=dn(11/10);
 if(l<=U){
  const K1=Math.max(md(dn(850/1000),p1),ad(md(dn(773/1000),p1),md(dn(150/1000),p2)));
  const lower=Math.max(ad(A,P),ad(core,mininv(Zpow,K1,l,U))),upper=Math.max(ad(A,md(Zpow,L)),ad(core,mininv(Zpow,K0,L,Infinity)));
  if(Math.min(lower,upper)>=1)return "residual";
 }else if(ad(core,mininv(Zpow,K0,l,Infinity))>=1)return "residual";
 return null;
}
const wbox=process.argv.includes('--high-w')?[.5,up(49/50)]:[0,.5];
const stack=[{B:[[dn(1/50),.5],[0,up(49/50)],wbox,[0,1],[0,1]],d:0}];
while(stack.length&&nodes<50000000){
 let E=stack.pop(),{B,d}=E;nodes++;deepest=Math.max(deepest,d);
 const c=check(B);if(c){rejected++;types[c]=(types[c]||0)+1;continue;}
 if(d>110){failed=E;break;}
 let dims=B.map(([l,h],i)=>(h-l)*[1.2,2,1.2,1,1][i]);const i=dims.findIndex(x=>x===Math.max(...dims)),[l,h]=B[i],m=(l+h)/2;
 const a=B.slice(),b=B.slice();a[i]=[l,m];b[i]=[m,h];
 stack.push({B:b,d:d+1},{B:a,d:d+1});
}
const out={nodes,rejected,deepest,failed,remaining:stack.length,types,last:stack.at(-1),table:[...cache.entries()]};if(failed||stack.length||nodes!==2*rejected-1) throw new Error(JSON.stringify({...out,table:out.table.length}));
console.log(JSON.stringify({...out,table:out.table.length}));
