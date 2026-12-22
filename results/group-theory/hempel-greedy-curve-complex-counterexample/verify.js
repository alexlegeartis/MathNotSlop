function make(n,p,sign){let t=new Int16Array(4*n),r=new Int16Array(4*n);for(let i=0;i<n;i++){let j=(i+1)%n;t[4*i]=4*j+2;t[4*j+2]=4*i;let v=p[i],w=p[j];t[4*v+1]=4*w+3;t[4*w+3]=4*v+1;for(let a=0;a<4;a++)r[i*4+a]=4*i+((a+(sign>>i&1?3:1))%4);}
let polys=[],f=new Int16Array(4*n),pos=new Int16Array(4*n);f.fill(-1);for(let d=0;d<4*n;d++)if(f[d]<0){let a=[],j=d;do{pos[j]=a.length;f[j]=polys.length;a.push(j);j=r[t[j]];}while(j!=d);if(a.length<4)return null;polys.push(a);}if(polys.length!=n-2)return null;return {n,p,sign,t,f,pos,polys};}
function cycles(S,dir){let {polys,t,f}=S, out=[],m=polys.length;let by=polys.map(P=>P.filter(d=>(d&1)==dir));for(let i=0;i<m;i++)for(let d of by[i]){let j=f[t[d]], seen=1<<i;if(j<i)continue;if(j==i){if(d<t[d])out.push([[i,d,t[d]]]);continue;}
function rec(cur,inc,steps,vis){for(let e of by[cur]){if(e==inc)continue;let k=f[t[e]];if(k==i){if(d<t[e])out.push([...steps,[cur,inc,e],[i,t[e],d]]);}else if(k>i&&!(vis>>>k&1))rec(k,t[e],[...steps,[cur,inc,e]],vis|1<<k);}}
rec(j,t[d],[],seen|1<<j);
}return out;}
function fills(S,b){let {polys,t,pos,f,n}=S,m=polys.length,ds=Array.from({length:2*m},(_,i)=>i),side=new Int16Array(4*n),num=m;for(let q of polys)for(let d of q)side[d]=f[d];for(let [i,d,e] of b){let ix=pos[d],iy=pos[e];if(ix>iy)[ix,iy]=[iy,ix];for(let j=ix+1;j<iy;j++)side[polys[i][j]]=num;num++;}
function root(i){while(ds[i]!=i)i=ds[i];return i;}
for(let k=0;k<4*n;k+=4){let a=root(side[k]),z=root(side[t[k]]);if(a==z)return false;ds[a]=z;}
return true;}

function forms(n,p,sign){let t=new Int16Array(4*n),r=new Int16Array(4*n);for(let i=0;i<n;i++){let j=(i+1)%n;t[4*i]=4*j+2;t[4*j+2]=4*i;let v=p[i],w=p[j];t[4*v+1]=4*w+3;t[4*w+3]=4*v+1;for(let a=0;a<4;a++)r[i*4+a]=4*i+((a+(sign>>i&1?3:1))%4);}let seen=new Uint8Array(4*n),F=0;for(let d=0;d<4*n;d++)if(!seen[d]){F++;let j=d;do{seen[j]=1;j=r[t[j]];}while(j!=d);}return F;}
function bform(S,b){let w=new Map(),sg=0;for(let j=0;j<b.length;j++){let [f,i,e]=b[j],k=e%4==1?e:S.t[e];w.set(k,j);if(e%4==1)sg|=1<<j;}let p=S.p.flatMap(i=>w.has(i*4+1)?[w.get(i*4+1)]:[]);return make(b.length,p,sg);}

function core(S,dir){let {polys,t,f}=S, out=[];let by=polys.map(P=>P.filter(d=>(d&1)==dir));for(let i=0;i<by.length;i++)if(by[i].length!=2)for(let d of by[i]){let j=f[t[d]],a=[d];while(by[j].length==2){let e=by[j].find(x=>x!=t[a.at(-1)]);a.push(e);j=f[t[e]];}if(d<t[a.at(-1)])out.push([i,j,a]);}return out;}
function comps(S,b){let {polys,t,pos,f,n}=S,m=polys.length,ds=Array.from({length:2*m},(_,i)=>i),side=new Int16Array(4*n),num=m;for(let q of polys)for(let d of q)side[d]=f[d];for(let [i,d,e] of b){let ix=pos[d],iy=pos[e];if(ix>iy)[ix,iy]=[iy,ix];for(let j=ix+1;j<iy;j++)side[polys[i][j]]=num;num++;}function root(i){while(ds[i]!=i)i=ds[i];return i;}let E=[];for(let k=0;k<4*n;k+=4){let a=side[k],z=side[t[k]];E.push([a,z]);ds[root(a)]=root(z);}let c={};for(let k=0;k<num;k++)(c[root(k)]??=[0,0])[0]++;for(let [u,v] of E)(c[root(u)]??=[0,0])[1]++;return Object.values(c).sort((x,y)=>x[0]-y[0]||x[1]-y[1]);}
const data = {"gs":[{"n":25,"p":[0,5,10,3,8,1,6,11,4,9,2,7,12,20,15,23,18,13,21,16,24,19,14,22,17],"sign":0,"faceLengths":[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,8,8],"lens":[10,11,12,13,14,15],"targetLen":10,"fills":true,"m":[{"x":[[4,33,11],[6,37,15],[8,41,19],[2,45,83],[13,49,87],[15,53,91],[17,57,95],[19,61,99],[3,65,3],[0,69,7]],"fills":true}]},{"n":10,"p":[1,9,2,0,3,6,4,7,5,8],"sign":0,"faceLengths":[4,4,4,4,4,4,8,8],"lens":[4,5,5,5,5,6],"targetLen":4,"fills":true,"m":[{"x":[[3,3,5],[1,39,19],[6,25,23],[0,29,9]],"fills":true}]},{"n":4,"p":[0,3,1,2],"sign":9,"faceLengths":[8,8],"lens":[1,1,2],"targetLen":1,"fills":false,"m":[{"x":[[0,1,15]],"fills":false},{"x":[[1,5,11]],"fills":false}]}],"C":[[4,33,11],[6,37,15],[8,41,19],[2,45,97],[22,79,93],[21,75,89],[20,71,85],[18,67,81],[16,63,77],[14,59,73],[0,55,7]],"D":[[1,6,20],[11,26,40],[8,46,12],[9,18,32],[4,38,4],[5,10,24],[12,30,44],[2,50,76],[16,82,56],[17,62,88],[21,94,68],[0,74,0]],"CD":{"n":4,"pd":[1,0,3,2],"sg":12,"boundaryComponents":4,"chi":2,"nonfill":true}};

function eq(a,b){if(JSON.stringify(a)!==JSON.stringify(b))throw Error(JSON.stringify({a,b}));}
function validate(S,B,q){
  eq(new Set(B.map(x=>x[0])).size,B.length);
  B.forEach(([f,i,o],j)=>{
    eq([S.f[i],S.f[o],i&1,o&1],[f,f,q,q]);
    if(i===o)throw Error('repeated dart');
    eq(S.t[o],B[(j+1)%B.length][1]);
  });
}
let S=make(25,data.gs[0].p,0), init=S;
const parts=[[[3,2],[3,2],[3,2],[4,3],[4,3],[4,3],[6,5],[6,5]],[[6,5],[6,5]],[[3,4]]];
const lengths=[[4,6,7,8],[2,2,3,3],[1,1,1,1]], sort=x=>x.sort((a,b)=>a-b);
for (const [j,g] of data.gs.entries()) {
  eq([S.n,S.p,S.sign],[g.n,g.p,g.sign]);
  eq(sort(S.polys.map(x=>x.length)),g.faceLengths);
  eq(sort(core(S,1).map(x=>x[2].length)),lengths[j]);
  const all=cycles(S,1);
  eq(sort(all.map(x=>x.length)),g.lens);
  const minima=all.filter(x=>x.length===g.targetLen);
  eq(minima,g.m.map(x=>x.x));
  for (const B of minima){validate(S,B,1);eq(fills(S,B),g.fills);eq(comps(S,B),parts[j]);}
  if(j<2)S=bform(S,minima[0]);
}
const {C,D,CD}=data;
validate(init,C,1);validate(init,D,0);
const onD=new Map(D.map(x=>[x[0],x])), hits=new Map();
let n=0, mask=0;
for(const [f,i,o] of C) if(onD.has(f)) {
  const [,u,v]=onD.get(f), m=init.polys[f].length, p=init.pos;
  const inside=x=>(p[x]-p[o]+m)%m < (p[i]-p[o]+m)%m;
  if(inside(u)!==inside(v)){hits.set(f,n);if(inside(v))mask|=1<<n;n++;}
}
const pd=D.flatMap(([f])=>hits.has(f)?[hits.get(f)]:[]);
eq([...hits.keys()],[4,8,21,16]);eq([n,pd,mask],[CD.n,CD.pd,CD.sg]);
eq(forms(n,pd,mask),4);
console.log('PASS: both greedy choices give length five; the competitor gives length at most four.');
