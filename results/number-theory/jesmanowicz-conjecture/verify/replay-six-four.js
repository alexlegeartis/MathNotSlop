console.log((()=>{
const maxC=1500000, spf=new Uint32Array(maxC);
for(let i=2;i*i<maxC;i++) if(spf[i]===0)
 for(let j=i*i;j<maxC;j+=i) if(!spf[j])spf[j]=i;
function primePowers(a){let r=[];while(a>1){const p=spf[a]||a;let q=1;
 do{q*=p;a/=p;}while(a%p===0);r.push(q);}return r;}
const g=(a,b)=>{while(b){[a,b]=[b,a%b];}return a};
let pairs=0, orientations=0, splits=0, found=[];
for(let u=2;u*u+1<maxC;u++)for(let v=1;v<u&&u*u+v*v<maxC;v++){
 if((u-v)%2!==1||g(u,v)!==1)continue;
 const c=u*u+v*v,c6=BigInt(c)**6n; pairs++;
 const e=2*u*v,o=u*u-v*v;
 for(const [a,b] of [[e,o],[o,e]]){
  orientations++;const a7=BigInt(a)**7n;
  const ds=[1];for(const q of primePowers(b)){let k=ds.length;for(let j=0;j<k;j++)ds.push(q*ds[j]);}
  for(let j=1;j<ds.length;j++){let w=ds[j];splits++;const w2=BigInt(w)**2n;
   if(a7*w2<c6&&a7*w2+BigInt(b/w)**4n===c6)found.push([u,v,a,b,c,w,b/w]);
  }
 }
}
return {pairs,orientations,splits,found};
})());
