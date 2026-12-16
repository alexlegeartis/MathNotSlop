const p=65537;
const pc=x=>x?1+pc(x&(x-1)):0;
const mod=x=>((x%p)+p)%p;
const pow=(a,m)=>{let x=1;while(m){if(m&1)x=x*a%p;a=a*a%p;m>>=1;}return x};
const choose=(n,k)=>{if(k<0||n<k)return [];if(k===0)return [[]];let a=[];for(let i=k-1;i<n;i++)for(let z of choose(i,k-1))a.push([...z,i]);return a};
const vec=(n,d,rep)=>{let z=101+rep*367;return Array.from({length:n},()=>Array.from({length:d},()=>{z=(Math.imul(z,1664525)+1013904223)>>>0;return z%p}));};
const det=(a,b,c,i,j,k)=>mod(a[i]*mod(b[j]*c[k]-b[k]*c[j])-a[j]*mod(b[i]*c[k]-b[k]*c[i])+a[k]*mod(b[i]*c[j]-b[j]*c[i]));
const dir=choose(5,3);
const use=[0,1,2].map(i=>{
 let V=vec(10,5,i),M=new Map();
 for(let [a,b,c] of choose(10,3)){
  M.set((1<<a)|(1<<b)|(1<<c),dir.map(([i,j,k])=>det(V[a],V[b],V[c],i,j,k)));
 }
 return M;
});
const rank=(M)=>{M=M.map(x=>[...x]);const m=M.length,n=m?M[0].length:0;let r=0;for(let i=0;i<n;i++){let k=r;while(k<m&&M[k][i]===0)k++;if(k===m)continue;[M[k],M[r]]=[M[r],M[k]];let v=pow(M[r][i],p-2);for(let t=r+1;t<m;t++){let w=M[t][i]*v%p;if(w)for(let j=i;j<n;j++)M[t][j]=mod(M[t][j]-w*M[r][j]);}r++;}return r;};
for(let m=4;m<=6;m++){
 let rem=Array(m).fill(3),col=[],a=0,b=0,bb=[];
 const go=(i,last)=>{
  if(i===m){
   const E=Array.from({length:m},(_,r)=>col.reduce((t,c,j)=>t|((c>>r&1)<<j),0));
   if(new Set(E).size!==m)return;
   if(m===6&&E.reduce((x,y)=>x&y))return;
   a++;
   for(let M of use)if(rank(E.map(e=>M.get(e)))===m)return;
   b++;if(bb.length<20)bb.push(E);
   return;
  }
  if(rem[i]===0){go(i+1,0);return;}
  for(let t=Math.max(last,1<<i);t<1<<m;t++){
   if((t&((1<<(i+1))-1))!==(1<<i)||pc(t)<2||col.some(q=>pc(q&t)>3))continue;
   let S=rem.map((_,j)=>j).filter(j=>t>>j&1);if(S.some(j=>!rem[j]))continue;
   col.push(t);for(let j of S)rem[j]--;
   go(i,t);
   col.pop();for(let j of S)rem[j]++;
  }
 };
 go(0,0);if(a!==[27,1194,82010][m-4]||b)throw Error(JSON.stringify({m,a,b,bb}));console.log({m,a,b});
}
