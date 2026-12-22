console.log((()=>{
const A=(x,y)=>[x[0]+y[0],x[1]+y[1]],M=(x,y)=>[x[0]*y[0]+x[1]*y[1],x[0]*y[1]+x[1]*y[0]+x[1]*y[1]],N=x=>x.map(z=>-z), S=(x,y)=>A(x,N(y)),Z=x=>x[0]===0&&x[1]===0;
const sign=x=>{let a=2*x[0]+x[1],b=x[1];if(a===0)return Math.sign(b);if(b===0||Math.sign(a)===Math.sign(b))return Math.sign(a);return (a*a>5*b*b)?Math.sign(a):Math.sign(b);};
const dot=(x,y)=>x.reduce((t,z,j)=>A(t,M(z,y[j])),[0,0]),cross=(x,y)=>x.map((_,j)=>S(M(x[(j+1)%3],y[(j+2)%3]),M(x[(j+2)%3],y[(j+1)%3])));
const O=[0,0],I=[1,0],F=[0,1],U=[-1,1],V=[1,1],i=N(I),f=N(F),u=N(U),v=N(V);
const P=[
[O,I,O],[O,F,I],[i,V,O],[i,F,U],[f,I,O],[i,I,I],[f,U,I],
[i,O,F],[f,u,I],[i,i,I],[i,f,U],[O,f,I],[U,i,F],[I,i,I],
[I,O,F],[F,u,I],[V,O,I],[F,U,I],[F,I,O],[I,F,U],[I,V,O],
];
const B=[[-1,0],[4,0],[11,0]],Q=[[3,0],[5,0],[11,0]];
const roots=[[I,O,O],[O,I,O],[O,O,I]];
for(const R of [[I,F,U],[F,U,I],[U,I,F]])for(const s of [-1,1])for(const t of [-1,1])roots.push([R[0],R[1].map(x=>s*x),R[2].map(x=>t*x)]);
const ico=[];
for(const Y of [[O,F,I],[F,I,O],[I,O,F]])for(const a of [-1,1])for(const b of [-1,1]) {
 let j=0;ico.push(Y.map(x=>{if(Z(x))return x;const k=j++?b:a;return x.map(t=>t*k);}));
}
const eq=(x,y)=>x.every((z,j)=>Z(S(z,y[j])));
for(const r of roots)for(const w of ico){
 const n2=dot(r,r)[0], letRep=dot(r,w), K=2/n2;
 const im=w.map((x,j)=>S(x,M(r[j],letRep).map(z=>K*z)));
 if(!ico.some(z=>eq(im,z)))throw Error('not icosahedral reflection');
}
const permutations=roots.map(r=>ico.map(w=>{
 const n2=dot(r,r)[0], letRep=dot(r,w), K=2/n2;
 const im=w.map((x,j)=>S(x,M(r[j],letRep).map(z=>K*z)));
 return ico.findIndex(z=>eq(im,z));
}));
const elems=[ico.map((_,i)=>i)],seen=new Set([elems[0].join(',')]);
for(let k=0;k<elems.length;k++)for(const g of [0,2,7]) {
 const r=elems[k].map(i=>permutations[g][i]),key=r.join(',');
 if(!seen.has(key)){seen.add(key);elems.push(r);}
}
if(elems.length!==120||!permutations.every(p=>seen.has(p.join(','))))throw Error('wrong H3 orbit');
const rp=P.map(p=>dot(p,B));const D=P.map((p,j)=>dot(Q,cross(p,P[(j+1)%P.length])));
const neg=rp.concat(D).filter(x=>sign(x)<=0);if(neg.length)throw Error('sign:'+JSON.stringify(neg));
const W=[I,O,O],sr=P.map(p=>S(M(dot(B,Q),dot(W,p)),M(dot(W,Q),dot(B,p))));
const s=sr.map(sign),turns=s.filter((x,j)=>x!==s[(j+1)%s.length]).length;
if(s.includes(0)||turns!==2)throw Error('radial:'+s.join());
const side=P.map((p,j)=>roots.flatMap((r,k)=>Z(dot(p,r))&&Z(dot(P[(j+1)%P.length],r))?[k]:[]));
if(side.some((L,j)=>L.length!==1||L[0]===side[(j+1)%side.length][0]))throw Error('side');
const links=P.map(p=>roots.filter(r=>Z(dot(p,r))).length);
if(links.some(m=>![2,3,5].includes(m)))throw Error('link count');
const gens=[0,2,7];if(gens.some(i=>!side.some(L=>L[0]===i)))throw Error('generators missing');
return {group:elems.length,radius:rp,orient:D,halfSigns:s,side:side.flat(),pencilOrders:links,qPlane:dot(Q,B),turns};
})());
