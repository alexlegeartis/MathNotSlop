// Optional independent validation of Table (7), not needed for the proof.
const H=[0,7,5,3,1,8], D=[6,4,2], L=H.map((v,i)=>[v,H[(i+1)%6]]);
const negativeBCD=["012","234","456","678"];
const witnesses=[
 [[2,3,4,"a"],[5,4,6,"b"]],[[3,2,4,"b"],[3,2,4,"b"]],
 [[3,2,4,"b"],[3,2,4,"b"]],[[6,4,5,"a"],"456"],
 ["456","234"],["234",[2,3,4,"a"]],
];
function negative(positive,parallel) {
 const out=[];
 for(let i=0;i<3;i++){
  const j=(i+1)%3;
  const v=H.find(x=>x%3===i&&!positive.some(e=>e[1]===x));
  const w=H.find(x=>x%3===j&&!positive.some(e=>e[0]===x));
  if(parallel.has(i))out.push([w,v],[D[j],D[i]]);
  else out.push([w,D[i]],[D[j],v]);
 }
 return out;
}
for(let s=0;s<6;s++)for(let t=1;t<=2;t++){
 const positive=[0,1,2].map(k=>L[(s+k)%6]), other=L.filter(e=>!positive.includes(e));
 const apex=H[(s+t)%6], color=apex%3;
 const A=negative(positive,new Set([color,(color+2)%3]));
 const B=negative(other,new Set());
 const row=witnesses[s][t-1];
 if(typeof row==="string"){
  const forced=[H.find(x=>x!==apex&&x%3===color),...D.filter((_,i)=>i!==color)].sort((x,y)=>x-y).join("");
  if(forced!==row||!negativeBCD.includes(row))throw Error("invalid repeated-triple entry");
 }else{
  const [v,x,y,owner]=row,E=owner==="a"?A:B;
  if(!negativeBCD.includes([v,x,y].sort((a,b)=>a-b).join(""))||
   ![x,y].every(w=>E.some(e=>e.includes(v)&&e.includes(w))))throw Error("invalid short-link entry");
 }
}
console.log("All 12 Table (7) witnesses checked.");
