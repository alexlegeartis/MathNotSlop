const pc=x=>{let n=0;while(x){x&=x-1;n++}return n};
const E=[];for(let v=0;v<8;v++)for(let q=0;q<3;q++){const u=v^(1<<q);if(v<u)E.push([v,u])}
const Hs=[];for(let h=0;h<256;h++)if(!Array.from({length:4},(_,v)=>(h>>v&1)&&(h>>(7^v)&1)).some(Boolean))Hs.push(h);
const peel=(H,occ,D)=>{let q;do{q=-1;for(let v=0;v<8;v++)if(H>>v&1){let n=0;for(let i=0;i<12;i++)if(!(occ>>i&1)){const[a,b]=E[i];if((a===v&&!(H>>b&1))||(b===v&&!(H>>a&1)))n++}
if(n>=((D>>v&1)?2:1)){q=v;break}}
if(q>=0)H^=1<<q}while(q>=0);return H}
const fixed=h=>Array.from({length:3},(_,b)=>b).filter(b=>{let s=0;for(let v=0;v<8;v++)if(h>>v&1)s|=1<<(v>>b&1);return s===1||s===2})
let a=0,ab=0,b=0,bb=0;
for(const h of Hs){
for(let d=h;d;d=(d-1)&h){a++;const p=peel(h,0,d);if(p){ab++;if(p!==h||d!==h||pc(h)!==4||fixed(h).length!==1)throw["case3",h,d,p]}}
for(let occ=0;occ<4096;occ++){
 if(Array.from({length:8},(_,v)=>v).some(v=>(h>>v&1)&&E.reduce((n,[s,t],i)=>n+((occ>>i&1)&&[s,t].includes(v)?1:0),0)>1))continue;
 b++;const p=peel(h,occ,0);if(p){bb++;if(p!==h||pc(h)!==4||fixed(h).length!==1)throw["case2shape",h,occ,p];for(let i=0;i<12;i++){const[u,v]=E[i];const uu=h>>u&1,vv=h>>v&1;if(uu!==vv&&!(occ>>i&1))throw["case2exit",h,occ,p];if(uu&&vv&&(occ>>i&1))throw["case2inner",h,occ,p]}}
}}
if (Hs.length!==81 || a!==544 || ab!==6 || b!==77888 || bb!==96) throw 'bad totals';
