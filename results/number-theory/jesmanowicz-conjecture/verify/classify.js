"use strict";
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
const expected={4:[[5,1],[5,2],[5,3]],5:[[6,1],[6,2],[7,1],[7,2]],6:[[7,1],[7,2],[7,3],[7,4]],7:[[8,1],[8,2],[8,3],[9,1],[9,2],[10,1],[10,2],[11,1],[11,2]],8:[[9,1],[9,2],[9,4],[11,1],[11,2],[13,1],[13,2]]};
const cases={};
for(let t=4;t<=8;t++){
 cases[t]=[];
 for(let r=t+1;r<=2*t-3;r++)for(let s=1;s<t;s++){
  const e=gcd(r,t);
  if(e>1&&s*e<=t*(e-1))continue;
  const k=s/gcd(s,t);
  if(s>=3&&k*(r-t)>=3&&(s!==3||k*(r-t)!==3||r%3===0))continue;
  cases[t].push([r,s]);
 }
}
if(JSON.stringify(cases)!==JSON.stringify(expected))throw Error("signature table mismatch");
console.log(cases);
