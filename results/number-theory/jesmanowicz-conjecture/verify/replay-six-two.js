console.log((()=>{const limit=60000;
const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
let euclid=0, pairs=0, orientation=0,tested=0;const found=[];
for(let u=2;u*u+1<limit;u++)for(let v=1;v<u&&u*u+v*v<limit;v++){
 if((u-v)%2!==1||gcd(u,v)!==1)continue;
 euclid++;const c=u*u+v*v, c6=BigInt(c)**6n;const e=2*u*v,o=u*u-v*v;
 for(const [a,b] of [[e,o],[o,e]]){ orientation++; const a7=BigInt(a)**7n; for(let w=2;w*w<=b;w++){
   if(b%(w*w))continue;pairs++;const b2=b/(w*w);if(gcd(w,b2)!==1)continue;
   tested++;if(a7*BigInt(w)+BigInt(b2)**2n===c6)found.push([u,v,a,b,c,w,b2]);
 }}
}return {euclid,orientation,squareDivisors:pairs,tested,found};
})());
