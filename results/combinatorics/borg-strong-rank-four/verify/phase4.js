const J=s=>s===0?0:s<3?3:s+(s%3!==0);
let bad=0;
for(const [t,e] of [[3,2],[4,1]])for(let m=4;m<=8;m++)
 for(const U of [3,5,6,7])if(U<m)for(let g=0;g<=4;g++)
  for(let a=1;a<=U;a++)for(let b=1;b<=a;b++)for(let k=0;k<=1;k++)
   for(let beta=0;beta<=14;beta++){
    if(3*a-g>2*U||3*b-g>2*U||J(m)>=b+t)continue;
    if(U<6&&(k!==1||a!==b||g<a||a!==(U===3?3:4)))continue;
    if(k===0&&(3*a>2*U||3*b>2*U))continue;
    if(a+b+g-t>=beta+e||J(m)+J(Math.max(0,beta-1))>=a+b+k+t-1)continue;
    bad++;
   }
if(bad!==0)throw Error(String(bad));
