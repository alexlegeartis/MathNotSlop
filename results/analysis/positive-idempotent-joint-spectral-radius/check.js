function run(){

const pow=(x,n)=>BigInt(x)**BigInt(n);
const dot=(x,y)=>x.reduce((a,b,i)=>a+b*y[i],0n);
const matvec=(A,v)=>A.map(row=>dot(row,v));
const matmul=(A,B)=>A.map(row=>B[0].map((_,j)=>row.reduce((a,b,i)=>a+b*B[i][j],0n)));
const trace=A=>A.reduce((a,row,i)=>a+row[i],0n);
const asBig=A=>A.map(row=>row.map(BigInt));
const eye=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>BigInt(i===j)));
const outer=(x,y)=>x.map(a=>y.map(b=>a*b));
const sign=n=>n>0n?1:n<0n?-1:0;
function spec3(N){
  const q=pow(4,N);
  return {
   A:asBig([[45,21,30],[21,45,30],[30,30,36]]),ad:96n,
   x:[5n,4n,3n],xd:4n,y:[120n*q-11n,144n*q+13n,120n*q+1n],yd:384n*q,
   formula:n=>{const z=pow(4,n);return [(z-1n)*(z-q),128n*z*z*q]},
   hit:N+1
  };
}
function spec4(N){
  return {
   A:asBig([[17,15,17,15],[17,17,15,15],[16,16,16,16],[14,16,16,18]]),ad:64n,
   x:[64n,64n,65n,63n],xd:64n,y:[61n*BigInt(N)-1n,65n*BigInt(N)+3n,65n*BigInt(N)-1n,65n*BigInt(N)-1n],yd:256n*BigInt(N),
   formula:n=>n===0?[0n,1n]:[BigInt(n-1-N),4096n*BigInt(N)*pow(32,n)],
   hit:N+2
  };
}
function verify(S,limit,words){
   const {A,ad,x,xd,y,yd,formula,hit}=S;
   if(A.some(row=>row.some(e=>e<=0n)||row.reduce((a,b)=>a+b,0n)!==ad)) throw "A row";
   if(A.some((_,j)=>A.reduce((a,row)=>a+row[j],0n)!==ad)) throw "A col";
   const R=outer(x,y),rd=xd*yd;
   if(R.some(row=>row.some(e=>e<=0n))||dot(y,x)!==rd) throw "R positive or idempotent";
   if(matmul(R,R).some((row,i)=>row.some((v,j)=>v!==rd*R[i][j]))) throw "R exact identity";
   let V=x,T=rd,count=0,first=null;
   for(let n=0;n<=limit;n++){
     const numer=dot(y,V)-T, [p,q]=formula(n);
     if(numer*q!==p*T) throw "bad c(n)";
     if(first===null&&sign(numer)>0) first=n;
     V=matvec(A,V); T*=ad; count++;
   }
   if(first!==hit) throw "bad first hit";
   let wcount=0, firstWord=null;
   if(words){
    function walk(P,Pden,k,hasR,L){
      if(k===0){ if(hasR&&trace(P)>Pden&&firstWord===null)firstWord=L;wcount++;return; }
      walk(matmul(P,A),Pden*ad,k-1,hasR,L);
      walk(matmul(P,R),Pden*rd,k-1,true,L);
    }
    for(let i=1;i<=hit+1;i++)walk(eye(x.length),1n,i,false,i);
    if(firstWord!==hit+1)throw "bad first word";
   }
   return [count,wcount];
}
let cs=0,ws=0;
for(const f of [spec3,spec4])for(const N of [1,2,3,4,5,12,24,64,128]) {
 const [c,w]=verify(f(N),N+8,N<=5); cs+=c;ws+=w;
}
return {matrixFamilyChecks:18,exactReturnChecks:cs,exhaustiveWords:ws};
}
console.log(JSON.stringify(run()));
