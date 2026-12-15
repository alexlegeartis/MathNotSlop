"use strict";
// Standalone exact certificate for scaled Jesmanowicz (r,t,s)=(7,6,1).
// Usage: node jesmanowicz-scaled-t6-r7-s1-verifier.js
const P = [[0,0,0,"-556164775709247844538305713"],[0,1,5,"-200958306199753962137293332"],[1,0,6,"1507229368474686264503822057"],[2,-1,7,"-46607374292634745423302881"],[0,2,10,"150155038175377882142718"],[1,1,11,"1046144834275814952352731"],[2,0,12,"64821954673969226397861"],[3,-1,13,"230177454291520760499463"],[4,-2,14,"9926992832994296299287"],[0,3,15,"17027227963344745074928789"],[1,2,16,"228942824731487910104896"],[2,1,17,"7503597623607064311370404"],[3,0,18,"9792936962091578000224"],[4,-1,19,"1538212755309602439379888"],[0,4,20,"3770928484598390786658816"],[5,-2,20,"-7794806451727817142600"],[1,3,21,"31367928908460769866213440"],[6,-3,21,"100934414719035923588970"],[2,2,22,"1620025300973484312262656"],[3,1,23,"12196833337929835751583104"],[4,0,24,"475778473117246513964928"],[0,5,25,"413301352465601028113690624"],[5,-1,25,"2021450284069321273740912"],[1,4,26,"2027941669256275268861952"],[6,-2,26,"77596617180156492780288"],[2,3,27,"617525293424514976374018048"],[7,-3,27,"153676527427276353217472"],[3,2,28,"877060084761827644588032"],[8,-4,28,"5618597321496524079104"],[4,1,29,"560206855803141815525595136"],[0,6,30,"28245930693672269053540927"],[5,0,30,"-38047398893268273463296"],[1,5,31,"-442000413670190882520039424"],[6,-1,31,"327409787328151514831884288"],[2,4,32,"71161311852281707508161914"],[7,-2,32,"-87402735057128702656512"],[3,3,33,"-1730700069130467619645358080"],[8,-3,33,"110986739101708300803487744"],[4,2,34,"95527712373810685830359473"],[9,-4,34,"-12830733544543634489344"],[0,7,35,"-8192851232081842727037173760"],[5,1,35,"-2337932649334741909425881088"],[10,-5,35,"16439881713516272370110464"],[1,6,36,"549697349776473771539955712"],[6,0,36,"79490547528386240893324524"],[2,5,37,"-2504726382801038707745882112"],[7,-1,37,"-846505021705975789913505792"],[3,4,38,"473731965792300186036338688"],[8,-2,38,"37968655596393051780147633"],[4,3,39,"806483835878518611096109056"],[9,-3,39,"-295209556073086106018512896"],[0,8,40,"1325635876750680814398734336"],[5,2,40,"-53875479248761611077287936"],[10,-4,40,"9222824521250047868951930"],[1,7,41,"11777467332826483840732102656"],[6,1,41,"2646442104649004408991907840"],[11,-5,41,"-44226016120694034671927296"],[2,6,42,"-2553393597592820240978280448"],[7,0,42,"-13056175189469507512864704"],[12,-6,42,"827389846122770684033599"]].map(([a,b,w,c])=>[a,b,w,BigInt(c)]);

const ab=x=>x<0n?-x:x;
function gcd(a,b){a=ab(a);b=ab(b);while(b)[a,b]=[b,a%b];return a}
function Q(a,b=1n){a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b}const d=gcd(a,b);if(!b)throw Error("zero denominator");return [a/d,b/d];}
const add=(x,y)=>Q(x[0]*y[1]+x[1]*y[0],x[1]*y[1]),neg=x=>[-x[0],x[1]],sub=(x,y)=>add(x,neg(y)),mul=(x,y)=>Q(x[0]*y[0],x[1]*y[1]),div=(x,y)=>Q(x[0]*y[1],x[1]*y[0]),abs=x=>[ab(x[0]),x[1]],lt=(x,y)=>sub(x,y)[0]<0n;
function pow([a,b],e){return e<0?pow([b,a],-e):Q(a**BigInt(e),b**BigInt(e))}
function de(a,b){if(a%b)throw Error("nonintegral series recurrence");return a/b}
function choose(a,b){let v=1n;for(let j=1;j<=b;j++)v=v*BigInt(a+1-j)/BigInt(j);return v}
function insist(a,message){if(!a)throw Error(message)}

function jets(kmax,nmax){
  const F=Array.from({length:kmax+1},()=>Array(nmax+1).fill(0n));
  for(let k=0;k<=kmax;k++)F[k][0]=1n;
  for(let n=1;n<=nmax;n++){
    for(let k=2;k<=kmax;k++){
      let v=0n;
      for(let j=1;j<n;j++)v+=BigInt((k+1)*j-n)*F[1][j]*F[k][n-j];
      F[k][n]=de(v,BigInt(n));
    }
    let e=F[12][n]-F[7][n];
    for(let j=1;j<=6&&2*j<=n;j++)e+=choose(6,j)*25n**BigInt(j)*F[12-2*j][n-2*j];
    if(n>=35)e-=10n**35n*(F[2][n-35]-(n===37?25n:0n));
    const a=de(-e,5n);F[1][n]=a;
    for(let k=2;k<=kmax;k++)F[k][n]+=BigInt(k)*a;
  }
  return F;
}

function analyticCheck(){
 const d=Math.max(...P.map(t=>t[2])),E=140,n0=3,H=35;
 const r=Q(1,16),h=Q(1,64),lo=Q(7,8),hi=Q(9,8);
 const one=Q(1),zz=Q(0);
 P.forEach(([a,b,w,c])=>insist(Number.isInteger(a)&&Number.isInteger(b)&&a>=0&&a+2*Math.min(b,0)>=0&&w===6*a+5*b&&c!==0n,"not an integer-valued monomial"));
 insist(d===42,"unexpected pole degree");
 const rouche0=mul(Q(5,8),pow(lo,11)),S=add(pow(hi,2),pow(r,2));
 const rouche1=add(mul(Q(6),mul(pow(r,2),pow(S,5))),mul(pow(mul(Q(2),r),35),S));
 insist(lt(rouche1,rouche0),"Rouche margin");
 insist(lt(mul(pow(lo,5),pow(add(one,pow(div(h,lo),2)),6)),one),"real branch test");

 const F=jets(Math.max(12,...P.map(t=>t[0])),d+E);
 function coeff(j){
   let q=zz;
   for(const [a,b,w,c] of P){const n=w+j;if(n>=0)q=add(q,Q(c*F[a][n],5n**BigInt(n)*64n**BigInt(a+b)));}
   return q;
 }
 for(let j=-d;j<n0;j++)insist(coeff(j)[0]===0n,"nonzero Laurent coefficient at "+j);
 insist(sub(coeff(n0),Q(77,262144))[0]===0n,"wrong leading coefficient");
 const M0=P.reduce((p,[a,b,w,c])=>add(p,mul(Q(ab(c),64n**BigInt(a+b)),mul(pow(r,d-w),pow(hi,a)))),zz);
 const err=div(mul(M0,div(pow(h,E-n0),pow(r,d+E))),sub(one,div(h,r)));
 insist(lt(err,Q(1,10n**12n)),"Cauchy tail too large");
 const a=Array.from({length:E-n0},(_,j)=>mul(coeff(n0+j),pow(h,j)));
 const total=mul(add(err,a.reduce((t,p)=>add(t,abs(p)),zz)),pow(h,n0));
 insist(lt(total,Q(1,2)),"Runge value not smaller than 1/2");
 const tail=add(err,a.slice(H+1).reduce((t,p)=>add(t,abs(p)),zz));
 insist(lt(tail,Q(1,10000000)),"sign tail too large");
 const threshold=Q(18059,73400320);
 insist(lt(tail,threshold),"incompatible sign tolerance");
 for(let k=0;k<=H;k++){
   let b=zz;
   for(let j=0;j<=k;j++)b=add(b,mul(a[j],Q(choose(k,j),choose(H,j))));
   insist(!lt(b,threshold),"negative Bernstein coefficient "+k);
 }
 return {terms:P.length,pole:d,first:"77/262144",absoluteUpper:"1/2",CauchyTailUpper:"1e-12",certifiedBernsteinLower:"18059/73400320",signedTailUpper:"1e-7",DStrictUpper:64**4};
}

function runFinite(){
 const Zmax=64n**5n,N6max=1n<<35n,Dmax=64n**4n;
 const ans=[]; 
 for(let sigma of [1n,2n]){
   const K=128n/sigma,s5=sigma**5n;
   const record={sigma:Number(sigma),segments:0,pairs:0,comparisons:0,exactZeros:0,sols:[]}; 
   for(let n=2n;n**6n<N6max;n++){
     if(sigma===1n && n%2n===0n)continue;
     const n5=n**5n, n6=n5*n;record.segments++;
     for(let v=1n;K*n*v*v<Zmax;v+=sigma===1n?1n:2n){
       if(gcd(v,n)!==1n)continue;
       record.pairs++;
       const vv=v*v, rhs0=K*n6*(v**7n);
       const test=u=>{record.comparisons++; const uu=u*u; return n5*(uu+vv)**6n-s5*(uu-vv)-rhs0*u**7n;};
       let a=v+1n,b=64n*v;
       while(a<b){let h=(a+b)>>1n;if(test(h)>=0n)b=h;else a=h+1n;}
       if(a>=64n*v||test(a)!==0n)continue;
       record.exactZeros++;
       if(sigma===1n ? (a-v)%2n===0n : a%2n===0n)continue;
       if(gcd(a,v)!==1n)continue;
       const B=(a*a-vv)/sigma;
       if(B%n5!==0n||gcd(n,B/n5)!==1n)continue;
       record.sols.push([a,v,n].map(String));
     }
   }
   ans.push(record);
 }
 return ans;
}

const analytic=analyticCheck(), replay=runFinite();
insist(replay.map(r=>[r.pairs,r.comparisons,r.exactZeros]).map(x=>x.join(",")).join(";")==="14187,213271,0;21301,332705,0","replay mismatch");
console.log(JSON.stringify({analytic,replay},null,2));
