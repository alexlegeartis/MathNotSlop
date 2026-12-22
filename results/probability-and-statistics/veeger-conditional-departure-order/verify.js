'use strict';
const B=200, S=10n**12n, r=[1,10,20], a=[1,3,6];
const D=[[-1,-1,-1],[1,0,-1],[1,1,-1],[1,2,-1]], lookup=new Map();
for(let n=2;n<B;n++) for(let i=0;i<3;i++) for(let j=i;j<3;j++)D.push([n,i,j]);
for(let k=1;k<D.length;k++)lookup.set(D[k].join(),k);
function st(n,i,j=-1){if(n===0||n===B)return 0; if(j>=0&&i>j)[i,j]=[j,i];let k=lookup.get([n,i,j].join());if(k===undefined)throw Error('state');return k;}
const E=D.map(()=>[]), den=D.map(()=>0n), b=D.map(()=>Array(4).fill(0n));
for(let k=1;k<D.length;k++){
  const [n,i,j]=D[k];
  function edge(to,w){E[k].push([to,BigInt(w)]);den[k]+=BigInt(w);}
  if(n===1){for(let z=0;z<3;z++)edge(st(2,i,z),5*a[z]); edge(0,10*r[i]);}
  else{
    edge(st(n+1,i,j),50);
    for(const [x,y] of [[i,j],[j,i]]){
      if(n===2)edge(st(1,y),10*r[x]);
      else for(let z=0;z<3;z++)edge(st(n-1,y,z),r[x]*a[z]);
      if(n===7||n===8){let w=10n*BigInt(r[x]); b[k][2*(n-7)]+=S*w; b[k][2*(n-7)+1]+=S*w*BigInt(r[y]);}
    }
  }
  if(den[k]!==10n*BigInt(5+r[i]+(j<0?0:r[j])))throw Error('denominator');
}
const v=D.map(()=>Array(4).fill(0n));
let sweeps=0, changed;
do{
 changed=false;
 for(let k=1;k<D.length;k++){
  let t=[...b[k]];
  for(let [j,w] of E[k])for(let q=0;q<4;q++)t[q]+=w*v[j][q];
  for(let q=0;q<4;q++){
    let w=t[q]/den[k];
    if(w<v[k][q])throw Error('not monotone');
    if(w>v[k][q])changed=true;
    v[k][q]=w;
  }
 }
 if(++sweeps>100000)throw Error('iteration cap');
}while(changed);
let lower=Array(4).fill(0n);
for(let i=0;i<3;i++)for(let q=0;q<4;q++)lower[q]+=BigInt(a[i])*v[st(1,i)][q];
console.log(JSON.stringify({sweeps,states:D.length-1,lower:lower.map(String),scale:String(10n*S)}));

const scale=10n*S, pad=100000n; // 10^(-8) on this scale
// z=3/10+(3/10)(15/14)+(3/5)(30/29).
const zD=10n*14n*29n;
const zN=3n*14n*29n+45n*29n+180n*14n;
if(5n*zN<=6n*zD || 15n*(zN-zD)>=4n*zD)throw Error('Lyapunov');
const continuation=5n*BigInt(B)+42n;
// Max tail reward 20 times continuation count; prove it is < 10^(-9).
if(45n*continuation*20n*10n**9n*5n**BigInt(B-2) >= 6n**BigInt(B-2))
  throw Error('tail');
if(10n*(2n*continuation+1000n)>=pad)throw Error('global pad');
const [c6,h6,c7,h7]=lower;
if(c6<=0n || c7<=0n)throw Error('nonpositive counts');
if(h7*c6 <= (h6+pad)*(c7+pad))throw Error('comparison');
for(const [c,h,lo,hi] of [[c6,h6,319011n,319013n],[c7,h7,319445n,319447n]]){
  if(100000n*h<=lo*(c+pad) || 100000n*(h+pad)>=hi*c)throw Error('bracket');
}
console.log('PASS',String(h7*c6-(h6+pad)*(c7+pad)),String(scale));
