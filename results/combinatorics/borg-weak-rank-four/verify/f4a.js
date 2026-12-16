const rows=[{"T":[13,22,42,49],"U":[7,56,11,52,19,44,25,38,26,37,28,35],"full":false,"states":627,"w":[[1,12,"19/31"],[2,48,"12/31"]]},{"T":[13,22,42,49],"U":[7,56,11,52,19,44,25,38,26,37,28,35],"full":true,"states":1035,"w":[[1,6,"19/32"],[8,48,"13/32"]]},{"T":[13,22,25,37,42,49],"U":[7,56,11,52,19,44,28,35],"full":false,"states":589,"w":[[1,12,"61/93"],[2,48,"32/93"]]},{"T":[13,22,25,37,42,49],"U":[7,56,11,52,19,44,28,35],"full":true,"states":1511,"w":[[1,6,"13/24"],[1,40,"5/24"],[8,48,"6/24"]]}];
const pc=x=>x?1+pc(x&(x-1)):0,R=n=>Array.from({length:n},(_,i)=>i);
const gcd=(a,b)=>b?gcd(b,a%b):a;
for(let {T,U,full,states:wanted,w} of rows){
 let d=full?2:3;
 const pairs=R(64).filter(P=>pc(P)===2);
 const shadow=new Set(pairs.filter(p=>T.some(t=>(p&t)===p)));
 let D=1n;
 const W=w.map(([x,Y,q])=>{const[a,b]=q.split('/').map(BigInt);D=D*b/gcd(D,b);return [x,Y,a,b]});
 if(W.reduce((z,[x,Y,a,b])=>z+a*(D/b),0n)!==D)throw "bad weights";
 for(const [x,Y,a,b] of W){if(pc(x)!==1||x&Y||a<0n||(!full&&!shadow.has(Y)&&!T.includes(Y)))throw 'invalid candidate';if(!full&&R(6).filter(y=>((Y>>y)&1)&&shadow.has(x|(1<<y))).length<2)throw 'centred candidate';}
 const pr=A=>W.reduce((z,[x,Y,a,b])=>z+((((A&x)&&(A&Y))||((A&Y)===Y))?a*(D/b):0n),0n);
 const Good4=R(64).filter(A=>pc(A)===4&&T.every(t=>A&t));
 const L=[];
 for(let A of R(64).filter(A=>pc(A)===3)){let v=2n*BigInt(d)*(pr(A)-(T.includes(A)?D:0n))-(U.includes(A)?2n*D:0n);if(v)L.push([A,0,v]);}
 for(let A of Good4){let v=2n*(pr(A)-D);if(v)L.push([A,0,v]);}
 for(let A of pairs)if(pr(A))for(let k=1;k<=4;k++)L.push([A,k,BigInt(d)*pr(A)]);
 let vals=new Map(L.map((x,j)=>[1n<<BigInt(j),x[2]])), Q=[];
 for(let q of R(64)){if(pc(q)>8-d||![...T,...U,...Good4].some(t=>(q&t)===t))continue;
  let z=0n;for(let [i,[A,k,v]]of L.entries())if((q&A)===A&&(!k||7-pc(q)>=k))z|=1n<<BigInt(i);if(z)Q.push([q,z]);}
 let neg=0n;for(let [k,v]of vals)if(v<0n)neg|=k;
 const val=z=>{let y=0n;while(z){let v=z&-z;z^=v;y+=vals.get(v);}return y;};
 Q.sort(([a,A],[b,B])=>pc(b)-pc(a)||Number(val(B)-val(A)));
 let suffix=Array(Q.length+1).fill(0n),comp=Q.map(([a])=>Q.reduce((z,[b],i)=>(a&b)===a||(a&b)===b?z|1n<<BigInt(i):z,0n));
 for(let i=Q.length-1;i>=0;i--)suffix[i]=suffix[i+1]|(Q[i][1]&neg);
 let states=0;function dfs(i,M,z,F){
  states++;if(z<0n)throw 'failed local transfer';
  if(z+val(suffix[i]&~M)>=0n)return;
  for(let j=i;j<Q.length;j++)if(!(F&(1n<<BigInt(j)))){let [q,B]=Q[j];dfs(j+1,M|B,z+val(B&~M),F|comp[j]);}
 }
 dfs(0,0n,0n,0n);
 if(states!==wanted)throw 'wrong replay count '+states+' != '+wanted;
}
