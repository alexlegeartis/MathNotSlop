// Standalone finite regression; does not certify the theorem.
console.log((() => {
  function enc(c){const [i,x,y]=c; return "a".repeat(2**x*3**y)+"b".repeat(i);}
  function next(P,c){
    const [i,x,y]=c;if(i===P.length+1)return null;
    const [kind,p,j]=P[i-1];const a=[x,y];
    let t=p===2?0:1;
    if(kind==="I"){a[t]++;return [i+1,a[0],a[1]];}
    if(a[t]===0)return [i+1,a[0],a[1]];
    a[t]--;return [j,a[0],a[1]];
  }
  function genuine(w,P,c0) {
    if(!/^(a+b+)+$/.test(w))return false;
    const runs=[...w.matchAll(/(a+)(b+)/g)];
    let c=c0;
    for(const m of runs){if(c===null || m[0]!==enc(c))return false;c=next(P,c);}
    return c===null;
  }
  function allFactors(w){const s=new Set([""]);for(let l=0;l<w.length;l++)for(let r=l+1;r<=w.length;r++)s.add(w.slice(l,r));return [...s];}
  function bad(w,P,c0,foreign) {
    const m=P.length+1;const B=enc(c0);
    if(w===""||w.startsWith("b")||w.endsWith("a")||foreign.some(c=>w.includes(c)))return true;
    if(w.length<B.length)return true;
    for(let i=0;i<B.length;i++){
      const opp=B[i]==="a"?"b":"a";
      if(w.startsWith(B.slice(0,i)+opp))return true;
    }
    if(w.startsWith(B+"b"))return true;
    if(w.includes("b".repeat(m+1)) || w.includes("a"+"b".repeat(m)+"a"))return true;
    for(let j=1;j<m;j++)if(w.endsWith("a"+"b".repeat(j)))return true;
    const f=allFactors(w);const unary=f.filter(t=>t+"a"==="a"+t);
    const runs = unary.filter(t=>t.startsWith("a"));
    function D(V,W) {
      for(let k=0;k<V.length;k++) {const z="a".repeat(k);if(V===W+"a"+z)return true;}
      for(let k=0;k<W.length;k++) {const z="a".repeat(k);if(W===V+"a"+z)return true;}
      return false;
    }
    for(const L of f){if(L!==""&&!L.endsWith("b"))continue;
      if(!w.startsWith(L))continue;
      for(const X of runs){if(!w.startsWith(L+X))continue;
        for(let i=1;i<m;i++){const C=L+X+"b".repeat(i);if(!w.startsWith(C))continue;
          for(const Y of runs){if(!w.startsWith(C+Y))continue;
            for(let j=1;j<=m;j++){const W=C+Y+"b".repeat(j);if(!w.startsWith(W))continue;
              const R=w.slice(W.length);if(R!==""&&!R.startsWith("a"))continue;
              const [kind,p,t]=P[i-1];
              if(kind==="I"){
                if(j!==i+1||D(Y,X.repeat(p)))return true;
              }else for(const U of unary){
                if(X===U.repeat(p)&&(j!==t||D(Y,U)))return true;
                for(let r=1;r<p;r++)if(X===U.repeat(p)+"a".repeat(r)&&(j!==i+1||D(Y,X)))return true;
              }
            }
          }
        }
      }
    }
    return false;
  }
  function words(A,L){
    const out=[""];let a=[""];
    for(let n=1;n<=L;n++){a=a.flatMap(s=>A.map(c=>s+c));out.push(...a);}
    return out;
  }
  let trials=0, valid=0;
  function check(w,P,c,foreign){const g=genuine(w,P,c),b=bad(w,P,c,foreign);if(g===b)throw Error(JSON.stringify([w,P,c,g,b]));trials++;valid+=g;}
  // Every 2-instruction program and every binary word through length 11.
  const I=[];
  for(const p of [2,3]){I.push(["I",p]);for(let q=1;q<=3;q++)I.push(["D",p,q]);}
  const W=words(["a","b"],11);
  for(const i of I)for(const j of I)for(const c of [[1,0,0],[1,1,0],[1,0,1],[3,0,0]]){
    const P=[i,j];
    for(const w of W)check(w,P,c,[]);
  }
  // Rank 3 incl. malformed foreign-letter words, plus complete long genuine samples.
  const S=words(["a","b","c"],7);
  for(const P of [[[ "D",2,3],["I",3]],[["D",3,2],["D",3,1]],[["I",3],["I",3]],[["D",2,1],["D",3,2]]]){
    for(const c0 of [[1,0,0],[1,0,1],[1,1,0],[1,1,1],[1,2,2],[3,0,0]]){
      for(const w of S)check(w,P,c0,["c"]);
      let w="",c=c0;
      for(let l=0;l<10&&c!==null;l++){w+=enc(c);c=next(P,c);}
      check(w,P,c0,["c"]);
      for(let i=0;i<w.length;i++){
        check(w.slice(0,i)+"c"+w.slice(i+1),P,c0,["c"]);
        check(w.slice(0,i)+w.slice(i+1),P,c0,["c"]);
      }
    }
  }
  // Independent finite monogenic carry test.
  let carries=0;
  function lexless(a,b,c,d){return a<c||(a===c&&b<d);}
  for(let j=1;j<=40;j++)for(let p=1;p<=40;p++){
    const h=Math.floor(j/p),s=j%p;
    const E=[];
    for(let q=0;q<=h+2;q++)for(let r=0;r<p;r++)if((q>0||r>0)&&lexless(q,r,h+1,s))E.push([q,r]);
    if(E.length!==j+p-1||E.some(([q,r],i)=>q*p+r!==i+1))throw Error("domain");
    for(const [q,r] of E)for(const [u,v] of E){
      const g=(q+u)*p+r+v;
      const z=g<j?g:j+(g-j)%p;
      let reps=0;
      for(let c=0;c<=1;c++){
        const Q=q+u+c,R=r+v-c*p;
        if(0<=R&&R<p){
          const W=lexless(Q,R,h,s)?Q:R>=s?h:h+1;
          if(W*p+R!==z)throw Error("carry");reps++;
        }
      }
      if(reps!==1)throw Error("not unique");
      carries++;
    }
  }
  return {machine_triples:trials,genuine_histories:valid,monogenic_products:carries};
})());
