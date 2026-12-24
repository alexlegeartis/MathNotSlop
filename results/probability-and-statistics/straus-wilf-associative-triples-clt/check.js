const assert=require('node:assert/strict');
const TS=[[0,1,3],[1,2,4],[3,2,5],[0,4,5]];
function countsFor(r){
  const a=Array(6*r).fill(0),cnt=new Map();
  let visits=0,compatible=0;
  function rec(k,m){
    if(k===6*r){
      visits++;
      const d=new Map();
      for(let j=0;j<r;j++) for(const t of TS){
        const [x,y,z]=t.map(q=>a[6*j+q]);
        const key=16*x+y; // r≤2 => all labels≤11, injective cell encoding
        if(d.has(key)&&d.get(key)[2]!==z)return;
        d.set(key,[x,y,z]);
      }
      compatible++;
      const v=m+1,e=d.size;
      if(r===1){
        const edges=[...d.values()];
        assert(v-e<=2);
        for(const [x,y,z] of edges)assert(new Set([x,y]).size>=v-e);
        for(let mask=1;mask<(1<<e);mask++){
          const labels=new Set();let ell=0;
          edges.forEach((t,i)=>{if((mask>>i)&1){ell++;t.forEach(z=>labels.add(z));}});
          assert(labels.size-ell>=v-e);
        }
      }
      const key=v+','+e;cnt.set(key,(cnt.get(key)||0)+1);return;
    }
    for(let q=0;q<=m+1;q++){a[k]=q;rec(k+1,Math.max(m,q));}
  }
  rec(1,0);return {counts:[...cnt],visits,compatible};
}
function mul(a,b){
  const p=new Map();
  for(const [i,x] of a)for(const [j,y] of b)p.set(i+j,(p.get(i+j)||0n)+x*y);
  return p;
}
function add(a,b,s=1n){
  const p=new Map(a);
  for(const [i,x] of b)p.set(i,(p.get(i)||0n)+s*x);
  return p;
}
function poly(cs){
  let p=new Map();
  for(const [key,c] of cs){
    const [v,e]=key.split(',').map(Number);let q=new Map([[0,1n]]);
    for(let i=0;i<v;i++)q=mul(q,new Map([[1,1n],[0,-BigInt(i)]]));
    p=add(p,new Map([...q].map(([i,x])=>[i-e,x])),BigInt(c));
  }
  return p;
}
const c1=countsFor(1),c2=countsFor(2);
assert.equal(c1.visits,203);assert.equal(c1.compatible,123);
assert.equal(c2.visits,4213597);assert.equal(c2.compatible,1548735);
const p1=poly(c1.counts),p2=poly(c2.counts),v=add(p2,mul(p1,p1),-1n);
const show=m=>[...m].filter(([k,x])=>x!==0n).sort((a,b)=>b[0]-a[0]).map(([k,x])=>[k,x.toString()]);
assert.deepEqual(show(p1),[[2,'1'],[1,'2'],[0,'-1'],[-1,'-3'],[-2,'2']]);
assert.deepEqual(show(p2),[[4,'1'],[3,'4'],[2,'3'],[1,'15'],[0,'-44'],[-1,'-175'],[-2,'507'],[-3,'-190'],[-4,'-472'],[-5,'352']]);
assert.deepEqual(show(v),[[2,'1'],[1,'25'],[0,'-37'],[-1,'-189'],[-2,'502'],[-3,'-178'],[-4,'-476'],[-5,'352']]);
console.log('PASS: all 203 single-motif partitions, and exact old first and second moments over 4,213,597 pair-motif partitions.');
