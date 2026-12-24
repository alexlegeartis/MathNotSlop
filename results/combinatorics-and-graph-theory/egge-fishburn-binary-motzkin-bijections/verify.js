console.log(JSON.stringify((() => {
const til=(xs)=>xs.join("");
const zero=(a)=>"0".repeat(a);
function encode1(h){
 const n=h.length;
 if (/^G*$/.test(h)) return zero(n);
 if (!h.includes("Z")) {
  if(h.endsWith("A"))return zero(n-1)+"1";
  const a=h.indexOf("Y");
  return zero(a-1)+"1"+zero(n-a);
 }
 const p=h.indexOf("Z"),v=h.slice(0,p),j=v.indexOf("Y");
 const [a,b]=j<0?[p-1,0]:[j-1,p-j];
 const tail=h.slice(p+1), e=tail.endsWith("A");
 const u=(e?tail.slice(0,-1):tail).replaceAll("AZ", "0").replaceAll("Z","1").replaceAll("0","01");
 return zero(a)+"1"+u+(e?"01":"1")+zero(b);
}
function decode1(s){
 if(!s.includes("1"))return "G".repeat(s.length);
 const a=s.indexOf("1"),b=s.length-1-s.lastIndexOf("1"),u=s.slice(a+1,s.length-b);
 if (!u.length) return b?"G".repeat(a+1)+"Y".repeat(b):"G".repeat(a)+"A";
 const v=u.match(/01|1/g);
 const e=v.pop()==="01";
 return (b?"G".repeat(a+1)+"Y".repeat(b):"G".repeat(a)+"A")+"Z"+v.map(z=>z==="1"?"Z":"AZ").join("")+(e?"A":"");
}
function details2(h){
 const idx=h.findIndex(x=>x[0]==="B");
 if(idx<0)return null;
 const a=Number(h[idx].slice(1))-1, c=idx-a-1;
 if(h[c]!=="R")throw Error("bad mark");
 const u=h.slice(0,c).join("").replaceAll("PQ","0").replaceAll("R","1").replaceAll("0","01");
 return [u,a,h.length-idx-1];
}
function encode2(h){
 const l=h.length;
 if(h.every(x=>x==="R"))return zero(l);
 const d=details2(h);
 if(!d&&l===1)return "1";
 if(!d)return h.join("").replaceAll("PQ","D").replaceAll("P","0").replaceAll("R","1").replaceAll("D","01");
 const [u,a,b]=d;
 if(a>0)return zero(a+1)+"1"+u+zero(b);
 if(!u.length)return "1".repeat(l);
 const j=u[0]==="1"?1:2;
 return zero(j-1)+"1"+u.slice(j)+zero(b+2);
}
function decode2(s){
 const parse=u=>u.match(/01|1/g)?.flatMap(c=>c==="1"?["R"]:["P","Q"])??[];
 const l=s.length;
 if(!s.includes("1"))return Array(l).fill("R");
 if(l===1)return ["P"];
 if(l>=2&& !s.includes("0"))return ["R","B1",...Array(l-2).fill("S")];
 if(!s.includes("00"))return [...parse(s),...(s.endsWith("0")?["P"]:[])];
 const k=s.indexOf("1"),b0=l-1-s.lastIndexOf("1"),v=s.slice(k+1,l-b0);
 const [u,a,b]=k>=2?[v,k-1,b0]:[(k?"01":"1")+v,0,b0-2];
 return [...parse(u),...Array(a+1).fill("R"),"B"+(a+1),...Array(b).fill("S")];
}
function motz(s){
 const a=s.indexOf("1"), b=s.length-1-s.lastIndexOf("1"), u=s.slice(a+1,s.length-b);
 const t=u.replaceAll("01","X").replaceAll("1","F").replaceAll("X","D");
 return "F".repeat(a)+"U".repeat(t.split("D").length)+t+"D"+"F".repeat(b);
}
function allowed(pi,p){
 const n=pi.length; 
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){
  const A=pi[a],B=pi[b],C=pi[c];
  if(A>B&&B>C)return false;
  if(b===a+1&&B>A&&A===C+1)return false;
  if(p===1423 && A<C&&C<B)for(let d=c+1;d<n;d++)if(C<pi[d]&&pi[d]<B)return false;
  if(p===3124 && B<C&&C<A)for(let d=c+1;d<n;d++)if(A<pi[d])return false;
 }
 return true;
}
function label1(pi){
 const n=pi.length;
 if(n===1)return "X";
 if(pi[n-1]===n) return pi.some((x,i)=>i&&pi[i-1]>x)?"Z":"G";
 return pi[n-2]===n&&pi[n-1]===n-1?"A":"Y";
}
function children(pi,p){let r=[];for(let i=0;i<=pi.length;i++){const c=pi.slice(0,i).concat(pi.length+1,pi.slice(i));if(allowed(c,p))r.push(c)}return r}
function targ(l){const o=[];for(let x=0;x<(1<<l);x++){const s=l?x.toString(2).padStart(l,"0"):"";if(!/100+1/.test(s))o.push(s)}return o.sort()}
function motzAll(n){const o=[];const f=(x,h,k)=>{if(x.length===n){if(!h&&k===1)o.push(x);return}
 f(x+"F",h,k);
 if(x.at(-1)==="U"||k===0)f(x+"U",h+1,k+(x.at(-1)!=="U"));
 if(h)f(x+"D",h-1,k);
 };f("",0,0);return o.sort()}
let t1=[[[1],""]],t2=[[[1],[],2]], hist=[];
const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
for(let n=1;n<=12;n++){
 const l=n-1, expected=targ(l), m=motzAll(n);
 if(!eq(t1.map(([,h])=>encode1(h)).sort(),expected)||!eq(t2.map(([,h])=>encode2(h)).sort(),expected))throw Error("set "+n);
 if(!t1.every(([,h])=>decode1(encode1(h))===h)||!t2.every(([,h])=>eq(decode2(encode2(h)),h)))throw Error("inverse "+n);
 if(!eq(t1.map(([,h])=>encode1(h)).filter(x=>x.includes("1")).map(motz).sort(),m)||!eq(t2.map(([,h])=>encode2(h)).filter(x=>x.includes("1")).map(motz).sort(),m))throw Error("motz "+n);
 const mB=t2.filter(([,h])=>h.some(x=>x[0]==="B")).map(([,h])=>{const [u,a,b]=details2(h);return motz(zero(a)+"1"+u+zero(b))}).sort();
 if(!eq(mB,motzAll(n-1)))throw Error("B "+n);
 hist.push([n,expected.length,m.length,mB.length]);
 t1=t1.flatMap(([pi,h])=>children(pi,1423).map(c=>[c,h+label1(c)]));
 t2=t2.flatMap(([pi,h,k])=>{const cs=children(pi,3124),q=k===0||k===1?1:k;if(cs.length!==q)throw Error("children "+pi+" "+k);return cs.map((c,i)=>k===0?[c,[...h,"Q"],2]:k===1?[c,[...h,"S"],1]:i===k-1?[c,[...h,"R"],k+1]:i===k-2?[c,[...h,"P"],0]:[c,[...h,"B"+(i+1)],1]);});
}
return hist;})()))
