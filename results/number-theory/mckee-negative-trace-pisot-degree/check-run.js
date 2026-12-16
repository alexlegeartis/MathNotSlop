'use strict';
const fs=require('node:fs');
const r=fs.readFileSync(process.argv[2]||'run.jsonl','utf8').trim().split(/\n/).map(s=>JSON.parse(s));
function check(b,t){if(!b)throw Error(t);}
const leaves=r.filter(x=>x.m);
check(leaves.length===12 && leaves.every(x=>x.clusteredDistinct===0&&!x.capped),'Missing or incomplete coefficient enumeration');
check(leaves.filter(x=>x.m!==8).map(x=>x.m).join()===Array.from({length:7},(_,i)=>i+1).join(),'Missing small trace degree');
check(leaves.filter(x=>x.m===8).map(x=>x.trace).join()==='13,14,15,16,17','Missing degree-15 trace');
const pairs=r.filter(x=>x.n);
check(pairs.length===17 && pairs.every(x=>x.retain===0),'Pair enumeration incomplete or nonempty');
check(pairs.filter(x=>x.n<15).map(x=>x.n).join()===Array.from({length:12},(_,i)=>i+3).join(),'Missing small Pisot degree');
const expected={13:[913,1178],14:[10485,16127],15:[1668,3326],16:[77444,164950],17:[120036,276910]};
check(pairs.filter(x=>x.n===15).every(x=>expected[x.trace]?.[0]===x.visits&&expected[x.trace]?.[1]===x.calls),'Degree-15 count mismatch');
check(pairs.reduce((s,x)=>s+x.visits,0)===324036 && pairs.reduce((s,x)=>s+x.calls,0)===628741,'Total count mismatch');
const w=r.find(x=>x.P);
check(w?.P?.length===17 && w.P[1]===1 && w.P1===-37 && w.SS?.join()==='-1,1,-1,1,-1,1,-1' && w.boundary===1,'Degree-16 witness mismatch');
console.log('PASS: all 324,036 pairs rejected; degree-16 witness certified.');
