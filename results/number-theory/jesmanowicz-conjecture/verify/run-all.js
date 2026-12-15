#!/usr/bin/env node
"use strict";
const {readFileSync}=require("node:fs");
const {join}=require("node:path");
const {runInNewContext}=require("node:vm");
const expect=(yes,what)=>{if(!yes)throw Error("verification failed: "+what);};
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const check={
 "classify.js":x=>Object.keys(x[0]).length===5,
 "primitive.js":x=>x[0]==="Rational interval checks passed."&&String(x.at(-1)).includes("324300 exact power comparisons; 20 standard solutions only"),
 "height-nine.js":x=>eq(x[0].map(r=>r[1].length),[8,17,6]),
 "replay-nine.js":([r])=>r.triples===3978&&r.cases===1870292&&r.muls===2296829&&!r.solutions.length,
 "height-seven-eight.js":([r])=>r.tests.length===10&&r.allCutoffs==="PASS",
 "replay-seven-eight.js":([r])=>r.triples===20695&&r.cases===446710&&r.muls===457048&&!r.solutions.length,
 "height-six-two.js":([r])=>r.tests6.length===8&&r.cutoff==="60000 PASS",
 "replay-six-two.js":([r])=>r.euclid===9541&&r.tested===12924&&!r.found.length,
 "height-six-four.js":([r])=>r.tests.length===8&&r.cutoff==="1500000 PASS",
 "replay-six-four.js":([r])=>r.pairs===238724&&r.splits===6952496&&!r.found.length,
 "four.js":x=>x.includes(1048575)&&x.includes(781)&&x.includes(460)&&x.at(-2)===0,
 "five-six-one.js":([c,r])=>c.length===1&&r.steps===77490549&&r.eligible===74224823&&r.afterMods===0&&!r.solutions.length,
 "five-six-two-inversion.js":([x])=>x==="Exact inversion coefficients and bounds PASS",
 "five-six-two-odd.js":([c,r])=>c.length===1&&r.small===3&&r.pairs===8278363&&r.squares===0&&!r.solutions.length,
 "five-seven.js":([c,r])=>c.length===2&&eq(r.map(v=>[v.checks,v.sol.length]),[[44,0],[1654,0]]),
 "six-one.js":([r])=>r.analytic.terms===60&&eq(r.replay.map(v=>[v.pairs,v.comparisons,v.exactZeros]),[[14187,213271,0],[21301,332705,0]]),
 "six-three.js":([c,r])=>c.length===2&&eq(r.map(v=>[v.comparisons,v.exactRoots,v.sols.length]),[[706010,0,0],[1163968,0,0]])
};
for(const [name,test] of Object.entries(check)){
 const events=[],logger={log:(...args)=>events.push(...args)};
 const src=readFileSync(join(__dirname,name),"utf8").replace(/^#![^\n]*\n/,"");
 runInNewContext(src,{console:logger},{filename:name});
 const out=events.map(x=>typeof x==="string"&&x.startsWith("{\n")?JSON.parse(x):x);
 expect(test(out),name);
 console.log("PASS "+name);
}
console.log("All "+Object.keys(check).length+" exact verifier runs passed.");
