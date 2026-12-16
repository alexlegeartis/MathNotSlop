"use strict";
// Node.js or any JavaScript environment supporting BigInt.
// Every comparison on the proof path is over exact integers.
const primes = [];
for (let p = 2n; p <= 359n; ++p) {
  let prime = true;
  for (let d = 2n; d*d <= p; ++d)
    if (p % d === 0n) { prime = false; break; }
  if (prime) primes.push(p);
}
function assert(ok) { if (!ok) throw new Error("certificate failed"); }
const prod = xs => xs.reduce((p, x) => p*x, 1n);
const small = primes.filter(p => p <= 72n);
assert(small.length === 20 && primes.length === 72);
assert(primes[68] === 347n && primes[71] === 359n);
const Q20 = prod(small);
const Q69 = prod(primes.slice(0,69));
const Q72 = prod(primes);
let F = 1n;
for (let j = 2n; j <= 71n; ++j) F *= j;
const C = prod(small.map(p => {
  const a = 71n/p - 72n/(p*p);
  return p ** (a < 0n ? 0n : a);
}));
assert(9487n**2n > 90000000n);
assert(24n*171n - 2000n === 2104n);
assert(Q20**4n > F);
assert(Q69 > F);
const lhs = Q72 ** 2104n;
const rhs = 1173n ** 48000n * C ** 2000n;
assert(lhs > rhs);
console.log("PASS; lhs/rhs bit lengths " +
            lhs.toString(2).length + " / " + rhs.toString(2).length);
