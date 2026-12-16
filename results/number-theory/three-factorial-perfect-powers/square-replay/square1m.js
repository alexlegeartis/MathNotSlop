/* Erdős #1108 l=1 square sieve. Exact Number operations: all multiplications are
 * below (1002000)^2 < 2^53. No randomized primality/equality tests. */
const B = 1000000, G = 2000, top = B + G;
const composite = new Uint8Array(top + 1), primes = [];
for (let i = 2; i <= top; i++) if (!composite[i]) {
  primes.push(i);
  if (i*i <= top) for (let j = i*i; j <= top; j += i) composite[j] = 1;
}
function pow(a, k, p) {
  let v = 1;
  while (k) {
    if (k & 1) v = v*a % p;
    a = a*a % p; k = Math.floor(k/2);
  }
  return v;
}
function mf(m,q) {
  const d = q-1-m;
  let f = 1;
  for (let j = 2; j <= d; j++) f = f*j % q;
  const a = pow(f, q-2, q);
  return d%2 ? a : q-a;
}
function non(a,q) { return pow(a,(q-1)/2,q) === q-1; }
let index=1, worst=0, wOR=[], numPairs=0, maxSecondary=0;
const missing=[], unknown=[];
for (let m=2; m<=B; m++) {
  while (primes[index]<=m) index++;
  if (m===4 || m===5 || m===7) continue;
  let witness=0;
  for (let k=index; k<primes.length && primes[k]<=m+G; k++) {
    const q=primes[k];
    if (non((mf(m,q)+1)%q,q)) { witness=q; break; }
  }
  if (!witness) { missing.push(m); continue; }
  if (witness-m>worst) { worst=witness-m; wOR=[m,witness]; }
  for (let n=m+1; n<witness; n++) {
    numPairs++;
    let s=index;
    while (primes[s]<=n) s++;
    let blocked=false, tested=0;
    for (; s<primes.length && primes[s]<=m+G; s++) {
      const q=primes[s];
      tested++;
      if (non((mf(m,q)+mf(n,q)+1)%q,q)) { blocked=true; break; }
      if (tested===64) break;
    }
    maxSecondary=Math.max(maxSecondary,tested);
    if (!blocked) unknown.push([m,n]);
  }
}
const result={B,G,worst,wOR,numPairs,maxSecondary,missing,unknown};
const expected='{"B":1000000,"G":2000,"worst":308,"wOR":[872735,873043],"numPairs":23539517,"maxSecondary":64,"missing":[],"unknown":[[2,3]]}';
if (JSON.stringify(result)!==expected) throw Error(JSON.stringify(result));
console.log(JSON.stringify(result));
