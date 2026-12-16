"use strict";
// Optional exact check of the two illustrative genus-two twists. The infinite
// families are proved in the note; no computation is used for that result.
const assert = (x, msg) => { if (!x) throw Error(msg); };

function stabilizer(roots, modulus = 0n) {
  const N = (x) => modulus ? (x % modulus + modulus) % modulus : x;
  const det = (a, b) => N(a[0] * b[1] - a[1] * b[0]);
  const eq = (a, b) => det(a, b) === 0n;
  const [u, v, w] = roots;
  let candidates = 0;
  const maps = [];
  for (const a of roots)
    for (const b of roots)
      for (const c of roots) {
        if (a === b || b === c || a === c) continue;
        candidates++;
        // Express in the two ordered projective frames; unique map
        // u -> a, v -> b, w -> c.
        const apply = (z) => {
          const s = N(det(z, v) * det(w, u) * det(c, b));
          const t = N(det(z, u) * det(w, v) * det(a, c));
          const y = [N(s * a[0] + t * b[0]), N(s * a[1] + t * b[1])];
          assert(y.some(x => x !== 0n), "zero projective vector");
          return y;
        };
        assert(eq(apply(u), a) && eq(apply(v), b) && eq(apply(w), c),
               "interpolation mismatch");
        if (roots.every(x => roots.some(y => eq(apply(x), y))))
          maps.push(apply);
      }
  assert(candidates === 120, "branch triples");
  return { maps, eq, candidates };
}

function squarefree(k) {
  for (let a = 2n; a * a <= k; a++)
    if (k % (a * a) === 0n) return false;
  return true;
}

const d1 = 288405865n;
const roots1 = [2n, 4n, 8n, 16n, 32n];
const f1 = (x) => roots1.reduce((p, a) => p * (x - a), 1n);
assert(squarefree(d1) && f1(63n) === d1 && f1(126n) === 64n*d1,
       "integral point equations");
const G1 = stabilizer([[1n, 0n], ...roots1.map(x => [x, 1n])]);
assert(G1.maps.length === 1 &&
       !G1.eq(G1.maps[0]([63n, 1n]), [126n, 1n]), "integral orbits");

const d2 = 199445n;
const H = (a, b) => b**6n + (a**3n - 3n*a*b*b)**2n;
const pts = [[11n, 7n], [-13n, 7n], [2n, 7n]];
assert(squarefree(d2) && pts.every(([a,b]) => H(a,b) === d2),
       "rational point equations"); // d2Y²=f(X), Y=1/343
const p = 113n;
for (let a=2n; a*a<=p; a++) assert(p % a !== 0n, "prime 113");
const roots2 = [];
for (let a=0n; a<p; a++) if (H(a,1n) % p === 0n) roots2.push([a,1n]);
assert(roots2.map(x => x[0]).join(",") === "18,32,50,63,81,95",
       "six distinct roots modulo 113");
const G2 = stabilizer(roots2,p);
assert(G2.maps.length === 2, "mod-113 branch stabilizer");
for (let i=0; i<3; i++)
  for (let j=i+1; j<3; j++)
    assert(G2.maps.every(M => !G2.eq(M(pts[i]), pts[j])), "rational orbits");
// A characteristic-zero geometric branch stabilizer specializes at 113
// because all six branch points have distinct reductions and the map is
// the interpolation of any three of them and their three distinct images.
console.log("PASS: integral d=288405865, 120 branch maps, singleton stabilizer;");
console.log("      rational d=199445, p=113, 120 branch maps, two automorphisms.");
