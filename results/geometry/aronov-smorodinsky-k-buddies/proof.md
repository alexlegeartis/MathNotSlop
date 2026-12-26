# Proof

## Original question

The [Weak k-Buddies Conjecture, p. 293](https://doi.org/10.1007/s00454-005-1174-2) asks (paraphrase) whether some fixed k≥2 gives subquadratically many k-buddies in every fixed dimension; its strong version asks for a linear bound.

## Proof

For each fixed integer k≥2, d≥3, and n≥k+2, we prove q_{k,d}(n)≥floor((n−1)/(k+1))², even for disjoint balls and with all witness transversals through the origin. Thus the quadratic trivial upper bound has sharp order in n. Both nested named conjectures (Aronov–Smorodinsky 2005, p293) fail.

For finitely many unit normals u and sampled directions v with every dot product nonzero, a ball centered at u of radius r<1 sufficiently close to one meets every line Rv on the half-line whose sign is sign(u·v). Scaling the balls into strictly separated radial shells makes the order along each ray exactly the shell order. Add one tiny central ball D. An oriented transversal lists negative labels in reverse shell order, D, then positive labels in shell order.

Take increasing t_0,…,t_m and s_1,…,s_{m+1}. Choose k increasing samples a_{i,h} in each interval (t_i,t_{i+1}), i=0,…,m−1, and thresholds c_{i,h} between successive samples. Choose b_j in (s_j,s_{j+1}), j=1,…,m. Line directions are the normalized (1,a_{i,h},b_j). Normals are normalized (−t_ℓ,1,0) for A_ℓ, (s_ℓ,0,−1) for B_ℓ, and (−c_{i,h},1,0) for C_{i,h}. Place the C-balls innermost, then B1,…,Bm then A1,…,Am. There are (k+1)m+1 balls including D.

On sample (i,j,h), the negative A and B labels occur in order A_m,…,A_{i+1},B_j,…,B_1, so A_{i+1},B_j are consecutive. Varying h across its k values preserves the pair while changing some C-label's position relative to D. These are distinct unoriented permutations because A_m always precedes D. All m² pairs are therefore k-buddies.

Pad with innermost balls of fixed positive sign, keeping the distinguished pairs; extend to higher dimensions by retaining centers and radii in a common three-dimensional subspace. This proves the claimed bound.

## Related Work

The 2005 paper’s tangent/radial-shell construction and prior k=1 result are credited. The additional threshold subdivision is the new mechanism. No claim concerns the total number of GPs for arbitrary convex objects or congruent balls.

## AI Usage and Review
OpenAI Dot constructed the proof and drafted the note; the coordinating Dot independently reviewed its scope and mathematical details.
