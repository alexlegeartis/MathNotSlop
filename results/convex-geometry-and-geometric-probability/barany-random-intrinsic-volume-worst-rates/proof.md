# Bárány (1989): sharp worst-case rates for random intrinsic-volume deficits


## Exact question and result

Imre Bárány, “Intrinsic volumes and f-vectors of random polytopes,” Math. Ann. 285 (1989), 671–699, December, DOI https://doi.org/10.1007/BF01452053 . The exact source is §3, printed p. 675, after (3.11); author scan https://www.renyi.hu/~barany/cikkek/34.pdf#page=5 (shell intermittently 403), publicly indexed text of the original typeset paper https://paperzz.com/doc/7279545/vectors-of-random-polytopes (lines 166–190), especially “One would expect the extreme classes to be the polytopes and smooth convex bodies.” For 1<s<d original guesses that, up to positive K-dependent constants, the expected V_s deficit lies between the smooth rate N^(-2/(d+1)) and the polytope rate N^(-1/(d−s+1)), with upper/lower roles reversed on the two sides of (d+1)/2. At their common exponent, Bárány explicitly highlights expected surface deficit Θ_K(N^-1/2) in R³. Both halves as a conjunction, and the explicit 3D assertion, are false. Rolf Schneider's pre-revision handbook asks the surface version verbatim as Problem 12.1.3, p. 9, https://home.mathematik.uni-freiburg.de/rschnei/Handbook.Schneider.pdf#page=9 . There is no new claim about the *fastest possible* decay across K, or the original lower bound in isolation. The modern standard V_(d−1) is half surface area; fixed normalization changes no exponent.

**Theorem.** Let K be a full-dimensional convex body in R^d and K_N the convex hull of N i.i.d. uniform points in K (volume, not boundary sampling). Fix 1≤s≤d−1 and write q=d−s and α=2/(s+1+2q)=2/(2d−s+1). Then
  D_s(K,N)=V_s(K)−E V_s(K_N)≤C_{d,s,r,R} N^(-α)
whenever r B^d⊂K⊂R B^d after translation. For the body
  B_(s,q)={(x,y)∈R^s×R^q: |x|+|y|≤1}
one has D_s(B_(s,q),N)≥c_{d,s} N^(-α) for large N. Thus α is the exact universal upper-decay exponent; in particular the three-dimensional surface deficit can decay like N^-2/5. For every 2≤s≤d−1, α<min(2/(d+1),1/(d−s+1)): s+1+2q=d+1+q>d+1 and s+1+2q>2q+2 for s>1. Thus the conjectural universal upper bound fails in every original dimension and index (not merely its simultaneous form). For s=1 our result recovers the known sharp exponent 1/d; this is not part of the novelty.

## Upper bound

Fix an orthogonal rank-s projection π onto F; write L=πK and μ=π_*(uniform_K), with s-dimensional density f. We have r B_F⊂L⊂R B_F. For x∈L use the gauge ρ_L and represent x=(1−λ)b with b∈∂L and λ=1−ρ_L(x) (for x=0 any b). Choose a lift b+z_b in K. Convexity and r B_(F^⊥)⊂K at projected point 0 show that the fiber over x contains the q-ball of radius λr at (1−λ)z_b. Hence, for almost every x,
  f(x)≥c_(d,q,r,R)(1−ρ_L(x))^q.
Here the denominator |K|≤κ_d R^d is uniform.

For an ordinary cap C=L∩{u·x≥h_L(u)−t} of depth 0<t≤2R, the half-depth cap has at least 2^(-s)|C|_s by contraction toward a support point. Set a=t/(4R)≤1/2. The homothety z↦(1−a)z maps the half-depth cap into C, since its u-coordinate decreases by at most aR=t/4. Its image is of volume ≥2^(-2s)|C|_s and has 1−ρ_L≥a. Therefore
  μ(C)≥c t^q |C|_s.                                            (1)

Let w(x) be the least μ-mass of a closed half-space in F containing x. This equals the infimum over normalized caps through x; it is continuous by absolute continuity of μ and compactness of unit directions. Write W(a)={x∈L:w(x)≤a}. Given H∈(0,r), each cap of μ-mass ≤a either has depth ≤H and lies inside the H-inner boundary strip, or has depth >H and by (1) is an ordinary volume cap of volume ≤a/(cH^q). The former strip has volume O(H), since (1−H/r)L +HB_F⊂L. We use the classical uniform wet-volume estimate
  |{x∈L: x lies in a cap of ordinary volume ≤b}|_s ≤ C_{s,r,R} b^(2/(s+1)).
A direct reduction: for N∼|L|/b, each such cap is missed by N uniform points in L with fixed positive probability; by Fubini the wet volume is bounded by a constant times their expected ordinary volume deficit. This deficit is no larger than that of a same-volume ball (Groemer, 1974, cited as (1.5) in Bárány–Larman 1988, https://www.renyi.hu/~barany/cikkek/31.pdf#page=2), with ball deficit O(N^-2/(s+1)) (s=1 exact, and ball case of classical Wieacker/Bárány–Larman in s≥2). The constants are uniform for volume in [κ_s r^s,κ_s R^s]. Hence
  |W(a)|_s≤C[H+(a/H^q)^(2/(s+1))]≤C' a^α                  (2)
by H=a^α for small a; enlarge C' for all a>0.

We explain the needed pointwise probabilistic bound to avoid an extra logarithm from a sample-wide ε-net. Replace the q-dimensional fibers of K by centered q-balls of equal volume, in the affine fibers above F, obtaining K*. The qth root of fiber volume is concave by Brunn–Minkowski and upper semicontinuous by compactness of K and continuity from above of outer neighborhoods of a fiber. This gives a compact convex full-dimensional K*, with rB^d⊂K*⊂RB^d, volume preserved, and the same projected sampling law μ. This is the same fiber symmetrization Bárány uses in §6. For x∈int L, write X=(x,0)∈int K*. A d-dimensional cap through X with projected normal u≠0 contains at least half of each fiber at y with u·(y−x)≥0, by the opposite-vertical-point pairing in the centered fiber; its mass is therefore at least w(x)/2. For u=0 the cap mass is exactly 1/2. Thus the uniform K*-volume halfspace depth of X is at least w(x)/2.

Write m(X)=|K*∩(2X−K*)|_d/|K*|_d. Use the standard Macbeath-region/halfspace-depth comparison: for any convex body C, if C[t] denotes the set of points of normalized volume halfspace depth ≥t, and C_u denotes the set of points with normalized Macbeath mass ≥u, then C[(2d)^d u]⊂C_u for 0<u<(4d)^(-d). This is equation (6) in Böröczky–Hoffmann–Hug 2008, pp. 147–148, https://www.renyi.hu/~carlos/quermass.pdf#page=6 , DOI 10.1007/s10998-008-8143-4; credited there to classical Bárány–Larman/Macbeath machinery. Apply with u=w(x)/(2(4d)^d) if w(x)>0. This proves m(X)≥c_d w(x) globally (trivial if w=0).

For completeness, the Wendel-based missing-point estimate is short. Let J count the N uniform K* points in the Macbeath region about X; J∼Bin(N,m). Given J=j those j points are i.i.d. uniform there, and the region is centrally symmetric about X. The event that the full hull misses X requires the inner hull to miss X. For j≥1 Wendel bounds the conditional probability by 2·2^(-j) Σ_(i=0)^(d−1) binom(j,i), also an upper bound for j=0. The expectation of 2^(-J)binom(J,i) is binom(N,i)(m/2)^i(1−m/2)^(N−i) by the binomial theorem, giving ≤C_d exp(−Nm/4) for the finite sum, since (1−m/2)≥1/2 and polynomials absorb half the exponential. This is the classical BFH Lemma 2.2 bound in another form. If the original projected hull misses x, a coupled sample from K* with those projections also misses X, so
  Pr{x∉πK_N}≤C_d exp(−c_d N w(x)).
Apply Fubini and e^(−b w)=∫_w^∞ b e^(−bt)dt with b=c_d N and (2). It gives E|L\πK_N|_s≤C N^(−α), uniformly over F. Kubota gives the stated V_s bound.

## Sharp lower bound

Let H_0=R^s×{0}. Consider the nonempty open Grassmann neighborhood of planes F for which all unit n=(u,v)∈F satisfy |v|<1/4, hence |u|≥√15/4. It has positive Haar measure. The support function of B_(s,q) is max(|u|,|v|), so for these F its projection onto F is exactly the ellipsoid E_F=π_F(B^s×{0}), with support |u| and radii in [√15/4,1].

For n=(u,v) as above and 0<h<1, consider the ambient cap cut by u·x+v·y≥|u|−h. From |x|+|y|≤1 we obtain (|u|−|v|)|y|≤h. Put a=x·u/|u|; then a≤1 and 1−a≤(h+|v||y|)/|u|≤C h. The remaining s−1 components of x have norm ≤√(1−a²)≤C√h for small h (if s=1 there are none). Therefore the cap is contained in a box/product of one interval of width Ch, an (s−1)-ball of radius C√h, and a q-ball of radius Ch. Its normalized probability is at most C h^[q+(s+1)/2]=C h^(1/α), uniformly over F,n.

Choose h_N=c N^(−α) small enough for this probability to be ≤1/(2N). Any z∈E_F\(1−h_N/2)E_F is λp with λ>1−h_N/2 and p∈∂E_F. Take a unit support normal n at p. Its height at z is strictly above h_E(n)−h_N because h_E(n)≤1. If that cap is empty (probability ≥(1−1/(2N))^N≥1/2), then z is missing from π_F K_N. This whole shell has s-volume |E_F|[1−(1−h_N/2)^s]≥c_{d,s}h_N, uniformly. Integrate over the Haar-positive neighborhood in Kubota for the lower estimate.

