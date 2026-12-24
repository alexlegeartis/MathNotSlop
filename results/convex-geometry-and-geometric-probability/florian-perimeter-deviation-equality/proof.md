# Florian’s equality conjecture for perimeter-deviation approximation

## Statement

For any n≥3, every planar nonempty compact convex K of perimeter L(K)>0 has
  E_n(K):=inf_{P=conv at most n points} ∫_0^{2π}|h_K(θ)−h_P(θ)|dθ ≤ L(K)(1−(2n/π) arcsin((1/2) sin(π/n))).
Equality holds iff K is a translated positive-radius disk. For a singleton both sides vanish. The displayed integral is exactly Florian's metric 2L(conv(K∪P))−L(K)−L(P) by Cauchy's formula L(K)=∫h_K(θ)dθ and h_conv=max. No smoothness or strict convexity hypothesis.

## Proof

Put a=π/n, b=arcsin((1/2)sin a), and u_θ=(cos θ,sin θ). Then 0<b<a/2<a<π/2 because sin(a/2)>sin a/2. Work first with K having nonempty interior. Write h=h_K. For any θ let p(θ) be the intersection of the two supporting lines with outer normals u_{θ±b}; these normals are independent, so p is continuous in θ. If p(θ)∈K, its support value is ≤h everywhere, and equal on the short arc [θ−b,θ+b] by the positive linear combinations of its endpoint normals. If p(θ)∉K, the cone {u:(p(θ)−x)·u≥0 for every x∈K} is closed convex, has angular aperture strictly less than π (if B(x₀,r)⊂K then (p(θ)−x₀)·u≥r for every unit u in the cone), and has nonempty interior by strict separation. The two endpoint rays given by the supporting lines are boundary rays: for each, a contact point x∈K differs from p(θ), so its defining halfspace has this ray on its boundary. Hence the cone cuts out exactly the short arc [θ−b,θ+b]. In its interior there can be no equality with h, since equality at a contact point x≠p would give a boundary ray by the same argument. In both cases, p(θ)·u≥h on the closed short arc and ≤h elsewhere.

For phase t, take θ_j=t+2ja, j=0,…,n−1, and P_t=conv{p(θ_j)}. On the inner subarc [θ_j−b,θ_j+b] of cell [θ_j−a,θ_j+a], p(θ_j)·u≥h while all others are ≤h, so h_{P_t}=p(θ_j)·u. Elsewhere in the cell all p(θ_i)·u≤h. With s(x)=+1 for |x|≤b and −1 for b<|x|≤a, this implies the pointwise bound
  |h_{P_t}(θ)−h(θ)| ≤ s(θ−θ_j)[p(θ_j)·u_θ−h(θ)].
The effective slack is zero on the inner subarc and h_{P_t}(θ)−p(θ_j)·u_θ on each open outer flank. On [-a,a] the integral of s(x)sin x vanishes by parity, and of s(x)cos x equals 4 sin b−2 sin a=0. Integrating the bound therefore drops the p term. Summing over the cells gives a signed functional S(t)=−∑∫_{−a}^a s(x) h(θ_j+x) dx, with E_n≤error(P_t)≤S(t). Its average over t∈[0,2π] is n(2a−4b)L(K)/(2π)=(1−2b/a)L(K). This also gives a direct signed-integral proof of Florian's 2008 rotating-support average bound.

For completeness a unit disk attains it. For a nondegenerate approximating polygon with m≤n vertices, its normal cells have lengths 2a_i∈(0,π) summing to 2π. In a cell centered at angle 0, write the active vertex coordinates as (A,B). Reflection invariance and convexity in (A,B) show the local L1 error is minimized for some B=0. For b_i=arcsin((1/2)sin a_i), the convex function A↦∫_{−a_i}^{a_i}|A cos t−1|dt is differentiable at A=sec b_i (only two contacts of measure zero), and its derivative there is 4sin b_i−2sin a_i=0. Its value there is 2a_i−4b_i by the same sign computation above. The function F(ℓ)=ℓ−4arcsin((1/2)sin(ℓ/2)) on [0,π] is strictly convex, with F(0)=0: the second derivative of arcsin(q sin t), q=1/2, is −q(1−q²)sin t/(1−q² sin²t)^(3/2). Pad the cell lengths with n−m zeros and apply Jensen to obtain at least nF(2π/n). Degenerate polygons follow by continuous approximation by a genuine triangle (n≥3). A regular n-gon with circumradius sec b realizes equality; scale and translate for every disk.

Suppose now K attains the upper bound. For every phase, S(t)≥error(P_t)≥E_n(K). Since S is continuous and its mean equals E_n(K), S(t)=error(P_t)=E_n(K) for all t. Each continuous nonnegative outer-flank slack must vanish everywhere on that flank. At a common boundary ψ of adjacent cells centered ψ−a and ψ+a, take limits from the two flanks; thus
  p(ψ−a)·u_ψ=p(ψ+a)·u_ψ
for every ψ. Let c=cos a/cos b. In the orthonormal axes u_θ,u'_θ the coordinates of p(θ) are (h(θ+b)+h(θ−b))/(2cos b) and (h(θ+b)−h(θ−b))/(2sin b). Using sin a/sin b=2, the equality reads
  (c+2)[h(ψ−a+b)−h(ψ+a−b)]+(c−2)[h(ψ−a−b)−h(ψ+a+b)]=0.
A nonzero Fourier coefficient ĥ(k) therefore requires
  c sin(ka) cos(kb)=2 cos(ka) sin(kb).                   (1)
The modes k=0, ±1 solve this as expected. We show no integer k≥2 does; conjugation covers negative k.

Put z=e^{ia}, ζ=z² (primitive n-th root of unity), and w=e^{ib}, all algebraic, with w−w^−1=(z−z^−1)/2. Fix an embedding of their algebraic number field into an algebraic closure of Q_2, and write v=v_2, v(2)=1, u=v(ζ−1). The following elementary root-of-unity facts suffice: if a nontrivial root of unity ξ has odd part >1 in its order, its odd-order factor cannot reduce to 1, by (X^m−1)/(X−1)≡m at X=1 for odd m, whereas every 2-power-order root reduces to 1. Thus v(ξ−1)=0. For ξ primitive of order 2^r, all primitive powers have equal valuation v(ξ−1) because their exponents are odd; factoring X^(2^(r−1))+1 at 1 gives exactly v(ξ−1)=1/2^(r−1). In particular any nontrivial root of unity has v(ξ−1)≤1, and 0≤u<1 since n≥3.

As z is a root of unity, v(z−z^−1)=u. Consequently v(w−w^−1)=u−1<0. It follows that v(w)≠0 and |v(w)|=1−u. Hence w is not a root of unity, so cos(kb)≠0. If cos(ka)=0, (1) is impossible immediately since sin(ka)=±1 and c>0. Otherwise divide using c/2=tan b/tan a to write (1) as
  tan(kb)/tan b=tan(ka)/tan a.
For W=w² define R_k(X)=(X^k−1)(X+1)/((X^k+1)(X−1)); the last identity is R_k(W)=R_k(ζ). All denominators in these expressions are nonzero from cos(ka) and cos(kb) nonzero, and n≥3. The identity R_k(X^−1)=R_k(X) permits replacing W by W^−1 without requiring any automorphism or choice of embedding. Take v(W)=2u−2<0. The algebraic identity
  R_k(X)−1=2(X^k−X)/[(X^k+1)(X−1)]
then gives v(R_k(W)−1)=1−v(W)=3−2u, for every k≥2. If ζ^k=ζ the other side is zero, incompatible. Otherwise 1+v(ζ^k−ζ)≤2 by the elementary root-of-unity fact above. Also v(ζ^k+1)≥u: for u=0 use integrality; for u>0, n is a power of two, and −ζ^k is a nontrivial root of unity of order dividing n, so apply the explicit valuation formula. Therefore v(R_k(ζ)−1)≤2−2u, contradiction.

Only 0,±1 remain. Fourier uniqueness for continuous periodic functions (e.g. Fejér summation) gives h=r+A cos θ+B sin θ. The perimeter yields r>0, and this is exactly a disk's support function. The positive-perimeter degenerate set is a segment, excluded by E_n=0 and 1−2b/a>0. This finishes the exact classification.


