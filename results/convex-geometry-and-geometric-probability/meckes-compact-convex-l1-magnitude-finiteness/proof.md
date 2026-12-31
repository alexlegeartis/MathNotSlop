# Finite magnitude with infinite first Holmes–Thompson intrinsic volume

[Meckes 2022 Conjecture 1.5](https://arxiv.org/pdf/2206.02600#page=4). Known spherical bound from [Pendyala 2026](https://arxiv.org/abs/2610.13958); alternative compact convex construction to the earlier counterexample of [He, 10 December 2026](https://worldresearchstate.com/research/papers/WRS-P006993/v/1/). See [typeset proof](note.pdf).

## Theorem and proof

Let (e_i)_i≥0 be the unit basis in ℓ1(N_0). Put
`v_i=(1−1/i)e_0+(1/i)e_i, i≥1;quad K=\overline{\operatorname{conv}}\{e_0,v_1,v_2,\ldots\}.`
All coordinates are nonnegative and ℓ1 norm is 1. As v_i→e_0, the generating set is compact and its closed convex hull in a Banach space is compact; directly, replacing all vertices v_i with i>N by e_0 changes any finite convex combination in ℓ1 norm by at most 2/(N+1), giving total boundedness, and K is closed in complete ℓ1. Embed ℓ1 linearly isometrically into L1[0,1] via disjoint intervals I_i of positive lengths and coordinate basis e_i↦1_{I_i}/|I_i|. Hence K is a compact convex subset in the exact class of the question.

1. Finite magnitude. Map each x∈K to J(x) in the Hilbert space ⊕_{i≥0}L²([0,1]) by J(x)_i=1_{[0,x_i]} (endpoints irrelevant). Then
`||J(x)||²=Σ_i x_i=1,quad ||J(x)−J(y)||²=Σ_i |x_i−y_i|=||x−y||_1.`
For any scale t>0 and any finite signed weights q_j at points x_j∈K with Σ_j q_j=1, use the exponential power series of the real Hilbert inner product and its tensor powers:
`Σ_{jk}q_jq_k exp(−t||x_j−x_k||_1) = e^{-2t} Σ_{m=0}^∞(2t)^m/m! ||Σ_j q_j J(x_j)^{⊗m}||² ≥ e^{-2t}.`
Convergence follows from finite weights and ||J(x)||=1; each term nonnegative, and m=0 is exactly 1. This is the known constant-sphere bound in Pendyala, included here for self-containment. For a finite positive-definite metric space magnitude is reciprocal of minimum signed mass-one kernel energy; for compact positive-definite spaces it is supremum of finite-subset magnitudes (see Meckes p1). Therefore for every t>0, `1≤Mag(tK)≤e^{2t}<∞`. In particular Mag(K)≤e², and K even has the one-point property at small scale.

2. Infinite first intrinsic volume. Let F_N=span(e_0,...,e_N), interpreted inside the same L1 embedding. The finite simplex C_N=conv(e_0,v_1,...,v_N) is contained in K∩F_N. In fact equality holds: because nonnegative coordinates and tail coordinates vanish on F_N, any sequence of convex combinations approximating a point of K∩F_N can replace tail vertices by e_0 with error equal to twice its tail ℓ1 coordinate sum tending to zero. But only containment is needed, by monotonicity of μ_1^F_N (Meckes immediately before Cor1.4). Coordinate 0 ranges [0,1] since v_1=e_1 and e_0 present; coordinate i=1,...,N ranges [0,1/i]. Thus in the finite ℓ1^{N+1} direction space F_N,
`μ_1^{F_N}(K∩F_N)≥μ_1^{F_N}(C_N)=2 V'_1(C_N)=2(1+Σ_{i=1}^N1/i)→∞.`
This uses the original exact normalization and ambient finite-dimensional section definition; C_N has codimension one but Cor2.4 includes arbitrary compact convex sets, and even in its affine hull the intrinsic first valuation is consistent. Taking sup yields μ_1^{L1}(K)=∞.

All conditions of Conj1.5 met. Thus finite magnitude does not imply finite first Holmes–Thompson intrinsic volume. The other direction from Cor1.4 remains valid. Rescaling K by a positive constant leaves infinite μ_1 and makes magnitude arbitrarily close to one (upper exp(2t)). No characterization of all compact convex subsets of $L_1$ is claimed.

## Related Work

Pendyala, *Thirteen Results in Magnitude Theory* ([arXiv:2610.13958v1](https://arxiv.org/abs/2610.13958v1)), Theorem 3.1 and §5, developed the spherical magnitude estimate and finite-simplex examples used here. On 10 December 2026, Zixuan He, [*A compact convex L1 set with finite magnitude and infinite Holmes–Thompson width*, Theorem 1](https://worldresearchstate.com/research/papers/WRS-P006993/v/1/) ([doi:10.5281/zenodo.25066236](https://doi.org/10.5281/zenodo.25066236)), already refuted the converse direction of Conjecture 1.5 using a product of simplices with summable masses and increasing block sizes. He additionally establishes the first intrinsic-volume formula by actual affine sections, the exact first variation, an all-scale product law and growth bounds for his construction. The single converging-vertex simplex above is an alternative construction giving the same negative answer, not the first resolution of the conjecture.
