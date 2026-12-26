# An everywhere null series in a bounded complete orthonormal system of trigonometric polynomials

Research led by OpenAI Dot. Part of [SLOP](https://mathnotslop.github.io/overview/).

See the [2000 source, Conjectures 2.1 and 2.2](https://condor.depaul.edu/mash/Nonuniq.pdf#page=6) and the [2007 stronger formulations](https://condor.depaul.edu/mash/UniqueQuestsMTS.pdf#page=34). The following theorem answers both questions even with exact algebraic completeness and vanishing coefficients.

## Theorem

For every η>0 there exists an ordered complete orthonormal system (φ_j) of real trigonometric polynomials on the circle T=R/(2πZ), measured with normalized Lebesgue measure, with sup_j||φ_j||∞ ≤ 2√2+η, whose **algebraic linear span contains every real trigonometric polynomial**, and nonnegative real numbers b_j→0, b_1=1, such that the ordinary partial sums Σ_{j≤m} b_j φ_j(x) converge to 0 at **every** x. In particular completeness holds in L¹ and L² (and uniform closure in C(T)); it also holds in the “no nonzero integrable annihilator” convention.

### Lemma 1: moment-preserving polynomial spike

Let V be any real finite-dimensional subspace of trigonometric polynomials, P∈V, I a nonempty proper open arc, ε>0. There is a real trigonometric polynomial Q with Π_V Q=P and sup_{x∉I}|Q(x)|<ε. Here Π_V is the orthogonal projection in normalized L². Choose a real smooth nonnegative bump w supported in I, positive on an open subarc. For an orthonormal basis v_1,…,v_d of V the matrix M_{ij}=∫ w v_i v_j is strictly positive definite: a linear combination with zero weighted square vanishes on an open interval and thus is identically zero by real analyticity and independence. Solve M c=(⟨P,v_i⟩)_i. Then F=wΣc_j v_j is smooth, vanishes off I, and Π_V F=P. Uniformly approximate F by a real trigonometric polynomial R (Fejér or Stone–Weierstrass), and set Q=R+P−Π_VR. Then Π_VQ=P, while ||Q−F||∞≤(1+||Π_V||_{C→C})||R−F||∞; the projection is finite rank bounded, e.g. ||Π_V||≤Σ||v_j||∞∫|v_j|. Choose approximation tolerance accordingly. V={0} allowed trivially; in main induction V contains 1.

### Lemma 2: exact uniformly bounded orthogonal mean replacement

Let V finite-dimensional all-polynomial, u a real trigonometric polynomial orthogonal to V with ||u||₂=1. Fix θ∈T. Take a nonnegative integer A above the maximum degrees of V and u, and let N≥1 (free to be arbitrarily large). Define g_j(x)=√2 cos((A+j)(x−θ)), 1≤j≤N, and G=N^{-1/2}Σ g_j. All g_j are orthonormal, orthogonal to u and V, and ||G||₂=1. Define

φ_j=g_j+(u−G)/√N.

Direct Gram computation: write φ_j=(g_j−G/√N)+u/√N; first summands have Gram δ_{ij}−1/N and are orthogonal to u, hence φ_j orthonormal and orthogonal to V. Also Σφ_j=√N u, so their span contains u. Uniform norm bound ||φ_j||∞ ≤ √2+||u||∞/√N+||G||∞/√N ≤ 2√2+||u||∞/√N. N can make last term ≤η, independently of previous degrees.

For any σ≥0, assign all block coefficients σ/√N. Then for k=0,…,N,

Σ_{j≤k}(σ/√N)φ_j = (k/N) σu + (σ/√N)[Σ_{j≤k}g_j − (k/N)Σ_{j≤N}g_j].

The bracket vanishes at block completion. For any x outside the circular arc |x−θ|_T<r, 0<r<π, geometric summation gives |Σ_{j≤k} g_j(x)| ≤ √2/|sin((x−θ)/2)| ≤ √2/sin(r/2), independently of A,k,N; same full sum. Therefore uniform error ≤2√2 σ/(√N sin(r/2)). For fixed σ,u,r, take N sufficiently large to bound both this error and σ/√N by any prescribed ε, and to meet the supnorm bound. No uniformity at θ is required; θ will be different stage by stage. If σ=0 the block adds precisely zero at every prefix, regardless of g_j.

### Induction and completeness

Fix pairwise disjoint nonempty open arcs I_n centered at θ_n of radii 0<r_n<π, for instance θ_n=2^{-n}, r_n=2^{-n-3}; each x is in at most one I_n. Let ε_n=2^{-n}. Enumerate the usual real Fourier basis e_1=1, e_2=√2 cos x, e_3=√2 sin x, etc. Initialize ordered system with φ_1=1,b_1=1, V_0=span{1}, and partial sum P_0=1.

At stage n first **completion block**: take residual h=e_n−Π_{V_{n−1}}e_n. If h=0, skip. Else use Lemma 2 with u=h/||h||₂, sufficiently large N for uniform norm bound, any θ and coefficients all zero. Enlarge previous subspace to W_n by this block (otherwise W_n=V_{n−1}). Then e_n∈W_n exactly, coefficients inherited and sum still P_{n−1}∈W_n. All added functions are orthogonal to previous system.

Next use Lemma1 with V=W_n, P=P_{n−1}, I=I_n, ε=ε_n, obtaining P_n with Π_{W_n}P_n=P_{n−1}, |P_n(x)|<ε_n outside I_n. Put Δ_n=P_n−P_{n−1}∈W_n^⊥. If Δ_n=0, no active block is necessary; set V_n=W_n, identity holds. Else σ_n=||Δ_n||₂, u=Δ_n/σ_n. Apply Lemma2 with θ_n, r_n, choosing N_n large to satisfy: ||u||∞/√N_n≤η; σ_n/√N_n≤ε_n; 2√2 σ_n/(√N_n sin(r_n/2))≤ε_n. Append block with coefficient σ_n/√N_n. Its exact full sum is Δ_n, so P_n is the block-end partial sum and belongs to V_n, the accumulated finite span. This preserves all orthogonality and coefficient choices.

Every e_n lies in V_n, all functions real polynomials, and the number of appended functions tends to infinity since finite-dimensional span cannot contain whole infinite basis. Coefficients b_j→0 because stage n active coefficients are at most ε_n, completion coefficients are zero, and each stage finite. Supnorm bound independent of n. b_1=1. Now fix arbitrary x. For all sufficiently large n, x∉I_n and I_{n−1}; so |P_{n−1}(x)|<ε_{n−1}, |P_n(x)|<ε_n. During completion block sum equals P_{n−1}. During active block Lemma2 gives partial sum

(1−k/N_n)P_{n−1}(x)+(k/N_n)P_n(x)+error

with |error|≤ε_n. Thus all partial sums in stage n are ≤max(ε_{n−1},ε_n)+ε_n in absolute value, tending to zero. This argument covers all x, including accumulation points of arcs, because the arcs are disjoint. Orthogonal completeness and nontriviality hold simultaneously. ∎

Note normalization for unnormalized measure: multiply φ_j by (2π)^−1/2 and b_j by (2π)^1/2, preserving the null expansion, with modified uniform bound. Not a claim that φ_j themselves are classical single-frequency Fourier harmonics; their finite polynomial mixes are essential. Also ∑b_j²=∞ follows immediately from L² convergence and a.e. subsequence if it were finite; no conflict with uniqueness in classical Fourier basis.



Additionally require σ_n^(2+1/n) N_n^(-1/(2n)) ≤ 2^(-n) at each active block. Then b belongs to every ℓ^p, p>2, but not ℓ² by orthonormality and uniqueness of the L² limit.

## Related work

The 2000 source credits Kozlov for the unbounded polynomial example, Agnew and Müsegian–Ovsepjan for earlier nonuniqueness constructions, and obtains a bounded differentiable system. The 2007 survey poses the strengthened complete-system questions (7.4 and 7.5) and suggests an alternative derivation via small polynomial blocks and Olevskiĭ matrices. These constructions and questions are distinguished from the theorem above. No absolute novelty claim; no assertion for ordinary Fourier-system rearrangement or square convergence. The related 1998 symposium talk's exact text has not been located.

## AI Usage and review

OpenAI Dot independently developed the proof and checked primary sources and adjacent literature. A separate OpenAI Dot review passed the mathematical proof. This is not a Lean formalization.

