# Saloff-Coste 2004: exact cutoff profile in every fixed finite L^p for discrete random transpositions


## Primary and priority

The AIM workshop *Sharp thresholds for mixing times*, December 20–23, 2004, notes p. 2, §3 Speaker III Laurent Saloff-Coste, Open Question 4, first clause: “With respect to all ℓ_p norm, 2<p<∞, the cut-off is 0.5n log n.” Official PDF https://aimath.org/WWN/mixingtimes/mixingtimes.pdf#page=2 ; official workshop date https://aimath.org/pastworkshops/mixingtimes.html . The model here is the original discrete Diaconis–Shahshahani random transposition chain: select two independent uniformly distributed labels, transpose, with probability 1/n the labels coincide and the chain stays put. Distinguish from a chain with independently added holding probability 1/2 and from a pure-transposition periodic chain. The random-to-random clause of the workshop question is not counted (Bernstein–Nestoridi 2017, arXiv:1703.06210, final 2019, together with Subag's lower bound, already resolves the cutoff). 


## Theorem

Let X_t be the above discrete chain started at identity in S_n, π_n uniform. Its density f_{n,t}(σ)=n! P(X_t=σ). Let t_n(c)=floor((n/2)log n+cn), c real fixed, a=e^(-2c), F_n(σ)=number of fixed points. For each fixed finite 1≤p<∞,
\[
\big\|f_{n,t_n(c)}-e^{-a}(1+a)^{F_n}\big\|_{L^p(\pi_n)}\longrightarrow0.
\]
Consequently the normalized L^p distance
\[
D_{p,n}(t_n(c))\longrightarrow
\big( E|e^{-a}(1+a)^Z-1|^p\big)^{1/p},\quad Z\sim {\rm Poi}(1).
\]
In p=1 this is twice the classical TV profile. For every fixed p>1 the profile tends to zero as c→+∞ and diverges as c→−∞, yielding the conjectured cutoff time (n/2)log n with order-n window. The convergence asserted is for each fixed p,c and is not uniform as p→∞. Pure-transposition parity and Poissonized continuous time are not silently identified with this discrete chain.

## Proof

Choose an even integer q≥max(2,p), fixed. Prove density convergence in L^q. We use classical Sn character orthogonality, branching, the hook formula, and Pieri's rule.

1. Fourier expansion and signs. Write λ⊢n, d_λ dimension, χ_λ irreducible character, λ' conjugate. For t>0 the central symmetric chain has exact expansion
\[
f_{n,t}=\sum_{\lambda\vdash n}d_\lambda r_\lambda^t\chi_\lambda,\qquad
r_\lambda=\frac1n+\frac2{n^2}\sum_{(i,j)\in\lambda}(j-i)
=\frac{\sum_i\lambda_i^2-2\sum_i(i-1)\lambda_i}{n^2}.
\]
The trivial term is 1. Conjugation tensors with sign, hence d_{λ'}=d_λ and ||χ_{λ'}||_q=||χ_λ||_q. Also r_{λ'}=2/n−r_λ. If r_λ<0, then r_{λ'}>2/n and
\[
\frac{|r_\lambda|}{r_{\lambda'}}=1-\frac{2}{nr_{\lambda'}}\le1-\frac2n.
\]
All eigenvalues ≤1 because the transition operator is stochastic and self-adjoint. Thus the entire negative-eigenvalue part has L^q norm at most (1−2/n)^t times the sum over positive eigenvalues of d_λ r_λ^t ||χ_λ||_q (including the trivial). We will show that positive sum is bounded uniformly in n for t=t_n(c). The negative part then vanishes, and eigenvalues equal to zero contribute nothing.

2. A character bound uniform in n and all j. Write λ=(n−j,μ) where μ⊢j and μ_1≤n−j. By Pieri, the irreducible representation V_λ occurs inside
W=Ind_{S_{n-j}×S_j}^{S_n}(1⊗V_μ):
indeed λ contains μ and λ/μ is a horizontal strip (λ_i≥μ_i=λ_{i+1}). Put f^μ=dim V_μ. It follows that
\[
d_\lambda\le {n\choose j} f^\mu.
\]
For q even the L^q norm of a character to the q-th power is the invariant dimension of V^{⊗q/2}⊗\overline V^{⊗q/2}. Inclusion of V_λ into W thus gives ||χ_λ||_q≤||χ_W||_q, since tensor products of inclusions are inclusions of representations. No pointwise character domination is assumed.

Let K_j(σ) be the number of σ-invariant j-subsets of [n]. The induced-character formula gives χ_W(σ)=∑_{S:σS=S,|S|=j}χ_μ(σ|_S). The permutation σ|_S is identified with an element of S_j; the character does not depend on the labeling. Pointwise Hölder yields
\[
|\chi_W|^q\le K_j^{q-1}\sum_{S\ {\rm invariant}}|\chi_\mu(\sigma|_S)|^q
\]
(including K_j=0). Take expectations under uniform σ. A fixed j-subset S is invariant with probability 1/{n choose j}; conditionally, σ|_S is uniform in S_j. Symmetry of all S and Cauchy–Schwarz yield
\[
E|\chi_W|^q\le
\big(E[K_j^{2q-2}\mid\sigma S=S]\big)^{1/2}
\big(E_{\tau\in S_j}|\chi_\mu(\tau)|^{2q}\big)^{1/2}.
\]
For integer r≥0, E[K_j^r|σS=S]=E K_j^{r+1}: sum over S of the marked invariant event, using symmetry and the above probability. Burnside lemma identifies E K_j^R (integer R≥1) with the number of Sn orbits on ordered R-tuples of j-subsets. Each orbit is determined by the sizes of the 2^R membership-pattern regions. Each nonempty-pattern size is in {0,...,j} and the empty-pattern size is determined by n. Thus E K_j^R≤(j+1)^{2^R−1}, uniformly in n. Also |χ_μ|≤f^μ and E|χ_μ|²=1 by character orthogonality. Therefore
\[
\|\chi_\lambda\|_q\le (j+1)^A(f^\mu)^{1-1/q},\qquad
A=(2^{2q-1}-1)/(2q).
\]
Use Σ_{\mu⊢j}(f^μ)^2=j!, Hölder with exponents 1/(1−1/(2q)) and 2q, and partition count p(j)≤2^{j-1} (≤2^j suffices). Summing over λ with n−λ_1=j gives the aggregate estimate
\[
\sum_{n-\lambda_1=j}d_\lambda\|\chi_\lambda\|_q
\le {n\choose j}(j+1)^A(j!)^{1-1/(2q)}p(j)^{1/(2q)}
\le n^j(j!)^{-1/(2q)}2^{j/(2q)}(j+1)^A. \tag{1}
\]
The final bound is useful because of the residual factorial in the denominator; simply interpolating character sup norms against L² would lose this summability.

3. Small j and the uniform summable tail. Set δ=1/(4q), s=j/n; consider 1≤j≤δn and r_λ>0. From the eigenvalue formula,
\[
r_\lambda\le ((n-j)^2+j^2)/n^2=1-2s+2s^2,\qquad
\log r_\lambda\le-2s+2s^2 .
\]
At t=floor((n/2)log n+cn), for n sufficiently large that t>0,
\[
r_\lambda^t\le n^{-j}\exp(js\log n+2|c|j+2).
\]
Indeed t≥(n/2)log n+cn−1 and −2s+2s²<0; the floor contributes at most 2 and the c-term at most 2|c|j. Now s log n=s log j−s log s≤δ log j+1/e. By j!≥(j/e)^j, combining with (1), the sum of d_λ r_λ^t ||χ_λ||_q over positive λ with n−λ_1=j is bounded by
\[
(j+1)^A C_{q,c}^{\,j} j^{-j/(4q)}
\]
for a finite constant C_{q,c}; this covers negative and positive fixed c alike. The displayed sequence is summable in j≥1. Hence all positive j in this range give a bounded aggregate, and their contribution over j>H goes uniformly to zero as H→∞.

4. Macroscopic j and all remaining shapes. For j≥δn, take a fixed small η>0. Define long rows λ_i≥η n, number L≤1/η, total α n; remaining m=(1−α)n boxes constitute a tail partition. In counting tableaux, choose which labels go in each long row and which go to the tail (at most (L+1)^n assignments). Each long row, once its labels are chosen, has unique increasing order. The remaining labels form a tail tableau, counted by at most sqrt(m!) because the square of any S_m irreducible dimension is ≤m!. Column constraints across the boundary only reduce this bound. Hence
\[
d_\lambda\le (L+1)^n\sqrt{m!},\qquad
\log d_\lambda^2\le(1-\alpha)n\log n+O_\eta(n).
\]
Here m=0 is allowed, and for n≥2 the inequality follows from m!≤n^m. Use ||χ_λ||_q≤d_λ. The eigenvalue bounds are
\[
r_\lambda\le\frac{\sum_i\lambda_i^2}{n^2}
\le\alpha^2+\eta(1-\alpha)\le\alpha^2+\eta,\qquad
r_\lambda\le\lambda_1/n\le1-\delta .
\]
For positive r_λ let R_η(α)=min(1−δ,α²+η). We claim that choosing η small enough gives a uniform γ>0 with
\[
(1-\alpha)+\tfrac12\log R_\eta(\alpha)\le-\gamma
\quad(0\le\alpha\le1).
\]
For η=0 this expression is strictly negative at every α∈(0,1): ≤1−α+log α<0. Near α=1 the fixed cap 1−δ gives a strictly negative bound, and near α=0 the log of α²+η tends uniformly to very negative values if both α,η are small. On the compact interval between these neighborhoods, continuity in η preserves a strict negative margin. For the chosen η, R_η is bounded below by min(η,1−δ)>0, so replacing 1/2 by t/(n log n) preserves a strict negative margin for large n. Consequently d_λ²r_λ^t≤exp(−γ n log n/2+O_η(n)). There are at most 2^{n−1} partitions, so the sum over all macroscopic j goes to zero. This argument covers a bounded number of long rows, very many short rows, and mixtures thereof without assuming a fixed shape.

Together with steps 1–3, this proves that the total positive absolute L^q Fourier bound is uniformly bounded, that the positive contribution with j>H vanishes in limsup as H→∞, and that all negative eigenvalue terms vanish. No unproved cancellation is used.

5. Exact low-character polynomial. For fixed j and μ⊢j, the hook formula gives
\[
d_{(n-j,\mu)}\sim n^j f^\mu/j!,
\quad
r_{(n-j,\mu)}=1-2j/n+O_j(n^{-2}),
\quad r^t\sim n^{-j}a^j .
\]
For the dimension, hooks below the first row are exactly the hooks of μ; the first-row product is (n−j)! times ∏_{k≤μ_1}(1+μ'_k/(n−j−k+1)), which tends to (n−j)! in ratio. The eigenvalue expansion follows directly from step1; its t-th power follows by t=O(n log n) and fixed j. For every fixed j, step2 bounds all individual low character L^q norms uniformly in n. Therefore, for any fixed H and n≥2H, the sum of all j≤H positive Fourier terms differs in L^q by o(1) from
\[
\sum_{j=0}^H\frac{a^j}{j!}T_{n,j},\qquad
T_{n,j}=\sum_{\mu\vdash j}f^\mu\chi_{(n-j,\mu)},\quad T_{n,0}=1.
\]
All fixed-j eigenvalues are positive for sufficiently large n.

The induced permutation representation Ind_{S_{n-j}}^{S_n}1 on ordered distinct j-tuples has character (F_n)_j, where (z)_j=z(z−1)...(z−j+1). The ordinary branching rule counts multiplicities of λ by the standard skew tableaux of λ/(n−j). For n≥2j its possible shapes are λ=(n−l,ν), ν⊢l, l≤j. The j−l boxes at the far right of the first row and the l boxes of ν lie in disjoint rows and columns; thus the multiplicity is {j choose l} f^ν. Consequently,
\[
(F_n)_j=\sum_{l=0}^j{j\choose l}T_{n,l},
\quad
T_{n,j}=T_j(F_n),\quad
T_j(z)=\sum_{l=0}^j(-1)^{j-l}{j\choose l}(z)_l .
\]
These are the classical Poisson–Charlier factorial polynomials underlying Teyssier's TV result. For any nonnegative integer z,
\[
\sum_{j=0}^\infty \frac{a^j}{j!}T_j(z)
=e^{-a}\sum_{l=0}^{z}\frac{a^l}{l!}(z)_l=e^{-a}(1+a)^z.
\]
Absolute sum is at most e^a(1+a)^z, by the same calculation with all terms in the inner sum nonnegative. It is legitimate to switch summations because the l sum is finite for fixed z.

6. Uniform generating-series tail and conclusion. Under π_n, E(F_n)_l=1 for l≤n (count ordered fixed tuples and multiply by probability they are fixed), zero otherwise. For any b≥1,
\[
E b^{F_n}=\sum_{l=0}^n (b-1)^l/l!\le e^{b-1}.
\]
Also F_n converges in law to Z∼Pois(1), by its factorial moment generating function or the elementary exact fixed-point law. The generating-series tail for j>H tends uniformly to zero in L^q(π_n): on F_n≤R there are finitely many possible z, each with vanishing absolute tail as H→∞; on F_n>R bound absolute tail by e^a(1+a)^{F_n}, and use the above bound for b=2(1+a)^q and 1_{F_n>R}≤2^{F_n-R}. Thus take R→∞ after H→∞. Combining this with the uniform positive Fourier tail and negative bound from steps1–4, and convergence of the fixed low Fourier terms in step5, proves
\[
\|f_{n,t_n(c)}-e^{-a}(1+a)^{F_n}\|_q\to0.
\]
L^p follows because π_n is a probability measure and q≥p. The same exponential moment bound gives uniform integrability of |e^{-a}(1+a)^{F_n}−1|^p (e.g. bound a higher moment), so the asserted profile follows.

As c→∞, a→0 and the profile→0 by dominated convergence (restrict to a≤1). As c→−∞, a→∞; for fixed p>1,
\[
\|e^{-a}(1+a)^Z\|_p=\exp[-a+((1+a)^p-1)/p]\to\infty.
\]
Reverse triangle gives divergence of D_p profile. At p=1, use the known TV profile, or the two Poisson laws with mean 1 and 1+a whose TV tends to 1. Markov contraction of density deviation in L^p makes D_{p,n}(t) nonincreasing in t. Thus for every fixed finite p>2 and every fixed positive distance threshold ε, the corresponding ε-mixing time is (n/2)log n+O_{p,ε}(n), with the exact nontrivial order-n profile above.

## Scope caution

The holding probability 1/n is essential for the parity argument. A transposition at each step without holding alternates parity and has no mixing to uniform Sn. The theorem is specifically discrete time. A rate-one Poissonized chain has mass at identity at least e^{-t}; its L^p density distance is at least (n!)^{1-1/p}e^{-t}−(n!)^{-1/p}. For p>2 this alone prevents the same half-nlogn cutoff in that different time model. No continuous-time result is counted or published here. The workshop's random-to-random clause is also excluded as prior-solved.


Root independent mathematical audit PASS, 2026-12-26 03:33 UTC (ledger receipt): checked Pieri inclusion and tensor moment, marked Burnside moments, Hölder aggregate factorial suppression, macro row tableau cap, sign conjugate suppression, low Charlier polynomial, uniform exponential moment tail. Targeted priority search no later exact finite-p theorem. ★4 queue; no publication yet.
