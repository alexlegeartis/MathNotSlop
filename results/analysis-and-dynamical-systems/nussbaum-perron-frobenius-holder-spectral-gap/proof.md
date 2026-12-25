# A Hölder spectral gap for Nussbaum's positive operator (2001)

## Related Work and primary source

Roger D. Nussbaum, *Periodic Points of Positive Linear Operators and Perron-Frobenius Operators*, Integral Equations and Operator Theory **39** (2001), 41–97, DOI [10.1007/BF01192149](https://doi.org/10.1007/BF01192149). Author full PDF [p. 83, PDF p. 43](https://sites.math.rutgers.edu/~nussbaum/Pubs/periodicIEOT.pdf#page=43), visually inspected p. 83. The conjecture after Corollary 5.2 is:

> If k > 1 and A is given by eq. (31), we conjecture that there exists λ > 0 such that ρ(A_λ) < 1 = r(A).

Equation (31), printed p. 80, defines A on X=C([0,1]) by
\[
(Af)(t)=t f((1-t)^k)+(1-t)f(t^k)\qquad (0\le t\le1),
\]
where k is a real number at least 1. X_λ is the ordinary Hölder Banach space on [0,1], with norm sup|f|+[f]_λ, 0<λ≤1; A_λ is its restriction. In the paper ρ is the essential spectral radius defined using the measure of noncompactness, whereas r is the usual spectral radius. Remark 5.2 and equation (30) give the derivative-sum criterion used below. The source Corollary 5.2 already proves the conclusion for all 0<λ≤1 and k>2−δ for some δ>0. Corollary 5.3 establishes the uniqueness/algebraic simplicity of peripheral eigenvalue 1 on X, independent of the missing spectral-gap claim. At k=1 the fixed space is infinite-dimensional, as explicitly observed immediately after the conjecture. These are credited; no novelty claim for them.

The later general positive-eigenvector theory, including Nussbaum (2016), is distinct. No exact all-k solution was located in the literature screened.

## Theorem

For every real k>1, define s(t)=min(t,1−t). Let
\[
a_k=\max_{0\le t\le1}\frac{(As)(t)}{s(t)},
\]
where at 0,1 the quotient is defined to be zero. Then a_k<1. Set
\[
\lambda_k=\min\{1,\ -\log(a_k)/(2\log k)\}>0.
\]
For every 0<λ≤λ_k, ρ(A_λ)<1. More strongly, there exist C<∞ and η∈(0,1), depending only on k,λ, such that
\[
\| A_\lambda^n-\Pi \|_{X_\lambda\to X_\lambda}\le C\eta^n,
\qquad \Pi f=f(0)\,1.
\]
This answers the entire 2001 conjecture for every real k>1; no assertion that λ_k is sharp or that all λ≤1 work in the previously unproved range.

## Proof

Write w_1(t)=(1−t)^k, b_1(t)=t; w_2(t)=t^k, b_2(t)=1−t. Then A is a positive sup-norm contraction, A1=1, so r(A)=1. It maps X_λ to itself since weights and maps are Lipschitz. Both A s and s are symmetric under t↦1−t.

**1. A strictly contracted folded distance.** For 0<t<1/2, s(t)=t and s(t^k)=t^k, while s((1−t)^k)≤1−(1−t)^k. Hence
\[
\frac{(As)(t)}{s(t)}
\le (1-t)t^{k-1}+1-(1-t)^k
=1-(1-t)\{(1-t)^{k-1}-t^{k-1}\}<1.
\]
At t=1/2 the exact quotient equals 2^{1−k}<1. The displayed upper bound tends to zero as t↓0 for k>1, and symmetry gives the other endpoint. The continuously extended quotient therefore attains a maximum a_k strictly between 0 and 1. This also handles arbitrarily small k−1 without any uniform-in-k claim.

**2. A positive weight for the derivative cocycle.** Fix 0<λ≤λ_k and put q=k^λ a_k<1. Define the positive continuous-function operator
\[
(B_\lambda h)(t)=t\,k^\lambda(1-t)^{(k-1)\lambda}h((1-t)^k)
 +(1-t)\,k^\lambda t^{(k-1)\lambda}h(t^k).
\]
It is the weighted local derivative operator. Since |w'_i|≤k,
\[
B_\lambda s\le k^\lambda As\le qs.
\]
At both endpoints B_λ1=0: the positive-probability map has derivative zero, and the other probability is zero. Its continuity gives ε∈(0,1/2) with B_λ1≤1/2 when s≤ε. On s≥ε choose a finite positive M sufficiently large that M(1−q)ε>max_{t∈[0,1]} B_λ1(t), e.g. M=(1+\|B_λ1\|_∞)/((1−q)ε). For h=1+Ms,
\[
B_\lambda h-h\le B_\lambda1-1-M(1-q)s<0
\]
on the whole interval: near endpoints the first summand is ≤−1/2, and away from them the choice of M suffices. Since h is strictly positive and the quotient continuous on a compact interval,
\[
r_0=\max_t (B_\lambda h)(t)/h(t)<1.
\]
By positivity and 1≤h,
\[
0\le B_\lambda^m1\le B_\lambda^m h\le r_0^m h.
\]
Here no weight vanishing at an endpoint is used as a Banach norm; h is bounded and bounded below.

**3. The exact source criterion.** Expanding A^m f(t) as a sum over all 2^m finite words I in {1,2}, denote the composed map by w_I and its path probability by b_I. Chain rule gives
\[
(B_\lambda^m1)(t)=\sum_{|I|=m}b_I(t)|w'_I(t)|^\lambda.
\]
All maps are C^1 on [0,1]: for k>1 the power derivative extends continuously at zero. Thus
\[
\sup_t\sum_{|I|=m}b_I(t)|w'_I(t)|^\lambda
\le (1+M/2)r_0^m.
\]
For sufficiently large finite m this is <1=r(A)^m. This is precisely Nussbaum's equation (30), which by his Remark 5.2 and Theorem 5.1 implies ρ(A_λ)<1. In fact applying the essential-radius estimate of Remark 5.2 to A^m and taking m-th roots gives ρ(A_λ)≤r_0<1. The original structural criterion is credited in full.

**4. An independent operator norm argument and the quantitative convergence companion.** This also proves the conjecture without reliance on the identification of noncompactness radii. Let g=Af. The formula shows g(1−t)=g(t), and g(0)=f(0). Also [Af]_λ≤k^λ[f]_λ+2||f||∞, by separating variation in f and in the two weights. Therefore |g(t)-g(0)|≤[g]_λ s(t)^λ. Positivity, A1=1, Jensen for λ≤1, and As≤a_k s give
\[
A^n(s^\lambda)\le (A^ns)^\lambda\le a_k^{n\lambda}s^\lambda.
\]
Consequently
\[
\|A^n f-\Pi f\|_\infty
\le [Af]_\lambda,2^{-\lambda} a_k^{(n-1)\lambda}
\quad(n\ge1).
\]

Choose fixed m so C_m:=sup_t Σ_I b_I(t)|w_I'(t)|^λ<1. All finitely many path probabilities are Lipschitz and all w_I' are uniformly continuous. For t,u sufficiently close, replacing each |w_I'(t)| by the supremum of |w_I'| on the interval between t and u changes the sum uniformly by as little as desired; this follows from uniform continuity and Σ b_I(t)=1. Thus choose c∈(C_m,1) and δ>0 with, whenever 0<|t−u|≤δ,
\[
\sum_I b_I(t) \frac{|w_I(t)-w_I(u)|^\lambda}{|t-u|^\lambda}\le c.
\]
In A^m v(t)−A^m v(u) separate weight changes. Their sum divided by |t−u|^λ is ≤Σ Lip(b_I)||v||∞ since |t−u|≤1 and λ≤1. For |t−u|>δ use sup norm instead. We obtain the elementary Lasota–Yorke estimate
\[
[A^m v]_\lambda\le c[v]_\lambda+D\|v\|_\infty
\]
for finite D. Let v=A^{mn}f−Πf, noting AΠ=ΠA=Π. Combining the sup estimate with this recursion,
\[
[A^{mN}f-\Pi f]_\lambda
\le c^N[f]_\lambda +D\sum_{j=0}^{N-1} c^{N-1-j}\|A^{mj}f-\Pi f\|_\infty.
\]
The sup norms are bounded by C_1 a_k^{mjλ}||f||_{X_λ} including j=0 after increasing C_1. Choose any θ strictly between max(c,a_k^{mλ}) and 1. The finite convolution of geometric terms is bounded by C_2 θ^N, including the case c=a_k^{mλ} (then N c^{N−1} is absorbed by the strictly larger θ). This proves operator-norm geometric decay at block times; the finitely many remainders A^r, 0≤r<m, are bounded on X_λ, so the asserted decay holds for all n with η=θ^{1/m}. Since Π has rank one, the essential spectral radius of A_λ is at most η<1. This verifies the defining conjecture directly as well.

At k=1 the formula is A f(t)=t f(1−t)+(1−t)f(t), which maps onto the symmetric functions. Every symmetric Hölder function is fixed; this infinite-dimensional fixed subspace forces essential spectral radius at least one, in agreement with the source. It is not a new question.

## Boundaries and attribution

The Lyapunov function is the folded distance to the absorbing endpoints, and it is used only as a drift witness; the actual norm comparison uses a strictly positive bounded weight. Neither a sharp critical λ nor a global contraction of both maps is claimed. Original k≥2−δ range, criterion Eq. (30), and peripheral eigenvalue result Corollary 5.3 are prior. The quantitative rank-one convergence is a consequence of the newly verified derivative-cocycle estimate and is not separately counted.

**AI Usage.** OpenAI Dot developed the folded-distance drift, strictly positive Lyapunov weight, derivative-cocycle estimate and direct Hölder norm convergence argument, checked the sources and drafted the note.

**AI Reviewers.** A separate OpenAI Dot review independently verified the primary source and proof, including finite-word derivative and Hölder norm arguments. This is not a Lean formalization.
