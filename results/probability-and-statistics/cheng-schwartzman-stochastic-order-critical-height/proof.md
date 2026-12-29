# Stochastic ordering of Gaussian critical-point heights (2018)

Alexey Kravatskiy

## 1. Model and notation

Let N≥1, and let X be the centered, unit-variance, smooth isotropic Gaussian field on R^N or the unit sphere S^N considered in the source. Smoothness is the source's Kac–Rice regularity condition (slightly stronger than C^2 and implied there by C^3); the covariance derivative assumptions of the source hold. Its critical-point index is the number of negative eigenvalues of the Hessian. The probability law of a typical critical height of index i is the law on R whose survivor function is the ratio of the expected count of index-i critical points above level x to the expected count at every height, both in the same unit-volume domain. This is the source's (1.2)–(1.3), through the Kac–Rice formula, with density h_i(x). The ratio is not the distribution of X conditioned on gradient zero alone; determinant weighting is essential.

For a real c≥−1/N, GOI(c) denotes the centered real symmetric Gaussian N×N matrix M with covariance

Cov(M_ab,M_cd)=(δ_ac δ_bd+δ_ad δ_bc)/2+c δ_ab δ_cd.

The matrix is nondegenerate iff c>−1/N, and at equality its trace is identically zero. If c>−1/N, its ordered eigenvalues λ_1<...<λ_N have joint density (source v1 Theorem 2.2, Eq. (2.6), p.5)

  f_c(λ)=d_{N,c} Δ(λ) exp[−Q_c(λ)/2],
  Δ(λ)=∏_{a<b}(λ_b−λ_a),
  Q_c(λ)=∑λ_a²−q(∑λ_a)², q=c/(1+Nc),

on the strictly ordered chamber and zero outside. The normalizer d_{N,c} is strictly positive and finite. Q_c is positive definite because the matrix I−q 11^T has eigenvalue 1/(1+Nc)>0 in the direction 1 and 1 on its orthogonal complement. We use only this known source density, not a new random-matrix theorem.

Let H denote the Hessian divided by its positive source scaling factor, a constant whose power cancels in the count ratio. Write b>0 for the conditional shift coefficient and c_0>0 for the covariance parameter of its unconditional law. In both of the source's parameter spaces,

 H ∼ GOI(c_0),  Cov(H_ab,X)=−b δ_ab,  H | (X=x) ∼ GOI(c_0−b²)−b x I.

The gradient is independent of (X,H). In R^N, Cov(X(s),X(t))=ρ(‖s−t‖²); ρ'=ρ'(0)<0, ρ''=ρ''(0)>0, κ=−ρ'/√ρ'', source v1 Lemma 3.1 p.8 and Lemma 3.3 p.9, v3 Lemmas 3.2 and 3.4 pp.7–8. Here H=∇²X/√(8ρ''), c_0=1/2, b=κ/√2, c=c_0−b²=(1−κ²)/2≥−1/N. The exact feasibility condition is κ²≤(N+2)/N. In S^N, write covariance C(〈s,t〉), C'=C'(1)>0, C''=C''(1)>0 as assumed by the source. In the v3/final notation η=√(C'/C''), κ=C'/√C'', and H=∇²X/√(2C''), c_0=(1+η²)/2, b=κ/√2, c=(1+η²−κ²)/2≥−1/N. The exact feasibility condition is κ²−η²≤(N+2)/N. In v1, the corresponding symbols κ_1=η² and κ_2=κ² are used, Lemmas 4.1 and 4.3 pp.16–17. We never assume the stronger Fyodorov-Schoenberg restriction c≥0; the negative-c and trace-zero boundary cases are included.

For an integer i between zero and N, define for t∈R

 K_{N,c,i}(t) = E[ |det(M−tI)| 1_{index(M−tI)=i} ], M∼GOI(c).

Then, with φ(x)=(2π)^(-1/2) exp(−x²/2),

 h_i(x) = φ(x) K_{N,c,i}(b x)/Z_i,
 Z_i = E[|det H| 1_{index(H)=i}] >0.       (1)

Equality follows from the source's Kac–Rice formula and Gaussian conditional law; both apply on the boundary as the source treats it in v1 Theorem 3.12 and Corollary 3.13 (p.15), Theorem 4.10 and Corollary 4.11 (pp.20–21), v3 §3.5 and §4.5. More directly, condition the original determinant-weighted joint Gaussian law on X: the gradient independent, and evaluation at critical heights by Kac–Rice divides by Z_i; conditional matrix law is valid with possibly singular covariance. Thus (1) holds including c=−1/N, with determinant event integrated against the traceless Gaussian law. The unconditional GOI(c_0) is strictly nondegenerate, so all sign-index chambers are nonempty open sets with positive Gaussian mass, and Z_i is finite and strictly positive. Formula (1) gives a continuous version of h_i: its integrand is continuous in t for every fixed matrix since determinant vanishes when an eigenvalue crosses t, and on compact t intervals it is dominated by a polynomial in its norm. In particular comparisons at all heights can be made from these densities and their survivor laws.

## 2. Ordered critical height laws in every dimension

The argument does not condition on the height before using the eigenvalue distribution. It therefore bypasses the potentially negative conditional parameter c. Let λ=(λ_1,...,λ_N) be the ordered eigenvalues of the unconditional positive-parameter GOI(c_0) Hessian H. For each index i let ν_i be the determinant-weighted probability distribution of λ on the chamber

 C_i={λ_1<...<λ_i<0<λ_{i+1}<...<λ_N},

interpreting the missing ends at i=0,N in the usual way. Its density is proportional on C_i to

 w(λ)= (∏_{j=1}^N |λ_j|) Δ(λ) exp[−(∑λ_j²)/2+q_0(∑λ_j)²/2],
 q_0=c_0/(1+Nc_0)>0.                 (5)

This distribution arises in Kac–Rice because the determinant weight depends only on λ. It is not the unweighted eigenvalue law conditioned on the number of negative eigenvalues. All moments are finite.

We prove ν_{i+1} is stochastically smaller than ν_i in the coordinatewise multivariate order. For clarity, write x∧y and x∨y for coordinatewise minima and maxima. The weight (5) is multiplicatively supermodular (multivariate totally positive of order two) on the ordered chamber:

 w(x)w(y)≤w(x∧y)w(x∨y).              (6)

Indeed, coordinatewise one-variable factors such as ∏|λ_j| exp(−(1−q_0)∑λ_j²/2) cancel exactly in (6). The remaining Gaussian factor is exp(q_0∑_{j<k}λ_jλ_k), whose logarithm is supermodular: in the nontrivial crossing case x_j≤y_j and x_k≥y_k, the difference between the sum of products at min,max and original equals (y_j−x_j)(x_k−y_k)≥0. For each Vandermonde factor λ_k−λ_j with j<k, ordered vectors guarantee positivity at both coordinatewise extrema. When the two coordinates have the same ordering in x,y, the product is preserved; in the crossing case x_j≤y_j and x_k≥y_k,

 ( (x∧y)_k−(x∧y)_j ) ( (x∨y)_k−(x∨y)_j )
 − (x_k−x_j)(y_k−y_j)
 = (y_j−x_j)(x_k−y_k)≥0.

The other crossing case follows by interchanging x and y. Multiply this inequality over pairs, proving (6); there is no need to take derivatives across the zero determinant surface.

Fix i<N and consider the common sign-constrained region S_i=C_i∪C_{i+1}, in which all coordinates except coordinate i+1 have prescribed signs, and coordinate i+1 is any nonzero value compatible with strict ordering. This region is closed under coordinatewise minima and maxima: strict coordinate ordering is preserved by each operation, the other fixed signs are unchanged, and the exceptional coordinate remains nonzero. Intersect with any bounded product grid avoiding zero; with its coordinate order the resulting finite nonempty region is a distributive lattice. On this lattice the positive weights satisfy (6). The classical FKG inequality (Fortuin–Kasteleyn–Ginibre, Comm. Math. Phys. 22 (1971), 89–103, DOI https://doi.org/10.1007/BF01651330; Karlin–Rinott J. Multivariate Anal. 10 (1980), 467–498, https://doi.org/10.1016/0047-259X(80)90065-2) implies that the normalized weights on S_i have nonnegative covariance for increasing functions. Pass to the continuous law by Riemann sums on a sequence of finer bounded grids, then send the bound to infinity. The weight and each bounded continuous test function are continuous off finitely many chamber hyperplanes; extending by zero outside S_i makes the integrand Riemann integrable on each compact box since all boundaries are measure zero. The same holds for the indicator {λ_{i+1}>0}. Tails vanish by integrability of (5). This supplies the continuous application without needing a strict-positivity extension on a noncompact domain. The lattice inequality itself is a known tool, not a new contribution.

Apply this association inequality to any bounded coordinatewise increasing continuous f and B=1_{λ_{i+1}>0} under the distribution proportional to w on S_i. Since both sign events have positive probability, it gives

 E[f|B=1]≥E[f|B=0], hence  ∫f dν_i≥∫f dν_{i+1}.       (7)

This is the required coordinatewise stochastic ordering. In particular, bounded truncated coordinate tests followed by dominated convergence give E_{ν_i}λ_j≥E_{ν_{i+1}}λ_j for every j. The inequality for j=i+1 is strict because that coordinate is strictly positive a.s. under ν_i and strictly negative a.s. under ν_{i+1}. Thus the corresponding expected traces are strictly ordered.

Relate the height to this regression. Cov(X,H_ab)=−bδ_ab and the diagonal covariance block of H equals I_N+c_0 11^T, while off-diagonal entries are independent of (X, diagonal entries). Invert that diagonal block or use its eigenvalue on the all-ones vector to obtain the exact Gaussian decomposition

 X = −b/(1+Nc_0) tr H + R,
 R independent of H and Gaussian, Var R=1−N b²/(1+Nc_0)≥0.        (8)

At the trace-zero conditional boundary the right variance is zero; (8) remains valid with R=0. The Kac–Rice reweighting by |det H|1_{index H=i} changes only the distribution of H, leaving R independent with the same law. Therefore a critical height Y_i of index i has the distribution

 Y_i = −b/(1+Nc_0) ∑_{j=1}^N L_{i,j}+R,     L_i∼ν_i, R independent.

For any increasing bounded continuous g on R, the function f(λ)=E[g(−b/(1+Nc_0)∑λ_j+R)] is bounded, continuous and coordinatewise decreasing (also if R=0). Apply (7) to −f. It follows that E[g(Y_i)]≤E[g(Y_{i+1})]. The bounded continuous monotone tests characterize one-dimensional stochastic order (approximate step functions monotonically or use continuity points and right continuity). By transitivity,

 Y_i ≼_st Y_j for every 0≤i<j≤N,
 i.e. ∫_x^∞ h_i(u)du ≤ ∫_x^∞ h_j(u)du for every x∈R.        (9)

The means are finite and strictly increasing by the strict trace mean comparison and b>0 in (8). Since X↦−X interchanges index i and N−i under determinant weighting, Y_{N−i} has the reflected law of Y_i. Consequently E[Y_i] is negative for i<N/2, zero if i=N/2, and positive if i>N/2. This also answers the mean sign expectation noted in v1, but is a companion of (9), no additional original count. We do not assert likelihood-ratio ordering, pointwise strict survivor inequality at every u in singular cases, or classification of modes/variances.


## Original question and related work

Cheng and Schwartzman [*Expected Number and Height Distribution of Critical Points of Smooth Isotropic Gaussian Random Fields*](https://escholarship.org/content/qt5gg6794n/qt5gg6794n_noSplash_8e0ecf025d2555abaf88748aea4b6d30.pdf#page=21), Bernoulli 24(4B) (2018), 3422–3446, §5 p.3442, expressly ask to establish stochastic ordering between critical heights of indices i<j. Their GOI density, Kac–Rice formulas, and conditional boundary analysis are the established starting point. The association tool is classical FKG ([1971](https://doi.org/10.1007/BF01651330)) and MTP2 ([Karlin–Rinott 1980](https://doi.org/10.1016/0047-259X(80)90065-2)). The determinant-weighted unconditional sign-chamber reduction gives the full fixed-dimension distribution order. Azaïs–Delmas [2019/2022](https://arxiv.org/abs/1911.02300v3) p11 Fig1 and Eq26 already imply the separate central Gaussian conjecture is false: in dimension4, the Bargmann–Fock field's central height density is a Gaussian tilt of a scaled non-Gaussian central GOE5 eigenvalue density. No new claim is made for that separate conjecture. Their [2026 landscape complexity paper](https://arxiv.org/abs/2503.20397v1) concerns large-dimensional unnormalized expected counts. Kuriki–Matsubara–Iso [2026](https://arxiv.org/abs/2607.23903v1) develop exact numerical integral formulas, rather than a full normalized stochastic comparison. No variance, mode, anisotropic model, or strict all-threshold assertion here.

## AI Usage
OpenAI Dot developed the stochastic-ordering argument and prepared the exposition.

## AI Reviewers
A different OpenAI Dot research agent independently checked the original question, complete proof and scoped priority. No formal verification or human review is claimed.
