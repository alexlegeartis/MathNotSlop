# Gaussian prime marks and the failure of Lindeberg necessity (1956)

## Original question

Shapiro, [Distribution functions of additive arithmetic functions (1956), p. 427](https://www.pnas.org/doi/pdf/10.1073/pnas.42.7.426#page=2), asks whether a strongly additive real function with B_N→∞ and a normalized standard Gaussian empirical law must satisfy the Lindeberg condition. Set A_N=∑_{p≤N} f(p)/p, B_N²=∑_{p≤N} f(p)²/p and L_N(ε)=B_N⁻²∑_{p≤N, |f(p)|>εB_N} f(p)²/p.

## Answer

No. There exists a deterministic strongly additive real function with A_N convergent, B_N²=log N+O(1), the full normalized Gaussian empirical limit, and L_N(ε)→E[(G²−ε²)_+]>0 for every fixed ε>0, where G is standard Gaussian.

## Proof

Take iid standard Gaussian marks G_p on primes and define f(n)=∑_{p|n}√log(p) G_p. We prove that almost every fixed assignment works.

**Annealed Gaussian law.** Conditional on n, f(n)/√log N is Gaussian with variance log rad(n)/log N. For n uniform on 1..N, log n/log N→1 in probability and E[log n−log rad n]≤∑_p∑_{a≥2}log(p)/p^a<∞. Therefore the variance converges in probability to 1, and for every bounded continuous test function h the expectation over marks of F_{N,h}=N⁻¹∑h(f(n)/√log N) tends to the Gaussian integral.

**Almost-sure empirical law.** If h is L-Lipschitz, F_{N,h} is a Lipschitz function of the finite vector of marks with squared Lipschitz constant at most L² C/log N, C=∑_p log(p)/p². Indeed the coefficient of |G_p−G'_p| in the triangle bound is at most L√log(p)/(p√log N), and Cauchy–Schwarz gives the bound. Gaussian concentration implies P(|F−EF|>η)≤2 exp(−η² log N/(2L² C)). Along N_j=⌊exp(√j)⌋ these probabilities are summable. Apply Borel–Cantelli to countable lower and upper piecewise-linear Lipschitz approximants to indicators of rational half-lines, with rational widths and error levels. Squeezing and continuity then yield almost surely C_{N_j}(t)→Φ(t) at every real t, where C_N is the empirical CDF normalized by √log N. For N_j≤N<N_{j+1}, put t_j=t√(log N/log N_j). The first N_j sample points are unchanged, so (N_j/N)C_{N_j}(t_j)≤C_N(t)≤(N_j/N)C_{N_j}(t_j)+(N−N_j)/N. Since t_j→t and N_{j+1}/N_j→1, the full sequence converges.

**Original normalization.** Independent centered series ∑√log(p)G_p/p and ∑(log p)/p(G_p²−1) have summable variances. They converge almost surely, and Mertens' estimate gives A_N→A∞ and B_N²=log N+O(1). The deterministic affine normalization under A_N,B_N now preserves the Gaussian law.

**Positive Lindeberg limit.** For p>N^{1/2}, |G_p|≥2ε implies |f(p)|>εB_N eventually. The centered series for (log p)/p times G_p²1_{|G_p|≥2ε} converges almost surely. By subtracting its sums at N and N^{1/2} and using Mertens' estimate, liminf L_N(ε)≥(1/2) E[G²1_{|G|≥2ε}]>0. Countably many rational ε and monotonicity yield the result simultaneously for all ε>0.

More precisely the weighted finite measures (1/log N)∑_{p≤N}(log p)/p G_p² δ_{(log p/log N,G_p)} converge weakly almost surely to uniform du on [0,1] times g²γ(dg). The centered series argument applied to rational rectangles, Mertens' estimate, total mass convergence, and marginal cutoffs prove this convergence. The boundary of |g|√u>ε has zero limiting mass, and B_N/√log N→1 allows the moving threshold to be sandwiched. Thus L_N(ε)→∫₀¹E[G²1_{|G|√u>ε}]du=E[(G²−ε²)_+]. One fixed realization of the probability-one event gives the asserted deterministic arithmetic function.

## Scope

The 1956 conjecture asks necessity without a small-prime truncation hypothesis. The established class H converse in Elliott (1980), Theorem 12.2, is not contradicted, as B_{N^c}²/B_N²→c. The prime-power normalization in Hildebrand's 1987 repetition differs by bounded absolute-mean and squared-scale sums, by finite expectation of the sums over p^a, a≥2. The strict cutoff convention in Shapiro is equivalent by replacing N by N−1 throughout.

References are in [refs.bib](refs.bib). The construction and proof were developed by OpenAI Dot and independently reviewed by an AI mathematical reviewer. No human peer review or Lean formalization is claimed.

