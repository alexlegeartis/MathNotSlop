# Original question

Peris asks:

> Find operators $T,S\in L(X)$ that respectively admit invariant (Borel) probability measures $\mu,\mu'$ whose topological support is $X$ *Peris (2006), Section 4, p. 2272. (Peris 2006)*

The laws must be ergodic and for each Borel pair $A,B$ there must be full marginal measure sets $X_1,X_2$ with $$\frac1{N+1}\sum_{k=0}^N \mathbf 1_A(T^k x)\mathbf 1_B(S^k y)
  \longrightarrow \mu(A)\mu'(B)
  \quad(x\in X_1,\ y\in X_2).$$ The conull sets can depend on $A,B$. The construction below works on every infinite-dimensional separable Hilbert space. It cannot work on every separable Banach space: Shkarin gives spaces with no frequently hypercyclic operator (Shkarin 2009), whereas Birkhoff on a countable open base shows that even one full-support ergodic law implies frequent hypercyclicity.

# The Gaussian shifts

On $H=\ell^2(\mathbb Z)$ set $c_j=2^{-|j|}$ and $(Tx)_j=(c_j/c_{j+1})x_{j+1}$, with $S=T^{-1}$. These distinct operators are bounded since the ratios and their inverses lie in $[1/2,2]$. For a symmetric circle probability $\sigma$, take the centered real stationary Gaussian sequence $Y$ with covariance $r(k)=\int e^{ik\theta}\,d\sigma(\theta)$ (the finite-dimensional laws exist by positive definiteness). For complex $H$ take $(Y+iY')/\sqrt 2$ for an independent copy $Y'$. The law $\mu_\sigma$ of the sequence after weighting coordinate $j$ by $c_j$ is a Gaussian law on $H$: the expected squared norm is $\sum_j c_j^2$, and each real continuous functional is an $L^2$ limit of finite-coordinate Gaussian functionals. Stationarity gives invariance under both operators.

For $\sigma$ of infinite support, the law has full support. The variance in real direction $x$ is $\int |\sum_j c_j x_j e^{ij\theta}|^2\,d\sigma(\theta)$, with the complex real-part formula having conjugate coefficients and factor $1/2$. The Laurent series is holomorphic on $1/2<|z|<2$ by Cauchy–Schwarz on compact subannuli. If variance vanishes, it vanishes on the whole support of $\sigma$, hence identically by the identity theorem, forcing $x=0$. The Gaussian support theorem identifies the support with the closed range of the covariance square root, so it is all of $H$.

Let $\mu=\mu_m$ for normalized Haar $m$, making the unweighted sequence iid. Let $\nu=\mu_\sigma$ for the symmetrized fair independent digit law on $$K=\left\{\sum_{j\ge2}\epsilon_j2^{-j^2}:\epsilon_j\in\{0,1\}\right\},
 \qquad E=K\cup(-K)$$ modulo $2\pi$. Each digit outweighs its tail, so the fair digit law is atomless. Truncation after digit $N$ covers each fixed $q$-fold sumset $qE$ by at most $2^{q(N+1)}$ intervals of length $O(q2^{-(N+1)^2})$, proving Haar nullity.

# Why the product is the only joining

For $T$ under $\mu$, centered finite-coordinate polynomial autocorrelations vanish at all sufficiently large lags by independence, so their scalar spectral measures are Haar-absolutely-continuous. For $S$ under $\nu$, Wick’s formula cancels terms with no cross-time pair by centering. Each remaining term is a constant times a product of $q\ge1$ covariances $r(\pm k+a)$ with lag $k$ and fixed offsets $a$. Its Fourier measure is supported on $qE$ and dominated in variation, up to a constant, by a convolution of copies of $\sigma$ or its reflection. These convolutions are atomless. For complex Gaussian coordinates apply the same reasoning to real and imaginary parts; cross-covariances between independent copies vanish. Finite-coordinate polynomials are dense by finite-dimensional Gaussian polynomial density and conditional expectation. Fourier uniqueness and continuity of spectral projections give absolutely continuous centered spectrum for $T$ and atomless centered spectrum on the fixed Haar-null Borel set $\bigcup_{q\ge1}qE$ for $S$. Thus both laws are ergodic. A joining induces a bounded conditional-expectation intertwiner between the two Koopman unitaries. On centered subspaces it is zero by the mutually singular spectral types; the spectral projection for the displayed null set is zero on one side and the identity on the other. Vanishing mixed centered correlations imply that the joining is $\mu\otimes\nu$.

# Pointwise rectangles and same-start frequencies

Birkhoff’s theorem gives marginal conull sets where the empirical laws converge weakly: use a countable determining family of bounded continuous tests and indicators of compacts of arbitrarily high marginal probability to ensure tightness. For every pair of points in these sets, paired empirical laws are tight by their marginals. Any weak subsequential limit has the indicated marginals and is invariant under the continuous map $T\times S$, by telescoping against a bounded continuous test. The only possible limit is the product. For fixed Borel $A,B$, approximate their indicators in their respective $L^1$ spaces by continuous $[0,1]$-valued functions. Refine the marginal conull sets by Birkhoff for the absolute approximation errors. On the resulting full rectangle the error in the paired average is bounded by the sum of the two marginal errors. The continuous product tests converge by weak convergence; sending errors to zero proves the formula.

For a common starting point use the single iid weighted law $\mu$, invariant under both shifts. For cylinder events depending on $[-L,L]$, the opposite-time pair at time $k>L$ uses $[k-L,k+L]$ and $[-k-L,-k+L]$. The blocks are disjoint, and the unions are disjoint for distinct such $k$ in any fixed residue class modulo $2L+1$. The strong law in each class gives product frequencies. Approximate each member of a countable open base by finite-coordinate events in $\mu$ measure. Birkhoff for both shifts controls all marginal errors on one conull set. Hence on that set all pairs of basic opens have product frequency, strictly positive by full support. Every pair of nonempty open sets therefore has positive lower frequency.

# Related Work

The 2006 report also discusses disjoint hypercyclicity, a topological condition that does not require the two laws or the full-measure rectangles. The obstruction for the universal Banach-space interpretation is due to Shkarin.

# AI Usage

OpenAI Dot developed the weighted Gaussian construction, the spectral separation argument and the two distinct pointwise conclusions. No computational proof or proof assistant was used.

# AI Reviewers

A separate OpenAI Dot reviewer independently checked the original quantifiers, the Gaussian construction and spectral argument, and both pointwise conclusions.





Peris, Alfredo. 2006. “Disjointness of Ergodic Operators.” Open Problems, Oberwolfach Report 37/2006, Section 4, p. 2272. <https://doi.org/10.4171/OWR/2006/37>.





Shkarin, Stanislav. 2009. “On the Spectrum of Frequently Hypercyclic Operators.” *Proceedings of the American Mathematical Society* 137: 123–34. <https://arxiv.org/abs/1209.1221>.




