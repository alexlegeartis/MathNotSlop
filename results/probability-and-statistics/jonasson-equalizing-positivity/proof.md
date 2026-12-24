# The conjecture

[Jonasson (2004), p. 136, Conjecture 2.5](https://publications.lib.chalmers.se/records/fulltext/local_25480.pdf#page=5) asks, for a $k\times k$ matrix $M$ with iid standard normal entries, whether $$4^{-(k-1)}\le\Pr(E_M)\le2\,4^{-(k-1)}.$$ Here $E_M$ is simultaneous sign-uniformity of $M^{-1}\mathbf1$ and $M^{-T}\mathbf1$. Their sums coincide, so this is precisely positivity of both normalized equalizers.

<div class="theorem">

For every $k\ge 1$ the lower bound holds, and as $k\to\infty$, $$\Pr(E_M)\sim\sqrt{\frac{\pi k}{2(\pi-1)}}\,4^{-(k-1)}.$$ In particular the upper bound is false at $k=144$.

</div>

# Joint density of the two equalizers

Rotate $e=\mathbf1/\sqrt{k}$ to the first coordinate in both spaces; the Gaussian law is unchanged. For $d=k-1\ge1$, write the matrix in the rotated axes as $$M=\begin{pmatrix}a&b^T\\c&D\end{pmatrix}.$$ The normalized equalizers have rotated coordinates $(1,u)/\sqrt{k}$ and $(1,v)/\sqrt{k}$ with $u=-D^{-T}b$, $v=-D^{-1}c$. These expressions hold almost surely since $D$ is invertible. Define $A=1+\|u\|^2$, $B=1+\|v\|^2$, $C=A+B-1$. The change from $(b,c)$ to $(u,v)$ has Jacobian $\det(D)^2$. Rotating $u,v$ individually to the first direction in their $d$-dimensional spaces, the Gaussian weight in $D$ is a product with variances $1/C$ at $(1,1)$, $1/A$ on the rest of the first row, $1/B$ on the rest of the first column and one elsewhere. Under that product the expectation of $\det(D)^2$ is the permanent of the variance matrix (distinct permutation cross terms have an entry to an odd power). Its value is $$(d-1)!\left[\frac1C+\frac{d-1}{AB}\right].$$ Indeed $(d-1)!$ permutations use entry $(1,1)$ and the other $(d-1)(d-1)!$ use both a first-row and a first-column off-diagonal entry. Integration over $D$ and $a$ consequently gives the density of $u,v$: $$(2\pi)^{-d}(d-1)! A^{-(d-1)/2}B^{-(d-1)/2}
 C^{-1/2}\left[\frac1C+\frac{d-1}{AB}\right].$$ Each marginal is multivariate standard Cauchy, with density $\Gamma((d+1)/2)\pi^{-(d+1)/2}(1+\|u\|^2)^{-(d+1)/2}$: the corresponding equalizer line is the uniform null line of a $d\times k$ Gaussian matrix, normalized to first coordinate $1/\sqrt k$. Gamma duplication gives the ratio of the joint density to the product density: $$R_k=\frac{\sqrt\pi\,\Gamma(d/2)}{2\Gamma((d+1)/2)}
 \frac{AB/C+d-1}{\sqrt C}.$$

# Asymptotic and finite refutation

Under the product marginal law, positivity of both equalizers in the original axes has probability $4^{-(k-1)}$. Conditional on it, each is independently distributed as $k$ iid standard half-normal variables divided by their sum. Thus $A=k\sum X_i^2/(\sum X_i)^2\to\pi/2$, and the analogous statement holds for $B$. Here $1\le A,B\le k$, $C\ge1$ and $AB/C\le\min(A,B)$. Consequently $R_k/\sqrt{k}$ is uniformly bounded (use the standard gamma ratio asymptotic) and converges in probability to $\sqrt{\pi/[2(\pi-1)]}$. Bounded convergence under this sequence of conditioned distributions proves the claimed probability asymptotic.

For an explicit dimension, Jensen applied to $\sqrt{G}$ for $G\sim\mathrm{Gamma}(d/2,1)$ gives $$\frac{\sqrt\pi\Gamma(d/2)}{2\Gamma((d+1)/2)}
 \ge\sqrt{\frac{\pi}{2d}}.$$ For a single positive half-normal vector, $\sum X_i\ge k/2$ and $\sum X_i^2\le2k$ with probability at least $1-18/k$: use Chebyshev, $\mathbb E X_i>3/4$, $\operatorname{Var}X_i<1$, $\operatorname{Var}X_i^2=2$. On this event $A\le8$. With probability at least $1-36/k$ both $A,B\le8$, so $C\le15$. Dropping a nonnegative term yields $$\mathbb E_+ R_k\ge (1-36/k)(k-2)
 \sqrt{\frac{\pi}{30(k-1)}}.$$ At $k=144$ this exceeds $(3/4)\cdot11/\sqrt{10}>2$ because $142/\sqrt{143}>11$ and $\pi>3$. This proves the finite violation without numerical integration.

Finally, the original lower bound follows from row and column sign flips of $M^{-1}$, which preserve its distribution. Maximize the sum of all entries over the $2^{2k-1}$ distinct sign flips. Its row and column sums must be positive almost surely (otherwise flipping one increases the total; zero sums have probability zero). Global negation gives another flip with all sums negative. Averaging the indicator over the orbit proves the lower bound. At $k=1$ the event has probability one.

# Related Work

Jonasson also gave the mean support asymptotic and posed the support concentration question (Conjecture 2.7). Cosson and Massoulié established the order of the Gaussian value variance. Zhou, posted 28 November 2026, already proved the stronger joint weak central limit theorems for support and value for symmetric finite-variance laws, including the critical rectangle regime. We do not claim those as new or count Conjecture 2.7 as an open question solved here. Roberts gives exact support and payoff laws for Cauchy matrices, a distinct entry law. The lower bound by sign flips is elementary; our contribution is the exact Gaussian equalizer positivity asymptotic and explicit refutation of Conjecture 2.5’s upper bound. Targeted searches did not locate this result in the preceding literature; no absolute priority claim is made.

# AI Usage

OpenAI Dot developed the Gaussian density calculation and finite counterexample and prepared this note.

# AI Reviewers

An independent OpenAI Dot review checked the source question, joint density and normalization, asymptotic and finite counterexample, and the recent Zhou priority. No Lean or human peer review is claimed.

Primary sources: [Jonasson (2004)](https://doi.org/10.1214/ECP.v9-1100), [Cosson–Massoulié (2026)](https://arxiv.org/abs/2601.07759), [Zhou (2026)](https://arxiv.org/abs/2611.38719), [Roberts (2006)](https://doi.org/10.1007/s00182-006-0016-7).
