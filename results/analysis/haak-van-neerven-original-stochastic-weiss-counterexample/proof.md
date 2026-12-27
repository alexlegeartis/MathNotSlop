# A counterexample to the original stochastic Weiss conjecture (2009)

## Which implication fails?

Let $A$ generate a strongly continuous semigroup on a Banach space $E$ of
finite cotype. Suppose $-A$ is injective, sectorial of angle less than
$\pi/2$, and admits a bounded $H^\infty$ calculus. Let $B:H\to E$ be
bounded, with $H$ a separable infinite-dimensional Hilbert space. Haak and
van Neerven asked whether the following are equivalent (paraphrased).

* **(a)** The equation $dU=AU\,dt+B\,dW_H$ driven by cylindrical Brownian
  motion has an invariant probability on $E$.
* **(b)** $(-A)^{-1/2}B$ is $\gamma$-radonifying.
* **(c)** The family $T_\lambda=\sqrt{\lambda}(\lambda-A)^{-1}B$ on
  $S_\theta=\{z\ne0:|\arg z|<\theta\}$ is uniformly $\gamma$-radonifying
  for some or all $0<\theta<\pi/2$.

> “Thus the implication that remains to be proved is (c)⇒(b).”
>
> [Haak and van Neerven, Conjecture 5.3, printed p. 789](https://files.ele-math.com/articles/oam-06-50.pdf#page=23)

The same page asks about (c)⇒(a) and records the historical €100 offer.
Current availability and eligibility are unverified.

**Theorem.** Both implications fail. On real $H=E=\ell^2$ take, for $n\ge1$,

$$
a_n=2^{-n},\quad b_n=\sqrt{a_n/n},\quad Le_n=a_ne_n,\quad
A=-L,\qquad B=L+b\otimes b.
$$

Here $(u\otimes v)x=\langle v,x\rangle u$. The noise operator is positive,
self-adjoint, injective and trace class with dense range. Even over the entire
nonzero closed right half-plane, (c) holds, the family has compact closure
in Hilbert–Schmidt norm, and its norm tends to zero at both ends.

## A common input controls the resolvent family

The quadratic form of $B$ is $\sum_n a_n|x_n|^2+|\langle b,x\rangle|^2$.
It is strictly positive off zero. Parseval gives trace $1+\|b\|^2$ in every
orthonormal basis. Both $L$ and $B$ have dense range by self-adjointness
and injectivity. The space has cotype two by orthogonality of random signs.
The semigroup $S(t)e_n=e^{-ta_n}e_n$ is contractive. On the complexification,
$f(L)e_n=f(a_n)e_n$ is a contractive calculus for all bounded symbols,
including bounded holomorphic functions. Sectoriality of angle zero follows
from $|z-a_n|^2\ge(1-\cos\phi)|z|^2$ for $|\arg z|\ge\phi$, $0<\phi\le\pi/2$.

For $s=|\lambda|>0$, $\operatorname{Re}\lambda\ge0$, write

$$
T_\lambda=D_\lambda+q_\lambda\otimes b,\quad
D_\lambda=\sqrt{\lambda}(\lambda+L)^{-1}L,\quad
q_\lambda=\sqrt{\lambda}(\lambda+L)^{-1}b.
$$

Since $|\lambda+a|^2\ge s^2+a^2$ and $(s+a/2)(s+a)\le2(s^2+a^2)$,

$$
|(D_\lambda)_{nn}|^2\le a_n/2,\qquad
n|(q_\lambda)_n|^2
\le\frac{s a_n}{s^2+a_n^2}
\le4\left(\frac{s}{s+a_{n+1}}-\frac{s}{s+a_n}\right).
$$

Telescoping gives $\sum_{n\ge N}|(q_\lambda)_n|^2\le4/N$. Thus both
the diagonal and the vector have bounded finite projections and uniformly
small square tails. Each entry vanishes at both ends. Compact closure and
the two limits follow in Hilbert–Schmidt norm since
$\|q\otimes b\|_{\mathrm{HS}}=\|q\|\,\|b\|$.

Choose *any* orthonormal basis $(h_k)$ and a separate frequency $\lambda_k$
for each index. By the two bounds and Parseval,

$$
\sum_k\|T_{\lambda_k}h_k\|^2
\le\sum_n a_n\sum_k|\langle e_n,h_k\rangle|^2
  +8\sum_k|\langle b,h_k\rangle|^2
=1+8\|b\|^2.
$$

For independent standard normals $\gamma_k$, the terms
$\gamma_k T_{\lambda_k}h_k$ are orthogonal in Bochner $L^2$. The sum
converges there, as required by [Definition 2.1](https://files.ele-math.com/articles/oam-06-50.pdf#page=3).
This proves **(c)**.

**(b) fails already on one vector.** If $L^{1/2}x=Be_1$, then
$x_n=b_1/\sqrt n$ for $n\ge2$, contradicting square summability.

## A bounded test rules out every invariant probability

Realize deterministic cylindrical Wiener integrals by one isonormal process
$W$ on $L^2(\mathbb R;H)$. It sends each input linearly to a centered Gaussian
of variance its squared norm, for instance by expanding against a Hilbert
basis and independent standard normals. At time $t\ge0$ the stochastic
convolution has coordinates

$$
Y_n(t)=W\left(u\mapsto\mathbf{1}_{[0,t]}(u)e^{-(t-u)a_n}Be_n\right).
$$

The kernel on that interval is $(S(t-u)B)^*e_n$. The sum of the variances
is at most $t\|B\|_{\mathrm{HS}}^2<\infty$, so $Y(t)$ exists in $L^2(\Omega;H)$.

At time $t_n=1/a_n$, the exponential in row $n$ is at least $e^{-1}$.
As $\|Be_n\|\ge b_1 b_n$, the variance of $Y_n(t_n)$ is at least $c/n$
with $c=e^{-2}b_1^2>0$. If $X$ had an invariant law and were independent of
the noise, then $X$ and $S(t_n)X+Y(t_n)$ would have equal laws. Hence

$$
\left|\mathbb E e^{i\sqrt n X_n}\right|
=\left|\mathbb E e^{i\sqrt n e^{-1}X_n}\right|
 e^{-n\operatorname{Var}(Y_n(t_n))/2}
\le e^{-c/2}.
$$

For $H_N=\sum_{n\le N}1/n$ consider

$$
F_N(x)=\frac1{H_N}\sum_{n\le N}\frac{1-\cos(\sqrt n\,x_n)}n.
$$

The preceding bound implies $\mathbb E F_N(X)\ge1-e^{-c/2}>0$. But
$0\le F_N(x)\le\min\{2,\|x\|^2/(2H_N)\}$, so dominated convergence
forces these expectations to zero. This disproves **(a)** without any
moment assumption on $X$ or independence of the output coordinates.

## Why the 2013 test detects the problem

[Abreu, Haak and van Neerven, Theorem 1.1(d) and (1.2)](https://arxiv.org/pdf/1206.3656#page=2)
requires convergence in probability of the Gaussian series of whole operators
$\sum_{k\in\mathbb Z}\gamma_k T_{2^k}$ in $\gamma(H,E)$, equivalently
convergence in $L^2$. In Hilbert space this requires
$\sum_k\|T_{2^k}\|_{\mathrm{HS}}^2<\infty$. Each dyadic term can use the
same input $e_1$. At $k=-n$,

$$
\|T_{a_n}\|_{\mathrm{HS}}^2
\ge|\langle e_n,T_{a_n}e_1\rangle|^2
\ge\frac{b_1^2 b_n^2}{4a_n}=\frac{b_1^2}{4n}.
$$

The series diverges, in agreement with the 2013 theorem. In the original
condition, Parseval limits the total squared weight of that input to one.

## General rank-one tests

For any nonnegative injective self-adjoint $L$ on a separable Hilbert space
and $B_v=b\otimes v$ with $0\ne v\in H$, let
$\mu_b(D)=\|P_L(D)b\|^2$ be the scalar spectral measure. Set

$$
w_j=\int_{[2^j,2^{j+1})}x^{-1}\,\mu_b(dx),\qquad j\in\mathbb Z.
$$

On any of the above sectors the three tests are exact.

* Uniform radonification holds exactly when $w\in\ell^\infty$.
* Compact closure in Hilbert–Schmidt norm holds exactly when $w\in c_0$.
* An invariant probability exists exactly when $w\in\ell^1$, equivalently
  when $L^{-1/2}B_v$ is radonifying.

In fact $T_\lambda=q_\lambda\otimes v$. For
$2^k\le|\lambda|<2^{k+1}$, the spectral theorem gives

$$
\|q_{2^j}\|^2\ge(2/9)w_j,\qquad
\|q_\lambda\|^2\le2\sum_j2^{-|j-k|}w_j.
$$

The kernel $s x/|\lambda+x|^2$ is at most $\min(s/x,x/s)$, and at
$\lambda=2^j$ it is at least $2/9$ on shell $j$. Boundedness suffices by
Parseval. For the converse choose a basis in which $v$ has all coordinates
nonzero, by rotating its normalization onto a unit vector with entries
proportional to $2^{-k}$. If the $q_\lambda$ were unbounded we could
choose $\|q_{\lambda_k}\|\,|\langle v,h_k\rangle|\ge1$ at every index,
preventing convergence.

For $w\in c_0$, convolution with the summable kernel vanishes at both ends.
Combine this with continuity on compact closed half-annuli. Conversely,
relative compactness makes $q_s$ bounded on the positive ray. As $s\downarrow0$,
testing on the dense union of spectral subspaces $x\ge\varepsilon>0$ gives
weak convergence to zero. Compactness gives norm convergence. Apply the
lower bound at the negative end and $w_j\le2^{-j}\|b\|^2$ at the positive end.
Finally Tonelli gives

$$
\int_0^\infty\|e^{-tL}B_v\|_{\mathrm{HS}}^2\,dt
=\frac{\|v\|^2}2\sum_j w_j.
$$

Finiteness is the criterion in [van Neerven and Weis, Proposition 4.4](https://repository.tudelft.nl/file/File_a138db5f-f890-4a04-af94-d25dfed30001#page=14)
and is equivalent to $b\in\operatorname{dom}L^{-1/2}$. Here $w_{-n}=1/n$,
and the other masses vanish. The [paper](note.pdf#page=4) also computes the
log-log variance growth for the simpler choice $B_0=b\otimes e_1$.

## Related Work

Conjecture 5.3 used positive frequencies in the [July 2009 preprint, p. 19](https://arxiv.org/pdf/math/0611724v2#page=19).
The [2011 revision, p. 19](https://arxiv.org/pdf/math/0611724v3#page=19)
and [2012 journal version, p. 789](https://files.ele-math.com/articles/oam-06-50.pdf#page=23)
use sectors. [Example 3.4](https://files.ele-math.com/articles/oam-06-50.pdf#page=14)
already uses the common input calculation. The [special case on p. 790](https://files.ele-math.com/articles/oam-06-50.pdf#page=24)
requires a basis whose images under $B$ are eigenvectors of $L$. Each image
would have just one nonzero entry, forcing $\langle Be_1,Be_2\rangle=0$
by self-adjointness and Parseval. Here that inner product is positive.

The [2013 theorem](https://arxiv.org/pdf/1206.3656#page=2) uses the distinct
dyadic test above. [Jacob and Partington, Theorem 1.3](https://eprints.whiterose.ac.uk/id/eprint/759/1/partingtonjr10_ieot.pdf)
and [Haak, Theorems 2.3–2.4](https://arxiv.org/pdf/1206.5109#page=3)
address deterministic observation admissibility. Searches on arXiv, Hexagon
and GitHub including 2025 through 27 December 2026 covered AI-assisted work,
the named conjecture, uniform radonification, rank-one resolvents and
invariant laws. We found no earlier exact match and draw no priority conclusion.

## Lean verification

[Weiss.original_counterexample](https://github.com/alexlegeartis/MathNotSlop/blob/a391e6034c0cb051e29fcf36cbd2550d683a3168/results/analysis/haak-van-neerven-original-stochastic-weiss-counterexample/lean/Weiss.lean#L91) checks the theorem
and the divergent dyadic square sum. [Weiss.dyadic_gaussian_fails](https://github.com/alexlegeartis/MathNotSlop/blob/a391e6034c0cb051e29fcf36cbd2550d683a3168/results/analysis/haak-van-neerven-original-stochastic-weiss-counterexample/lean/Weiss/Dyadic.lean#L91)
checks failure of the operator-valued Gaussian series in $L^2$. The proof
constructs the Wiener integrals and does not invoke the general
invariant-measure criterion. The general shell tests, variance asymptotic
and 2013 equivalence theorem are outside the formalization.
The [verification guide](lean/README.md) gives the declarations, toolchain,
commands and axiom reports.

## AI Usage

OpenAI Dot developed the example, its positive trace-class extension and the
rank-one tests. OpenAI Codex formalized the counterexample and revised the
proof using the telescoping estimate and bounded cosine tests.

## AI Reviewers

A separate OpenAI Dot review examined the earlier proof, source formulations,
shell tests and variance asymptotic. No human peer review is claimed.
