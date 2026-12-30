# Generic inefficiency of polynomial approximation on entire graphs (2005)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

Locally analytic curves need not admit dimension-optimal approximation of Lipschitz functions by polynomial restrictions. In fact, a residual set of real entire graphs has full restriction-space dimension $(n+1)^2$ at every bidegree bound $n$, while on each nondegenerate compact interval its worst uniform approximation error $E_n$ is $O(n^{-1})$ and satisfies $\limsup_{n\to\infty} n^{1+\eta}E_n=\infty$ for every $\eta>0$. This answers the question of Kroó and Saff negatively. The proof uses a lacunary perturbation to localize every bounded polynomial restriction of a fixed bidegree, followed by a Baire category argument.

## The original question

For a continuous curve $\Gamma\subset\mathbb R^d$ of finite length, let $\mathcal P_n^d$ denote the real polynomials of degree at most $n$ in each variable and put $r_n(\Gamma)=\dim(\mathcal P_n^d|_\Gamma)$. Define

$$
E_n(\Gamma)=\sup_{\operatorname{Lip}_\Gamma(h)\le1}
\inf_{P\in\mathcal P_n^d}\|h-P\|_{C(\Gamma)},
$$

where the Lipschitz constant is computed using Euclidean distance. The general dimensional lower bound of Lorentz [Lorentz] gives $E_n(\Gamma)\ge c_\Gamma/r_n(\Gamma)$; Kroó and Saff call the curve efficient if $E_n(\Gamma)=O(1/r_n(\Gamma))$. After establishing efficiency for several families of analytic curves, they asked:

> is every locally analytic curve $\gamma(t)\subset\mathbb R^d$ ($a\le t<b$) efficient?

Kroó and Saff [KS], [author manuscript, p. 4, after (6)](https://www.math.vanderbilt.edu/saffeb/texts/200.pdf#page=4). The definition is on manuscript pp. 1–2.

## Theorem

Let $\mathcal H_\mathbb R$ be the space of entire functions $F$ with $F(\overline z)=\overline{F(z)}$, equipped with the topology of locally uniform convergence. There is a residual subset $\mathcal G$ of $\mathcal H_\mathbb R$ with the following property. For every $F\in\mathcal G$ and every nondegenerate compact real interval $I$, the regular analytic graph $\Gamma_{F,I}=\{(t,F(t)):t\in I\}$ satisfies

$$
r_n(\Gamma_{F,I})=(n+1)^2,\qquad
E_n(\Gamma_{F,I})=O_{F,I}(n^{-1}),
$$

and

$$
\limsup_{n\to\infty} n^{1+\eta}E_n(\Gamma_{F,I})=\infty
\quad\text{for every }\eta>0.
$$

In particular, $\liminf_{n\to\infty}(-\log E_n)/\log n=1$ and the graph is not efficient. This refutes the original universal statement in dimension two. In the half-open interval of the original question, deleting the endpoint changes neither the norm of any continuous restriction nor its linear relations, and Lipschitz targets extend uniquely to the closure. Thus the same counterexamples apply.

## A finite Müntz estimate

Fix nonnegative $d$, positive integer $n$, put $D=n(d+1)$, and take an integer $M>D$. Consider the space

$$
W=\left\{ Q(t)=\sum_{k=0}^n t^{kM}q_k(t):
\deg q_k\le D\right\}.
$$

Its distinct monomial exponents are $\Lambda=\{kM+\ell:0\le k\le n,\,0\le\ell\le D\}$, of cardinality $L=(n+1)(D+1)$. Write $B=2nM+2D+1$. If $Q=\sum_{\lambda\in\Lambda}c_\lambda t^\lambda$, then

$$
|c_\lambda|\le B^L\|Q\|_{L^2(0,1)}
\quad(\lambda\in\Lambda).
$$

Indeed, the Gram matrix of these monomials is $G_{ij}=1/(\lambda_i+\lambda_j+1)$. It is positive definite. Cauchy–Schwarz in the inner product with matrix $G$ gives $|c_i|\le\sqrt{(G^{-1})_{ii}}\|Q\|_2$. Taking the ratio of the principal cofactor and the determinant in the Cauchy determinant identity gives

$$
(G^{-1})_{ii}=(2\lambda_i+1)
\prod_{j\ne i}
\left(\frac{\lambda_i+\lambda_j+1}{\lambda_i-\lambda_j}\right)^2.
$$

Since the exponents are distinct integers, each denominator has absolute value at least one, and each numerator is at most $B$. The same bound holds for $2\lambda_i+1$, proving the estimate. Consequently

$$
\left\|\sum_{k=1}^{n} t^{kM}q_k(t)\right\|_{C[0,1/2]}
\le LB^L2^{-M}\|Q\|_{C[0,1]}.
$$

For fixed $n,d$, the coefficient on the right tends to zero as $M$ tends to infinity.

## The finite-scale obstruction

Let $p$ be any real polynomial of degree at most $d$. Choose $M>D$ so large that $LB^L2^{-M}<a/4$, where $a=1/[4(D+1)]$. For any nonzero real $\delta$, set $g(t)=p(t)+\delta t^M$. This perturbation can be made arbitrarily small on any given compact subset of $\mathbb C$.

For $P(x,y)=\sum_{0\le i,j\le n}b_{ij}x^iy^j$, binomial expansion gives

$$
P(t,g(t))=\sum_{k=0}^n t^{kM}q_k(t),
\qquad
q_k(t)=\delta^k\sum_{i=0}^n\sum_{j=k}^n
b_{ij}\binom jk t^i p(t)^{j-k}.
$$

Every $q_k$ has degree at most $D$, so the entire restriction space lies in $W$. This is independent of the size of $\delta$ or of the coefficients $b_{ij}$. Also, the polynomials $t^ig(t)^j$ have distinct leading degrees $i+jM$, because $M>n$, with nonzero leading coefficients $\delta^j$. The largest leading degree in any nontrivial combination cannot cancel. Thus the restriction space has dimension $(n+1)^2$.

Let $h$ be the piecewise linear function with alternating values $h(t_j)=(-1)^ja$ at $t_j=j/[2(D+1)]$, $j=0,\ldots,D+1$, continued constantly on $[1/2,1]$. It is 1-Lipschitz and has uniform norm $a$. On any graph $(t,F(t))$, the function $h(t)$ remains a Euclidean contraction because $|t-s|\le\|(t,F(t))-(s,F(s))\|_2$.

No ordinary polynomial $q$ of degree at most $D$ can satisfy $\|h-q\|_{C[0,1/2]}<a$: its values would alternate in strict sign at $D+2$ points, forcing at least $D+1$ distinct roots. If, on the other hand, $Q=P(t,g(t))$ approximated $h$ within $a/2$ on $[0,1]$, then $\|Q\|_{C[0,1]}<3a/2\le1$. The preceding estimate would imply that its $k=0$ block $q_0$ approximates $h$ within $3a/4$ on $[0,1/2]$, a contradiction. Hence

$$
\operatorname{dist}_{C[0,1]}(h,\mathcal P_n^2|_{\Gamma_{g,[0,1]}})
\ge\frac{1}{8(n(d+1)+1)},
$$

where the restriction space is identified with functions of $t$.

On a general interval $I=[u,v]$ of length $\ell>0$, use $s=(t-u)/\ell$, the perturbation $g(t)=p(t)+\delta s^M$ and the target $\ell h(s)$. The invertible affine change of first coordinate preserves the degree bound in each variable and the target remains 1-Lipschitz. Thus the same argument gives a full-rank perturbation with

$$
\operatorname{dist}_{C(I)}(\ell h(s),\mathcal P_n^2|_{\Gamma_{g,I}})
\ge\frac{\ell}{8(n(d+1)+1)}.
$$

## Stability of the restriction space

At fixed $n$ and $I$, identify coefficient vectors with $\mathbb R^{(n+1)^2}$ and use the $\ell^1$ norm. Let $T_F$ be the linear map to $C(I)$ defined by

$$
T_Fc=\sum_{i,j=0}^n c_{ij}t^iF(t)^j.
$$

Uniform convergence of $F$ on $I$ implies operator norm convergence of $T_F$, since the finitely many powers are uniformly continuous on every bounded set of values of $F$.

If $T_G$ is injective, compactness of the coefficient unit sphere gives $\sigma=\min_{\|c\|_1=1}\|T_Gc\|_\infty>0$. Whenever $\|T_F-T_G\|<\sigma/2$, we have $\|T_Fc\|_\infty\ge(\sigma/2)\|c\|_1$, so full rank is open. Moreover, for fixed $h\in C(I)$, the function $d_n(F,h)=\inf_c\|h-T_Fc\|_\infty$ is continuous at each full-rank $G$. To see this, choose an $\varepsilon$-minimizing coefficient $c$ for $F$. Since zero is an admissible coefficient, $\|T_Fc\|_\infty\le 2\|h\|_\infty+\varepsilon$, and hence $\|c\|_1\le 2(2\|h\|_\infty+\varepsilon)/\sigma$. It follows that

$$
d_n(G,h)\le d_n(F,h)+\varepsilon+
\frac{2(2\|h\|_\infty+\varepsilon)}{\sigma}\|T_F-T_G\|.
$$

The reverse inequality follows by taking an approximate minimizer for $G$ and using $\|T_Gc\|_\infty\ge\sigma\|c\|_1$. Let $\varepsilon$ decrease to zero. In particular, the lower bound of the preceding section persists, with any strictly smaller margin, on an open neighborhood of $g$. No uniform bound on the inverse condition number as $M$ grows is needed.

## Baire category and all intervals

The space $\mathcal H_\mathbb R$ is a closed real subspace of the complete compact-open space of entire functions. Hence it is a Baire space. Real-coefficient polynomials are dense by locally uniform convergence of Taylor sections.

For each nondegenerate rational-endpoint interval $I$ and positive integers $k,m$, let $U_{I,k,m}$ consist of functions $F$ for which some $n\ge m$ and some real 1-Lipschitz $h$ on $I$ satisfy

$$
\operatorname{rank}T_F=(n+1)^2,\qquad
n^{1+1/k}d_n(F,h)>m.
$$

Each set is open by the preceding section. To prove density, choose a real polynomial $p$ in any specified nonempty open neighborhood, and let $d$ bound its degree. Writing $\ell=|I|$, choose $n\ge m$ so large that

$$
\frac{n^{1+1/k}\ell}{8(n(d+1)+1)}>m.
$$

Then choose $M$ as in the finite-scale obstruction and $\delta\ne0$ sufficiently small that the perturbed graph belongs to the same neighborhood. Its full rank and lower bound show that it belongs to $U_{I,k,m}$.

Thus $\mathcal G=\bigcap_{I,k,m}U_{I,k,m}$ is residual. For every $F\in\mathcal G$, every rational interval $I$, and every $k$, the values $n^{1+1/k}E_n(\Gamma_{F,I})$ are unbounded along an unbounded sequence of $n$. The witnesses are functions of the first coordinate that are 1-Lipschitz on $I$. If $\eta>0$, choose $1/k\le\eta$ and obtain the asserted limsup. Full rank occurs along an unbounded sequence of $n$. Any polynomial relation at a fixed bidegree would persist at all higher bidegrees, so in fact full rank holds for every $n$.

Every nondegenerate compact interval $J$ contains a nondegenerate rational-endpoint interval $I$. A relation on $J$ would be a relation on $I$. Each of the 1-Lipschitz witnesses on $I$ extends to $J$ by clamping the first coordinate to $I$, while an approximation on $J$ restricts to one on $I$. Thus both the dimension and lower limsup conclusions extend to $J$.

Finally any Euclidean contraction on $\Gamma_{F,J}$ pulls back to a real function on $J$ with Lipschitz constant at most $\sqrt{1+\sup_J|F'|^2}$. The usual univariate Jackson theorem approximates it by a polynomial of degree at most $n$ with error $O_{F,J}(1/n)$, and that polynomial belongs to the bivariate restriction space. This proves the upper bound. The lower limsup estimates and upper bound imply the claimed logarithmic exponent, completing the proof.

## Related Work

Lorentz [Lorentz] established the general dimensional lower bound; the work of Newman and Raymon [NR68, NR69] initiated the study of efficient polynomial approximation on curves. The 1968 paper gives an efficient nonalgebraic graph with very rapidly decaying power-series coefficients, as described in [KS, p. 2]. The same authors' later inefficiency arguments for exponential and fractional-power curves were corrected by Kroó and Saff [KS, Remark 2]. Their question asks about all locally analytic curves.

An important antecedent of the lacunary construction is the analytic gap-series graph of Bos, Levenberg, Milman and Taylor [BLMT], which fails tangential Markov inequalities of every finite exponent. This example is explicitly recalled by Kroó [Kroo, p. 31] and Bos, Brudnyi and Levenberg [BBL01, p. 2]. The latter preprint and the subsequent four-author paper [BBLT03] establish tangential Markov inequalities on certain exponential curves. Brudnyi [Brudnyi] develops Bernstein-type inequalities for complex holomorphic graphs. These are derivative or growth inequalities, not bounds on the minimax uniform approximation error of arbitrary Lipschitz functions. A large derivative of one bounded polynomial alone does not impose a lower bound on that error.

The contribution here is the uniform finite-scale localization of **all** bounded restrictions, which yields the residual inefficiency theorem and the rate obstruction on every interval. It does not assert that every analytic curve is inefficient, nor that the lower estimate is of order $1/n$ for every $n$. The antecedent gap-series constructions and the classical determinant, Jackson and Baire ingredients are credited above. The earlier 1968 and 1995 papers were identified through the cited primary discussions; their complete text was not available for comparison. No claim of absolute priority is made.

## AI Usage

OpenAI Dot developed the argument and prepared the exposition.

## AI Reviewers

A separate OpenAI Dot reviewer checked the source formulations, proof and related literature. This is not human peer review.

## References

- [KS] András Kroó and Edward B. Saff. [Jackson-type theorems on some transcendental curves in R^n](https://doi.org/10.1016/j.jmaa.2004.07.019). Journal of Mathematical Analysis and Applications 301(2), pp. 255–264 (2005).
- [Lorentz] George G. Lorentz. [Lower bounds for the degree of approximation](https://doi.org/10.1090/S0002-9947-1960-0117487-3). Transactions of the American Mathematical Society 97, pp. 25–34 (1960).
- [NR68] Donald J. Newman and L. Raymon. [A class of curves on which polynomials approximate efficiently](https://doi.org/10.1090/S0002-9939-1968-0225056-2). Proceedings of the American Mathematical Society 19, pp. 595–599 (1968).
- [NR69] Donald J. Newman and L. Raymon. [Quantitative polynomial approximation on certain planar sets](https://scispace.com/pdf/quantitative-polynomial-approximation-on-certain-planar-sets-1a25lpeeur.pdf). Transactions of the American Mathematical Society 136, pp. 247–259 (1969).
- [BLMT] L. Bos, N. Levenberg, P. Milman and B. A. Taylor. [Tangential Markov inequalities characterize algebraic submanifolds of R^n](https://doi.org/10.1512/iumj.1995.44.1980). Indiana University Mathematics Journal 44(1), pp. 115–138 (1995).
- [Kroo] András Kroó. [Classical Polynomial Inequalities in Several Variables](https://www.math.bas.bg/mathmod/Proceedings_CTF/CTF-2002/files_CTF-2002/P1-02-Kroo.pdf). Constructive Theory of Functions, Varna 2002, B. Bojanov (ed.), DARBA, Sofia, pp. 19–32 (2003).
- [BBL01] L. P. Bos, A. Brudnyi and N. Levenberg. [A Tangential Markov Inequality on Exponential Curves](https://arxiv.org/abs/math/0104238v1). arXiv:math/0104238v1 (2001).
- [BBLT03] L. P. Bos, A. Brudnyi, N. Levenberg and V. Totik. [Tangential Markov inequalities on transcendental curves](https://doi.org/10.1007/s00365-002-0510-5). Constructive Approximation 19, pp. 339–354 (2003).
- [Brudnyi] Alexander Brudnyi. [Bernstein type inequalities for restrictions of polynomials to complex submanifolds of C^N](https://doi.org/10.1016/j.jat.2017.10.005). Journal of Approximation Theory 225, pp. 106–147 (2018); arXiv:1612.08736 (2016).
