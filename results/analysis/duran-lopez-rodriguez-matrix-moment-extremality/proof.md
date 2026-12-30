# An extreme matrix moment measure without polynomial density in L¹ (1997)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## Abstract

We construct a positive $2\times2$ matrix measure which is an extreme point of the set of measures with its moments, but whose matrix polynomials are not dense in $L^1$. The construction combines three mutually singular scalar N-extremal measures with the same moments and three rank-one projections. The projections are linearly independent, although their generating vectors are linearly dependent. These two properties yield extremality and non-density, respectively, answering a question of Durán and López-Rodríguez (1997).

## Original question

Let $\mu$ be a positive $N\times N$ matrix measure on $\mathbb R$, meaning that $\mu(A)$ is positive semidefinite for every Borel set $A$. Assume that all moments are finite. Write $\tau=\operatorname{tr}\mu$ and $M=d\mu/d\tau$. For measurable row-vector functions $f:\mathbb R\to\mathbb C^{1\times N}$, the norm of Durán and López-Rodríguez [1, p. 300] is

$$
\|f\|_{1,\mu}=\int_{\mathbb R}(f(x)M(x)^2f(x)^*)^{1/2}\,d\tau(x)
=\int_{\mathbb R}\|f(x)M(x)\|_2\,d\tau(x).
$$

Functions with $(f-g)M=0$ almost everywhere are identified, and $L^1(\mu)$ consists of the resulting classes with finite norm. Matrix-polynomial density is equivalent to row-polynomial density [1, p. 303]. Let $[\mu]$ be the convex set of positive matrix measures sharing all the moments of $\mu$.

Durán and López-Rodríguez proved in Theorem 1 of [1], extending the classical scalar result of Naimark, that extremality in $[\mu]$ is equivalent to polynomial density in $L^1(\mu)$ when the smallest eigenvalue of $M$ is uniformly bounded away from zero. They asked whether this holds in general.

> Do the extreme points of $[\mu]$ coincide with the matrix measures for which the matrix polynomials are dense in $L^1$, without restrictions on the eigenvalues of the Radon–Nikodym derivative?
>
> [Durán and López-Rodríguez, 1997, p. 317](https://idus.us.es/server/api/core/bitstreams/db24e4c0-99df-47a3-beea-7c0fd3385405/content#page=19).

The answer is negative. Positivity of a matrix measure does not require $M$ to be invertible.

**Theorem.** There exists a positive real symmetric $2\times2$ matrix measure $\mu$ with $\mu(\mathbb R)=I_2$, finite moments of every order and positive definite block Hankel moment matrices, such that $\mu$ is extreme in $[\mu]$ but row and matrix polynomials are not dense in $L^1(\mu)$. Its trace derivative has rank one almost everywhere with respect to $\tau$.

## Construction

Choose an indeterminate Hamburger probability moment sequence $(m_k)_{k\ge0}$. For example, take the moments of $X=e^Y$ with $Y$ standard normal. Multiplying the density of $X$ by $1+\varepsilon\sin(2\pi\log X)$, with $|\varepsilon|<1$, preserves its moments, since

$$
\mathbb E[X^k\sin(2\pi\log X)]
=\operatorname{Im}\exp((k+2\pi i)^2/2)=0 \qquad (k\ge0).
$$

The lognormal density has infinite support and all scalar Hankel matrices are positive definite.

By the classical scalar Nevanlinna parametrization and Riesz density theorem, the sequence has N-extremal representing probability measures at each parameter in $\mathbb R\cup\{\infty\}$. Distinct parameters give disjoint countable supports, and the polynomials are dense in the corresponding $L^2$ spaces [2–4]. Choose three such measures $\nu_j$ at distinct parameters, with supports $E_j$.

Let

$$
v_1=(1,0)^T,\qquad v_2=(-1/2,\sqrt3/2)^T,\qquad v_3=(-1/2,-\sqrt3/2)^T
$$

and put $P_j=v_jv_j^T$. Then

$$
\sum_{j=1}^3v_j=0,\qquad\sum_{j=1}^3P_j=\frac32 I_2.
$$

The rank-one projections $P_j$ are linearly independent: in a relation $aP_1+bP_2+cP_3=0$ the off-diagonal entry gives $b=c$, the lower diagonal entry gives $b+c=0$, and hence $a=b=c=0$.

Define $\mu(A)=\frac23\sum_jP_j\nu_j(A)$ for Borel $A$. This is a positive matrix measure of mass $I_2$ and moments

$$
\int x^k\,d\mu(x)=\frac23m_k\sum_jP_j=m_kI_2.
$$

All absolute moments are finite by finiteness of the even scalar moments. The block Hankel matrices are positive definite: the quadratic form of any nonzero row polynomial equals the sum of the scalar moment quadratic forms of its components; at least one is strictly positive by the lognormal representation. Each projection has trace one; the disjoint supports therefore give $d\tau=\frac23\,d\nu_j$ and $M=P_j$ on $E_j$.

## Extremality

Suppose $\mu=(\mu_++\mu_-)/2$ with $\mu_\pm\in[\mu]$. Then $0\le\mu_+\le2\mu$. Every scalar quadratic form of $\mu_+$ is absolutely continuous with respect to $\tau$, hence polarization gives absolute continuity for all its entries. Let $M_+=d\mu_+/d\tau$. Testing the inequalities on a countable dense set of constant complex vectors and taking limits gives $0\le M_+(x)\le2M(x)$ outside a common null set.

On $E_j$, $M=P_j$, so if $w$ belongs to $\ker P_j$, we have $w^*M_+(x)w=0$. Since $M_+(x)$ is positive semidefinite, $M_+(x)^{1/2}w=0$. Its range lies in the span of $v_j$. Thus

$$
M_+(x)=a_j(x)P_j,\qquad 0\le a_j(x)\le2 \quad(x\in E_j).
$$

The equality of matrix moments gives

$$
0=\int x^k\,d(\mu_+-\mu)(x)
=\frac23\sum_{j=1}^3P_j\int x^k(a_j(x)-1)\,d\nu_j(x)
\qquad (k\ge0).
$$

By independence of the projections, every integral is zero. The function $a_j-1$ is bounded, belongs to $L^2(\nu_j)$ and is orthogonal to the polynomials. Their density implies $a_j=1$ almost everywhere. Therefore $\mu_+=\mu$ and $\mu_-=\mu$. The midpoint criterion for convex extremality proves that $\mu$ is extreme in $[\mu]$.

## Non-density

For row functions define

$$
\mathcal L(f)=\frac23\sum_{j=1}^3\int_{E_j}f(x)v_j\,d\nu_j(x).
$$

Since $P_jv_j=v_j$, the functional is well-defined on the quotient. The unit length of $v_j$ gives

$$
|\mathcal L(f)|\le\frac23\sum_j\int |f(x)v_j|\,d\nu_j(x)=\|f\|_{1,\mu}.
$$

The function $g(x)=v_j^T$ on $E_j$ (zero elsewhere) belongs to $L^1(\mu)$ and has $\mathcal L(g)=2$. However, for a row polynomial $p(x)=\sum_{k=0}^d c_kx^k$,

$$
\mathcal L(p)=\frac23\sum_{k=0}^d m_kc_k\left(\sum_jv_j\right)=0.
$$

The polynomials lie in a proper closed kernel, so they cannot be dense. The equivalence of row and matrix polynomial density [1, p. 303] completes the proof. ∎

## Relation to earlier results

For the truncated matrix moment problem, Durán and López-Rodríguez [5, Theorem 1, p. 709] characterize extremal measures using finite-degree $L^2$ polynomial spaces. Their Remark on p. 713 already gives the implication from $L^2$ polynomial density to extremality in the full moment problem. Matrix N-extremality is characterized by $L^2$ density and extremality of the Stieltjes-transform image or a constant unitary Nevanlinna parameter in the later work [6–9]. These results do not identify extreme points of the entire moment set with $L^1$-dense measures. D'Ariano, Lo Presti and Perinotti [10, Theorem 1 and Corollary 5] give a related finite rank-one extremality criterion for positive operator-valued measures. In our construction, independence of projection effects and scalar N-extremality jointly control perturbations at infinitely many support points, whereas the dependence of their generating vectors supplies the annihilating functional.

The example refutes the unrestricted implication from convex extremality to $L^1$ polynomial density. It does not address the case of an invertible trace derivative almost everywhere, or contradict the original theorem under a uniform positive lower eigenvalue.

## AI Usage

OpenAI Dot led the research, construction, and preparation of the proof.

## AI Reviewers

A separate OpenAI Dot reviewer checked the proof, original question, and scope of prior results.

## References

1. A. J. Durán and P. López-Rodríguez. [The Lᵖ space of a positive definite matrix of measures and density of matrix polynomials in L¹](https://doi.org/10.1006/jath.1996.3073). Journal of Approximation Theory 90 (1997), 299–318. [Full text](https://idus.us.es/server/api/core/bitstreams/db24e4c0-99df-47a3-beea-7c0fd3385405/content).
2. C. Berg. [Moment problems and polynomial approximation](https://doi.org/10.5802/afst.847). Annales de la Faculté des Sciences de Toulouse, 6th series, S5 (1996), 9–32.
3. K. Schmüdgen. [The Moment Problem](https://doi.org/10.1007/978-3-319-64546-9). Graduate Texts in Mathematics 277, Springer, 2017.
4. C. Berg and R. Szwarc. [Special N-extremal solutions to indeterminate moment problems](https://doi.org/10.1007/s11785-026-02000-9). Complex Analysis and Operator Theory 20 (2026), article 138. [arXiv:2603.26302](https://arxiv.org/abs/2603.26302).
5. A. J. Durán and P. López-Rodríguez. [Density questions for the truncated matrix moment problem](https://doi.org/10.4153/CJM-1997-034-5). Canadian Journal of Mathematics 49 (1997), 708–721.
6. P. López-Rodríguez. [Riesz's theorem for orthogonal matrix polynomials](https://doi.org/10.1007/s003659900101). Constructive Approximation 15 (1999), 135–151.
7. A. J. Durán and P. López-Rodríguez. [N-extremal matrices of measures for an indeterminate matrix moment problem](https://doi.org/10.1006/jfan.2000.3585). Journal of Functional Analysis 174 (2000), 301–321.
8. A. J. Durán and P. López-Rodríguez. [The matrix moment problem](https://www.emis.de/proceedings/Chicho2001/Pedro-Duran.pdf). In L. Español and J. L. Varona (eds.), Margarita Mathematica, Universidad de La Rioja, 2001, 333–348.
9. P. López-Rodríguez. [The Nevanlinna parametrization for a matrix moment problem](https://doi.org/10.7146/math.scand.a-14340). Mathematica Scandinavica 89 (2001), 245–267.
10. G. M. D'Ariano, P. Lo Presti, and P. Perinotti. [Classical randomness in quantum measurements](https://doi.org/10.1088/0305-4470/38/26/010). Journal of Physics A: Mathematical and General 38 (2005), 5979–5991. [arXiv:quant-ph/0408115](https://arxiv.org/abs/quant-ph/0408115).
