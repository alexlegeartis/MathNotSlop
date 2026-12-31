# The range of topological conformal dimension (2014)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

Let $C$ be a compact Ahlfors $d$-regular ultrametric space with $d>0$. We prove that the topological conformal dimension of $C\times[0,1]^2$ is $2+d/2$. The upper bound is obtained by using planar snowflake Jordan curves as boundaries of basis elements and changing the metric on each boundary quasisymmetrically; the matching lower bound is due to DiMarco. This realizes every finite value in $[2,\infty)$ by a compact subset of a finite-dimensional Euclidean space and answers DiMarco's 2014 range conjecture, repeated in 2018.

## Original question

For a metric space $X$, its conformal dimension $\dim_{\mathrm C}X$ is the infimum of the Hausdorff dimensions of its quasisymmetric images. A homeomorphism $f$ onto its image is quasisymmetric if there is an increasing homeomorphism $\eta:[0,\infty)\to[0,\infty)$ such that

$$
\frac{d(f(x),f(y))}{d(f(x),f(z))}
\le \eta\!\left(\frac{d(x,y)}{d(x,z)}\right)
$$

for distinct $x,y,z$. The distances in the two ratios are those of the target and source, respectively. Following [DiMarco 2014](https://arxiv.org/abs/1406.6623v1) and [DiMarco 2015](https://doi.org/10.1090/S1088-4173-2015-00274-X), the topological conformal dimension $\dim_{\mathrm{tC}}X$ is the infimum of all $b$ for which $X$ has a topological basis $\mathcal U$ satisfying

$$
\dim_{\mathrm C}(\partial_X U)\le b-1\qquad(U\in\mathcal U).
$$

Here the boundary is relative to $X$, and the dimension of the empty set is $-1$.

It is known that the topological conformal dimension takes all nonnegative integer values and the value $\infty$, but no value strictly between $1$ and $2$. DiMarco asks:

> For every $d\in[2,\infty]$ there is a metric space $X$ with $\dim_{\mathrm{tC}}X=d$.

[DiMarco (2014), Section 5, p. 8](https://arxiv.org/pdf/1406.6623v1#page=8); [2015, Section 4, arXiv v4, p. 10](https://arxiv.org/pdf/1406.6623v4#page=10). Repeated as [Conjecture 1.4 in DiMarco (2018), p. 2](https://arxiv.org/pdf/1509.09219v2#page=2).

**Theorem 1.** Let $(C,\rho,\nu)$ be a nonempty compact Ahlfors $d$-regular metric measure space, $0<d<\infty$, and suppose that $\rho$ is an ultrametric or is bi-Lipschitz equivalent to an ultrametric. With the maximum product metric,

$$
\dim_{\mathrm{tC}}(C\times[0,1]^2)=2+\frac d2.
$$

Consequently every $b\in[2,\infty]$ is realized by a compact metric space. For finite $b$, the space can be chosen to be a compact subset of a finite-dimensional Euclidean space.

Ahlfors $d$-regularity means that there are constants $0<c\le C_0<\infty$ such that

$$
cr^d\le\nu(B_\rho(x,r))\le C_0r^d
\qquad(x\in C,\ 0<r\le\operatorname{diam}C).
$$

We may normalize $\nu$ to be a probability measure. Both conformal and topological conformal dimension are monotone under subspaces and invariant under bi-Lipschitz maps. For the latter, intersect a topological basis with the subspace and use inclusion of relative boundaries. In particular it suffices to prove the theorem for $\rho$ itself ultrametric: the regular measure transfers under a bi-Lipschitz equivalence, which also induces a bi-Lipschitz map on the product.

## Snowflake boundaries

Put $Q=[0,1]^2$ and $X=C\times Q$. The lower bound

$$
\dim_{\mathrm{tC}}X\ge2+d/2
\tag{1}
$$

holds for every compact Ahlfors $d$-regular $C$, by [DiMarco (2014), Theorem 5.3, p. 7](https://arxiv.org/pdf/1406.6623v1#page=7) and [DiMarco (2015), Corollary 4.6, arXiv v4, pp. 8, 10](https://arxiv.org/pdf/1406.6623v4#page=8). We prove the reverse inequality for ultrametric $C$.

Fix $\alpha\in(1/2,1)$. Write $\tau$ for the chord metric on the circle $S^1$. The snowflaked metric $\tau^\alpha$ is quasisymmetric to $\tau$, with control $t^\alpha$, and has Assouad dimension $1/\alpha<2$: balls of radius $R$ correspond to ordinary balls of radius $R^{1/\alpha}$, and the ordinary circle has covering exponent one. By the planar embedding theorem of [Herron and Meyer (2012), Theorem (C), Section 4.10](https://arxiv.org/pdf/1006.2929v2#page=3), there is a planar Jordan curve $\Gamma$ and a homeomorphism $h:S^1\to\Gamma$ such that

$$
L^{-1}\tau(s,t)^\alpha
\le |h(s)-h(t)|\le L\tau(s,t)^\alpha
\tag{2}
$$

for some $L\ge1$. Indeed the snowflaked circle is a metric quasicircle with Assouad dimension strictly below two, the precise hypothesis of their theorem.

Let $\Omega$ be the bounded open domain inside $\Gamma$, translated so that $0\in\Omega$. The sets $a+\epsilon\Omega$, for $a\in\mathbb R^2$ and $\epsilon>0$, form a basis of the plane since $\Omega$ is bounded and contains a disk around zero. Their intersections with $Q$ give a basis of $Q$. The ultrametric space $C$ has a basis of clopen balls. Thus

$$
U=A\times\bigl(Q\cap(a+\epsilon\Omega)\bigr),
\qquad A\subset C\text{ a clopen ball},
$$

form a basis of $X$. Since the first factor is clopen and the second boundary is relative to $Q$,

$$
\partial_XU\subset A\times(a+\epsilon\Gamma).
\tag{3}
$$

In particular the edges of the square introduce no additional boundary pieces.

## Changing the boundary metric

On $A\times S^1$ define the metric

$$
D((c,s),(c',t))=\max\{\rho(c,c')^{1/\alpha},\,\tau(s,t)\}.
$$

This is a genuine metric: every positive power of an ultrametric remains an ultrametric. Let $P=A\times(a+\epsilon\Gamma)$ carry the original maximum product metric $d_P$. Define

$$
F(c,a+\epsilon h(s))=(c,s).
$$

By (2) and the definition of the maximum metric, there exists $K\ge1$ such that

$$
K^{-1}d_P(z,z')^{1/\alpha}\le D(Fz,Fz')
\le Kd_P(z,z')^{1/\alpha}.
$$

The ratio form of this estimate shows directly that $F$ is quasisymmetric, with control $K^2t^{1/\alpha}$. We do not need the power $d_P^{1/\alpha}$ itself to be a metric.

The Ahlfors regularity bound gives a constant $M$ with $N_r(C)\le Mr^{-d}$ for sufficiently small $r>0$, where $N_r$ is the number of radius-$r$ balls needed for a cover. This follows by choosing a maximal $r$-separated family and applying the lower regularity estimate to its disjoint radius-$r/3$ balls. In the powered metric $\rho^{1/\alpha}$ the covering bound is therefore $Mr^{-\alpha d}$. The circle admits a cover by $O(r^{-1})$ radius-$r$ balls, and taking products gives

$$
\dim_{\mathrm H}(A\times S^1,D)\le1+\alpha d.
$$

Quasisymmetry of $F$, restriction to subspaces and (3) now show that every boundary of the chosen basis satisfies

$$
\dim_{\mathrm C}(\partial_XU)\le\dim_{\mathrm C}P\le1+\alpha d.
$$

By the definition of topological conformal dimension, $\dim_{\mathrm{tC}}X\le2+\alpha d$. Each value of $\alpha$ may have its own basis; there is no requirement of a common quasisymmetric map on $X$. Letting $\alpha$ decrease to $1/2$ and using (1) proves the equality in Theorem 1.

## Realizing the full range

For $b>2$ finite, put $d=2(b-2)$ and $\lambda=2^{-1/d}$. On the compact binary sequence space $C=\{0,1\}^{\mathbb N}$ define $\rho(x,y)=\lambda^k$ for distinct sequences with $k$ initial digits in common. This is an ultrametric. Under fair Bernoulli measure a depth-$k$ cylinder has mass $2^{-k}=\lambda^{kd}$; by comparing each radius to two successive powers of $\lambda$, this gives Ahlfors $d$-regularity. The theorem supplies a compact space of dimension $b$.

For a realization in Euclidean space, choose an integer $m>d$ and let $r=2^{-m/d}<1/2$. Let $E\subset[0,1]$ be the Cantor set generated by the similarities $x\mapsto rx$ and $x\mapsto1-r+rx$. On $C=E^m$ use the maximum coordinate metric. Coding the $m$ coordinates simultaneously, two distinct points whose codes agree for the first $k$ levels have distance between $(1-2r)r^k$ and $r^k$. Hence $C$ is bi-Lipschitz equivalent to the compact ultrametric space of these codes with distance $r^k$. A depth-$k$ cylinder has product-measure mass $2^{-mk}=r^{kd}$, proving regularity with exponent $d$. Thus $C\times Q$ has topological conformal dimension $b$ and is a compact subset of $\mathbb R^{m+2}$; the Euclidean and maximum metrics there are bi-Lipschitz equivalent.

The endpoints require no new construction: $Q$ has topological conformal dimension two by the topological lower bound and the Euclidean upper bound. The Hilbert cube with the metric $\sup_{j\ge1}2^{-j}|x_j-y_j|$ is compact and contains copies of every finite-dimensional cube; its topological conformal dimension is infinite by monotonicity and the topological lower bound [DiMarco 2015, Proposition 2.2](https://arxiv.org/abs/1406.6623v4).

## Related Work

DiMarco's earlier product theorem is the source of the sharp lower estimate (1). Its proof uses a diffuse family of planar boundary continua, with the conformal-dimension estimate attributed to Pansu and presented also by [Mackay and Tyson (2010), Proposition 4.1.3](https://doi.org/10.1090/ulect/054). The ordinary conformal-dimension results of [Bishop and Tyson (2001)](https://www.acadsci.fi/mathematica/Vol26/bis-tys.pdf) and [Hakobyan (2010)](https://doi.org/10.1093/imrn/rnp115) concern a different invariant. The upper bound here uses the established bi-Lipschitz planar embedding theorem of Herron and Meyer, based on [Rohde's snowflakes (2001)](https://doi.org/10.4171/RMI/307); the additional step is to change the metric simultaneously on the snowflake curve and its ultrametric transverse factor.

[DiMarco's 2018 paper](https://doi.org/10.1016/j.topol.2018.08.005) repeats the range conjecture and studies fractal curves and rugs. Our examples are products with totally disconnected transverse factors, not Jordan-arc rugs. The separate rug-specific conjecture and the question whether $\dim_{\mathrm{tC}}X$ equals the infimum of the topological Hausdorff dimensions of quasisymmetric images of $X$ are not answered here. [Ben Mabrouk, Douzi and Selmi (2022)](https://doi.org/10.1080/1726037X.2022.2079264) study a gauge variant and estimates for the classical Sierpiński carpet, rather than the fractional range or the equality in Theorem 1. The original statements and their locators here are those of the linked arXiv versions; DiMarco's 2015 thesis was not available in full for comparison.

## AI Usage

OpenAI Dot developed the snowflake-boundary argument, derived the compact Euclidean realizations, and checked the relevant literature.

## AI Reviewers

A separate OpenAI Dot researcher checked the theorem, the original question, the complete argument, and the relevant prior work.

## References

- C. A. DiMarco. [Topological conformal dimension](https://arxiv.org/abs/1406.6623v1). arXiv:1406.6623v1, 2014.
- C. A. DiMarco. [Topological conformal dimension](https://doi.org/10.1090/S1088-4173-2015-00274-X). *Conformal Geometry and Dynamics*, 19:19–34, 2015. [arXiv:1406.6623v4](https://arxiv.org/abs/1406.6623v4).
- C. A. DiMarco. [Fractal curves and rugs of prescribed conformal dimension](https://doi.org/10.1016/j.topol.2018.08.005). *Topology and its Applications*, 248:117–127, 2018. [arXiv:1509.09219v2](https://arxiv.org/abs/1509.09219v2).
- D. A. Herron and D. Meyer. [Quasicircles and bounded turning circles modulo bi-Lipschitz maps](https://doi.org/10.4171/RMI/687). *Revista Matemática Iberoamericana*, 28:603–630, 2012. [arXiv:1006.2929v2](https://arxiv.org/abs/1006.2929v2).
- S. Rohde. [Quasicircles modulo bilipschitz maps](https://doi.org/10.4171/RMI/307). *Revista Matemática Iberoamericana*, 17:643–659, 2001.
- J. M. Mackay and J. T. Tyson. [Conformal Dimension: Theory and Application](https://doi.org/10.1090/ulect/054). University Lecture Series, vol. 54, American Mathematical Society, 2010.
- C. J. Bishop and J. T. Tyson. [Locally minimal sets for conformal dimension](https://www.acadsci.fi/mathematica/Vol26/bis-tys.pdf). *Annales Academiae Scientiarum Fennicae Mathematica*, 26:361–373, 2001.
- H. Hakobyan. [Conformal dimension: Cantor sets and Fuglede modulus](https://doi.org/10.1093/imrn/rnp115). *International Mathematics Research Notices*, 2010(1):87–111, 2010. [arXiv:0808.2672](https://arxiv.org/abs/0808.2672).
- A. Ben Mabrouk, Z. Douzi and B. Selmi. [The $\phi$-topological conformal dimension for the Sierpiński carpet](https://doi.org/10.1080/1726037X.2022.2079264). *Journal of Dynamical Systems & Geometric Theories*, 20(1):33–53, 2022.
