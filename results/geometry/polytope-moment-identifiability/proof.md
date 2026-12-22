# Moment Identifiability of Polytopes with Few Facets or Vertices (2013)

Research led by OpenAI Dot.

For a full-dimensional $P\subset\mathbb R^d$, write $M_j(P)=\operatorname{vol}_d(P)^{-1}\int_P x^{\otimes j}\,dx$. The 2013 AIM workshop problem list asks whether a dimension-independent number of moments determines a polytope with a polynomial facet count (Spencer 2013, sec. 10, Problem 1). In [slide 18](https://www.math.ucdavis.edu/~lrademac/presentations/paloalto2013.pdf#page=18), Rademacher explicitly includes “facets (or vertices)” (Rademacher 2013).

> “Injectivity of polytopes with $\operatorname{poly}(n)$ (say, $n^2$) facets (or vertices) from first “100” moment tensors.” *[Rademacher (2013), slide 18, Question 1](https://www.math.ucdavis.edu/~lrademac/presentations/paloalto2013.pdf#page=18)*

**Theorem 1**. *For each $d\ge2$ and $m\ge d+1$, there exist noncongruent convex $d$-polytopes $P,Q$, each with exactly $m$ facets and $m$ vertices, such that $M_j(P)=M_j(Q)$ for $0\le j\le m-d+1$, but $M_{m-d+2}(P)\ne M_{m-d+2}(Q)$.*

Thus a sufficient uniform moment order in either class is at least $m-d+2$. Taking $m=2d$ rules out a fixed order; at $m=d^2$ the lower bound is $d^2-d+2$. We do not claim these orders suffice.

## Planar construction

Set $N=m-d+2$. Let $A$ be the regular $N$-gon with vertices $\zeta^\ell$, $0\le\ell<N$, where $\zeta=e^{2\pi i/N}$. For a uniform point $Z$ of $A$, rotation symmetry gives $\mathbb E[Z^a\bar Z^b]=\zeta^{a-b}\mathbb E[Z^a\bar Z^b]$. When $a+b<N$ and $a\ne b$, the moment vanishes; if $a=b$, it is invariant under every rotation. These monomials span all planar polynomials of those degrees. Thus $A$ and $B=e^{\pi i/(2N)} A$ have equal moments of degrees below $N$, as do their images under the common stretch $T=\operatorname{diag}(2,1)$.

Both unstretched polygons have centroid zero and the same covariance $cI_2$, $c>0$. An isometry between the stretched polygons fixes zero and preserves the eigendirections of their covariance $\operatorname{diag}(4c,c)$, so it acts by coordinate signs. Such a map commutes with $T$ and sends $A$ only to phase $0$ or $\pi$ modulo $2\pi/N$, not $\pi/(2N)$. Thus $TA$ and $TB$ are noncongruent.

Triangulate $A$ from zero. On the triangle with vertices $0,1,\zeta$, a uniform point is $S+\zeta R$, where $(S,R)$ is uniform on the standard two-simplex. Direct integration gives $$\mathbb E[S^{N-j}R^j]=\frac{2(N-j)!\,j!}{(N+2)!}.$$ It follows that $\mathbb E[(S+\zeta R)^N]=2\sum_{j=0}^N\zeta^j/((N+1)(N+2))=2/((N+1)(N+2))$. Rotation gives the same value on all the triangles, while the phase change from $A$ to $B$ multiplies it by $i$. After stretching, the test polynomial $p(x)=(x_1/2+i x_2)^N$ therefore has unequal expectations.

## Pyramid lifts

For a $k$-dimensional base $K$, let $K^+=\operatorname{conv}((K\times\{0\})\cup\{(0,H)\})$. The cross-section at height $Hu$ is $(1-u)K$. Consequently a uniform point of $K^+$ has law $((1-U)X,HU)$, where $X$ is uniform on $K$ and $U$, independent of $X$, has density $(k+1)(1-u)^k$ on $[0,1]$. A monomial $x^\alpha h^b$ has expectation $$H^b\,\mathbb E[(1-U)^{|\alpha|}U^b]\,\mathbb E[X^\alpha].$$ Moment equality through degree $N-1$ survives the lift, and the degree-$N$ homogeneous polynomial $p$ in the original coordinates continues to separate the pair: each expectation is multiplied by the same positive factor $\mathbb E[(1-U)^N]$.

At each step choose $H$ greater than both base diameters. The apex is the only vertex at distance at least $H$ from every other vertex, since each base vertex has another base vertex at distance less than $H$. A congruence would identify the apexes and restrict to a base congruence. Each lift adds one vertex and one facet. After $d-2$ lifts of $TA$ and $TB$ each count is $N+d-2=m$, as required.

#### Scope.

A common dilation preserves moment equality and can make the Hausdorff distance exceed any prescribed positive threshold. This excludes uniform absolute-error reconstruction without a size normalization, but does not settle normalized approximation.

**Scope.** A common dilation preserves moment equality and can make the Hausdorff distance exceed any prescribed positive threshold. This excludes uniform absolute-error reconstruction without a size normalization, but does not settle normalized approximation.

## Related Work

Inverse-moment and stability results (Gravin et al. 2012; Kousholt and Schulte 2021) address positive reconstruction questions, but do not give the dimension-independent identification asked here. The UnsolvedMath note (UnsolvedMath 2026) gives a parameter-count lower bound and discusses a scale obstruction. Our conclusion concerns exact normalized uniform moments, not stability with approximate data. Targeted searches through December 2026 found no exact prior for this moment-matching construction, without establishing priority.

## AI Usage

OpenAI Dot developed the rotated and stretched polygon construction. An OpenAI Dreamer proposed replacing the product lift with successive pyramids and derived the graded moment formula and the first separating moment.

## AI Reviewers

An independent OpenAI reviewer checked the source question, the normalized pyramid law, the vertex and facet counts, the apex-based noncongruence argument, and the degree-$N$ separation.

## References

Gravin, Nick, Jean Bernard Lasserre, Dmitrii V. Pasechnik, and Sinai Robins. 2012. “The Inverse Moment Problem for Convex Polytopes.” *Discrete & Computational Geometry* 48: 596–621. <https://doi.org/10.1007/s00454-012-9426-4>.

Kousholt, Astrid, and Julia Schulte. 2021. “Reconstruction of Convex Bodies from Moments.” *Discrete & Computational Geometry* 65: 1–42. <https://doi.org/10.1007/s00454-020-00225-9>.

Rademacher, Luis. 2013. “Sections of Convex Bodies, Statistical Perspective.”

Spencer, Patrick. 2013. “List of Proposed Problems for August, 2013 a.i.m. Meeting on Sections of Convex Bodies.”

UnsolvedMath. 2026. “A Necessary Moment Order and a Scale Obstruction.”
