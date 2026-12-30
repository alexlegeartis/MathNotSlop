# The maximal simplex inradius in an ellipsoid

Alexey Kravatskiy  
Research led by OpenAI Dot  
30 December 2026

## Abstract

For an ellipsoid in $\mathbb R^n$ with semiaxes $a_1,\ldots,a_n$, the largest inradius of a contained $n$-simplex is $(\sum_i a_i^{-1})^{-1}$. A barycentric trace identity proves the bound without any assumption on the incenter. An induction using an apex and an ellipsoidal section constructs an attaining simplex with every vertex on the ellipsoid and a concentric insphere. This answers Klamkin's 1995 question in arbitrary dimension; the cases $n\leq3$ follow from earlier results.

## The question

In 1995 Klamkin asked for the largest inradius of an $n$-simplex inscribed in an ellipsoid with prescribed semiaxes ([Remarks on a generalization of Euler's inequality](https://cms.math.ca/wp-content/uploads/crux-pdfs/Crux_v21n09_Nov.pdf#page=2), p. 293). His preceding bound was $nr\le a_{\max}$, extending the classical circumradius–inradius inequality.

**Theorem.** Let $E$ be a nondegenerate ellipsoid in Euclidean $n$-space with positive semiaxes $a_1,\ldots,a_n$. Among all nondegenerate $n$-simplices $S\subseteq E$, the maximum inradius equals

$$
r_*=\left(\sum_{j=1}^n\frac1{a_j}\right)^{-1}.
$$

It is attained by a simplex whose vertices all lie on $\partial E$. Every maximizing simplex has its incenter at the center of $E$.

## Upper bound

The case $n=1$ is an interval. Let $n\ge2$. By a rigid motion write $E=A B_2^n$ where $A=\operatorname{diag}(a_1,\ldots,a_n)$ and $B_2^n$ is the Euclidean unit ball. Write $S=\operatorname{conv}(v_0,\ldots,v_n)$ with $v_i=A z_i$, $\|z_i\|\le1$. Let $c$ and $r>0$ denote its incenter and inradius. Let $u_i$ be the outward unit normal to the facet opposite $v_i$, and let $A_i$ be this facet's area. The corresponding halfspace is $u_i\cdot(x-c)\le r$.

Set $\lambda_i=A_i/\sum_j A_j$. The barycentric coordinate $\ell_i(c)$ is the volume fraction of the pyramid with apex $c$ over the $i$th facet. Since all the heights equal $r$, $\ell_i(c)=\lambda_i$. As $\ell_i$ is affine and vanishes on the opposite facet,

$$
\ell_i(x)=\lambda_i\left(1-\frac{u_i\cdot(x-c)}{r}\right).
$$

Differentiating $\sum_i\ell_i(x)=1$ and $\sum_i v_i\ell_i(x)=x$ gives

$$
\sum_i\lambda_i u_i=0,\qquad
\sum_i\lambda_i v_i u_i^{\mathsf T}=-r I_n.
$$

Multiply the second identity on the left by $A^{-1}$ and take the trace. Since every $\lambda_i>0$ and $\sum_i\lambda_i=1$,

$$
r\operatorname{tr}(A^{-1})
=-\sum_i\lambda_i z_i\cdot u_i
\le\sum_i\lambda_i=1.
$$

This proves the upper bound regardless of the position of the incenter, even if some vertices lie in the interior of $E$. Equality forces $z_i=-u_i$ for every $i$. Thus $\|z_i\|=1$ and every vertex lies on $\partial E$. Also,

$$
c=\sum_i\lambda_i v_i=-A\sum_i\lambda_i u_i=0.
$$

## Attainment by induction

We construct a simplex with concentric insphere by induction on the dimension. The interval $[-a_1,a_1]$ is the initial case. Let $n\ge2$, set $a=a_n$ and $r=r_*$, and put $k=\sqrt{1-r^2/a^2}>0$. In coordinates $(x,z)\in\mathbb R^{n-1}\times\mathbb R$, the section of $E$ at $z=-r$ has semiaxes $k a_i$, $i<n$.

By induction choose an inscribed $(n-1)$-simplex $B$ in this section's ellipsoid in $\mathbb R^{n-1}$, with incenter zero and inradius

$$
\rho=\frac{k}{\sum_{i<n}a_i^{-1}}
=\frac{kr}{1-r/a}
=\frac{r(1+r/a)}{k}.
$$

Take the pyramid

$$
S=\operatorname{conv}\bigl(\{(0,a)\}\cup (B\times\{-r\})\bigr).
$$

It is an $n$-simplex; the apex and all base vertices lie on $\partial E$. The origin is an interior point because $0\in\operatorname{int}B$ and lies strictly between the base and apex.

The base facet has outward inequality $-z\le r$. For any facet of $B$, write its outward inequality as $w\cdot x\le\rho$ with $\|w\|=1$. The corresponding lateral facet of $S$ has outward inequality

$$
k\,w\cdot x+\frac ra z\le r.
$$

Indeed, equality holds at the apex and on the lifted base facet, since $k\rho-r^2/a=r$, and all the other base vertices satisfy the inequality. The normal $(kw,r/a)$ has norm one. The base normal is also a unit vector. Consequently all $n+1$ facets support the ball of radius $r$ centered at the origin. As a simplex is the intersection of its facet halfspaces, this ball lies in $S$. The upper bound proves that $r$ is its inradius. This includes the step from an interval to a triangle and completes the induction.

When all $a_i=a$, this formula specializes to the Euler bound $r\le a/n$.

## Earlier results and scope

For a planar ellipse, the classical concentric Poncelet condition for a circular caustic gives the same attainment formula, as for example in [Jaud–Reznik–Garcia, Eq. (1)](https://arxiv.org/abs/2104.13174v3). In fact the *unrestricted* optima in dimensions two and three follow from the nested-simplex characterization of quantum steering ellipsoids ([Jevtic–Pusey–Jennings–Rudolph, Appendix D, Lemmas 2–3 and Eq. (D22)](https://arxiv.org/abs/1303.4724)) and its formulation in [Milne, Theorem 1 and Corollary 4](https://arxiv.org/abs/1404.0525). To see the connection, apply $A^{-1}$ to the simplex and insphere. The transformed insphere is a possibly displaced ellipsoid with semiaxes $s_i=r/a_i$ inside a simplex in the unit ball. In the corresponding canonical separable two-qubit description, the correlation matrix $T$ has singular values $s_i$ (and a zero for the planar case). In a separable mixture, $T=\sum_j p_j b_j d_j^{\mathsf T}$ with $\|b_j\|,\|d_j\|\le1$. The nuclear-norm inequality gives $\sum_i s_i\le1$. Conversely, for a centered ellipsoid with $\sum_i s_i=1$, the equally signed pairs of Bloch vectors $\pm e_i$ with weights $s_i/2$ produce a separable state with correlation matrix $\operatorname{diag}(s_i)$. The nested-simplex characterization gives attainment. Thus these low-dimensional cases are prior; the present answer concerns the arbitrary-dimensional extension, in particular $n\ge4$.

The facet-coordinate normalization in the upper bound is closely related to the simplex absorption identities in [Nevskii, Theorem 1, Eqs. (11)–(14)](https://arxiv.org/abs/1905.01937v1). The unit-ball case also recovers the classical Euler inequality discussed there. Projective polar-simplex trace conditions appear in [Dolgachev, Proposition 2.3.8, Eq. (2.17)](https://sites.lsa.umich.edu/idolga/wp-content/uploads/sites/1334/2024/08/CAG.21.pdf#page=119), and rank-one decompositions under trace constraints are classical ([Sturm–Zhang](https://doi.org/10.1287/moor.28.2.246.14485)). These are antecedents of algebraic approaches to nested quadrics.

A particularly close all-dimensional antecedent is the description of ball–ball separable cones by [Hildebrand, Proposition 2](https://arxiv.org/abs/quant-ph/0503194v1). The diagonal Lorentz–Lorentz separability criterion is given explicitly in [Hildebrand, Lemma 3.12](https://optimization-online.org/wp-content/uploads/2005/12/1260.pdf#page=7), and the corresponding nuclear-norm criterion for central Lorentz-entanglement breaking maps is also discussed in [La Piana–Müller-Hermes](https://arxiv.org/abs/2506.14480v1). Such cone criteria do not themselves state the geometric realization by a simplex with exactly $n+1$ vertices or the unrestricted maximal-inradius theorem. Our proof gives the elementary upper bound and an explicit geometric induction. No novelty is claimed for the preceding cone, trace, or low-dimensional results, nor do we address other problems about prescribed displaced inspheres.

## References

1. M. S. Klamkin. [Remarks on a generalization of Euler's inequality](https://cms.math.ca/wp-content/uploads/crux-pdfs/Crux_v21n09_Nov.pdf#page=2). *Crux Mathematicorum* 21(9), 293 (1995).
2. M. S. Klamkin and G. A. Tsintsifas. The circumradius–inradius inequality for a simplex. *Mathematics Magazine* 52, 20–22 (1979). [DOI:10.1080/0025570X.1979.11976743](https://doi.org/10.1080/0025570X.1979.11976743).
3. D. Jaud, D. Reznik and R. Garcia. Poncelet plectra: harmonious curves in cosine space. [arXiv:2104.13174v3](https://arxiv.org/abs/2104.13174v3) (2021).
4. S. Jevtic, M. Pusey, D. Jennings and T. Rudolph. Quantum steering ellipsoids. *Physical Review Letters* 113, 020402 (2014). [DOI:10.1103/PhysRevLett.113.020402](https://doi.org/10.1103/PhysRevLett.113.020402); [arXiv:1303.4724](https://arxiv.org/abs/1303.4724).
5. A. Milne. The Euler and Grace–Danielsson inequalities for nested triangles and tetrahedra: a derivation and generalisation using quantum information theory. *Journal of Geometry* 106, 455–463 (2015). [DOI:10.1007/s00022-014-0257-8](https://doi.org/10.1007/s00022-014-0257-8); [arXiv:1404.0525](https://arxiv.org/abs/1404.0525).
6. M. V. Nevskii. On some problems for a simplex and a ball in $\mathbb R^n$. *Modeling and Analysis of Information Systems* 25(6), 680–691 (2018). [DOI:10.18255/1818-1015-2018-6-680-691](https://doi.org/10.18255/1818-1015-2018-6-680-691); [arXiv:1905.01937v1](https://arxiv.org/abs/1905.01937v1).
7. I. V. Dolgachev. [Classical Algebraic Geometry: A Modern View](https://sites.lsa.umich.edu/idolga/wp-content/uploads/sites/1334/2024/08/CAG.21.pdf#page=119). Cambridge University Press (2012).
8. J. F. Sturm and S. Zhang. On cones of nonnegative quadratic functions. *Mathematics of Operations Research* 28(2), 246–267 (2003). [DOI:10.1287/moor.28.2.246.14485](https://doi.org/10.1287/moor.28.2.246.14485).
9. R. Hildebrand. Cones of ball–ball separable elements. [arXiv:quant-ph/0503194v1](https://arxiv.org/abs/quant-ph/0503194v1) (2005).
10. R. Hildebrand. An LMI description for the cone of Lorentz-positive maps. *Linear and Multilinear Algebra* 55(6), 551–573 (2007). [DOI:10.1080/03081080701251249](https://doi.org/10.1080/03081080701251249).
11. F. La Piana and A. Müller-Hermes. Annihilating and breaking Lorentz cone entanglement. *Linear Algebra and its Applications* 739, 68–103 (2026). [DOI:10.1016/j.laa.2026.03.012](https://doi.org/10.1016/j.laa.2026.03.012); [arXiv:2506.14480v1](https://arxiv.org/abs/2506.14480v1).

## AI Usage

OpenAI Dot developed the argument and prepared the exposition, beginning with the original question and the related literature.

## AI Reviewers

Two separate AI reviews checked the historical formulation, proof and scope against the relevant literature. The second review was conducted independently without access to the first review's conclusions. Neither found a mathematical defect; the earlier low-dimensional and cone-theoretic results are explicitly credited above.
