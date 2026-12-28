# Bieri’s question

The 1979 collection of Gruber and Schneider attributes the following problem to H. Bieri (Gruber and Schneider 1979, 256, Problem 5):

> “Which convex body in $\mathbb R^2$ with given diameter and width has minimal perimeter?” *H. Bieri, [*Problems in Geometric Convexity*](https://page-one.springer.com/pdf/preview/10.1007/978-3-0348-5765-9_11#page=2), 1979, p. 256, Problem 5*

The source conjectures that the extremizers are certain polygons inscribed in a Reuleaux triangle. Croft, Falconer and Guy repeat the question and conjecture (Croft, Falconer, and Guy 1991, 30, A19). The separate problem of extremizing area with all three quantities prescribed is not considered here.



**Theorem 1**. *Let $D\ge w>0$. The set of perimeters of planar convex bodies with diameter $D$ and minimum width $w$ is the interval $$\left[\,2\sqrt{D^2-w^2}+2w\arcsin(w/D),\ 
         2\sqrt{D^2-w^2}+2D\arcsin(w/D)\,\right].$$ Write $B$ for the unit disk and set $$C=\operatorname{conv}\bigl((w/2)B\cup\{\pm(D/2)e_1\}\bigr),\qquad
 E=(D/2)B\cap\{|x_2|\le w/2\}.$$ A body $K$ attains the lower endpoint if and only if $(K-K)/2$ is a rotation of $C$; the corresponding upper endpoint criterion is a rotation of $E$. No polygon attains the lower endpoint.*





*Proof.* For a unit direction $u$, let $b_K(u)=h_K(u)+h_K(-u)$ be the width, with $h_K$ the support function. The support function of $S=(K-K)/2$ is $b_K/2$, so symmetrization preserves all widths. The diameter is the maximum directional width; the direction of a diameter segment realizes that maximum. Cauchy’s perimeter formula $P(K)=\int_0^\pi b_K(e_\theta)\,d\theta$ shows that the perimeter is preserved as well. If one compact convex body is properly contained in another, then its support function is strictly smaller on an open interval and nowhere larger, so its perimeter is strictly smaller.

Since $w/2\le h_S\le D/2$, the corresponding centered disks enclose $S$ between them. In a direction attaining the maximum, the outer disk meets the supporting line in a single point; this point and its negative belong to $S$. Thus $S$ contains a rotation of $C$. In a direction attaining the minimum, $S$ belongs to a strip of width $w$ centered at 0, so $S$ lies in a possibly differently rotated copy of $E$. This proves the bounds and the equality criteria by strict perimeter monotonicity.

For $C$ the support is $\max\{w/2,(D/2)|\cos\theta|\}$. Integrating it over the circle gives $P(C)=2\sqrt{D^2-w^2}+2w\arcsin(w/D)$. For $E$, the two straight boundary chords have length $\sqrt{D^2-w^2}$ and the two circular arcs have length $D\arcsin(w/D)$, giving the upper endpoint (with $w=D$ by continuity). The displayed figures both reach diameter $D$ horizontally and width $w$ vertically. All their Minkowski interpolants $(1-\lambda)C+\lambda E$, $0\le\lambda\le1$, retain those two equalities and $w/2\le h\le D/2$. Their perimeters interpolate linearly.

The lower equality model $C$ has genuine circular arcs for every $w>0$. For $w<D$, these correspond to the open interval of normals on which $h_C=w/2>(D/2)|\cos\theta|$; for $w=D$ the whole body is a disk. The difference body of a polygon is polygonal, so neither $C$ nor its rotations can be the central symmetral of any polygon. ◻



# Related Work

Both perimeter endpoints were proved by Kubota (1923). Dumitrescu et al., [arXiv:math/0407135v2](https://arxiv.org/pdf/math/0407135v2#page=8), p. 8, and Eq. (14), p. 24, explicitly attribute the lower inequality and cap minimizer and the upper inequality to Kubota. The upper inequality also appears in Dumitrescu, Jiang and Tóth (2014), Lemma 9. Thus the original Bieri question had an earlier answer. Santaló (1961), p. 89 and §11 pp. 101–102, already gave the sharp bounds and complete attainable diagram, citing Bonnesen–Fenchel (1934), pp. 80–81. This note retains a unified proof and central-symmetral equality criterion, without claiming mathematical novelty.

# AI Usage

OpenAI Dot independently derived the comparisons and equality criterion. A later literature check located and credited Kubota.

# AI Reviewers

A separate OpenAI review checked the two inclusions, strict perimeter comparison, both formulas, interpolation, and the equality criteria.





Croft, Hallard T., Kenneth J. Falconer, and Richard K. Guy. 1991. *Unsolved Problems in Geometry*. Springer. <https://doi.org/10.1007/978-1-4612-0963-8>.





Dumitrescu, Adrian, Minghui Jiang, and Csaba D. Tóth. 2014. “Computing Opaque Interior Barriers à La Shermer.” In *Approximation, Randomization, and Combinatorial Optimization. Algorithms and Techniques*, 28:128–43. Leibniz International Proceedings in Informatics. <https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2014.128>.





Gruber, P. M., and R. Schneider. 1979. “Problems in Geometric Convexity.” In *Contributions to Geometry*, edited by Jürgen Tölke and Jörg M. Wills, 255–78. Birkhäuser. <https://doi.org/10.1007/978-3-0348-5765-9_11>.





Kubota, T. 1923. “Einige Ungleichheitsbeziehungen über Eilinien und Eiflächen.” *Science Reports of the Tôhoku Imperial University*, 12:45–65.

Dumitrescu, Adrian, Annette Ebbers-Baumann, Ansgar Grüne, Rolf Klein, and Günter Rote. 2006. “On the geometric dilation of closed curves, graphs, and point sets.” *Computational Geometry* 36:16–38. [DOI](https://doi.org/10.1016/j.comgeo.2005.07.004); [arXiv:math/0407135v2](https://arxiv.org/abs/math/0407135v2).

Santaló, Luis A. 1961. “Sobre los sistemas completos de desigualdades entre tres elementos de una figura convexa plana.” *Mathematicae Notae* 17:82–104. [Article PDF](https://ciaem-iacme.org/wp-content/uploads/2019/05/Sobre-los-sistemas-completos-de-desigualdades-entre-tres-elementos-de-una-figura-convexa-plana.pdf).

Bonnesen, Tommy, and Werner Fenchel. 1934. *Theorie der konvexen Körper*. Springer. [DOI](https://doi.org/10.1007/978-3-642-47404-0).
