# The question

Problem B1 in (Croft, Falconer, and Guy 1991, 50–51) asks when a triangle of prescribed edge lengths fits in another. It continues that *the same problem may be asked for tetrahedra in three dimensions*, with the arrangement of their edge lengths now relevant. Post answered the planar question (Post 1993). We answer the tetrahedral clause for closed containment. Each length is labeled by its pair of endpoints; no correspondence between the labels of the two tetrahedra is imposed in the placement.



**Theorem 1**. *Given the twelve labeled edge lengths of two nondegenerate tetrahedra $P,Q$, the criterion below decides whether $P$ contains a congruent copy of $Q$. It uses arithmetic, square roots, sign comparisons, and real roots of univariate polynomials of degree at most eight. It applies also to orientation-preserving containment if the reflected source is omitted.*



# Eliminate translation and force contact

Realize each tetrahedron from the positive-definite Gram matrix $(d_{0j}^2+d_{0k}^2-d_{jk}^2)/2$ at vertex $0$, using Cholesky factorization. Write $P=\{x:u_i\cdot x\le b_i,\ 0\le i\le3\}$, where $u_i$ is the unit outward normal and $a_i>0$ the area of facet $i$. The divergence theorem gives $$\sum_i a_i u_i=0,\qquad C:=\sum_i a_i b_i=3\operatorname{vol}(P).$$ For an orthogonal matrix $R$, put $$E(R)=\sum_i a_i h_Q(R^T u_i),\qquad h_Q(w)=\max_j q_j\cdot w .$$ Then $RQ+t\subseteq P$ for some $t$ if and only if $E(R)\le C$. Indeed the translation inequalities are $u_i\cdot t\le c_i:=b_i-h_Q(R^T u_i)$. Necessity follows by summing with weights $a_i$. Conversely choose $s_i\ge0$ with $\sum_i a_i s_i=C-E(R)$. The map $t\mapsto(u_i\cdot t)_i$ has three-dimensional image equal to $(a_i)_i^\perp$, so some $t$ has image $(c_i-s_i)_i$. At equality all four supporting planes are touched. The objective $E$ is translation invariant in $Q$, and $E(R)>0$ by evaluating with the origin inside $Q$.

Consider a minimizer of $E$ in one of the compact components of $O(3)$. If all four support directions select unique vertices, the same vertices remain selected for sufficiently small changes of $R$. Let $U$ run over the six rotations by angles $\pm\tau$ about the three coordinate axes, with $\tau\ne0$ sufficiently small. As matrices their mean is $(1+2\cos\tau)I/3$. On the neighborhood with fixed support vertices the objective is linear in the matrix entries. Therefore the values $E(UR)$ average to $(1+2\cos\tau)E(R)/3<E(R)$, contrary to minimality. Thus some support direction selects an entire edge, and for some one of the 24 facet/edge pairs $$u_i\cdot R(q_j-q_k)=0.
 \label{eq:contact}$$ Consequently it is enough to test rotations satisfying at least one of these equalities. We need not enforce that the particular edge in <a href="#eq:contact" data-reference-type="eqref" data-reference="eq:contact">[eq:contact]</a> is exposed in the subsequent feasibility test: the full support inequality is still checked. At the maximum similarity scale $C/\min E$, a minimizing rotation and its translation realize the edge contact with a host facet.

# The explicit finite tests

Use proper rotations of $Q$ and $-Q$ to include both orientation classes. For a pair $(i,e)$, $e=q_j-q_k$, choose positively oriented orthonormal frames $A,B$ whose third columns are $e/\|e\|$, $u_i$, respectively. A transverse column can be made by projecting and normalizing a coordinate vector, and the remaining column by cross product. Exactly all proper rotations satisfying <a href="#eq:contact" data-reference-type="eqref" data-reference="eq:contact">[eq:contact]</a> are $$R=BZ(\theta)Y(\pi/2)Z(\phi)A^T,$$ where $Y,Z$ are the standard rotations about their corresponding axes: $Z(\theta)Y(\pi/2)$ places the third axis on the equator, and $Z(\phi)$ gives all residual rotations fixing the initial third axis.

For each $J=(j_0,j_1,j_2,j_3)\in\{0,1,2,3\}^4$ require $$\sum_{i=0}^3 a_i u_i\cdot Rq_{j_i}-C\le0 .$$ The maximum over these 256 choices is $E(R)-C$. In each angular variable use both charts $$(\cos\alpha,\sin\alpha)
    =\epsilon\left(\frac{1-z^2}{1+z^2},\frac{2z}{1+z^2}\right),
 \qquad -1\le z\le1,\quad \epsilon\in\{+1,-1\}.$$ Thus we test four chart pairs per orientation and facet/edge pair. Each resulting test consists of polynomials $p(x,y)$ required to be simultaneously nonpositive at some $(x,y)\in[-1,1]^2$. They have separate degrees at most two, because each matrix entry is at most linear in each pair of sine and cosine variables, and the cleared denominator $(1+x^2)(1+y^2)$ is positive.

#### Finite sign test.

From the nonzero $p$’s collect the factors depending only on $x$ and a list of primitive positive-$y$-degree factors $f$ that are squarefree and pairwise coprime over the rational-function field in $x$. One can obtain these lists by removing contents, taking gcds in $y$ with derivatives and between factors, and making factors primitive again. Gauss’s lemma ensures every factor divides some original polynomial over the polynomial ring, so its separate degrees are at most two. Retain the original $p$’s for final sign evaluations.

Use the following nonzero polynomials to partition the $x$-axis: the $x$-only factors, each $y$-leading coefficient, the side values $f(x,-1),f(x,1)$, and $$\operatorname{Res}_y(f,\partial_y f),\qquad
 \operatorname{Res}_y(f,g)\quad(f\ne g).$$ All have degree at most eight: the Sylvester determinants have size at most four with entries of $x$-degree at most two. An identically zero side value corresponds to a permanent endpoint factor and does not create an event. Test both endpoints and every listed real root in $[-1,1]$, together with a midpoint between each two consecutive distinct partition points. At each selected $x$, test $y=\pm1$, every real root in $[-1,1]$ of the nonzero specializations $p(x,y)$, and the midpoints between consecutive points of that partition. Accept if all original inequalities hold at one tested pair, for any of the charts.

On an open $x$-interval complementary to the partition, the $y$-degrees do not drop. The real roots inside $[-1,1]$ have continuous ordered graphs, since they are simple, no two distinct factors share a root, and no root crosses an endpoint. Persistent endpoint roots stay fixed. All original polynomials have constant sign on each graph and in each strip between graphs; when a factor vanishes on a graph, its parent polynomial vanishes there identically. Thus the selected midpoint in $x$ tests every sign pattern over that interval. At each partition point the direct univariate test is exact, including when a constraint vanishes identically. This proves the claimed finite criterion.

# Scope and related work

The answer is an exact root-and-sign test, not a short list of length inequalities or a complexity claim for approximate real input. It does not answer the separate general algorithmic question for arbitrary polyhedra in B1. Generic real quantifier elimination already gives qualitative decidability; the point here is the contact reduction and explicit low-degree test. Firsching (Firsching 2015) gives a general quadratically constrained optimization formulation for polyhedron containment and treats the Platonic cases. Choi and Choi (Choi and Choi 2026) study planar triangle containment. Neither is used as a premise of this criterion.

# AI Usage

OpenAI Dot developed the rotation-averaging contact argument, eliminated translations, and derived the exact two-angle sign test including nongeneric contacts. No computer search or formal kernel replay was used.

# AI Reviewers

An independent OpenAI reviewer checked the original tetrahedral scope, the support and orientation reductions, the two closed angular charts, and the degree and exceptional-case analysis of the root test.





Choi, Yoonsung, and Sunghee Choi. 2026. “The Containment Polytope of a Triangle and a Convex Polygon.” <https://arxiv.org/abs/2611.08556>.





Croft, Hallard T., Kenneth J. Falconer, and Richard K. Guy. 1991. “Polygons, Polyhedra, and Polytopes.” In *Unsolved Problems in Geometry*, 48–78. New York: Springer. <https://doi.org/10.1007/978-1-4612-0963-8_3>.





Firsching, Moritz. 2015. “Computing Maximal Copies of Polyhedra Contained in a Polyhedron.” *Experimental Mathematics* 24 (1): 98–105. <https://doi.org/10.1080/10586458.2014.956374>.





Post, K. A. 1993. “Triangle in a Triangle: On a Problem of Steinhaus.” *Geometriae Dedicata* 45 (1): 115–20. <https://doi.org/10.1007/BF01667408>.




