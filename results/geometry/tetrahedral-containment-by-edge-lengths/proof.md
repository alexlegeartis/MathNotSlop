# An exact edge-length test for fitting two tetrahedra (1991)

Note 795. Alexey Kravatskiy. Research led by OpenAI Dot. First published 23 December 2026; revised 1 January 2027.

## Abstract

We give an exact criterion for fitting one nondegenerate tetrahedron inside another from their labeled edge lengths, as asked by Croft, Falconer and Guy in 1991. Using the known simplex translation criterion, averaging rotations forces a tied support at a minimum. This reduces both orientation classes to a finite test of real polynomial roots of degree at most eight, including exceptional configurations. General real quantifier elimination already implies decidability; the result here is the explicit low-degree test.

Croft, Falconer and Guy [7, Problem B1, pp. 50--51] extended Steinhaus's question about fitting one triangle inside another to tetrahedra in three dimensions. Post [10] answered the planar question. In three dimensions the assignment of lengths to edges matters. We consider nondegenerate tetrahedra, with each edge length labeled by its endpoints and no prescribed matching between the vertices of the two tetrahedra.

> Which conditions on the labeled edge lengths of two tetrahedra $P,Q$ ensure that $P$ contains a congruent copy of $Q$?
>
> [Croft, Falconer and Guy, Problem B1, pp. 50--51 (1991), paraphrased](https://doi.org/10.1007/978-1-4612-0963-8_3).

We require closed containment and work with exact real arithmetic and root and sign oracles. We prove a finite criterion, not a claim of efficient numerical computation on approximate input.

**Theorem 1.** From the twelve labeled edge lengths of two nondegenerate tetrahedra $P,Q$, one can decide whether $P$ contains a congruent copy of $Q$ (closed containment). The finite test below uses exact real arithmetic, square roots, sign comparisons and an oracle for real roots of nonzero univariate polynomials of degree at most eight; no generic-position assumption is imposed. If oriented coordinate realizations are specified, the same test with the reflected source omitted decides containment by proper rotations and translations alone.

*Proof.* Translate vertex 0 of each tetrahedron to the origin. Write $B_P,B_Q$ for the invertible $3\times3$ matrices with columns the three remaining vertex vectors. For either tetrahedron, its labeled lengths determine the Gram matrix $G=B^TB$ by

$$
G_{jk}=\tfrac12(d_{0j}^2+d_{0k}^2-d_{jk}^2),\qquad 1\le j,k\le3.
$$

It is positive definite. The upper triangular Cholesky factor has first row

$$
a=\sqrt{G_{11}},\quad b=G_{12}/a,\quad c=G_{13}/a,
$$

second row $(0,d,e)$ with $d=\sqrt{G_{22}-b^2}$, $e=(G_{23}-bc)/d$, and third row $(0,0,f)$ with $f=\sqrt{G_{33}-c^2-e^2}$. The second radicand is the squared norm of the component of the second column perpendicular to the first, hence positive. Expanding the determinant gives $\det G=a^2d^2(G_{33}-c^2-e^2)>0$, so the final radicand is positive as well. Direct multiplication shows that this factor has Gram matrix $G$. Two invertible matrices with equal Gram matrices differ by a left orthogonal matrix: if $A^TA=B^TB$, then $BA^{-1}$ is orthogonal. Thus the Cholesky representatives determine containment up to orthogonal transformations from the six lengths of each tetrahedron.

*Eliminating translations.* We first eliminate translations, leaving only rotations. Write $L=B_P^{-1}$ and use the barycentric description

$$
P=\{x:(Lx)_j\ge0,\ \sum_{j=1}^3(Lx)_j\le1\}.
$$

Define normals $n_0=\sum_j L_{j,*}$, $n_j=-L_{j,*}$ for $1\le j\le3$, and bounds $b_0=1,b_j=0$. Then $P=\{x:n_i\cdot x\le b_i,\ 0\le i\le3\}$, $\sum_i n_i=0$, and $\sum_i b_i=1$. We use these normalized barycentric normals instead of facet-area weights. Every $n_i$ is nonzero because $L$ is invertible.

For $R\in O(3)$, let $q_j$ be the vertices of $Q$, with $q_0=0$, and put

$$
h_i(R)=\max_{0\le j\le3}n_i\cdot Rq_j,\qquad E(R)=\sum_{i=0}^3 h_i(R).
$$

Since a tetrahedron is the convex hull of its vertices, the translated rotated copy is contained in $P$ exactly when $h_i(R)+n_i\cdot t\le b_i$ for every $i$. Summing shows $E(R)\le1$. Conversely, if this inequality holds, set $t=B_P(h_1(R),h_2(R),h_3(R))^T$. The three inequalities through the origin become equalities, and the remaining inequality is precisely $E(R)\le1$. At $E(R)=1$ every facet is touched by this placement. Also $E(R)>0$: all $h_i\ge0$, and if every $h_i=0$, then each rotated source vertex must satisfy $(LRq_j)_i\ge0$ and $\sum_i(LRq_j)_i\le0$, so all source vertices would coincide with the origin.

This fixed-orientation criterion is the barycentric-coordinate version of Lutwak's mixed-volume formula for circumscribing simplices [9, Proposition, pp. 230--231], also stated as an equivalence by Chen, Khovanova and Klain [3, Theorem 2.1 and (2.3), p. 1164]. Indeed, if the facet has area $a_i$ and outward unit normal $u_i$, its altitude is $3\operatorname{vol}(P)/a_i$, so $n_i=a_i u_i/(3\operatorname{vol}(P))$. Thus $E(R)=V_1(P,RQ)/\operatorname{vol}(P)$, where $V_1$ is their first mixed volume (one copy of $RQ$). The fixed-orientation condition and the all-facet contact at maximal scaling are known; our explicit translation is a coordinate proof. We next reduce the rotation search to two angles.

*Reducing to a supporting edge.* The main geometric reduction is that a source edge is supported in a host facet direction at an optimum. Restrict initially to $SO(3)$, which is compact, and minimize the continuous positive function $E$. If at a minimizing $R$ every maximum $h_i$ had a unique active vertex $q_{j_i}$, then all four active vertices would remain fixed in some neighborhood of $R$. In this neighborhood $E$ equals the matrix-linear function

$$
\ell(R')=\sum_i n_i\cdot R'q_{j_i}.
$$

Take the rotations by angles with cosine $c=(1-u^2)/(1+u^2)$ and sine $\pm s=\pm2u/(1+u^2)$ about each of the three coordinate axes, where $u\ne0$ is small. There are six proper rotations $U$, all arbitrarily close to the identity, and their sum is $(2+4c)I$. It follows that

$$
\sum_U E(UR)=\sum_U\ell(UR)=(2+4c)E(R)<6E(R),
$$

contradicting minimality. Hence a minimizer has a tie between distinct vertices $q_j,q_k$ at some facet $i$, and in particular

$$
n_i\cdot R(q_j-q_k)=0. \tag{1}
$$

If $E(R)=1$, the translating vector constructed above puts both vertices and their entire edge in the host facet. When $E(R)<1$, the tie alone need not put the edge in that facet before scaling. For finding a feasible rotation, it is enough to look for rotations satisfying (1) for one of the $4\cdot6$ unordered facet/edge pairs. For sufficiency, we will test the entire support inequality; we need not check that the edge of the chosen pair is actually exposed at the tested rotation. Taking both orders of each endpoint pair merely duplicates tests.

*Two-angle charts.* Equation (1) permits an exact two-angle parameterization. For each nonzero pair $n_i,e=q_j-q_k$, choose positively oriented orthonormal frames $B,A$ with third columns $n_i/\|n_i\|$, $e/\|e\|$. To construct a frame from a unit vector $v=(v_1,v_2,v_3)$, if $v_1^2+v_2^2>0$, take first column $(-v_2,v_1,0)/\sqrt{v_1^2+v_2^2}$, second $v\times$ the first, and third $v$. In the remaining case take first column $(1,0,0)$, second $v\times(1,0,0)$, and third $v$. All formulas use arithmetic and square roots. The exact proper rotations satisfying (1) are

$$
R=B Z(\theta)Y(\pi/2)Z(\phi)A^T, \tag{2}
$$

where $Z,Y$ rotate around their indicated coordinate axes. Indeed $B^TRA$ must send the third coordinate axis to some unit vector on the equator. The first two rotation factors inside the frames in (2) do exactly that. After their inverse is applied, the remaining proper rotation fixes the third axis, and its upper-left block must be a planar rotation. Conversely, every matrix (2) obeys (1).

The condition $E(R)\le1$ is equivalent to the simultaneous inequalities

$$
\sum_{i=0}^3 n_i\cdot Rq_{J(i)}-1\le0
 \qquad(J:\{0,1,2,3\}\longrightarrow\{0,1,2,3\}).
 \tag{3}
$$

There are $4^4=256$ of them: the maximum of the left sides is $E(R)-1$. Parameterize each angular variable by the two closed semicircle charts

$$
(\cos\alpha,\sin\alpha)
  =\epsilon\left(\frac{1-z^2}{1+z^2},\frac{2z}{1+z^2}\right),
 \quad\epsilon\in\{1,-1\},\quad -1\le z\le1.
$$

These cover the full circle: for $c\ge0$ and $c^2+s^2=1$, use $z=s/(1+c)\in[-1,1]$; otherwise negate both coordinates. Include all four pairs of charts. Each $Z$-matrix after clearing its positive factor $1+z^2$ is a matrix polynomial of degree at most two in $z$. Multiplying these cleared matrices with the constant frames and the quarter-turn in (2) shows explicitly that multiplying (3) by $(1+x^2)(1+y^2)>0$ yields polynomials $p_J(x,y)\le0$ of separate degrees at most two.

*Finite root test.* We now give the finite root test, including all zero-polynomial and repeated-factor cases. It is convenient to adjoin the two inequalities $y-1\le0$ and $-y-1\le0$ to the polynomial family during projection. Their factors are permanent boundary sections, so recording pairwise resultants with them records when the other factors meet the two sides. The final samples must satisfy the original inequalities (3); the two added polynomials record the sides of the square.

*Projection.* For the augmented family, remove identically zero members when forming the factor list. In the ring $\mathbb R[x][y]$, write each member as

$$
p(x,y)=c_p(x)\prod_{f\in\mathcal F} f(x,y)^{m_{p,f}},
$$

where $c_p$ includes all factors of $y$-degree zero, and $\mathcal F$ consists of primitive factors of positive $y$-degree that are squarefree and pairwise coprime over $\mathbb R(x)$. A zero member has $c_p=0$ and all multiplicities zero. This is the classical squarefree-basis decomposition via Gauss's lemma [11, Theorems 6.6 and 6.8; Algorithm 14.21 and Theorem 14.23]: remove contents, take gcds with derivatives over the rational-function field (characteristic zero), and split common factors by pairwise gcds until the distinct factors are coprime (normalize them over the fraction field, remove duplicates and constants, and replace two overlapping factors by their gcd and two quotients; each proper split decreases the sum of the degrees of the current list). This uses only polynomial arithmetic and exact coefficient tests (in the real-arithmetic oracle model), not extraction of roots of general bivariate polynomials. Making factors primitive uses gcds in $\mathbb R[x]$, and Gauss's lemma gives genuine divisibility in $\mathbb R[x,y]$. In either ordering of the two variables, degrees add for products of nonzero polynomials over an integral domain. Hence every factor and every nonzero content has separate degrees at most two.

Use as projection polynomials the nonzero $c_p$, all leading coefficients in $y$ of members $f\in\mathcal F$, and the Sylvester resultants

$$
\operatorname{Res}_y(f,\partial_y f),\qquad
 \operatorname{Res}_y(f,g)\quad(f\ne g).
$$

The latter are nonzero by the Sylvester resultant theorem [11, Corollaries 6.15 and 6.17] and squarefreeness and coprimality over the fraction field. Both arguments of each Sylvester determinant have degree at most two in $y$, and its entries have degree at most two in $x$. The determinant's order is at most four, giving degree at most eight in $x$, the usual resultant degree estimate [11, Theorem 6.22]. For linear $f$, its nonzero derivative is constant in $y$, so the same determinant convention still works. Contents and leading coefficients have degree at most two.

Let $S$ consist of $-1,1$ and all distinct real roots in $[-1,1]$ of these nonzero projection polynomials. It is finite. Select every point of $S$, together with the midpoint of each consecutive pair in its sorted order. At each selected $x$, apply the same one-variable rule to the family $p_J(x,\cdot)$: select endpoints, all distinct real roots of nonzero specializations inside the interval, and midpoints of consecutive partition points. These fiber polynomials have degree at most two. Accept the chart if all original inequalities hold at a selected pair $(x,y)$.

To prove exactness, first note that a finite univariate family has a constant sign vector in each open complementary interval of its root partition: a change from positive to negative would force a zero by the intermediate value theorem. Identically zero polynomials have constant zero sign. This shows that the direct fiber test is exact at every projection point, including all specializations at which some $p_J$ vanishes identically.

For an open interval between consecutive projection points, every leading coefficient and every derivative and pair resultant listed above is nonzero. The classical real-polynomial cylindrical algebraic decomposition (CAD) projection/lifting theorem (McCallum's theorem, reproduced by Brown [2, Theorem 2.1 and Sections 2--4]) applies over this connected open real interval. Specifically the degree of each factor is constant, every real root is simple (the derivative resultant is nonzero), and distinct factors have no common roots (their pairwise resultants are nonzero); the discriminants are therefore nonvanishing and order-invariant. The root graphs are continuous and ordered, and the sign-invariant sections and strips form a stack over the entire interval. Equivalently, for any base point $x$, any ordinate $y$, and any other base point $x'$ in the same interval, some ordinate $y'$ over $x'$ has the same signs of all factors. The contents have constant signs on the interval by the univariate intermediate value theorem (or they are identically zero), so restoring all multiplicities preserves the signs of every augmented polynomial. In particular its two boundary inequalities also preserve signs: if $-1\le y\le1$, then $-1\le y'\le1$. Choose $x'$ to be the selected midpoint and then use the univariate root-and-midpoint rule at $x'$. This represents every feasible sign pattern, even where an input polynomial vanishes because of multiple factors. Conversely each selected pair is in the square, and acceptance directly implies (3). Thus the sample test is both necessary and sufficient for each chart.

Apply the test to both $Q$ and its central reflection $-Q$. Every orthogonal matrix of negative determinant is the negative of a proper rotation in dimension three, so the two tests together cover all congruent placements; proper-only placement is tested by the first. Applied to the two Cholesky representatives, the unrestricted test depends only on the labeled length arrays. For a prescribed orientation-preserving placement we retain the given oriented representatives in the construction; the lengths alone do not specify their handedness. This proves the theorem.

$\square$

## Maximum-scale companion

Because $E>0$ and $E(rQ,R)=rE(Q,R)$ for $r>0$, in each orientation class the maximal admissible scale is $1/\min E$. At that scale the minimizing rotation realizes an actual translated placement, all four support equalities hold, and a distinct pair of active source vertices gives an edge in a host facet. Taking the larger optimum over the two components yields the same statement for unrestricted orthogonal placements. We do not assert a degree-eight bound for the optimal scale itself.

## Related work and scope

General quantifier elimination over real closed fields [5] already decides the existence of $R,t$ by the polynomial constraints for orthogonality and vertex containment. The result above reduces to two bounded angular variables and an explicit degree-eight root test. It is not a short list of edge-length inequalities, a bit-complexity analysis for approximate real input, or an answer to B1's separate general efficient-algorithm problem for arbitrary polyhedra. The sign and root oracles are exact operations in the mathematical criterion.

Croft [6] developed an earlier local-contact approach for maximal inscribed regular polyhedra, described by Firsching [8, p. 98] as requiring seven linear constraints apart from exceptional cases. The present averaging proof does not require that generic description. Bezdek and Bezdek [1, p. 338], already cited in B1 [7, p. 51], give a sufficient facewise translation condition for general convex polyhedra, including edges and vertices among the faces. Their sufficient condition is distinct from the known exact simplex translation criterion used here. Firsching [8, Problem 2.1, p. 99] gives general quadratic optimization constraints and numerical methods with exact algebraic reconstructions, distinct from the explicit two-angle procedure. Choi and Choi [4] study the planar containment polytope. The factor-basis and open-cell CAD lifting facts used here are standard; the resultant degree estimate is also classical.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/15a9af472f90e9693391b8e846d29a6621d7402a/results/geometry/tetrahedral-containment-by-edge-lengths/lean) verifies the closed tetrahedron containment equivalence from valid labeled squared edge arrays, the proper-rotation variant for oriented realizations, translation elimination, the tied support at the minimum, full two-angle coverage, the degree bounds and finite sign test, and the attained maximal-scale contact statement. The two explicit established premises are the existence of a squarefree factor basis with the stated degree bounds and nonzero resultants, derived from [11, Sections 6.2--6.3 and 14.6], and the open-interval sign-invariant stack theorem, as derived from McCallum's theorem in [2, Theorem 2.1]. The exceptional projections and restoration of contents and powers are checked, not assumed. All 19 modules were independently replayed successfully; the eight main axiom reports use standard Lean axioms only, with the two results remaining explicit theorem premises. The formal test is a mathematical equivalence, not an executable root-finding program.

Earlier generic Lean results include Mathlib's [resultant--coprimality criterion](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Polynomial/Resultant/Basic.lean#L909) and Tau Ceti's October 2026 [irreducible-basis existence](https://github.com/TauCetiProject/TauCeti/blob/cc38d8f6902e706e56a7c34495e85c4751d03ad1/TauCeti/RingTheory/Polynomial/IrreducibleBasis.lean#L244) and [local delineability](https://github.com/TauCetiProject/TauCeti/blob/5a58ecfae85e18b165c2ce06757ac680a4ea628e/TauCeti/Geometry/RealAlgebraic/Stack/Discriminant.lean#L51) theorems. Its [McCallum lifting theorem](https://github.com/TauCetiProject/TauCeti/blob/7f5d03ac815d739116a7ec6431feaa26b4c80445/TauCeti/Geometry/RealAlgebraic/CAD/McCallum/Basic.lean#L92) uses its own projection hypotheses. These supply related generic algebraic ingredients, not the combined low-degree geometric test; they are not imported here.

## AI Usage

OpenAI Dot developed the support and averaging argument, prepared the exact sign criterion and its Lean formalization, and checked the sources. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, literature and formal correspondence, and independently replayed Lean. This is AI verification, not human peer review.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/367eaa2e2b79bde350244d4ec1dd4bf4a536536d/results/geometry/tetrahedral-containment-by-edge-lengths/note.pdf) used area-weighted facet normals, trigonometric averaging and explicit polynomial evaluations at chart boundaries. The revised proof uses barycentric normals, rational rotations and permanent side factors to match the Lean formalization. It distinguishes oriented realizations from length-only data and records the algebraic premises and the earlier simplex translation criterion. The main criterion is unchanged.

## References

[1] A. Bezdek and K. Bezdek. [When is it possible to translate a convex polyhedron in an other one?](https://real-j.mtak.hu/5463/1/StudScientMath_21.pdf#page=351) *Studia Scientiarum Mathematicarum Hungarica*, 21:337–342, 1986.

[2] Christopher W. Brown. Improved projection for cylindrical algebraic decomposition. *Journal of Symbolic Computation*, 32(5):447–465, 2001. [doi:10.1006/jsco.2001.0463](https://doi.org/10.1006/jsco.2001.0463)

[3] Christina Chen, Tanya Khovanova, and Daniel A. Klain. Volume bounds for shadow covering. *Transactions of the American Mathematical Society*, 366(3):1161–1177, 2014. [doi:10.1090/S0002-9947-2013-05855-2](https://doi.org/10.1090/S0002-9947-2013-05855-2) · [arXiv:1109.1619v1](https://arxiv.org/abs/1109.1619v1)

[4] Yoonsung Choi and Sunghee Choi. The containment polytope of a triangle and a convex polygon, 2026. [arXiv:2611.08556v2](https://arxiv.org/abs/2611.08556v2)

[5] George E. Collins. Quantifier elimination for real closed fields by cylindrical algebraic decomposition. In H. Brakhage, editor, *Automata Theory and Formal Languages*, volume 33 of *Lecture Notes in Computer Science*, pages 134–183. Springer, 1975. [doi:10.1007/3-540-07407-4_17](https://doi.org/10.1007/3-540-07407-4_17)

[6] H. T. Croft. On maximal regular polyhedra inscribed in a regular polyhedron. *Proceedings of the London Mathematical Society*, s3-41(2):279–296, 1980. [doi:10.1112/plms/s3-41.2.279](https://doi.org/10.1112/plms/s3-41.2.279)

[7] Hallard T. Croft, Kenneth J. Falconer, and Richard K. Guy. Polygons, polyhedra, and polytopes. In *Unsolved Problems in Geometry*, pages 48–78. Springer, New York, 1991. [doi:10.1007/978-1-4612-0963-8_3](https://doi.org/10.1007/978-1-4612-0963-8_3)

[8] Moritz Firsching. Computing maximal copies of polyhedra contained in a polyhedron. *Experimental Mathematics*, 24(1):98–105, 2015. [doi:10.1080/10586458.2014.956374](https://doi.org/10.1080/10586458.2014.956374)

[9] Erwin Lutwak. Containment and circumscribing simplices. *Discrete & Computational Geometry*, 19(2):229–235, 1998. [doi:10.1007/PL00009342](https://doi.org/10.1007/PL00009342)

[10] K. A. Post. Triangle in a triangle: on a problem of Steinhaus. *Geometriae Dedicata*, 45(1):115–120, 1993. [doi:10.1007/BF01667408](https://doi.org/10.1007/BF01667408)

[11] Joachim von zur Gathen and Jürgen Gerhard. *Modern Computer Algebra*. Cambridge University Press, 3rd edition, 2013. [doi:10.1017/CBO9781139856065](https://doi.org/10.1017/CBO9781139856065)
