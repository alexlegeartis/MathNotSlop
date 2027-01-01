# Prescribing cubical facets of simple four-polytopes (1995)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 22 December 2026; revised 1 January 2027.

## Abstract

We give a negative answer to Ziegler's 1995 question about prescribing the shape of a facet of a simple four-polytope. A simple four-polytope with seven facets has a distinguished combinatorially cubical facet that cannot be projectively equivalent to the standard cube in any realization of the marked face lattice. The obstruction comes from four facets that meet this cube along two pairs of opposite squares and also meet at a vertex outside it.

Barnette and Grünbaum [2, p. 299] proved that any prescribed convex polygon of the appropriate combinatorial type can be extended to a realization of a three-dimensional polytope with its original face lattice. Ziegler asks whether facet shapes can likewise be prescribed for simple four-dimensional polytopes. A full-dimensional four-polytope is simple if each vertex belongs to exactly four facets.

> "Can you prescribe the shape of a facet for simple 4-polytopes?"

> [Ziegler, Problem 6.19(ii), p. 189](https://ebooks.karbust.me/Mathematics/Gu%CC%88nter%20M.%20Ziegler%20-%20Lectures%20on%20Polytopes%20(1995)%20%5B978-1-4613-8431-1%5D.pdf#page=204) [9], first edition (1995), corrected and updated printing (2007).

The classical examples of non-prescribable facets discussed by Ziegler in four dimensions are not simple; see Ziegler [9, Example 6.22]. We show that the answer is no even if the requested shape is the projective class of the ordinary cube.

**Theorem 1.** There is a simple convex four-polytope with seven facets and a distinguished combinatorially cubical facet that is not projectively equivalent to a standard cube in any realization of the marked face lattice.

*Proof.* The obstruction uses four facets which meet the distinguished cube along two opposite pairs of its square faces and also meet at a vertex outside that cube. Such incidences are combinatorial, but a projectivity to a standard cube would impose a linear relation on their supporting forms. We first construct these incidences in a simple four-polytope.

*Construction.* In coordinates $(x,y,z,t)$, let $P$ be defined by the seven inequalities 

$$
\begin{gathered}
-t\leq 1,\\
2x+z+t\leq 1,\qquad 2y+t\leq 1,\qquad
-2x+t\leq 1,\qquad -2y+t\leq 1,\\
z\leq 1,\qquad -z\leq 1.
\end{gathered}
$$

 Denote their equality faces by $F,G_1,G_2,G_3,G_4,G_5,G_6$, respectively. The tilt $z$ in the inequality for $G_1$ forces the intersection of the four middle equalities to be a single point, while the two $x$-sides of the section at $t=-1$ remain separated for all $z\in[-1,1]$.

The origin satisfies every inequality strictly, so $P$ has nonempty interior. The first and the two $y$-inequalities give $-1\leq t\leq1$; the last two bound $z$ by 1. Substitution also bounds all remaining coordinates in absolute value by 2. Thus $P$ is a bounded intersection of seven closed halfspaces, hence a four-polytope. To see directly that each displayed inequality defines a different facet, the points 

$$
\begin{gathered}
(0,0,0,-1),\quad (1/2,0,0,0),\quad (0,1/2,0,0),\quad (-1/2,0,0,0),\\
(0,-1/2,0,0),\quad (0,0,1,-1/2),\quad (0,0,-1,0)
\end{gathered}
$$

 satisfy equality for the respective inequality and strict inequality for all the others. In its equality hyperplane each such point therefore has a relative neighborhood in $P$.

At a vertex of a four-dimensional polytope the active normals must span $\mathbb R^4$: otherwise a nonzero vector annihilated by all of them would give a short segment centered at the vertex, because all other inequalities are strict. In particular at least four inequalities are active. For $P$, no more than four can be active anywhere. Indeed, the last two cannot both be active. If $t=-1$, neither of the pairs $(G_1,G_3)$, $(G_2,G_4)$ can both be active: the first pair would give $z=4$, and the second $t=1$. There are then at most four active inequalities, including $F$. If $t>-1$, at most three of the four middle inequalities can be active unless all four are; in that case their equations give $t=1$, $x=y=z=0$, so neither last inequality is active. Thus $P$ is simple.

*Geometric faces.* The geometric facts about faces used below can be derived directly from a finite halfspace description. At a vertex, active equations determine the point uniquely, so finitely many active sets give finitely many vertices. If a point is not a vertex, take a nonzero direction annihilating the active equations through a segment centered at the point. In either direction, boundedness forces a first new active inequality at a positive finite distance; the point is a strict convex combination of these endpoints. Induction on the number of inactive constraints expresses every point as a convex combination of vertices.

Every nonempty exposed face is an intersection of equality faces. To see this, choose a point in the exposed face with a minimal number of active inequalities. The midpoint with any other point of that face can have only a subset of its active inequalities. Minimality shows that all of them are active throughout the face. Conversely, if another point of the polytope satisfies those active equalities, extend the segment from it towards the chosen point slightly beyond the chosen point. The inactive constraints are strict there, so the extension remains feasible. If the other point were outside the exposed face, this extension would exceed the supporting value, an impossibility. This proves the intersection description. Conversely each intersection of equality faces is exposed, by adding their supporting forms. Facets are exactly the equality faces in an irredundant description, as their sole-active witnesses show. If the original finite halfspace description is redundant, minimize the number of rows defining the same set. For each retained row some point violates that row but satisfies all the others; the segment from an interior point to this point yields a sole-active witness. Thus this argument covers every full-dimensional polytope in its halfspace representation [9, Definition 0.1 and Theorem 1.1].

An exposed face is the convex hull of its vertices: in a convex combination achieving a supporting equality, all vertices with positive coefficients achieve that equality. A face of an exposed face is also an exposed face of the original polytope. Indeed, for a supporting form on the smaller face add a sufficiently large positive multiple of a supporting form for the larger face. There are finitely many vertices outside the larger face, and each has a strict positive slack there, so one coefficient suffices for all of them. The resulting form supports exactly the smaller face. These facts allow us to identify the complete face lattice, including the empty face, from the consistent active sets of constraints.

On $F$, which lies at $t=-1$, the remaining bounds reduce to 

$$
-1\leq x\leq 1-z/2,\qquad -1\leq y\leq1,\qquad -1\leq z\leq1.
$$

 At every $z\in[-1,1]$ the $x$-interval has positive length. The vertices are exactly the eight choices of one endpoint in each of these three coordinate pairs: first choose $z=\pm1$, then $y=\pm1$, and then $x=-1$ or $x=1-z/2$. Each such point is determined by the four indicated equality constraints and hence is a vertex; conversely at least three remaining constraints must be active at any vertex in $F$, and at most one from each pair can be active. The nonempty faces of $F$ are specified by fixing any subset of these three endpoint choices, including the empty subset for all of $F$. Indeed, the faces of a polytope given by inequalities are intersections of its facet equality faces, and such an intersection here is empty precisely when opposite endpoint choices are required simultaneously. Its vertex set consists of exactly the choices consistent with its fixed coordinates. The same description holds for the standard cube by minimizing its affine forms coordinatewise, hence these ordered sets (with the empty face added) are isomorphic.

The pairs $G_1,G_3$ and $G_2,G_4$ meet $F$ along opposite square faces. Any square from the first pair shares an edge with any square from the second. Moreover, 

$$
q=(0,0,0,1)
$$

 is the common point of the four middle equality hyperplanes. At $q$ all four middle inequalities are tight and all three other inequalities are strict; their common equalities determine $q$ uniquely, so it is a vertex outside $F$.

*Projective obstruction.* Consider any realization of the marked face lattice of $P$. Retain the labels $F,G_1,\ldots,G_6,q$ for the corresponding faces and vertex. The four middle facets still have the incidences just established. Write their supporting inequalities, together with the other facets, as $a_i\cdot p\le b_i$, with index 0 for $F$ and indices 1 through 6 for the $G_i$. In homogeneous coordinates $(\lambda,p)\in\mathbb R^5$, let 

$$
\ell_i(\lambda,p)=b_i\lambda-a_i\cdot p.
$$

Suppose that $F$ is projectively equivalent to $C=[-1,1]^3$. A projective equivalence is represented by an injective linear map $T:\mathbb R^4\to\mathbb R^5$ on homogeneous coordinates. For $u\in C$, write $T(1,u)=c(u)(1,p(u))$, where $p(u)\in F$ and $c(u)\ne0$; the map $p(u)$ is a bijection onto $F$. The affine function $c$ has constant sign on the cube, since it is nonzero everywhere, and replacing $T$ by $-T$ if necessary makes $c>0$. This choice matters: it makes every $\ell_i(T(1,u))$ nonnegative.

Preimages of the eight vertices of $F$ are cube corners. To see this, if a preimage $u$ is in the open part of a segment joining two distinct cube points $u_1,u_2$, write $u=s u_1+(1-s)u_2$ with $0<s<1$. Linearity and the positive denominators show that 

$$
p(u)=\frac{s c(u_1)}{c(u)}p(u_1)+
      \frac{(1-s)c(u_2)}{c(u)}p(u_2),
$$

 a strict convex combination of two distinct points of $F$. This is impossible for a vertex. Any point of the cube that is not a corner lies in such a segment. Distinct vertices have distinct preimages, and there are eight cube corners, so this is a bijection of vertices.

For $i=1,\ldots,4$, the pulled-back form $\ell_i(T(1,u))$ is affine and nonnegative on $C$, and vanishes on exactly four corners, those of the corresponding square. An affine function attaining its minimum on cube corners fixes each coordinate with nonzero coefficient at its minimizing endpoint. If two coefficients were nonzero, at most two corners could minimize it. Since the affine function here has both zero and nonzero corner values, it has exactly one nonzero coordinate coefficient. Its four zero corners therefore form one of the ordinary coordinate squares of $C$.

The two opposite squares belonging to $G_1,G_3$ have no common corner, so their pulled-back zero squares must fix the same coordinate, at opposite endpoints. The same holds for $G_2,G_4$. The coordinates for these two pairs are different: squares from different pairs share two corners but are not equal. There is consequently a third coordinate $k$ fixed by none of the four pulled-back forms. The nonzero homogeneous vector 

$$
w=T(0,e_k)
$$

 is annihilated by $\ell_1,\ldots,\ell_4$, where $e_k$ is the $k$-th coordinate vector in $\mathbb R^3$. It is also annihilated by $\ell_0$: the latter pulled-back form vanishes on the whole cube, so all its homogeneous coefficients are zero.

Use an irredundant halfspace representation as justified above. At $q$ the active inequalities are precisely those for $G_1,\ldots,G_4$. If $w=(\lambda,v)$, subtract $\lambda(1,q)$ to obtain the vector $(0,v-\lambda q)$, still annihilated by the four active forms. The active-normal argument at a vertex shows $v-\lambda q=0$, hence $w=\lambda(1,q)$. But $\ell_0(1,q)>0$ because $q\notin F$. From $\ell_0(w)=0$ we get $\lambda=0$, contrary to injectivity of $T$. This contradiction proves the theorem. ∎

## Related work

Kleinschmidt [5, p. 99] gave a four-polytope with an octahedral facet whose three main diagonals cannot be made concurrent. That polytope is not simple. The four-dimensional prism over a square pyramid has a non-prescribable cubical facet, an example due independently to Barnette [1] and Sturmfels [7, Proposition 5.1], as Ziegler records in [8, p. 500] ([author's preprint](https://www.mi.fu-berlin.de/math/groups/discgeom/ziegler/Preprintfiles/037PREPRINT.pdf)) and [9, Example 6.22, p. 174]. Gouveia, Macchia, Thomas and Wiebe [3, §4.2, arXiv pp. 14--15] discuss the prism explicitly using its slack matrix. Its vertices over the pyramid apex have degree five, so it too is not simple. These earlier examples differ from our obstruction: the prism's cubical facet can, for example, be realized as an ordinary cube by choosing a square base and the appropriate interval length. Richter-Gebert and Ziegler [6] found shape obstructions even for two-faces of unrestricted four-polytopes. Graham [4, Theorem 1] states that every realization of a $d$-polytope with at most $d+3$ facets is projectively inscribable; placing the vertices on a sphere does not prescribe the projective type of an individual facet. None of these antecedents establishes the stated simple-four-polytope obstruction.

## Verification

The construction is the same as the earlier seven-point dual construction: its seven normals are the earlier dual points translated by $(0,0,0,1)$. The direct halfspace argument avoids tetrahedral facet enumeration and the polar face-correspondence theorem. The projective obstruction uses the spare homogeneous coordinate instead of computing a matrix rank. The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/af1a4649a7bac73a9745ea5e70fefabc8e67c707/results/geometry/ziegler-nonprescribable-cube-facet/lean) proves the actual finite vertex convex hull, exact facet representation, simplicity in terms of actual incident facets, the order-isomorphism of the two complete face lattices, and the obstruction for an arbitrary finite halfspace representation of an arbitrary marked realization. Redundant rows can be removed within the proof. Projectivity is defined by the injective homogeneous linear map, nonzero denominators and a bijection on the entire cube and actual facet. All twenty-two modules were independently replayed and the final declarations depend only on standard Lean axioms. No additional mathematical premise or numerical enumeration is used. Graham's separate [Lean development](https://github.com/6/clank-lab/blob/5ab864461c1dca1df2762482a44435765c354364/results/few-facet-inscribability/lean/Challenge.lean) verifies the one-dimensional distance identity and quadratic bound, not a facet-prescription theorem; it is not imported or replayed here.

## AI Usage

OpenAI Dot developed the original seven-point construction and rank obstruction and prepared the direct halfspace proof and formalization.

## AI Reviewers

Separate AI reviewers checked the source question, geometric construction, projective obstruction, face-lattice correspondence and independently replayed the twenty-two Lean modules. This is not human peer review.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/geometry/ziegler-nonprescribable-cube-facet/note.pdf) used the same example via duality and the rank of the facet restrictions. The revision gives the matched direct halfspace proof, makes the geometric and projective correspondence explicit, and clarifies the prior nonsimple examples and source printing. The mathematical theorem is unchanged.

## References

[1] David W. Barnette. Two “simple” 3-spheres. *Discrete Mathematics*, 67(1):97–99, 1987. [doi:10.1016/0012-365X(87)90169-5](https://doi.org/10.1016/0012-365X(87)90169-5).

[2] David W. Barnette and Branko Grünbaum. Preassigning the shape of a face. *Pacific Journal of Mathematics*, 32(2):299–306, 1970. [doi:10.2140/pjm.1970.32.299](https://doi.org/10.2140/pjm.1970.32.299).

[3] João Gouveia, Antonio Macchia, Rekha R. Thomas, and Amy Wiebe. The slack realization space of a polytope. *SIAM Journal on Discrete Mathematics*, 33(3):1637–1653, 2019. [doi:10.1137/18M1233649](https://doi.org/10.1137/18M1233649), [arXiv:1708.04739v4](https://arxiv.org/abs/1708.04739v4).

[4] Peter Graham. Projective inscribability of polytopes with few facets. Hexagon preprint, 2612.00247v1, 2026. [doi:10.5281/zenodo.24759708](https://doi.org/10.5281/zenodo.24759708).

[5] Peter Kleinschmidt. [On facets with non-arbitrary shapes](https://msp.org/pjm/1976/65-1/pjm-v65-n1-p10-s.pdf). *Pacific Journal of Mathematics*, 65(1):97–101, 1976.

[6] Jürgen Richter-Gebert and Günter M. Ziegler. Realization spaces of 4-polytopes are universal. *Bulletin of the American Mathematical Society*, 32(4):403–412, 1995. [doi:10.1090/S0273-0979-1995-00604-X](https://doi.org/10.1090/S0273-0979-1995-00604-X), [arXiv:math/9510217v1](https://arxiv.org/abs/math/9510217v1).

[7] Bernd Sturmfels. Some applications of affine Gale diagrams to polytopes with few vertices. *SIAM Journal on Discrete Mathematics*, 1(1):121–133, 1988. [doi:10.1137/0401014](https://doi.org/10.1137/0401014).

[8] Günter M. Ziegler. [Three problems about 4-polytopes](https://www.mi.fu-berlin.de/math/groups/discgeom/ziegler/Preprintfiles/037PREPRINT.pdf). In T. Bisztriczky, P. McMullen, R. Schneider, and A. Ivić Weiss, editors, *Polytopes: Abstract, Convex and Computational*, pp. 499–502. Kluwer Academic Publishers, Dordrecht, 1994. [doi:10.1007/978-94-011-0924-6_20](https://doi.org/10.1007/978-94-011-0924-6_20).

[9] Günter M. Ziegler. *Lectures on polytopes*. Graduate Texts in Mathematics 152, Springer, 1995. [doi:10.1007/978-1-4613-8431-1](https://doi.org/10.1007/978-1-4613-8431-1).
