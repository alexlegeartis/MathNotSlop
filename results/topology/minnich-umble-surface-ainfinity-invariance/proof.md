# Topological invariance of polygonal surface coalgebras (2018)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## The question

Minnich and Umble, [*An A-infinity-coalgebra structure on a closed compact surface*](https://doi.org/10.1515/gmj-2018-0052), *Georgian Mathematical Journal* 25(4) (2018), 593–602, construct higher coproducts on the cellular chains of a directed polygon and descend them to homology after gluing the edges to form a closed surface. In the [third arXiv version, §5, p. 12](https://arxiv.org/pdf/1801.08071v3#page=12) (22 February 2018) they ask if the structure is topologically induced; in the [fifth version, §5, pp. 12–13](https://arxiv.org/pdf/1801.08071v5#page=12) (30 July 2018) they conclude:
> But whether or not the $A_\infty$-coalgebra structure on homology observed here is topologically invariant is an open question.

We establish the comparison with actual topological chains for their compatible directed polygons, which yields ordinary $A_\infty$-invariance.

## Main result

**Theorem.** Let $S$ be a connected closed surface with orientable genus $g\ge2$ or nonorientable genus $g\ge2$. Let $P$ be any of the one-vertex polygonal presentations to which the directed two-path construction of Minnich–Umble §4–5 applies: every boundary edge is directed from an initial vertex to a terminal vertex along one of two boundary paths, each pair to be identified carries the same directed label, and after pairwise gluings all vertices become one vertex. Let $H$ be their quotient $A_\infty$-coalgebra on $H_*(S;\mathbb F_2)$.

Then $H$ is $A_\infty$-quasi-isomorphic, by a coaugmented morphism, to normalized singular chains of $S$ with the Alexander–Whitney coalgebra (or equivalently the normalized chains of a simplicial $K(\pi_1 S,1)$). Its $A_\infty$-isomorphism class is therefore independent of the admissible polygonal presentation. Strict preservation of the specified operations by an invertible linear map is false in general: the same nonorientable surface of genus four has admissible choices with $\Delta_6=0$ and $\Delta_6\ne0$.

The orientable torus, sphere, and real projective plane cases discussed at the end of §5 are also addressed below, although the open question itself focuses on the stated genus $g\ge2$ application. No assertion is made for arbitrary cell decompositions not in the authors' construction or for an $E_\infty$-coalgebra enhancement.

## The polygonal cobar differential

Work over $k=\mathbb F_2$. All signs are immaterial. The quotient has a unique vertex $v$, $m$ directed one-cells $e_1,\ldots,e_m$ (where $m=2g$ for orientable genus $g$, $m=g$ for nonorientable genus $g$), and one cellular two-generator $p$. Every label occurs twice in the boundary, so the cellular differential vanishes over $k$; this complex is exactly homology. The two paths, both read in their own direction from initial to terminal vertex, give words
$$
 U=e_{i_1}\cdots e_{i_a},\qquad V=e_{j_1}\cdots e_{j_b}.
$$
The usual boundary traversal is $UV^{-1}$, not $UV$: the second path is traversed backward. All label identifications align arrows. Therefore $\pi_1(S)=\langle g_1,\ldots,g_m\mid U(g)V(g)^{-1}=1\rangle$.

The generalized formula of Minnich and Umble (Corollary 15) sums over increasing subsequences on the first path and decreasing boundary indices on the second, exactly increasing *path order* after reading both directed paths. Thus the quotient coalgebra is strictly coaugmented and counital, with $v$ group-like, $e_i,p$ primitive parts in $\Delta_2$, and $\Delta_k$ for $k\ge3$ zero on the vertex and edges. For the reduced $\Delta_k$ on $p$, $k\ge2$, sum one tensor over every ordered $k$-subsequence of $U$, plus every ordered $k$-subsequence of $V$. Each occurrence is separate; repeated labels do not mean choosing distinct symbols, and terms cancel only by addition mod 2. This descends for every compatible gluing because the images of identified vertices and directed edges have identical reduced operations. The $A_\infty$ identities follow from their Corollary 15 and the surjective quotient.

For a coaugmented $A_\infty$-coalgebra write $\bar H=H/kv$. Its reduced cobar is the tensor algebra $T(s^{-1}\bar H)$, with differential determined by the reduced operations on desuspended generators. Here all operations are finite. Write $x_i=s^{-1}e_i$, degree zero, and $y=s^{-1}p$, degree one. Then
$$
 dx_i=0,\qquad
 dy=R(x):=\prod_{l=1}^a(1+x_{i_l})+\prod_{l=1}^b(1+x_{j_l}).
 \tag{1}
$$
Indeed the constant terms cancel, the linear terms cancel because every label appears twice, and the degree $k\ge2$ terms are precisely the indicated ordered subsequences. In particular $d$ has no constant or linear term on generators. No convergence or completion is needed for (1).

## A comparison with topological chains

Let $G=\pi_1(S)$. The normalized simplicial bar complex of the group is $C_*(BG;k)$, where an $r$-simplex $[a_1|\cdots|a_r]$ is nondegenerate if no $a_i=1$. Its usual simplicial realization is a $K(G,1)$. Alexander–Whitney coproduct is deconcatenation, with the unique vertex as coaugmentation. Write $X_a=s^{-1}[a]$ of degree zero and $Z_{a,b}=s^{-1}[a|b]$ of degree one in its reduced cobar. For the identity set $X_1=0$ and $Z_{1,b}=Z_{a,1}=0$, consistent with normalized chains. The bar faces and reduced Alexander–Whitney product give
$$
 dX_a=0,\qquad
 dZ_{a,b}=X_b+X_{ab}+X_a+X_aX_b
          =(1+X_a)(1+X_b)+(1+X_{ab}).
 \tag{2}
$$
Equation (2) also holds when one of $a,b$ or their product is the identity by the normalized conventions (if a factor is the identity, the right side is zero).

For a finite sequence $W=(w_1,\ldots,w_\ell)$ of elements of $G$, let $[W]_G=w_1\cdots w_\ell$ and $P_W=\prod(1+X_{w_i})$. Define a degree-one polynomial $Y_W$ recursively by $Y_\varnothing=0$, and, for $W=W'w$,
$$
 Y_{W'w}=Y_{W'}(1+X_w)+Z_{[W']_G,w}.
$$
Then
$$
 dY_W=P_W+(1+X_{[W]_G}).
 \tag{3}
$$
The empty case is $1+1=0$; the induction follows by Leibniz and (2), since the middle $(1+X_{[W']_G})(1+X_w)$ terms cancel.

Read the polygonal words $U,V$ in $G$, so $[U]_G=[V]_G$. Equations (1) and (3) yield an augmented graded algebra map commuting with the differential:
$$
 \Phi:\Omega H\longrightarrow\Omega C_*(BG;k),
 \qquad x_i\longmapsto X_{g_i},\quad
 y\longmapsto Y_U+Y_V.
 \tag{4}
$$
There are no constant terms in images of generators, and each is a finite polynomial (one degree-one bar generator followed by a finite product of degree-zero factors in each summand). In particular (4) extends continuously to completed tensor algebras if that usual convention for general $A_\infty$-coalgebra morphisms is used.

For precision about that correspondence, expand the image of each desuspended generator by tensor length. Its length-$n$ component, resuspended on input and outputs, is a map $F_n:\bar H\to (\overline{C_*(BG)})^{\otimes n}$ of homological degree $n-1$. The conditions that (4) is a graded algebra map and $d\Phi=\Phi d$, read by tensor length on the generators, are exactly the $A_\infty$-coalgebra morphism equations (all Koszul signs vanish mod 2). Thus (4) defines an $A_\infty$-coalgebra morphism $F$, not merely a map between degree-zero quotient rings. The coaugmentation is sent to the unique vertex and higher components on it are zero; passing between reduced and strictly counital/coaugmented structures restores all the primitive terms. No conilpotence or bounded degree of bar chains is being assumed to get (4); tensor-length finiteness of images is explicit.

## The quasi-isomorphism

The length-one equation says that $F_1$ is a chain map. On $H_0$ it identifies the vertices, and on $H_1$ it sends the given basis to the classes of $[g_i]$. This is an isomorphism: the abelianization modulo 2 of the displayed one-relator group presentation has $m$ free mod-2 generators, as each letter occurs twice. On the two-cell, $F_1(p)$ is a two-cycle in bar chains (equivalently, take the length-one part of $d\Phi(y)=\Phi(dy)$, whose right side has no linear term).

We verify its homology class is nonzero without assuming that the specified higher operations already came from topology.

**Lemma.** The quadratic part $R_2$ of (1) is nonzero for every admissible polygon of a nonspherical closed surface.

**Proof.** Let $r=UV^{-1}$ be the actual free-group relator and let $M$ be the Magnus substitution $g_i\mapsto1+x_i$ into formal noncommutative power series, inverse $g_i^{-1}\mapsto(1+x_i)^{-1}$. Then $M(r)-1=R(x)M(V)^{-1}$, whose quadratic part is $R_2$ because $R$ has no lower terms and $M(V)^{-1}$ has constant term one.

Use the standard presentation of the same surface group $G$, with $m$ generators and relator $r_0=\prod [a_i,b_i]$ in the orientable case, or $r_0=\prod a_i^2$ in the nonorientable case. Its Magnus quadratic part is respectively $\sum_i(A_iB_i+B_iA_i)$ or $\sum_i A_i^2$, both nonzero. Lift the images of the standard generators under an isomorphism of these group presentations to words in the free group on $g_1,\ldots,g_m$; denote the resulting free-group homomorphism by $f$. The linear part of its Magnus substitution is invertible, because both presentations have free mod-2 abelianization of dimension $m$ and the homomorphism induces the given group isomorphism. Consequently the nonzero quadratic part of $M(r_0)-1$ remains nonzero after this substitution. But $f(r_0)$ belongs to the normal closure of $r$. If $R_2$ vanished, $M(r)\equiv1\pmod{(\mathbf x)^3}$, and every finite product of conjugates of $r^{\pm1}$, including $f(r_0)$, would have the same property. Contradiction. This proves the lemma.

By (1), $R_2$ is the reduced binary coproduct on the source two-cell. The length-two $A_\infty$-morphism equation implies that $F_1$ respects binary coproducts on homology: the homotopy term is a boundary. Explicitly, $F_1^{\otimes2}\bar\Delta_2(p)$ and $\bar\Delta_2 F_1(p)$ are homologous in the tensor complex of bar chains. The first is a nonzero homology class in bidegree $(1,1)$, by the lemma, the $H_1$ isomorphism, and Künneth over the field. Therefore $F_1(p)$ is not a boundary, since Alexander–Whitney is a chain map.

Every connected closed orientable surface of positive genus and every nonorientable surface of genus at least two is aspherical (the exceptional closed surfaces are $S^2$ and $\mathbb RP^2$). Hence $BG$ is homotopy equivalent to $S$, so $H_2(BG;k)=k$ and the higher homology vanishes. We have proved that $F_1$ is an isomorphism on all homology, including degree 2. The standard simplicial-to-singular chain comparison of $BG$ preserves the Alexander–Whitney coproduct, and a homotopy equivalence of spaces induces a quasi-isomorphism of such singular chain coalgebras. Thus (4) indeed compares the specified polygonal structure to actual topological chains, answering the stronger v3 formulation; no need to identify the entire completed cobar homology or to assume convergence of a non-simply-connected Adams cobar spectral sequence.

Dualize over $k$. The algebraic dual of $F_1$ is a quasi-isomorphism because vector-space duality is exact. Each higher component $F_n$ defines an $A_\infty$-algebra map in the reverse direction, by evaluating $n$ cochains on the $n$ tensor factors; no identification of a full infinite-dimensional tensor dual with a tensor of duals is needed. The polygon dual is finite dimensional and minimal ($m_1=0$). The strict augmented cochain algebra has a minimal $A_\infty$ model, unique up to $A_\infty$-isomorphism, by the classical Kadeishvili theorem (see [Keller, §§3.3–3.7](https://arxiv.org/abs/math/9910179)). Consequently two such polygonal duals are $A_\infty$-isomorphic in the augmented strictly unital setting. Dualizing between the finite-dimensional polygon models gives the asserted coaugmented coalgebra $A_\infty$-isomorphism. It is not necessarily a strict isomorphism, nor is a natural uniquely chosen isomorphism claimed. A quasi-isomorphism in a chain of topological models suffices for this minimal-model uniqueness. This establishes the full ordinary invariant question for the authors' admissible decompositions.

## Strict dependence on the directed presentation

The distinction between ordinary and strict isomorphism already appears in [Minnich's 2017 thesis, §6, p. 30](https://sites.millersville.edu/rumble/StudentProjects/Minnich/thesis.pdf#page=30), where the Klein bottle has a nonzero operation $\Delta_3(K)=b\otimes a\otimes b$, whereas the standard Klein bottle model in the final 2018 article has only a binary operation. The following octagon gives another illustration within the general directed-polygon construction.

Take the standard octagon with cyclic boundary $a,a,b,b,c,c,d,d$, gluing like labels along the boundary orientation, yielding the connected sum of four projective planes. All its vertices become one. Direct the first four boundary edges forward and the last four backward (reverse the arrow on each occurrence of $c,d$); the two directed paths then read $U=aabb,\ V=ddcc$. Both path endpoints are distinct vertices of the octagon but identified in the surface. The label gluing aligns arrows (each duplicate pair lies wholly within one path). With this admissible two-path marking, $\Delta_k(p)=0$ for $k>4$.

For the same polygon with unchanged edge identifications, instead direct the first six forward and last two backward; the paths read $U=aabbcc,\ V=dd$. The quotient surface is unchanged, and the arrows again align for each pair. The source operation in arity six contains exactly the term
$$
             \Delta_6(p)=a\otimes a\otimes b\otimes b\otimes c\otimes c\ne0
$$
from the length-six path; no term from the length-two path. In both coaugmented minimal structures the edge classes form a basis, so a strict linear coalgebra isomorphism, which must commute with every specified $\Delta_k$, cannot carry zero $\Delta_6$ to nonzero. Both cases satisfy Corollary 15; no use of invalid incompatible directed pair orientations (in orientable cases the signs of each edge occurrence must be opposite in the oriented boundary, one occurrence on each path). The source's special standard decompositions in Figures 5–6 remain valid; this illustrates the wider compatible polygon construction, not a contradiction to its calculations. By the theorem above these structures are nevertheless $A_\infty$-isomorphic through higher components.

## Low genera

The torus is aspherical and the same proof applies to its admissible 4-gon; its source-standard reduced operation is binary only. The Klein bottle is already included as nonorientable genus two; our proof covers even admissible alternative polygon choices, without presupposing that every such choice has only a binary operation.

For the sphere $S^2$ the reduced homology is one-dimensional in degree two. Degree reasons force all minimal reduced higher coproducts to vanish: $\Delta_k$ has degree $k-2$, so its output on a degree-two class has total degree $k$, whereas $k$ reduced factors have total degree $2k$. The unique minimal strictly counital structure is the topological one by Kadeishvili over the field.

For $\mathbb RP^2$, the source final paragraph says that only $\Delta_2$ is nonzero, with the ordinary cup square. This structure is genuinely a topological chain model: take the simplicial bar construction of $C_2=\{1,a\}$, whose normalized chains have one simplex $[a|\cdots|a]$ per degree. Its simplicial 2-skeleton has one vertex, an edge, and one 2-cell attached along the loop $a^2$, hence its realization is homotopy equivalent to $\mathbb RP^2$ (it is the standard degree-two attaching-map CW homotopy type). Over $\mathbb F_2$, its normalized differential is zero: in the two-cell the two outer faces agree and the middle face is degenerate; likewise the edge's endpoints agree. Reduced Alexander–Whitney on the two-cell gives $[a]\otimes[a]$. There are no higher operations in this strict simplicial chain coalgebra. The simplicial-to-singular chain comparison gives precisely the minimal structure described by the source. This treats the low-genus examples separately, not by incorrectly identifying $\mathbb RP^2$ with $BC_2$.

## Relation to earlier work

The higher polygonal operations are due to Minnich and Umble; their binary diagonal builds on [Kravatz's construction](https://sites.millersville.edu/rumble/StudentProjects/Kravatz/finaldraft.pdf). As noted above, Minnich's 2017 thesis already illustrates strict dependence on a polygonal presentation. Our contribution is the explicit comparison of the full specified structure with actual topological chains and the resulting ordinary $A_\infty$-invariance, not the first example of distinct strict higher operations.

The bar construction, Alexander–Whitney coproduct, cobar description of infinity morphisms and minimal-model uniqueness are standard; see [Keller](https://arxiv.org/abs/math/9910179) and [Negron–Volkov–Witherspoon](https://arxiv.org/abs/1805.03167). Related connections between group presentations and higher operations occur in [Fenn–Sjerve, Theorem 4.2](https://doi.org/10.4153/CJM-1987-015-5) and [Gadish](https://arxiv.org/abs/2308.13635), using iterated Fox derivatives or Magnus expansions and Massey products. [Positselski](https://arxiv.org/abs/1507.04691) gives a broader context for bar constructions and quasi-formality. [Pál and Quick, Theorems 1.1–1.2 and §5](https://arxiv.org/abs/2612.15091v1) study finite formality for continuous pro-$p$ cochains, including surface group completions. This is distinct from the comparison of these particular polygonal operations with ordinary topological chains. No formality or $E_\infty$ claim is made.

The [Left to Solve entry](https://lefttosolve.com/p/arxiv-1801.08071) records a formal-statement mismatch in [PR 241822](https://github.com/lefttosolve2/open-math-agents/pull/241822): the formal proof concerns the graded Hom differential identity of Proposition 1, not the surface invariance question.

## References

- Q. Minnich and R. Umble, [*An A-infinity-coalgebra structure on a closed compact surface*](https://doi.org/10.1515/gmj-2018-0052), Georgian Mathematical Journal 25(4) (2018), 593–602; [arXiv:1801.08071](https://arxiv.org/abs/1801.08071).
- Q. Minnich, [*An A-infinity-coalgebra structure on the cellular chains of a polygon*](https://sites.millersville.edu/rumble/StudentProjects/Minnich/thesis.pdf), Senior Honors Thesis, Millersville University, 2017.
- D. Kravatz, [*Diagonal approximations on an n-gon and the cohomology ring of closed compact orientable surfaces*](https://sites.millersville.edu/rumble/StudentProjects/Kravatz/finaldraft.pdf), Senior Honors Thesis, Millersville University, 2008.
- B. Keller, [*Introduction to A-infinity algebras and modules*](https://arxiv.org/abs/math/9910179), Homology, Homotopy and Applications 3(1) (2001), 1–35.
- C. Negron, Y. Volkov and S. Witherspoon, [*A-infinity-coderivations and the Gerstenhaber bracket on Hochschild cohomology*](https://doi.org/10.4171/JNCG/372), Journal of Noncommutative Geometry 14 (2020); [arXiv:1805.03167](https://arxiv.org/abs/1805.03167).
- R. Fenn and D. Sjerve, [*Massey products and lower central series of free groups*](https://doi.org/10.4153/CJM-1987-015-5), Canadian Journal of Mathematics 39(2) (1987), 322–337.
- N. Gadish, [*Letter-braiding: bridging combinatorial group theory and topology*](https://arxiv.org/abs/2308.13635), arXiv:2308.13635 (2023), v4 (2026).
- L. Positselski, [*Koszulity of cohomology = K(π,1)-ness + quasi-formality*](https://doi.org/10.1016/j.jalgebra.2017.03.022), Journal of Algebra 483 (2017), 188–229; [arXiv:1507.04691](https://arxiv.org/abs/1507.04691).
- A. Pál and G. Quick, [*On the completed group algebra and formality for pro-p groups*](https://arxiv.org/abs/2612.15091v1), arXiv:2612.15091v1 (2026).

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

A separate OpenAI Dot agent checked the mathematical proof, original formulation and related literature. No human peer review or Lean formalization of this note is claimed.
