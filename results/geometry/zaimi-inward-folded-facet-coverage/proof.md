# The question

Igor Pak’s 2012 olympiad theorem says that rotating the side faces of a convex pyramid inward about its base edges covers the base (Pak 2012). In a 2020 discussion of this theorem, Gjergji Zaimi asked whether an arbitrary convex polytope has any facet covered by its folded neighbors (Zaimi 2020). Each fold fixes the shared edge pointwise and puts the neighbor in the plane of the target, on the same side of the edge as the target. Only facets sharing a whole edge are neighbors. This is a covering test after folding, not a simultaneous-motion or hinge-relocation question.



**Theorem 1**. *The convex hull of these points, numbered $0,\ldots,5$, has no facet covered by its inward-folded neighbors: $$(21,0,1),\ (9,6,-2),\ (-12,6,-3),\ (-21,0,1),\
 (-6,-6,2),\ (12,-6,0).$$*



# The eight facets and the folds

Table <a href="#tab:cert" data-reference-type="ref" data-reference="tab:cert">1</a> lists the eight facets. The second column gives $\det(B-A,C-A,E-A)$ for the vertices $E$ not in the row, in increasing order. The three determinants in each row are strictly of one sign, so these are supporting triangles and the hull is three-dimensional. Euler’s formula and $3f\le 2e$ give $f\le2v-4\le8$: the list is exhaustive.

For a target face, consider its edges in cyclic order. At one such edge call its endpoints $A,B$, its remaining vertex $C$, and the neighboring face’s remaining vertex $D$. Put $$e=B-A,\quad c=C-A,\quad d=D-A,\quad L=e\cdot e,\quad
 m_c=e\cdot c,\quad m_d=e\cdot d.$$ Let $N_C=L(c\cdot c)-m_c^2>0$, $N_D=L(d\cdot d)-m_d^2>0$, $U=LA+m_d e$, and $V=Lc-m_c e$. The inward-folded neighboring triangle is $ABD'$, where $$D'=(U+rV)/L,\qquad r=\sqrt{N_D/N_C}.$$ Indeed $U/L$ is the projection of $D$ to the hinge line, and $rV/L$ points to the target side of the hinge while having the original perpendicular length.

# One uncovered point in each face

Use $[u,v]=u_1v_2-u_2v_1$ for the determinant after horizontal projection. The listed triples $ABC$ are projected counterclockwise, so $[B-A,D'-A]=r[B-A,C-A]>0$ in each cyclic test. Given the three weights from a row in its listed vertex order, let $Y$ be the weighted sum of the vertices. They sum to $16$, so $W=Y/16$ is in the relative interior of the target triangle.

The entries $BD'$ and $D'A$ in the final column select a directed boundary side of the folded triangle. For each of the three neighbors in cyclic edge order, the selected side gives a strictly negative orientation test at $W$. After multiplying by $16L$, the two tests are respectively $$[U-LB,Y-16B]+r[V,Y-16B],
 \qquad [LA-U,Y-16A]-r[V,Y-16A].$$ The support determinants are integers and the sign tests have the form $a+b\sqrt{N_D/N_C}$ with integers $a,b$. When $a,b$ have opposite signs the sign is decided by comparing $a^2 N_C$ and $b^2 N_D$; otherwise it is immediate. The table and the accompanying exact verifier give the strict signs. Hence no folded neighbor covers $W$, for any of the eight facets.



| Face  | Supporting determinants | Weights  | Neighbor thirds | Negative sides |
|:-----:|------------------------:|:--------:|:---------------:|:--------------:|
| $013$ |       $-252,-504,-1008$ | $3,11,2$ |     $5,2,4$     | $BD',D'A,BD'$  |
| $015$ |          $378,1008,684$ | $9,3,4$  |     $3,2,4$     | $D'A,BD',BD'$  |
| $034$ |        $-504,-756,-504$ | $2,3,11$ |     $1,2,5$     | $BD',BD',D'A$  |
| $045$ |       $-684,-1044,-504$ | $3,2,11$ |     $3,2,1$     | $D'A,BD',D'A$  |
| $123$ |        $-252,-522,-882$ | $2,11,3$ |     $5,4,0$     | $BD',D'A,D'A$  |
| $125$ |           $378,882,720$ | $12,2,2$ |     $3,4,0$     | $D'A,BD',BD'$  |
| $234$ |            $756,522,36$ | $6,6,4$  |     $1,0,5$     | $BD',D'A,BD'$  |
| $245$ |           $1044,720,36$ | $1,14,1$ |     $3,0,1$     | $BD',D'A,BD'$  |

Exact facet and noncoverage certificates. Columns four and five are in the cyclic hinge order for each target face.



#### Scope.

The example does not contradict Pak’s theorem, where the base of a pyramid always passes the test. The Zalgaller projection question discussed later in the same thread asks for a congruent copy of a shadow and is separate. The complete thread was checked for an earlier answer to the hinge-covering question; none was found. We make no absolute priority claim.

# AI Usage

OpenAI Dot developed the thin-polyhedron construction, found the integer configuration and interior witnesses, verified the sign comparisons with integer arithmetic, and drafted the note and verifier.

# AI Reviewers

An independent OpenAI reviewer checked the original source and all of its follow-up comments, and independently replayed the eight facet checks and 24 strict inward-fold exclusions by exact arithmetic.





Pak, Igor. 2012. “Inward Folding of the Side Faces of a Convex Pyramid.” All-Russian Mathematical Olympiad, grade 11, problem 11.4; Problems.ru record 116774. <https://problems.ru/view_problem_details_new.php?id=116774>.





Zaimi, Gjergji. 2020. “Facet Coverage by Folding Neighboring Faces.” MathOverflow comment 962706 on answer 379204, 18 December. <https://mathoverflow.net/questions/8247/one-step-problems-in-geometry/379204#comment962706_379204>.




