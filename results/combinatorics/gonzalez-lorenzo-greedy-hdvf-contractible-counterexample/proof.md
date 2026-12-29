# Greedy homological discrete vector fields can fail on contractible complexes (2016)

## Original question and result

A homological discrete vector field (HDVF) is a pair of disjoint sets $(P,S)$ of primary and secondary cells such that, in each degree, the boundary submatrix with secondary-cell columns and primary-cell rows is invertible over the coefficient ring. Cells in neither set are called critical. An HDVF determines a reduced chain complex based on the critical cells; it is perfect if the reduced differential is zero.

In his 2016 dissertation, González-Lorenzo posed [Question 1, §3.6.3, printed pp.41–42](https://theses.fr/2016AIXM4073.pdf#page=62):

> Question 1: does Algorithm 1 return a perfect HDVF?

The question was repeated by González-Lorenzo, Bac, Mari and Real in [§6.3, pp.18–19](https://idus.us.es/server/api/core/bitstreams/809014e2-73db-4716-85d2-d4cc0fe62dc2/content#page=19) of their 2017 paper. They give an affirmative answer over fields and a negative example for an abstract integral chain complex with torsion-free homology. The question then explicitly remains open for simplicial or cubical complexes. It concerns every permitted execution of Algorithm 1, not the existence of some successful execution.

Over $\mathbb Z$, Algorithm 1 starts with all cells critical and successively chooses a consecutive-dimensional pair $\sigma,\tau$ with reduced boundary coefficient $\langle d'(\tau),\sigma\rangle$ equal to $\pm1$. It adds these cells to the primary and secondary sets and updates the reduced differential. In the corresponding degree, the update is the Schur complement of the deleted row and column (Propositions 6.1 and 6.4 in the 2017 paper). The algorithm does not impose a choice rule, and it stops when no unit remains.

**Theorem.** There is a finite contractible two-dimensional simplicial complex, and also a finite contractible two-dimensional cubical complex, each with a permitted execution of Algorithm 1 leaving one critical vertex, two critical edges and two critical two-cells. After choosing orientations of those cells, the only nonzero reduced boundary matrix is
$$
B=\begin{pmatrix}2&3\\3&5\end{pmatrix}.
$$
In particular the greedy algorithm need not return a perfect HDVF.

## A simplicial presentation complex

Let $G$ be the wedge of two directed three-edge cycles $x$ and $y$, with respective vertices $(o,x_1,x_2)$ and $(o,y_1,y_2)$. There are no two-dimensional simplices in the graph. Attach two disks along the closed edge paths $w_1=x^2y^3$ and $w_2=x^3y^5$, using the following explicit triangulation.

For one word, the successive vertices of its traversal are $q_i$, indexed modulo the path length $\ell$; consecutive vertices are distinct, but other occurrences may coincide in $G$. The two path lengths are 15 and 24. Introduce fresh distinct vertices $p_0,\dots,p_{\ell-1}$ and $c$, separate for each word. Add the triangles
$$
\{q_i,q_{i+1},p_{i+1}\},\qquad
\{q_i,p_{i+1},p_i\},\qquad
\{p_i,p_{i+1},c\}
\quad (0\le i<\ell)
$$
and all their faces. Together with $G$ they define a simplicial complex $K$.

To check the realization, first regard the boundary occurrences as distinct vertices $q_i^*$. The first two triangles for each $i$ triangulate an annulus between the two polygonal cycles; the last triangle is a sector of the cone on the inner polygon. The resulting triangulated disk attaches along $q_i^*\mapsto q_i$ and the corresponding directed edges. No distinct simplices outside the boundary become identified: the only edges joining $p_i$ to old vertices are the vertical edge to $q_i$ and the diagonal edge to $q_{i-1}$, whose endpoints differ. The three triangle types have distinct fresh vertex sets or different numbers of old vertices; every additional shared face lies in the identified boundary graph. The quotient of the disks and $G$ maps continuously and bijectively to $|K|$ by the affine face maps. Compactness and the Hausdorff property give a homeomorphism.

By van Kampen,
$$
\pi_1(K)=\langle x,y\mid x^2y^3,x^3y^5\rangle=1.
$$
Indeed, $x^2=y^{-3}$ and $x^3=y^{-5}$ imply $x=y^{-2}$ and then $y^{-1}=1$. The exponent-sum boundary matrix of the ordinary presentation CW complex has columns $(2,3)^{\mathsf T}$ and $(3,5)^{\mathsf T}$ and determinant 1. Thus the homology in positive degrees vanishes, as will also follow directly from the cancellations below. A simply connected acyclic CW complex is contractible by the Hurewicz and Whitehead theorems.

## Cancellation on a cellulated disk

**Lemma.** Suppose a connected graph $G$ is glued to finitely many oriented disks along closed boundary edge paths. Each disk has a finite regular polygonal cellulation, none of its interior cells are identified with one another or with cells of other disks or of $G$, and the face orientations are coherent. Let $T_0$ be a spanning tree of $G$. There is an execution of Algorithm 1 leaving one vertex, the edges of $G$ outside $T_0$, and one polygon from each disk. The remaining boundary columns are the attaching edge paths projected to the surviving graph edges.

**Proof.** In each unglued disk $D$, take a forest $T_D$ of edges outside the boundary, with every interior vertex in the forest and exactly one boundary root in each component. To obtain it, contract the boundary vertices of the unglued disk to one vertex in the one-skeleton, choose a spanning tree of that graph, and lift its edges. In particular $|T_D|$ is the number of interior vertices.

After the boundary gluing, the union of the forests and $T_0$ is a spanning tree $T$ of the whole graph. Each forest component attaches at only one vertex of $G$, even if different boundary roots become identified. Cancel along $T$, successively choosing a leaf vertex other than a fixed root and its parent edge. The current degree-one boundary is obtained by contracting the previously canceled tree edges, so every selected incidence is a unit. The update of the degree-two boundary simply deletes the row of this edge: the degree-one projection kills that edge and fixes all other edge generators, while the degree-two generators are unchanged. At the end only the root remains, the degree-one boundary is zero, and all polygon generators remain.

In the unglued disk, consider its dual graph whose vertices are polygonal faces and whose edges represent the interior edges *not* in $T_D$. An interior edge means an edge not contained in the disk boundary, even if an endpoint lies on that boundary. We claim the dual graph is a tree.

The full dual graph using all interior edges is connected, since interior points of any two polygons can be joined in the disk interior by a path avoiding vertices and crossing edges transversely. If the reduced dual graph were disconnected, sum the coherently oriented polygonal faces in one of its proper components. The boundary of this two-chain, relative to the disk boundary, is supported on $T_D$. But the relative boundary map on chains supported on $T_D$ is injective: successively remove all leaves other than the unique boundary root of each component. The relative boundary of our two-chain is a relative cycle and therefore vanishes. This contradicts the existence of an edge of the full dual graph joining the component to its complement, whose boundary coefficient is $\pm1$.

Writing $F,V_{\rm int},E_{\rm int}$ for the numbers of polygons, interior vertices and interior edges of the disk, Euler's identity gives
$$
E_{\rm int}-V_{\rm int}=F-1
$$
because the boundary circle has as many vertices as edges. Removing the $V_{\rm int}$ forest edges thus leaves a connected dual graph with $F-1$ edges, a tree.

Cancel along the dual tree, choosing the row corresponding to the interior edge incident to a dual-tree leaf and the column of that leaf polygon. The row has two opposite unit coefficients in the incident face columns. The Schur complement adds these columns in their coherent orientations and deletes the pivot row and leaf column. The successive surviving columns represent sums of coherently oriented faces in the contracted dual clusters. Each remaining dual edge connects two different clusters, since contracting tree edges cannot create a cycle; its row again contains exactly two opposite units. All other columns on this row are zero, including any from another disk. Hence all these individual cancellations are permitted.

At the end, every remaining non-boundary edge has been canceled, and exactly one two-cell generator from each disk survives. Its reduced boundary is the projection onto surviving graph edges of the sum of the oriented polygon boundaries of its disk. Interior edges cancel in that sum, so it is precisely the projected attaching edge path. $\square$

## The terminal integral boundary

Take $T_0$ to consist of the first two edges of each directed cycle in $G$. One traversal of a cycle contributes $+1$ to its one surviving edge in the corresponding orientation. In each triangulated disk, an explicit forest $T_D$ consists of all the vertical edges $\{q_i^*,p_i\}$ and the radial edge $\{p_0,c\}$. The complementary dual tree has the cone triangles on a path, each joined to its two associated annulus triangles along the inner-polygon edge and the diagonal. The leaf-cancellation prescription in the lemma specifies a permitted sequence.

The simplicial complex has 46 vertices, 162 edges and 117 triangles: each disk contributes $\ell+1$ fresh vertices, $4\ell$ fresh edges and $3\ell$ triangles. The tree stage deletes 45 vertex–edge pairs and the dual stage deletes 115 edge–triangle pairs. The remaining boundary columns are the exponent sums of the two words, so
$$
\partial'_2=B=\begin{pmatrix}2&3\\3&5\end{pmatrix},
\qquad \partial'_1=0.
$$
There are no higher cells. There is no unit entry in $B$, and the algorithm terminates even though $\det B=1$. The reduction is not perfect, and its homology is $\mathbb Z$ in degree zero and zero otherwise.

The matrix $B$ can be canceled in one two-pair block by the authors' already-established extension rule (2017 paper, §6.4). This shows that the complex actually has a perfect HDVF; it is the greedy single-pair algorithm that may fail.

## An embedded cubical complex

Let $V$ be the finite vertex set of $K$. In the coordinate unit cube $[0,1]^V$, form the union of the cubes
$$
C_{\sigma,\tau}=\{z:z_i=1\ (i\in\sigma),\ z_i=0\ (i\notin\tau),\
0\le z_i\le1\ (i\in\tau\setminus\sigma)\},
\quad \varnothing\ne\sigma\subseteq\tau\in K.
$$
Here a simplex is identified with its vertex set. These are standard axis-parallel unit cubes; their intersections are common faces or empty, and their faces are again included. Their largest dimension is two. The mutually inverse continuous maps
$$
z\mapsto z/\sum_{i\in V}z_i,\qquad
y\mapsto y/\max_{i\in V}y_i
$$
identify the cubical complex with the barycentric realization of $K$. The cubical complex is consequently contractible. Each original triangle splits into three quadrilaterals, represented by coordinate squares; each original edge splits into two intervals. These decompositions agree on shared faces.

Apply the same subdivision to each unglued disk and the graph before identifying boundary paths. The subdivision formula respects every individual boundary edge map because that map is injective on the edge. A subdivided cell outside the boundary has a maximal original simplex $\tau$ not in the boundary. All such original simplices were individually distinct after attachment, so only the intended boundary cells are identified. The embedded cubical complex is therefore also a pair of regularly cellulated disks attached along the subdivided graph. The lemma applies directly. Choose a spanning tree of the subdivided graph omitting one edge of each of the two cycles, now with six edges apiece. A traversal contributes $+1$ to its one surviving edge in the corresponding orientation.

There are 325 cubical vertices (one per nonempty simplex of $K$), 675 cubical edges (two per original edge and three per original triangle), and 351 squares (three per original triangle). The prescribed individual unit pivots again produce exactly $B$, leaving one vertex, two edges and two squares. No further unit pivot is possible. This completes the negative answer in both classes. $\square$

## Related work

The abstract chain-complex obstruction and the reduced boundary update are already in the 2016 dissertation and the 2017 paper. The contribution here is their realization on actual contractible complexes with an explicit permitted sequence of unit pivots. The later technical report of Gazull, González-Lorenzo and Bac, [§2.1, arXiv:2509.09350](https://arxiv.org/pdf/2509.09350v1#page=2), considers the characterization of computed homology bases over fields, not the integral greedy obstruction. A related journal article appeared in 2026; its final text was not accessible for comparison. No assertion is made about Questions 2 and 3, or about every possible execution of Algorithm 1.

## AI Usage

An OpenAI Dot research agent identified the question, devised the simplicial and cubical constructions and the cancellation argument, and supplied the proof. OpenAI Dot prepared this manuscript.

## AI Reviewers

A separate OpenAI Dot research agent independently inspected the original printed question, checked the full construction, contractibility, unit-pivot sequence and related literature. This is AI review, not human peer review or formal verification.

## References

- Aldo González-Lorenzo. [Computational Homology Applied to Discrete Objects](https://theses.fr/2016AIXM4073.pdf). PhD dissertation, Aix-Marseille Université and Universidad de Sevilla, 2016. [DOI 10.70675/a95fcb81ze808z4eafz9f6dz26764b15c6b2](https://doi.org/10.70675/a95fcb81ze808z4eafz9f6dz26764b15c6b2).
- Aldo Gonzalez-Lorenzo, Alexandra Bac, Jean-Luc Mari and Pedro Real. Allowing cycles in discrete Morse theory. *Topology and its Applications* 228 (2017), 1–35. [DOI 10.1016/j.topol.2017.05.008](https://doi.org/10.1016/j.topol.2017.05.008).
- Yann-Situ Gazull, Aldo Gonzalez-Lorenzo and Alexandra Bac. Characterization of the computed homology and cohomology bases -- technical report. 2025. [arXiv:2509.09350](https://arxiv.org/abs/2509.09350).
- Yann-Situ Gazull, Aldo Gonzalez-Lorenzo and Alexandra Bac. Characterization of the Homology and Cohomology Bases Computed by Standard Methods. *Journal of Mathematical Imaging and Vision* 68(6) (2026), article 76. [DOI 10.1007/s10851-026-01356-z](https://doi.org/10.1007/s10851-026-01356-z).
