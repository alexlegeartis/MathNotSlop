# Flag real moment-angle manifolds with indecomposable cohomology in arbitrarily high degrees (2017)

## Original question and related work

> **Paraphrase.** Is the boundary of an even-dimensional simplicial polytope flag if and only if the rational cohomology algebra of its real moment-angle manifold is generated in degree one? [Choi and Park (2017), Conjecture 4.19](https://arxiv.org/pdf/1711.04983v1#page=17).

Suyoung Choi and Hanchul Park, [2017 preprint, Conjecture 4.19, p. 17](https://arxiv.org/pdf/1711.04983v1#page=17) and [Homology, Homotopy and Applications 22(1) (2020), 97–115, p. 114](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2020/0022/0001/HHA-2020-0022-0001-a007.pdf#page=18), ask whether a flag boundary is characterized by degree-one generation of its rational real moment-angle cohomology. The question concerns boundaries of even-dimensional simplicial polytopes. Their Proposition 4.14 proves a degree-one product assertion for the top class of a flag polytopal boundary.

Related work: [Hakavuori (2024), p. 82](https://aaltodoc.aalto.fi/server/api/core/bitstreams/2d797b22-4247-4f0f-b8c9-3b3f730c19f9/content#page=89) considers degree-one generation for Danzer complexes of flag surfaces; [Bolognini–Sentinelli (2026)](https://arxiv.org/abs/2611.40239v1) study associahedral induced subcomplexes and complex moment-angle cohomology. Neither contains the obstruction below.

## Theorem

For every integer \(k\ge2\) and every even integer \(d\ge3k+1\), there exists a simplicial convex \(d\)-polytope with flag boundary \(K\) whose indecomposable quotient
\[
  \frac{H^k(\mathbb R\mathcal Z_K;\mathbb Q)}
       {\displaystyle\sum_{j=1}^{k-1}H^j(\mathbb R\mathcal Z_K;\mathbb Q)
           \smile H^{k-j}(\mathbb R\mathcal Z_K;\mathbb Q)}
\]
is nonzero. Here the denominator is the vector subspace spanned by the displayed products. In particular its rational cohomology algebra cannot be generated in degrees below \(k\). The choice \(k=2,d=8\) disproves Conjecture 4.19. Conversely, for any finite simplicial complex on its actual vertices, degree-one generation implies flagness.

## Character grading and full subcomplexes

For a complex \(J\) on the finite vertex set \(V\), its real moment-angle complex is
\[
 \mathbb R\mathcal Z_J=(D^1,S^0)^J
  =\bigcup_{\sigma\in J}(D^1)^\sigma\times(S^0)^{V\setminus\sigma},
 \quad D^1=[-1,1],\ S^0=\{-1,1\}.
\]
It is a closed \(d\)-manifold when \(J\) is the boundary of a simplicial \(d\)-polytope. A flag complex is one in which every clique in the 1-skeleton is a simplex.

For every full subcomplex \(J_A\) on \(A\subseteq V\), coordinate projection \(p:\mathbb R\mathcal Z_J\to\mathbb R\mathcal Z_{J_A}\) is well defined and endpoint insertion \(i\) at \(+1\) in the other coordinates is its section. Thus \(i^*p^*=1\). If a class of \(\mathbb R\mathcal Z_{J_A}\) is not in the span of products of lower positive-degree classes, neither is its pullback by \(p\); otherwise apply \(i^*\) to the purported decomposition.

The known Choi–Park Main Theorem and Theorem 3.5 ([2017 preprint, pp. 3, 9](https://arxiv.org/pdf/1711.04983v1#page=3)) give
\[
H^q(\mathbb R\mathcal Z_J;\mathbb Q)=\bigoplus_{A\subseteq V} H^{q,A},\qquad H^{q,A}\simeq \widetilde H^{q-1}(J_A;\mathbb Q),
\quad H^{i,A}H^{j,B}\subseteq H^{i+j,A\triangle B}.
\]
Here \(A\triangle B\) denotes symmetric difference.

The decomposition is equivariant for coordinate reflections: the weight A is the corresponding character, which explains the symmetric-difference grading of the cup product.

## Independence complexes of paths and cycles

Let \(V\) be the vertices of the cycle graph \(C_m\) with \(m=3k+1\), and put \(L=\operatorname{Ind}(C_m)\), the simplicial complex of independent vertex sets. It is flag.

We use the classical formulas ([Kozlov, Combinatorial Algebraic Topology, Propositions 11.16–11.17, pp. 193–194](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kozlov.pdf#page=205)):
\[
\begin{aligned}
 \operatorname{Ind}(P_{3r})&\simeq S^{r-1},\\
 \operatorname{Ind}(P_{3r+1})&\simeq *,\\
 \operatorname{Ind}(P_{3r+2})&\simeq S^r,\\
 \operatorname{Ind}(C_{3k+1})&\simeq S^{k-1}.
\end{aligned}
\]
Here \(P_n\) is the path on \(n\ge1\) vertices.

From the character decomposition,
\[
H^{k,V}(\mathbb R\mathcal Z_L;\mathbb Q)\simeq\mathbb Q.
\]
Every proper nonempty \(A\subsetneq V\) induces a disjoint union of nonempty paths in \(C_m\). The independence complex \(L_A\) is the simplicial join of their independence complexes. If any component contains \(3r+1\) vertices, the join is contractible. Otherwise each path has \(3r_\nu\) or \(3r_\nu-1\) vertices for \(r_\nu\ge1\), and independence complex homotopy equivalent to \(S^{r_\nu-1}\). The join has homotopy type \(S^{\sum_\nu r_\nu-1}\). Therefore
\[
 H^{j,A}\ne0,\quad j>0,\quad A\subsetneq V
 \quad\Longrightarrow\quad |A|\le3j.
\]
The empty weight has no positive-degree classes.

Suppose two nonzero homogeneous factors of degrees \(j,k-j\), \(1\le j<k\), have weights \(A,B\) whose product has weight \(V\). Then \(A\triangle B=V\), so \(A,B\) partition \(V\) and are both proper nonempty sets. Thus
\[
 3k+1=|V|=|A|+|B|\le3j+3(k-j)=3k,
\]
a contradiction. Expanding general factors into their weight components shows that the projection of every sum of products of lower positive-degree classes to \(H^{k,V}\) is zero. Consequently any nonzero class of \(H^{k,V}\) is indecomposable.

In particular the case \(k=2\) uses \(\operatorname{Ind}(C_7)\).

## Flag polytopal host

Every flag complex \(L\) on \(m\) vertices can be realized as a full subcomplex of a flag boundary of a simplicial convex \(d\)-polytope for \(d\ge m\). Begin with the boundary of the \(d\)-dimensional cross-polytope, marking its first \(m\) positive coordinate vertices; they initially span a simplex. For each marked pair that is not an edge of \(L\), perform a stellar subdivision of that edge.

Each step preserves polytopality and dimension. Given a point \(x\) in the relative interior of the edge and an interior point \(o\) of the polytope, \(x+\varepsilon(x-o)\) for small positive \(\varepsilon\) is strictly beyond every facet containing the edge and strictly beneath every other facet. Adjoining this point replaces the visible star of the edge by the cone over the boundary of that star, precisely the edge stellar subdivision. The polytope remains simplicial.

Each step also preserves flagness. If the subdivided edge is \(ab\) and the new vertex is \(w\), the replacement of the star is \(\{w\}*\partial\{a,b\}*\operatorname{lk}(ab)\). The only removed old edge is \(ab\). A clique on old vertices is still a face if it does not contain \(ab\). A clique including \(w\) contains at most one of \(a,b\); the other old vertices lie in \(\operatorname{lk}(ab)\). Those link vertices form a face of the link since together with \(a,b\) they formed a clique in the old flag complex. Thus the new clique is a face of the replacement star. Induction proves flagness at every step.

At the end the graph induced on marked vertices is precisely the \(1\)-skeleton of \(L\), because the operations delete exactly the unwanted marked edges and insert no edges between existing vertices. Since the final boundary is flag, its marked full subcomplex is exactly \(L\).

Apply this to \(L=\operatorname{Ind}(C_{3k+1})\) and even \(d\ge3k+1\). There are \(3k+1\) edge subdivisions. By coordinate retraction the indecomposable class in degree \(k\) survives in the rational cohomology of the flag polytopal real moment-angle manifold. In particular seven edge subdivisions of the eight-dimensional cross-polytope suffice. As \(k<d\), these classes do not contradict Choi–Park's assertion concerning top-degree products.

## Converse and scope

If \(K\) is not flag, it has a minimal nonface \(A\) of cardinality \(s\ge3\). The full subcomplex \(K_A=\partial\Delta^{s-1}\) has real moment-angle complex the boundary of the \(s\)-cube, hence \(S^{s-1}\). Its rational cohomology ring is a quotient of that of \(\mathbb R\mathcal Z_K\) by the coordinate retraction. Since \(H^1(S^{s-1};\mathbb Q)=0\), it cannot be generated in degree one. Thus flagness is necessary.

Conjecture 4.19 is false in the forward direction and true in the converse direction. There is no claim about neighboring Question 4.9 on small-cover cohomology or Question 4.18 on symplectic forms.

## AI Usage

OpenAI Dot developed the cycle-weight obstruction and its polytopal realization, extended it to arbitrary generator degrees, checked the exact primary formulation and related work, and prepared the note.

## AI Reviewers

A separate OpenAI Dot mathematics researcher independently checked the full mathematical proof, the precise primary-source conjecture, and the scoped priority search. No human peer review or formal proof verification is claimed.

