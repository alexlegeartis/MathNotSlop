Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 1279

# Three center conjectures for equifacetal simplices (2004, 2009)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First published 24 December 2026; revised 2 January 2027.

## Abstract

We prove Edmonds' continuous-center and finite-list characterizations of equifacetal simplices, posed in 2004 and 2009, in every dimension. Every symmetry-fixed point of a simplex's affine span is realized by a continuous center defined on the whole simplex domain. The specific criterion proposed in 2009, vertex uniformity together with coincidence of the incenter and centroid, fails for an eleven-dimensional simplex constructed from a known walk-regular graph.

A simplex is equifacetal if its facets are congruent. Edmonds [1, Lemmas 3.1–3.2 and Theorem 3.3, arXiv v2] showed that this is equivalent to vertex transitivity under the Euclidean symmetry group. His [2004 preprint, Conjecture 1](https://arxiv.org/pdf/math/0408132v1#page=5), asks whether a simplex with only one possible center is equifacetal.

A center function in Edmonds' later definition [2, Definition 1, pp. 565–566] is continuous on all affinely independent $(d+1)$-tuples in $\mathbb R^n$, $n\ge d$, takes values in their affine span, is invariant under relabeling and equivariant under every ambient Euclidean isometry. Equivariance under similarities is optional; our constructions have this stronger property. Edmonds [2, Lemmas 3.1–3.3 and Proposition 3.4] proved that the set of center values is an affine subspace of the symmetry-fixed set, that the latter is a singleton precisely under vertex transitivity, and hence that equifacetal simplices have a unique center.

The [2009 paper](https://www.researchgate.net/publication/243105743_The_center_conjecture_for_equifacetal_simplices) asks three questions. Version 1 (p. 567) asks the converse to unique center. Version 2 (p. 567) asks for a finite list of center functions in each dimension whose values agree precisely on equifacetal simplices. Version 3 (p. 569) asserts that vertex uniformity, meaning equal incident edge-length multisets at all vertices, together with coincidence of centroid and incenter implies equifacetality. By Theorem 4.1 (p. 568), vertex uniformity is equivalent to coincidence of the perimeter centers $P_0,\ldots,P_d$ defined below. Corollary 4.3 and Sections 6–7 establish Version 3 through dimension six.

**Theorem 1.** For every $d\ge1$ and ambient dimension $n\ge d$, the set of possible center values of a $d$-simplex is exactly its symmetry-fixed set in the affine span. There is a finite family of continuous similarity-equivariant centers, depending only on $d$, whose values coincide if and only if the simplex is equifacetal. Both the constructed family and the centers realizing individual fixed points extend continuously to all vertex tuples, including degenerate ones.

This answers Versions 1 and 2. A zero-dimensional simplex is a single point and both assertions there are immediate. For Version 3 we give a different construction in Theorem 2.

**Proof.** *Separating vertex orbits.*
Put $N=d+1$ and label the vertices by a fixed $N$-element set $I$. Normalize the squared distances:

$$
W_{ab}=\frac{\|v_a-v_b\|^2}{\sum_{h,j\in I}\|v_h-v_j\|^2}.
$$

The denominator is positive, $W$ is continuous in the vertices, similarities preserve it, and relabeling permutes both matrix indices. Fix an enumeration $e_0,\ldots,e_{m-1}$ of $I\times I$, where $m=N^2$, and a distinguished label $b\in I$. For a permutation $\sigma$ of $I$ define

$$
L_\sigma(t)=\sum_{k=0}^{m-1}W_{\sigma(e_k^1),\sigma(e_k^2)}t^k,
$$

where $e_k=(e_k^1,e_k^2)$. Let $P=N!$ and use the fixed finite test set

$$
\mathcal T=\{0,\ldots,Pm\}\times\{0,\ldots,P\}.
$$

At each root $i$ define a vector $z_i\in\mathbb R^{\mathcal T}$ by

$$
z_i(t,r)=\prod_{\sigma(b)=i}(r+L_\sigma(t)).
 \tag{1}
$$

Every feature is continuous and nonnegative. Similarities leave these vectors unchanged. If $e$ relabels the tuple to $v\circ e$, the correspondence $\sigma\mapsto e\circ\sigma$ in (1) shows that the new $z_i$ is the old $z_{e(i)}$.

The features separate vertex orbits exactly. If a distance-preserving permutation $e$ sends $i$ to $j$, the same correspondence makes $z_i=z_j$. Conversely, suppose $z_i=z_j$ and fix a permutation $\sigma$ with $\sigma(b)=i$. For any test value of $t$, the two products in (1), regarded as polynomials in $r$, have degree at most $P$ and coincide at $P+1$ distinct points. Hence they are identical. Evaluating at $r=-L_\sigma(t)$ makes the first product zero, so some $\tau$ with $\tau(b)=j$ satisfies $L_\sigma(t)=L_\tau(t)$.

If no such $\tau$ satisfies $L_\sigma=L_\tau$ as polynomials, each difference is nonzero of degree at most $m-1$ and has at most $m-1$ real roots. There are at most $P$ candidate permutations, so their combined root set has size at most $P(m-1)$. But we have a match at all $Pm+1$ test values of $t$. Thus one $\tau$ matches every coefficient:

$$
W_{\sigma(a),\sigma(c)}=W_{\tau(a),\tau(c)}
 \qquad(a,c\in I).
$$

Since the common normalization is positive, $\tau\sigma^{-1}$ preserves the actual distances and sends $i$ to $j$.

A distance-preserving bijection between labeled finite Euclidean configurations extends to an ambient affine isometry. Indeed, match the first vertex by translation, then proceed one vertex at a time. At each step the current and target positions of the next vertex have equal distances to every already matched vertex. Reflection across their perpendicular bisector exchanges these positions while fixing the matched vertices; use the identity if the positions coincide. The composition supplies the required isometry. Thus the feature vectors detect actual Euclidean symmetry orbits, not just abstract permutations.

We recall the earlier equivalence of equifacetality and vertex transitivity [1, Theorem 3.3, arXiv v2] in a short length-sum form. Let $D_i=\sum_j\|v_i-v_j\|$ and let $T$ be the sum of distances over all ordered pairs. The facet opposite $i$ has ordered-pair distance sum $T-2D_i$, so congruence of the facets makes $D_i$ independent of $i$. Given a distance-preserving bijection between the facets opposite $i$ and $j$, the total incident sum at each mapped vertex and its incident sum within the facet are unchanged. Subtraction gives the missing distance to $i$ or $j$. The bijection therefore extends by $i\mapsto j$ to a distance-preserving permutation, and hence to an ambient symmetry. Conversely, transitivity maps the deleted-vertex sets isometrically.

*The finite family.*
Let $G=\sum_i v_i/N$ be the centroid. For each $(t,r)\in\mathcal T$ use the center

$$
C_{t,r}(v)=
 \frac{\sum_i(1+z_i(t,r))v_i}{\sum_i(1+z_i(t,r))}.
$$

The normalized weights are positive and sum to one. The feature properties give continuity, relabeling invariance, and similarity equivariance; the values even lie in the simplex. Include $G$ in the list. By uniqueness of barycentric coordinates, $C_{t,r}=G$ exactly when $z_i(t,r)$ is independent of $i$. Simultaneous coincidence is equivalent to equality of all $z_i$, hence to vertex transitivity and equifacetality.

*All fixed points.*
The original definition allows arbitrary metric isometries, even if not initially assumed affine. Restricted to the tuple of vertices augmented by a center value, such an isometry agrees on this finite configuration with an affine isometry by the reflection argument. Thus equivariance under affine isometries suffices for our centers. Conversely, the value of every center is fixed by all symmetries, as in Edmonds' Lemma 3.2.

Fix one simplex and a symmetry-fixed point $p$ of its affine span. Its signed barycentric coordinates $w_i$ sum to one and, by uniqueness, are constant on each vertex orbit. Hence $w_i$ is constant on equal feature vectors $z_i$ for this simplex. Let $Z$ be their finite set of distinct values, and assign $a(z_i)=w_i$. In the Euclidean feature space the continuous function

$$
q(y)=\sum_{z\in Z}a(z)
       \prod_{h\in Z\setminus\{z\}}\frac{\|y-h\|^2}{\|z-h\|^2}
$$

interpolates these values: at $z$ its own term equals $a(z)$ and every other term vanishes. Use this one fixed function $q$ to define a center on *every* simplex by

$$
C_q(v)=\sum_i
 \left(\frac1N+q(z_i(v))-\frac1N\sum_j q(z_j(v))\right)v_i.
$$

The signed weights sum to one. The feature properties again give continuity, relabeling invariance and similarity equivariance. At the specified simplex the weights are $w_i$, giving $C_q(v)=p$. Together with the necessary fixed-point condition this proves the claimed characterization. In particular, vertex transitivity gives just the centroid, and the finite family already distinguishes any non-equifacetal simplex.

*Degenerate tuples.*
The denominator defining $W$ remains positive away from all-coincident tuples. At a constant tuple set $W=0$. Each entry of $W$ is always in $[0,1]$. The features are continuous functions of $W$ on this compact matrix cube, so all feature values and the values of any fixed continuous $q$ on their image are bounded. The positive normalized weights lie in $[0,1]$; the signed interpolation weights have some common uniform absolute bound $M$. As a tuple tends to a constant tuple with common vertex $p$, its center satisfies

$$
\left\|\sum_i w_i(v)v_i-p\right\|
 \le M\sum_i\|v_i-p\|\longrightarrow0.
$$

Here the weights sum to one, so the center at the constant tuple is $p$. This establishes continuity on all tuples without assuming continuity of the normalized distance features at the constant ones. □

**Theorem 2.** Every non-vertex-transitive walk-regular simple graph on $N\ge3$ vertices gives a non-equifacetal $(N-1)$-simplex with equal incident edge-length multisets and coincident centroid, incenter, circumcenter and all perimeter power centers. In particular, there is such an eleven-dimensional simplex.

A graph is walk-regular when its adjacency matrix $A$ has constant diagonal in every power $A^r$ [4, Theorem 4.1(a,b), p. 57]; $r=2$ also gives regularity. Godsil and McKay's Theorem 4.1(c) identifies the equivalent vertex-deleted cospectral condition. The geometric ingredients of the conclusion also have antecedents. Devidé's characterization, as cited by Edmonds [2, p. 568], is that the circumcenter and centroid coincide exactly when the sums of squared facet edge lengths are constant. Edmonds [2, p. 569] records the resulting implication from vertex uniformity and relates coincidence of incenter and centroid to equal facet areas. We give a direct Gram and altitude argument.

**Proof.** Write $k$ for the graph's degree, choose $\varepsilon>0$ with $\varepsilon k<1$, and put $T=I-\varepsilon A$. For any real vector $x$, summing $2x_ix_j\le x_i^2+x_j^2$ with weights $A_{ij}\ge0$ gives

$$
x^TAx\le \frac12\sum_{i,j}A_{ij}(x_i^2+x_j^2)
 =k\sum_i x_i^2.
$$

Thus $x^TTx\ge(1-\varepsilon k)\|x\|^2>0$ for nonzero $x$. The positive definite matrix $T/2$ is the Gram matrix of $N$ linearly independent Euclidean vectors $v_i$ in $\mathbb R^N$ (for instance the columns of its positive square root). These form an affinely independent $(N-1)$-simplex. Subtracting their centroid gives the equivalent centered Gram matrix $HTH/2$, where $H=I-\mathbf1\mathbf1^T/N$ and $\mathbf1$ is the all-ones vector. For $i\ne j$,

$$
\|v_i-v_j\|^2=T_{ii}/2+T_{jj}/2-T_{ij}
 =1+\varepsilon A_{ij}.
 \tag{2}
$$

Every symmetry must preserve the adjacency entries, so the lack of graph vertex transitivity implies lack of simplex vertex transitivity. The simplex is therefore not equifacetal.

At each vertex the incident edge-length multiset consists of $k$ copies of $\sqrt{1+\varepsilon}$ and $N-1-k$ copies of $1$. Thus for any function $f$ on edge lengths the sum of $f$ over incident edges is independent of the vertex. Taking $f(x)=x^q$, $q$ a nonnegative integer, the ordered opposite-facet power sum equals the whole ordered sum minus twice the incident sum and is also independent of the omitted vertex. The perimeter center $P_q$ is the barycentric combination with weights proportional to the opposite-facet power sums [2, Definitions 3–4, pp. 567–568]. Our ordered-pair sums are twice the original unordered sums, and the factor cancels on normalization. For $N\ge3$ these weights are positive. All $P_q$, including $P_0$, equal the centroid; this is also the forward implication of Edmonds' Theorem 4.1.

To check the incenter, let $S$ be the real span of all powers $A^r$ (including $I$). Left multiplication by $T$ maps $S$ into itself, as multiplication by $A$ shifts the powers. Since $T$ is invertible, this map on the finite-dimensional space $S$ is injective and hence onto. Thus $C=T^{-1}$ belongs to $S$ and has constant diagonal. Write $t=1-\varepsilon k>0$ and $c=t^{-1}$. The equality $T\mathbf1=t\mathbf1$ gives $C\mathbf1=c\mathbf1$. Define

$$
g_i=2\sum_j\left(C_{ij}-\frac cN\right)v_j.
$$

The coefficients sum to zero, so $g_i$ belongs to the direction space of the affine span. The Gram identity, $CT=I$, and the constant column sum $t$ of $T$ give

$$
\langle v_j,g_i\rangle=\delta_{ij}-\frac{ct}N
 =\delta_{ij}-\frac1N.
 \tag{3}
$$

In particular the pairing of $v_i-v_j$ with $g_i$ equals one for $j\ne i$, and the pairings with differences of two opposite-facet vertices vanish. Thus $g_i$ is perpendicular to the opposite facet's direction inside the simplex direction space. The altitude vector from its foot to $v_i$ lies in the same one-dimensional perpendicular complement. Its inner product with $g_i$ is one, since the foot is an affine combination of the other vertices. If $h_i$ denotes the altitude length, we obtain $h_i\|g_i\|=1$. Summing (3) against the coefficients of $g_i$ gives

$$
\|g_i\|^2=2\left(C_{ii}-\frac cN\right).
$$

Since $C$ has constant diagonal, all altitude lengths are equal. A point with positive barycentric coordinates $\lambda_i$ has distance $\lambda_i h_i$ to the opposite facet hyperplane. The incenter has all these distances equal, so its weights are proportional to $1/h_i$ (the opposite-facet areas). Hence it equals the centroid.

For the circumcenter, let $G=\sum_i v_i/N$. All squared vertex norms equal $1/2$, and all $\langle v_i,G\rangle=t/(2N)$ by the row sums of $T$. Thus $G$, which lies in the affine span, is equidistant from the vertices and is the circumcenter.

*An explicit graph.*
Take the second graph of order twelve in Mark Farrell's 2016 listing [3], given in graph6 format by `KCOfeqkfJkLg`. Its neighbor lists are

$$
\begin{array}{c|l@{\qquad}c|l}
0&3,6,7,8,9&6&0,1,2,3,10\\
1&4,6,7,10,11&7&0,1,3,4,11\\
2&5,6,8,10,11&8&0,2,4,5,9\\
3&0,6,7,9,10&9&0,3,4,5,8\\
4&1,7,8,9,11&10&1,2,3,5,6\\
5&2,8,9,10,11&11&1,2,4,5,7
\end{array}
$$

The adjacency matrix is symmetric, has zero diagonal and row sum five. Starting with $B_0=I$, compute $B_{r+1}=B_r A$ by the entry recurrence $(B_{r+1})_{ij}=\sum_{h\sim j}(B_r)_{ih}$ through $r=6$. The exact integer identities are

$$
A^6=A^5+21A^4+11A^3-68A^2-60A,
$$

and

$$
(A^r)_{ii}=1,0,5,8,67,240
 \qquad(r=0,\ldots,5)
$$

for every vertex $i$. Multiplying the polynomial identity by $A^{r-6}$ for $r\ge6$ gives constant diagonals at every power by induction. The recurrence and finite certificate are checked in the formalization; graph existence is not an assumed computational input.

The vertices $1,4,7,11$ form a four-clique, but vertex $0$ belongs to none: its neighbors induce only the edges $36,37,39,89$, so contain no triangle. The graph is therefore not vertex-transitive. Set $\varepsilon=1/10$ in the construction; $\varepsilon k=1/2$. This gives twelve affinely independent vertices in $\mathbb R^{12}$, an eleven-dimensional simplex with squared edge lengths $1$ and $11/10$. It is vertex-uniform with all the stated centers coincident but is not equifacetal. □

In particular the example refutes precisely Version 3, not just the criterion omitting the incenter. No assertion is made about the least dimension of a counterexample.

## Related work

Prieto-Martínez [6, Theorems 4–5 and Section 5, arXiv v2] had obtained the fixed-point realization and center characterization for equivariant maps not required to be continuous. The finite features and interpolation here ensure actual continuity on the full simplex domain. The review by Martínez-Rico, Prieto-Martínez and Sánchez-Cauce [5, Section 4, Theorem 4.1 and Open Questions 2 and 4] likewise uses orbit choices without continuity and poses broader questions on geometric-object spaces. Our results concern simplices only. Our finite list does not give one universal center distinct from the centroid at every non-equifacetal simplex. The graph itself is known.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/3c033dff139b35adfe32296f75ea683a328781b4/results/convex-geometry-and-geometric-probability/edmonds-equifacetal-simplex-centers/lean) verifies both affirmative characterizations in positive dimensions, actual ambient isometries, finite orbit separation, fixed-point realization and continuity on all tuples. It checks the general Gram and altitude construction, literal incident length multisets, incenter, circumcenter and all nonnegative integer perimeter powers, including the exact eleven-dimensional example. No additional mathematical premises are needed. All 24 accepted modules were independently replayed; 198 named axiom reports contain only standard axioms (or none). The singleton case is immediate on paper.

## AI Usage

OpenAI Dot developed the constructions, checked related literature, drafted and revised the proof and formalized it in Lean.

## AI Reviewers

A separate OpenAI Dot review reconstructed the proof, checked sources and earlier results, independently calculated the graph certificate and replayed all 24 accepted modules.

## Revision history

The revision replaces multivariate factorization by finite polynomial tests and the inverse-series argument by a finite matrix span and altitude proof. It makes the isometry and degenerate-tuple arguments explicit and retains all original conclusions. The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/convex-geometry-and-geometric-probability/edmonds-equifacetal-simplex-centers/note.pdf) remains accessible.

## References

[1] Allan L. Edmonds. The Geometry of an Equifacetal Simplex. *Mathematika*, 52(1–2):31–45, 2005.
[doi:10.1112/S0025579300000310](https://doi.org/10.1112/S0025579300000310) · [arXiv:math/0408132v2](https://arxiv.org/abs/math/0408132v2)

[2] Allan L. Edmonds. The Center Conjecture for Equifacetal Simplices. *Advances in Geometry*, 9(4):563–576, 2009.
[doi:10.1515/ADVGEOM.2009.027](https://doi.org/10.1515/ADVGEOM.2009.027)

[3] Mark Farrell. [Examples of Walk-Regular Graphs](https://markfarrell.github.io/2016/12/17/examples-of-walk-regular-graphs.html), December 2016.

[4] C. D. Godsil and B. D. McKay. Feasibility Conditions for the Existence of Walk-Regular Graphs. *Linear Algebra and its Applications*, 30:51–61, 1980.
[doi:10.1016/0024-3795(80)90180-9](https://doi.org/10.1016/0024-3795(80)90180-9)

[5] M. Magdalena Martínez-Rico, L. Felipe Prieto-Martínez, and R. Sánchez-Cauce. On the Concept of Center for Geometric Objects and Related Problems, 2025.
[arXiv:2501.11444v1](https://arxiv.org/abs/2501.11444v1)

[6] Luis Felipe Prieto-Martínez. The Concept of Center as an Equivariant Map and a Proof of an Analogue of the Center Conjecture for Equifacetal Simplices, 2023.
[arXiv:2301.09945v2](https://arxiv.org/abs/2301.09945v2)
