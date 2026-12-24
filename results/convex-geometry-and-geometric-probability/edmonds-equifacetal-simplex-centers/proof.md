# The questions

An equifacetal simplex has congruent facets. Edmonds proved that this is equivalent to vertex transitivity under its Euclidean isometry group [@edmonds2004 Theorem 3.3 in the revised preprint]. In particular, every center of such a simplex is its centroid. The converse was conjectured in 2004 [@edmonds2004 Conjecture 1 in arXiv v1], and restated with a precise definition in 2009 [@edmonds2009 Definition 1 and Version 1, pp. 565--567]. A $d$-simplex center function is continuous on all affinely independent $(d+1)$-tuples of points in $\mathbb R^n$, $n\ge d$, takes values in their affine span, is invariant under permutations of the vertices and equivariant under Euclidean isometries. The center conjecture asks whether a simplex with only one possible center value is equifacetal.

Version 2 in [@edmonds2009 p. 567] asks, for each dimension, for a finite list of globally defined center functions whose values agree precisely on equifacetal simplices. Version 3 proposes a specific such list: the $d+1$ perimeter centers $P_0,\ldots,P_d$ together with the incenter. By [@edmonds2009 Theorem 4.1, p. 568], equality among the perimeter centers is equivalent to vertex uniformity, meaning that the multiset of incident edge lengths is the same at every vertex. Thus the precise Version 3 on p. 569 asserts that vertex uniformity and coincident centroid and incenter imply equifacetality. This was established up to dimension six in [@edmonds2009]. We answer Versions 1 and 2 affirmatively and Version 3 negatively.

# A finite family of continuous centers

::: theorem
In every dimension $d\ge1$ there is a finite family of continuous similarity-equivariant center functions, defined for all $d$-simplices, whose values coincide if and only if the simplex is equifacetal.
:::

::: proof
*Proof.* Put $N=d+1$. Given vertices $v_1,\ldots,v_N$, normalize the squared distances by $$w_{ab}=\frac{\|v_a-v_b\|^2}{\sum_{h<j}\|v_h-v_j\|^2}.$$ In indeterminates $t_0$ and $(t_{ab})_{1\le a<b\le N}$ define, for vertex $i$, $$Q_i(t)=\prod_{\substack{\sigma\in S_N\\ \sigma(1)=i}}
       \left(t_0+\sum_{a<b}w_{\sigma(a)\sigma(b)}t_{ab}\right).$$ Let $c_i=(c_{i,\alpha})_\alpha$ be its coefficient vector in the fixed list of monomials of degree $(N-1)!$. All these coefficients are nonnegative and continuous. Relabeling the vertices merely permutes the vectors $c_i$, and similarities leave the normalized distances unchanged.

We claim $c_i=c_j$ if and only if some isometry of the simplex sends $v_i$ to $v_j$. One direction follows by reindexing the factors. Conversely, if $Q_i=Q_j$, unique factorization gives equality of the multisets of their linear factors; every factor has coefficient one at $t_0$, so there is no scalar ambiguity. A matching pair of factors gives permutations $\sigma,\tau$ with $\sigma(1)=i$, $\tau(1)=j$ and $$w_{\sigma(a)\sigma(b)}=w_{\tau(a)\tau(b)}\qquad(a<b).$$ This distance-preserving vertex correspondence extends to an isometry of the affine span and hence of the ambient Euclidean space.

Include the centroid $G=\sum_i v_i/N$ and the following center for every coefficient index $\alpha$: $$C_\alpha=\frac{\sum_i(1+c_{i,\alpha})v_i}
                {\sum_i(1+c_{i,\alpha})}.$$ Each is continuous, lies in the simplex, is relabeling invariant, and is similarity equivariant. The family is finite and depends only on $d$. By uniqueness of barycentric coordinates, $C_\alpha=G$ iff the coefficients $c_{i,\alpha}$ are independent of $i$. Simultaneous coincidence therefore holds iff all the $c_i$ are equal, equivalently the isometry group is vertex-transitive. Edmonds' equivalence proves the claim. ◻
:::

::: corollary
The set of continuous center values of every simplex is exactly the fixed-point set of its isometries within its affine span.
:::

::: proof
*Proof.* Equivariance gives necessity. For sufficiency fix a simplex $S_0$ and a fixed point $p$ with signed barycentric coordinates $\lambda_i$ summing to one. They are constant on the vertex orbits, which the vectors $c_i(S_0)$ distinguish. There is a real polynomial $q$ satisfying $q(c_i(S_0))=\lambda_i$: for distinct feature vectors $z_1,\ldots,z_s$, the polynomials $$L_j(z)=\prod_{h\ne j}\frac{\|z-z_h\|^2}{\|z_j-z_h\|^2}$$ interpolate any assigned values. On every simplex $S$ define $$F_q(S)=\sum_i\left(\frac1N+q(c_i(S))
                 -\frac1N\sum_h q(c_h(S))\right)v_i.$$ Its barycentric weights sum to one, and it has all the required continuity and equivariance properties. At $S_0$ the weights equal $\lambda_i$, so $F_q(S_0)=p$. ◻
:::

These functions are well defined even on non-singleton degenerate tuples by the same formulas; at singleton tuples they extend continuously to the common vertex, since the normalized distances and thus all coefficients are bounded in fixed dimension. This extension is not required in the nondegenerate definition. The theorem proves Version 2, hence Version 1, and the corollary strengthens the latter.

# Why the proposed specific list fails

A graph with adjacency matrix $A$ is walk-regular if the diagonal of $A^m$ is constant for every nonnegative integer $m$ [@gm]. Such graphs need not be vertex-transitive.

::: theorem
Every $k$-regular walk-regular graph on $N$ vertices that is not vertex-transitive gives a non-equifacetal $(N-1)$-simplex that is vertex-uniform, with coincident centroid, incenter and circumcenter.
:::

::: proof
*Proof.* Let $0<\varepsilon<1/k$, let $J$ be the all-ones matrix, $H=I-J/N$, and $E=\mathbf1^\perp$. Define $$B=\tfrac12H(I-\varepsilon A)H,\qquad
 v_i=B^{1/2}e_i\in E.$$ Because $A\mathbf1=k\mathbf1$ and $\|A\|\le k$, the symmetric matrix $B$ is positive definite on $E$ and kills $\mathbf1$. The $N$ vectors form an affinely independent simplex in $E$, with centroid zero. For $i\ne j$, $$\|v_i-v_j\|^2=(e_i-e_j)^TB(e_i-e_j)=1+\varepsilon A_{ij}.$$ Every vertex has the same multiset of incident edge lengths. Conversely, an isometry of the simplex induces an automorphism of the graph, so the simplex is not vertex-transitive and is not equifacetal. The diagonal of $B$ is constant since the adjacency diagonal is zero and its row sums are $k$; hence the circumcenter is zero as well.

For $x\in E$ the barycentric-coordinate vector is $$\lambda(x)=\tfrac1N\mathbf1+B^{+1/2}x,$$ where $B^{+1/2}$ is the inverse of $B^{1/2}$ on $E$, zero on $\mathbf1$. Consequently the squared norm of the facet-coordinate gradient $\nabla\lambda_i$ is $(B^+)_{ii}$, and $$B^+=2\left((I-\varepsilon A)^{-1}
                 -(1-\varepsilon k)^{-1}J/N\right).$$ The Neumann series for the inverse converges in norm; walk regularity gives its constant diagonal and thus the constant positive norm $b$ of all the facet-coordinate gradients. The distance from zero to every facet hyperplane $\lambda_i=0$ is $1/(Nb)$. The ball of this radius centered at zero is contained in every facet halfspace. For any inscribed ball of radius $r$ centered at $x$, the inequalities $\lambda_i(x)\ge rb$ imply $1=\sum_i\lambda_i(x)\ge Nrb$; equality forces all coordinates to be $1/N$. Thus zero is the incenter. ◻
:::

#### An explicit eleven-dimensional example.

Use the second walk-regular graph of order twelve in Farrell's list [@farrell], with vertices numbered $0,\ldots,11$ and neighbors as follows: $$\begin{array}{c|ccccc@{\qquad}c|ccccc}
0&3&6&7&8&9 &6&0&1&2&3&10\\
1&4&6&7&10&11&7&0&1&3&4&11\\
2&5&6&8&10&11&8&0&2&4&5&9\\
3&0&6&7&9&10&9&0&3&4&5&8\\
4&1&7&8&9&11&10&1&2&3&5&6\\
5&2&8&9&10&11&11&1&2&4&5&7
\end{array}$$ The adjacency matrix $A$ has row sum five and the exact power identities $$A^6-A^5-21A^4-11A^3+68A^2+60A=0,\qquad
 (A^m)_{ii}=1,0,5,8,67,240\quad(m=0,\ldots,5),$$ independently of $i$. These are direct integer matrix multiplications and can be checked by the short recurrence $P_0=I$, $(P_{m+1})_{ij}=\sum_{h\in N(j)}(P_m)_{ih}$ through $m=6$. The identity then proves walk regularity at all powers. The graph is not vertex-transitive: $\{1,4,7,11\}$ is a four-clique, but vertex $0$ belongs to none, because its neighbors induce only the edges $36,37,39,89$ and thus no triangle. Set $\varepsilon=1/10$ in the theorem. The resulting simplex has dimension eleven and squared edge lengths $1$ and $11/10$. It refutes Version 3.

# Context and scope

The earlier result of Prieto-Martínez [@prieto] covers general equivariant maps without a continuity requirement. The 2025 review [@mpr Section 4] explicitly discusses the question of continuous centers as still open. Our argument gives the continuous characterization and the uniform finite-list criterion on the space of simplices; it does not claim to settle the full 2025 problem for other geometric-object spaces. The graph construction uses a known walk-regular graph and refutes the specific third version; we do not claim that eleven is the smallest possible dimension of a counterexample. No earlier exact solution was found in our targeted literature search.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot identified the original conjectures, devised the polynomial center construction and the walk-regular graph reduction, verified the integer graph identities, reviewed the related literature, and drafted the proof.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent OpenAI reviewer checked the original scope, polynomial orbit separation and fixed-point interpolation, the graph-to-simplex Gram and pseudoinverse argument, and the counterexample logic. The exact adjacency-matrix identities were separately replayed by elementary integer matrix multiplication.
