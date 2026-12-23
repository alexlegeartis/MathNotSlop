# The question

Kovalev asked the following for an arbitrary metric space $X$ and $n\ge2$ in his 2021 preprint (Kovalev 2021, Question 7.2); see also (Kovalev 2022, Question 2).

> Does the existence of a Lipschitz retraction $X(n+1)\to X(n)$ imply the existence of Lipschitz retraction $X(n)\to X(n-1)$?

A retraction must fix the smaller space pointwise. We identify $X(1)$ with $X$ by the singleton map. An absolute Lipschitz retract is a metric space onto which every metric space containing an isometric copy of it has a Lipschitz retraction.



**Theorem 1**. *Let $X$ be a connected finite geometric polyhedron with its inherited Euclidean metric and with $\widetilde H_*(X;\mathbb Z)=0$. Then $X(2)$ is an absolute Lipschitz retract. If $X$ is not contractible, $X(2)$ does not retract continuously onto $X(1)$. In particular the implication in Kovalev’s question fails at $n=2$.*



# The symmetric square

An unordered pair with repetitions represents its underlying subset of cardinality at most two, and a singleton is represented by a doubled point. Thus $X(2)$ is homeomorphic to the symmetric square $\mathrm{SP}^2 X$: the continuous map from the compact quotient to the Hausdorff metric space is bijective. By Dold’s homology invariance theorem (Dold 1958, Theorem 7.2), $\mathrm{SP}^2 X$ has the integral homology of $\mathrm{SP}^2(\mathrm{point})$, hence of a point. The classical fundamental group formula gives $\pi_1(\mathrm{SP}^2 X)=H_1(X;\mathbb Z)=0$ (Kallel and Taamallah 2013). The finite polyhedral realization below gives CW type. By Hurewicz and Whitehead the symmetric square is contractible.



**Lemma 1**. *For any finite geometric polyhedron $X\subset\mathbb R^d$, $X(2)$ with the Hausdorff metric is bi-Lipschitz equivalent to a finite geometric polyhedron with its inherited Euclidean metric.*





*Proof.* For two pairs, their Hausdorff distance equals their minimum bottleneck matching distance. Indeed, join entries of opposite pairs whose distance is at most the Hausdorff distance, keeping repeated entries as two vertices. Every vertex of the resulting $2$-by-$2$ bipartite graph has a neighbor, so the graph contains a perfect matching; the reverse inequality is immediate.

Write the pairs as $\{m+v,m-v\}$ and $\{m'+w,m'-w\}$. For either matching the larger of the two displacement lengths lies between $\max(|m-m'|,|v\mp w|)$ and $|m-m'|+|v\mp w|$, by the half-sum and half-difference identities. Hence, up to a factor of two, the distance is $\max(|m-m'|,\min(|v-w|,|v+w|))$.

Choose $2d-1$ linear forms $\ell_j$ such that any $d$ are independent, for instance the rows of a Vandermonde matrix. Use the coordinates $$(m,|\ell_1(v)|,\ldots,|\ell_{2d-1}(v)|).$$ They are Lipschitz. For at least $d$ indices the signs of $\ell_j(v)$ and $\ell_j(w)$ all agree, or for at least $d$ they all disagree (assign signs at zeros arbitrarily). On the chosen set their absolute-value differences in magnitude equal $|\ell_j(v-w)|$ or all equal $|\ell_j(v+w)|$, respectively. Inverting the corresponding $d$-by-$d$ matrix yields the inverse Lipschitz bound, uniformly over the finitely many choices. This is the elementary real phase-retrieval argument of (Balan, Casazza, and Edidin 2006). On each product of two simplices of $X$, cutting by the finitely many sign hyperplanes makes the coordinate map affine on every cell. Each cell has a polytope as image; the finite union admits a common triangulation. ◻



# From contractibility to a Lipschitz retraction



**Lemma 2**. *Every nonempty contractible finite geometric polyhedron $P\subset\mathbb R^D$ is an absolute Lipschitz retract.*





*Proof.* Triangulate a cube containing $P$ so that $P$ is a subcomplex. After barycentric subdivision it is a full subcomplex: any simplex all of whose vertices belong to $P$ lies in $P$. Write $\lambda_v$ for the vertex barycentric functions and $\lambda=\sum_{v\in P}\lambda_v$. On $\lambda\ge1/2$ set $$\rho(x)=\lambda(x)^{-1}\sum_{v\in P}\lambda_v(x)v .$$ This point belongs to $P$ by fullness. The map is Lipschitz, because its numerator and denominator are piecewise affine on a finite triangulation of a cube and the denominator is bounded away from zero. It fixes $P$.

Take a contraction $H:P\times[0,1]\to P$ from the identity to a constant vertex $p$. Relative simplicial approximation, keeping the two end maps fixed, lets us take $H$ piecewise linear. It is Lipschitz for the inherited Euclidean metric: after triangulating an ambient cube compatibly, its finitely many affine coordinate functions extend piecewise linearly to that cube by specifying values at the remaining vertices. Define $R(x)=H(\rho(x),2(1-\lambda(x)))$ where $\lambda\ge1/2$, and $R(x)=p$ elsewhere. On the first region the formula is Lipschitz. If $\lambda(x)\ge1/2\ge\lambda(y)$, then $$|R(x)-p|\le\operatorname{Lip}(H)\,(2\lambda(x)-1)
 \le2\operatorname{Lip}(H)\operatorname{Lip}(\lambda)|x-y|.$$ Thus $R$ is a Lipschitz retraction of the cube. Precomposing with coordinatewise projection extends it to all of $\mathbb R^D$. In any metric superspace of $P$, extend each coordinate of the inclusion $P\hookrightarrow\mathbb R^D$ by the McShane formula and compose with $R$. The same argument applies after a bi-Lipschitz change of coordinates, extending the forward coordinates and postcomposing with the inverse. ◻



These lemmas make $X(2)$ an absolute Lipschitz retract, in particular a Lipschitz retract of each $X(N)$ for $N\ge2$. On the other hand, if $X(1)$ were a continuous retract of $X(2)$, composing a contraction with the inclusion and that retraction would contract $X$.

For a concrete example remove the interior of a closed PL $3$-ball from the Poincaré integral homology $3$-sphere (Kirby and Scharlemann 1979), and realize a finite triangulation of the result as a geometric polyhedron $X$. Mayer–Vietoris gives $\widetilde H_*(X;\mathbb Z)=0$: the fundamental class maps to the generator of the boundary sphere in degree two. Van Kampen shows that deleting the ball does not change the nontrivial binary icosahedral fundamental group. This proves the claimed separation.

# Related work and scope

Kovalev’s question concerns arbitrary metric spaces, so one counterexample at $n=2$ suffices; no conclusion for every individual $n>2$ is needed or asserted. The obstruction uses the classical homology and fundamental group of a symmetric square, not any bound on retraction constants for normed spaces. In particular it is different from the question about bounded turning posed in the same paper.

# AI Usage

OpenAI Dot developed the counterexample from an acyclic noncontractible space, supplied the Hausdorff metric model and Lipschitz retraction, and checked the original question and the topological inputs.

# AI Reviewers

An independent OpenAI Dot review checked the exact question, Dold’s homology theorem, the Hausdorff matching formula, the piecewise-linear metric model, and the absolute Lipschitz retraction argument. No human review or proof-assistant verification is claimed.





Balan, Radu, Pete Casazza, and Dan Edidin. 2006. “On Signal Reconstruction Without Phase.” *Applied and Computational Harmonic Analysis* 20: 345–56. <https://doi.org/10.1016/j.acha.2005.07.001>.





Dold, Albrecht. 1958. “Homology of Symmetric Products and Other Functors of Complexes.” *Annals of Mathematics*, 2nd series, 68: 54–80. <https://doi.org/10.2307/1970043>.





Kallel, Sadok, and Walid Taamallah. 2013. “The Geometry and Fundamental Group of Permutation Products and Fat Diagonals.” *Canadian Journal of Mathematics* 65: 575–99. <https://doi.org/10.4153/CJM-2012-028-3>.





Kirby, Robion, and Martin Scharlemann. 1979. “Eight Faces of the Poincaré Homology 3-Sphere.” In *Geometric Topology*, 113–46. Academic Press. <https://doi.org/10.1016/B978-0-12-158860-1.50015-0>.





Kovalev, Leonid V. 2021. “Lipschitz Clustering in Metric Spaces.” <https://arxiv.org/abs/2108.03535>.





———. 2022. “Lipschitz Clustering in Metric Spaces.” *Journal of Geometric Analysis* 32: Article 188. <https://doi.org/10.1007/s12220-022-00928-w>.




