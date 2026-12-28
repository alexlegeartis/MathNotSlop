# Torsion over a dual-neighborly five-polytope (2009)

## Original question and statement

[Gitler–López de Medrano, arXiv:0901.2580v1, p.9 (2009)](https://arxiv.org/pdf/0901.2580v1#page=9) and the [published discussion pp.1510–1511](https://msp.org/gt/2013/17-3/gt-v17-n3-p05-p.pdf#page=14) ask whether free integral homology might be automatic for a $(c-1)$-connected real intersection-of-quadrics manifold of dimension $2c+1$, $c>1$. [López de Medrano 2020 p.1](https://arxiv.org/pdf/2003.07508v1#page=1) reiterates the possibility. The question is negative already at $c=2$. Moreover, [Kovyrshina–Panov 2026 p.20, Remark after Proposition 6.2](https://arxiv.org/pdf/2609.19945v1#page=20) proposes exactly a neighborly even-dimensional sphere containing a full torsion-bearing subcomplex, such as a minimal triangulation of RP², as a counterexample to the broad Bosio–Meersseman conjecture. [Simmons 2023, Example 3.4.11, pp.74–75](https://web.archive.org/web/20240711121135id_/https://eprints.soton.ac.uk/476510/1/Homotopy_Theory_of_Polyhedral_Products.pdf#page=87) already constructed such an abstract simplicial 4-sphere. Our contribution is its convex-polytopal analogue, which realizes an intersection of quadrics as in the original 2009 question.

There is a simplicial convex 5-polytope $Q$ on 16 vertices with every pair of vertices an edge, whose boundary $K$ contains the minimal six-vertex triangulation of RP² as a full subcomplex. Its dual simple polytope is dual-neighborly. The real moment-angle manifold is simply connected of dimension 5 and has a direct Z/2 summand in integral $H^3$, hence torsion in $H_2$. The complex moment-angle manifold has a direct Z/2 summand in $H^9$. Neither can have the homotopy type of a connected sum of sphere products.

## Construction and exact face tests

Let $\varphi=(1+\sqrt5)/2$. In the affine 5-space of symmetric real 3×3 matrices of trace 1, use the rank-one projectors $X(v)=vv^{\mathsf T}/(v^{\mathsf T}v)$. Fix the six vectors
$$(v_1,\ldots,v_6)=((0,1,-\varphi),(0,1,\varphi),(-\varphi,0,1),(\varphi,0,1),(1,-\varphi,0),(1,\varphi,0)).$$
Put $X_i=X(v_i)$. All vectors have squared norm $\varphi+2$ and distinct pair dot products $\pm\varphi$, with $(\varphi+2)^2=5\varphi^2$. Thus the six projectors have Gram matrix $(4/5)I_6+(1/5)J_6$ in the trace inner product. They are an affine basis of the trace-one space, with barycentric coordinates
$$\lambda_i(X)=\frac{5\operatorname{tr}(X_iX)-1}{4}.$$

Add ten auxiliary rank-one projectors from the following parameter vectors. Each has squared norm 3. Direct dot products give $(v_i\cdot w)^2=\varphi^4$ or $\varphi^{-2}$; the larger value occurs at precisely the indicated triple $T$. Hence $\lambda_i(X(w))=a=(1+\sqrt5)/6$ for $i\in T$ and $b=(1-\sqrt5)/6$ outside $T$.

| Auxiliary vector | High triple |
|---|---|
| $(1,-1,-1)$ | 235 |
| $(1,-1,1)$ | 145 |
| $(1,1,-1)$ | 136 |
| $(1,1,1)$ | 246 |
| $(0,\varphi,-\varphi^{-1})$ | 156 |
| $(0,\varphi,\varphi^{-1})$ | 256 |
| $(-\varphi^{-1},0,\varphi)$ | 123 |
| $(\varphi^{-1},0,\varphi)$ | 124 |
| $(\varphi,-\varphi^{-1},0)$ | 345 |
| $(\varphi,\varphi^{-1},0)$ | 346 |

If a proper face contained the three old vertices of a high triple $T$, subtract the supporting functional's maximum to obtain a nonconstant affine $\ell\le0$ on the polytope, with $\ell(X_i)=0$ for $i\in T$. At least one of the other three old values is strictly negative because the old projectors affinely span the ambient affine space. Their barycentric coordinates at the auxiliary assigned to $T$ are all $b<0$. Thus $\ell(X(w))=\sum_i\lambda_i(X(w))\ell(X_i)>0$, contradiction.

For any other triple $R$, the affine functional $\sum_{i\in R}\lambda_i$ is one on that old triangle, zero on all other old vertices, and at most $2a+b=(3+\sqrt5)/6<1$ on every auxiliary. It exposes the triangle. All these inequalities are strict and persist under sufficiently small perturbations of the auxiliary parameter directions. The surviving ten old triangles are
$$125,\ 126,\ 134,\ 135,\ 146,\ 234,\ 236,\ 245,\ 356,\ 456.$$
The six links are 5-cycles:
- 1: 2,5,3,4,6
- 2: 1,5,4,3,6
- 3: 1,4,2,6,5
- 4: 1,3,2,5,6
- 5: 1,2,4,6,3
- 6: 1,2,3,5,4

Every pair is in exactly two of the triangular faces. In the simplicial realization below, no face with four old vertices can occur, as its triangles would give a 3-cycle in a vertex link. The induced complex is a connected closed triangulated surface of Euler characteristic $6-15+10=1$, and hence is RP².

## Genericity and ambient neighborliness

Keep the six original vectors fixed and choose the ten auxiliary directions in sufficiently small open neighborhoods of the displayed choices. They can be chosen sequentially avoiding every plane spanned by two previous vectors and the preimages under $X$ of affine hulls of five previous projectors. For the old six, every triple of the normalized parameter vectors has Gram determinant $1-3/5\pm2/(5\sqrt5)>0$, and their six projectors are affinely independent. Each inverse image to avoid is contained in a proper polynomial zero set: a proper affine hyperplane of the trace-one space has equation $\operatorname{tr}(MX)=0$ for a nonzero symmetric $M$, whose pullback is $v^{\mathsf T}Mv=0$. Finite unions of such loci have empty interior, so the choices are possible while all strict triangle face tests persist.

Thus every three of the sixteen vectors are linearly independent and every six projector points are affinely independent. Each projector is an exposed vertex via the functional given by orthogonal projection onto its parameter line. For every pair, their parameter vectors span a two-plane $E$. The functional $Y\mapsto\operatorname{tr}(\Pi_EY)$ is one at exactly the two projectors and strictly smaller at the other fourteen, since no third parameter vector lies in $E$. It exposes their joining edge. The resulting convex hull has dimension five by the original affine basis. No six vertices lie on a facet hyperplane, so it is simplicial. The polar after translating an interior point to zero is a simple 5-polytope with every pair of facets meeting, exactly the required dual-neighborliness.

## Integral torsion and exact scope

The real and complex moment-angle spaces of $K$ are closed manifolds of dimensions 5 and 21. The real one has the full 2-skeleton of the 16-cube, since K contains every edge, and is thus simply connected. The integral additive Hochster decompositions are
$$H^p(\mathcal R_K;\mathbb Z)\cong\bigoplus_{J\subseteq[16]}\widetilde H^{p-1}(K_J;\mathbb Z),\qquad H^p(\mathcal Z_K;\mathbb Z)\cong\bigoplus_{J\subseteq[16]}\widetilde H^{p-|J|-1}(K_J;\mathbb Z).$$
For real moment-angle cells, grouping interval cochains $1,t,u$ with $dt=u$ by the set J of nonconstant coordinates gives the augmented cochains of $K_J$ shifted by one; in the complex case disk cochains $1,u,v$ with $du=v$ give the shift by $|J|+1$. These are integral direct sums, not field-coefficient comparisons.

Take $I=\{1,\ldots,6\}$. Then $K_I=\mathbb{RP}^2$ as a triangulated space, so $\widetilde H^2(K_I;\mathbb Z)=\mathbb Z/2$. The two decompositions give precisely the summands in degrees 3 and 9 asserted above. The universal coefficient theorem gives torsion in integral $H_2(\mathcal R_K)$, which refutes automatic freeness at real dimension five and connectivity one. Homology of connected sums of sphere products is torsion-free.

Earlier torsion constructions of [Bosio–Meersseman 2004, pp.61–62](https://arxiv.org/pdf/math/0405075v1#page=62) and [Li–Wang 2019](https://doi.org/10.4310/HHA.2019.v21.n2.a11), [Stanton–Theriault 2025, Remark 6.9](https://arxiv.org/pdf/2412.04116v2#page=17), and [Jevtić–Timotijević–Živaljević 2025](https://arxiv.org/abs/2504.21345v1) do not give the required ambient neighborly boundary. The last construction realizes the Bier sphere of RP², which omits matched cross-copy edges. [Han–Li 2026](https://doi.org/10.1093/imrn/rnag024) have arbitrary torsion for simplicial 4-spheres, with no ambient-neighborliness claim in the available abstract; the full article could not be accessed. A distinct and especially close prior is [Simmons 2023, Example 3.4.11](https://web.archive.org/web/20240711121135id_/https://eprints.soton.ac.uk/476510/1/Homotopy_Theory_of_Polyhedral_Products.pdf#page=87), a 12-vertex simplicial 4-sphere with complete 1-skeleton and induced RP², constructed by stellar subdivisions, edge contractions and bistellar moves. It already gives the torsion example in the broader simplicial-sphere class (and is minimally non-Golod by Proposition 3.4.4). The thesis does not establish a convex realization of that sphere. Our contribution is the strict analytic neighborly **polytopal** construction.

The original Bosio–Meersseman displayed conjecture (2004 p.61) has preceding context restricted to even-dimensional polytopes (p.60). The **odd-dimensional intersection-of-quadrics question posed unambiguously in 2009** is the result claimed here. The abstract simplicial-sphere form was already answered by Simmons in 2023; the complex polytopal consequence here is linked, not a second result. Neither the even-dimensional setting nor the theorem assuming free homology is refuted.


## Related Work

The [2009 preprint](https://arxiv.org/pdf/0901.2580v1#page=9) poses the odd-dimensional extra-hypothesis question; the [2013 publication](https://doi.org/10.2140/gt.2013.17.1497) clarifies the strictly even-dimensional Bosio–Meersseman scope. The [2026 remark of Kovyrshina–Panov](https://arxiv.org/pdf/2609.19945v1#page=20) specifies the induced projective plane in a neighborly even-dimensional sphere. Prior stellar-subdivision constructions and the polytopal Bier sphere are discussed in the article; they do not establish ambient neighborliness. Simmons's 2023 example establishes ambient neighborliness for an abstract sphere, without a demonstrated convex realization. The full text of Han–Li (2026) remained inaccessible.
