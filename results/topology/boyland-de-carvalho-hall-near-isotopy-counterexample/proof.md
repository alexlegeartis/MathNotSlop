# A Continuous Path of Near-Homeomorphisms That Is Not a Near-Isotopy (2012)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

There is a compact metric space $X$ and a continuous path of near-homeomorphisms $f_t:X\to X$ such that every continuous path of homeomorphisms $h_t:X\to X$ has uniform approximation error at least $1/2$. This answers the question of Boyland, de Carvalho and Hall (2012). Taking a cone over the example preserves the failure of approximation, even on a path-connected continuum.

## Original question

Philip Boyland, André de Carvalho and Toby Hall, [*Inverse limits as attractors in parameterized families*](https://arxiv.org/abs/1205.5660v1), [arXiv:1205.5660v1, p. 2](https://arxiv.org/pdf/1205.5660v1#page=2), dated 25 May 2012; subsequently published in the *Bulletin of the London Mathematical Society* **45** (2013), 1075–1085, [DOI](https://doi.org/10.1112/blms/bdt032), ask:

> The question of whether or not a continuous family of near-homeomorphisms is necessarily a near-isotopy appears to be subtle.

For compact metric spaces $X,Y$, equip the spaces $C(X,Y)$ and $H(X,Y)$ of continuous maps and homeomorphisms with the uniform metric. A near-homeomorphism is a uniform limit of homeomorphisms. A continuous family $(f_t)_{t\in I}$ is a near-isotopy if it can be uniformly approximated in both variables by continuous families $(h_t)_{t\in I}$ in $H(X,Y)$. The parameter space $I$ is compact metric, with $[0,1]$ as the standard case. We give a counterexample with $X=Y$ and $I=[0,1]$.

## Theorem and proof

**Theorem.** There is a compact metric space $X$ and a continuous path $f:[0,1]\to C(X,X)$ of near-homeomorphisms such that every continuous path $h:[0,1]\to H(X,X)$ satisfies

$$
\sup_{0\leq t\leq 1}\,\sup_{x\in X}d(h_t(x),f_t(x))\geq \frac12.
$$

*Proof.* In the Euclidean plane set

$$
J=[0,1]\times\{0\},\quad
D=\bigcup_{n\geq1}\{(k/n,1/n):0\leq k\leq n\},\quad X=J\cup D.
$$

The space $X$ is compact: only the base interval can contain limit points of infinitely many different rows. Its isolated points are precisely the points of $D$. Write $z_i=(0,1/(i+1))$ for $i\geq0$ and $o=(0,0)$. Thus $z_i\to o$. For $t\in[0,1]$ define

$$
f_t(x)=
\begin{cases}
(t,0),&x=z_0,\\
z_{i-1},&x=z_i,\ i\geq1,\\
x,&\text{otherwise}.
\end{cases}
$$

Continuity is immediate at isolated points. Along a sequence tending to $J$, any moved terms eventually escape each finite set of positive-height chain points; their indices tend to infinity and their displacement tends to zero. All other terms are fixed. Hence $f_t$ is continuous at every point of $J$ as well. Each $f_t$ is onto, and $\|f_t-f_s\|_\infty=|t-s|$.

### Individual uniform approximations

Fix $t$ and $\varepsilon>0$. Choose $N\geq1$ so that $d(z_i,o)<\varepsilon/4$ whenever $i\geq N$. Subdivide the base segment from $(t,0)$ to $o$ into steps of length less than $\varepsilon/4$ (when $t=0$, take just $o$). Every neighborhood of a point of $J$ contains infinitely many points of $D\setminus\{z_i:i\geq0\}$: at height $1/n$, choose a positive grid abscissa nearest the desired abscissa. Choose distinct such points $v_1,\ldots,v_m$, one within $\varepsilon/8$ of each subdivision point, in order from $(t,0)$ to $o$. They satisfy

$$
d(v_1,(t,0))<\varepsilon/8,\quad
d(v_j,v_{j+1})<\varepsilon/2,\quad
d(v_m,z_N)<3\varepsilon/8.
$$

Let $g$ act by the finite cycle

$$
z_N\longmapsto z_{N-1}\longmapsto\cdots
\longmapsto z_0\longmapsto v_1\longmapsto\cdots
\longmapsto v_m\longmapsto z_N
$$

and fix all other points. The cycle consists of finitely many isolated points, which are clopen in $X$; the permutation and the identity on the complement therefore define a homeomorphism.

The maps $g$ and $f_t$ agree at $z_1,\ldots,z_N$. At $z_0$ and each $v_j$ their discrepancies are among the distances estimated above. At $z_i$ with $i>N$ their discrepancy is $d(z_i,z_{i-1})<\varepsilon/2$, and elsewhere they agree. Thus

$$
\|g-f_t\|_\infty\leq\varepsilon/2<\varepsilon,
$$

proving that each $f_t$ is a near-homeomorphism.

### Obstruction to approximation of the path

Let $h:[0,1]\to H(X,X)$ be any continuous path. The path $t\mapsto h_t(z_0)$ is continuous and takes values in $D$, since homeomorphisms preserve isolated points. As $D$ is discrete, this path is constant, say equal to $p\in D$. The two endpoints of the prescribed path at $z_0$ are $o$ and $(1,0)$. The triangle inequality gives

$$
1\leq d(o,p)+d(p,(1,0))
\leq 2\sup_t\|h_t-f_t\|_\infty.
$$

Therefore $f$ is not a near-isotopy. $\square$

## A path-connected counterexample

**Corollary.** There is a path-connected compact metric space $Z$ and a continuous path of near-homeomorphisms of $Z$ that is not a near-isotopy.

*Proof.* Use the space $X$ above. Realize its cone as

$$
Z=\{[x,s]=(s x,s)\in\mathbb R^3:x\in X,\ 0\leq s\leq1\}.
$$

It is compact and every point can be joined to the apex by a radial segment. The positive-height part is homeomorphic to $X\times(0,1]$, with continuous label projection $(a,b,s)\mapsto(a/s,b/s)$.

The maps $F_t([x,s])=[f_t(x),s]$ are well defined and their joint evaluation is continuous by the compact-to-Hausdorff cone quotient map (also after taking the product with the parameter interval). Compactness implies continuity of the path in the uniform metric. The cone extension of a homeomorphism $g$ of $X$ is a homeomorphism of $Z$ and the pointwise discrepancy from $F_t$ is $s\,d(g(x),f_t(x))\leq\|g-f_t\|_\infty$. Hence every $F_t$ is a near-homeomorphism.

Let $p=[z_0,1/2]$. It has an open neighborhood homeomorphic to an open interval. In contrast, each relative neighborhood in $Z$ of any point of the solid planar triangle $C(J)$ contains a small circle in the triangle's interior. It therefore cannot be homeomorphic to an open interval: a circle cannot embed in an interval, since every nondegenerate compact connected subset of an interval has a cut point, whereas a circle has none. This applies also at the triangle's boundary and at the apex.

Thus if $H_t$ is a continuous path of homeomorphisms of $Z$, then $H_t(p)$ avoids $C(J)$, has positive height, and its base label belongs to the discrete set $D$. The continuous base-label path is constant. If such paths approximated $F_t$ uniformly, their values at $p$ at both parameter endpoints would eventually have height at least $1/4$. The label projection is uniformly continuous on the compact subset of $Z$ of heights at least $1/4$. Their common label would consequently have to be arbitrarily close both to the label $o$ of $F_0(p)$ and to the label $(1,0)$ of $F_1(p)$, a contradiction. $\square$

## Related Work

The 2012 paper already observes that the asserted approximation property does hold for compact manifolds and interval parameters, by local contractibility of the homeomorphism group. This theorem was proved by Černavskiĭ (1969), [Theorem 1, p. 290](https://www.maths.gla.ac.uk/~mpowell/Cernavskii%20local%20contractibility.pdf#page=5), and by Edwards and Kirby (1971), [Corollary 1.1, proof on p. 77](https://math.berkeley.edu/~kirby/papers/Edwards%20and%20Kirby%20-%20Deformations%20of%20spaces%20of%20imbeddings%20-%20MR0283802.pdf#page=15); the latter paper explicitly acknowledges the earlier 1968 announcement. Indeed the uniform metric on the homeomorphism group of a compact metric space is right invariant, so local path connectedness at the identity gives uniformly small joining paths between sufficiently close homeomorphisms. Choosing close approximating homeomorphisms at the vertices of a sufficiently fine subdivision of the parameter interval and joining them by such paths proves the positive manifold case.

The same authors discuss this positive sphere case again in [Definition A.4 and Remark A.5 of the 2021 paper](https://arxiv.org/pdf/1704.06624#page=76). Their torus rotation-set construction also uses compact-manifold unwrappings. The counterexamples here concern the more general compact metric assertion, not compact manifolds. Neither the classical inverse-limit theorem of Brown nor the parameterized version in Boyland, de Carvalho and Hall, Theorem 2.2, is contradicted: the latter specifically assumes a near-isotopy.

The construction uses finite permutations of isolated points, followed by a standard cone construction. Its distinguishing step is the obstruction to a *continuous family* of approximating homeomorphisms, despite the existence of arbitrarily close homeomorphisms separately at every parameter. The connected companion does not claim failure for locally connected continua.

## References

- P. Boyland, A. de Carvalho and T. Hall, *Inverse limits as attractors in parameterized families*, Bulletin of the London Mathematical Society **45** (2013), 1075–1085, [DOI](https://doi.org/10.1112/blms/bdt032), [arXiv:1205.5660v1](https://arxiv.org/abs/1205.5660v1) (2012).
- A. V. Černavskiĭ, *Local contractibility of the group of homeomorphisms of a manifold*, Mathematics of the USSR-Sbornik **8** (1969), 287–333, [DOI](https://doi.org/10.1070/SM1969v008n03ABEH001121).
- R. D. Edwards and R. C. Kirby, *Deformations of spaces of imbeddings*, Annals of Mathematics **93** (1971), 63–88, [DOI](https://doi.org/10.2307/1970753).
- P. Boyland, A. de Carvalho and T. Hall, *Natural extensions of unimodal maps: virtual sphere homeomorphisms and prime ends of basin boundaries*, Geometry & Topology **25** (2021), 111–228, [DOI](https://doi.org/10.2140/gt.2021.25.111), [arXiv:1704.06624](https://arxiv.org/abs/1704.06624).
- P. Boyland, A. de Carvalho and T. Hall, *New rotation sets in a family of torus homeomorphisms*, Inventiones Mathematicae **204** (2016), 895–937, [DOI](https://doi.org/10.1007/s00222-015-0628-2), [arXiv:1410.7727](https://arxiv.org/abs/1410.7727).
- M. Brown, *Some applications of an approximation theorem for inverse limits*, Proceedings of the American Mathematical Society **11** (1960), 478–483, [DOI](https://doi.org/10.1090/S0002-9939-1960-0115157-4).

## AI Usage

OpenAI Dot developed the counterexample, checked the related literature and prepared the note.

## AI Reviewers

Two independent OpenAI Dot researchers verified the mathematical proof, the original question and the related literature within the stated scope; the second assessment was blinded to the first.
