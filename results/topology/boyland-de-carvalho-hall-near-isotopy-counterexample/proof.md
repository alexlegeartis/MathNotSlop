# A path of near-homeomorphisms that is not a near-isotopy (2012)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 2462

Alexey Kravatskiy

Research led by OpenAI Dot

First published 30 December 2026; revised 2 January 2027

## Abstract

We prove that a continuous path of near-homeomorphisms of a compact metric space need not be a near-isotopy, answering a question of Boyland, de Carvalho and Hall (2012). Finite permutations suffice to approximate each map individually, but isolation prevents a moving image from being approximated by a continuous homeomorphism path. A cone construction gives a path-connected counterexample, with a positive uniform approximation gap.

In their original preprint ([arXiv v1, p. 2](https://arxiv.org/pdf/1205.5660v1#page=2)), Boyland, de Carvalho and Hall [1] ask whether a continuous family of near-homeomorphisms between compact metric spaces must be a near-isotopy. They give both continuous maps $C(X,Y)$ and homeomorphisms $H(X,Y)$ the uniform metric. A near-homeomorphism is in the uniform closure of $H(X,Y)$ in $C(X,Y)$; a near-isotopy over a compact parameter space is a continuous family uniformly approximable in both parameter and space variables by continuous families of homeomorphisms. We take the interval $[0,1]$ as parameter and $X=Y$. The idea is to move the image of one isolated point along a nonisolated interval, while approximating each map separately by a finite permutation of isolated points.

## Theorem 1

There is a compact metric space $X$ and a continuous path $f:[0,1]\to C(X,X)$ such that each $f_t$ is a uniform limit of homeomorphisms but every continuous path $g:[0,1]\to H(X,X)$ satisfies

$$
\sup_{t\in[0,1]}\sup_{x\in X}d(g_t(x),f_t(x))\ge \tfrac12.
$$

There is also a path-connected compact metric space with the analogous property and lower bound $1/8$.

## Proof

### The space and its maps.
Use

$$
\begin{gathered}
 J=[0,1]\times\{0\},\qquad h_n=\frac1{n+1},\\
 D=\bigcup_{n\ge0}\left\{\left(\frac{k}{n+1},h_n\right):k=0,1,\ldots,n+1\right\},\qquad X=J\cup D .
 \end{gathered}
$$

Use the maximum-coordinate metric on $\mathbb R^2$, and later on $\mathbb R^3$. The underlying subsets of Euclidean space are unchanged from the earlier version. In dimension $k$ the Euclidean metric $d_2$ obeys $d_\infty\le d_2\le\sqrt{k}\,d_\infty$; hence our claims also hold with the Euclidean metrics, including the lower bounds.

All points of $X$ lie in the closed unit square. For any positive height cutoff the part of $X$ above it is finite, since $h_n\to0$ and each row is finite. Thus every limit point at positive height belongs to $X$: intersect a neighborhood of the limit point with a height region above half its height and use finiteness. All possible limit points at height zero lie in $J$. Therefore $X$ is closed in the compact square, and compact. For the same reason a point of positive height is isolated in $X$ (in that height region exclude the remaining finite set).

For $a\in[0,1]$ put $b(a)=(a,0)$. For use here and in the approximation argument, take the row points

$$
\begin{gathered}
 v_n(a)=\left(\frac{\max(1,\lceil (n+1)a\rceil)}{n+1},h_n\right),\\
 0<(v_n(a))_1\le 1,\qquad d(v_n(a),b(a))\le h_n .
 \end{gathered}\tag{1}
$$

Indeed the integer numerator is between $1$ and $n+1$ and its difference from $(n+1)a$ is between 0 and 1, including $a=0,1$. These points in distinct rows have positive heights tending to zero. Consequently no point of $J$ is isolated and the isolated set is exactly $D$. It is discrete in its relative topology.

Let $z_n=(0,h_n)$, $o=b(0)$. Define

$$
f_t(x)=
\begin{cases}
 b(t),&x=z_0,\\
 z_n,&x=z_{n+1}\text{ for some }n\ge0,\\
 x,&\text{otherwise}.
\end{cases}
$$

The mutually distinct $z_n$ make this well-defined. It is onto: $z_n$ has preimage $z_{n+1}$, and every point not on the chain is fixed. At isolated points it is continuous. At any $x\in J$, $f_t(x)=x$, and on the complement of $\{z_0\}$

$$
d(f_t(y),y)\le y_2.\tag{2}
$$

For $y=z_{n+1}$ this follows from $h_n-h_{n+1}\le h_{n+1}$, and otherwise it follows from the identity. As $y\to x\in J$, the neighborhood can exclude $z_0$ and $y_2\to0$; the triangle inequality and (2) give continuity at $x$. For all $t,s$, the two maps agree except possibly at $z_0$, where their images are $b(t),b(s)$. Their uniform distance is exactly $|t-s|$, so the path is continuous in the actual uniform metric on $C(X,X)$.

### Individual approximation.

Fix $t\in[0,1]$ and $\varepsilon>0$. Choose $N\ge0$ with $h_N<\varepsilon/8$ and $m\ge1$ with $1/m<\varepsilon/4$. Subdivide the interval from $b(t)$ to $o$ at $b(a_j)$, where $a_j=(1-j/m)t$, $0\le j\le m$. Consecutive subdivision points have distance at most $1/m$. Choose

$$
w_j=v_{N+j}(a_j).
$$

By (1) these are distinct positive-height points (their rows differ), and all avoid the chain because their abscissae are positive. Their distances to their corresponding subdivision points are at most $h_{N+j}<\varepsilon/8$.

Take the finite permutation $g$ with the cycle

$$
z_N\mapsto z_{N-1}\mapsto\cdots\mapsto z_0\mapsto w_0\mapsto w_1\mapsto\cdots\mapsto w_m\mapsto z_N,
$$

fixing the complement. Its points are distinct even if $N=0$. They form a finite clopen union of isolated singletons, so the permutation and its inverse are continuous, and $g$ is a homeomorphism.

At $z_0$ the discrepancy from $f_t$ is at most $h_N$. At $z_1,\ldots,z_N$ there is no discrepancy. At $w_j$ with $j<m$, $f_t$ fixes $w_j$ and

$$
d(w_{j+1},w_j)\le h_{N+j+1}+1/m+h_{N+j}<\varepsilon/2.
$$

At $w_m$ the discrepancy $d(z_N,w_m)\le h_N+h_{N+m}<\varepsilon/4$. At each $z_i$ with $i>N$ the approximation is the identity and (2) bounds the discrepancy by $h_i<\varepsilon/8$. All remaining points are fixed by both maps. The uniform distance is consequently at most $\varepsilon/2<\varepsilon$, proving that every $f_t$ is a near-homeomorphism. The use of increasingly fine rows lets the cycle return from $b(t)$ to the origin by steps as small as desired, even though neither such endpoint is isolated.

### Obstruction to a near-isotopy.

Let $g_t$ be any continuous family in $H(X,X)$. Evaluation is continuous for the uniform metric, so $t\mapsto g_t(z_0)$ is a continuous path. Homeomorphisms preserve isolated points and therefore its range is in the discrete set $D$. A continuous map from a connected interval into a discrete space is constant; write the common value as $q$. Equivalently, the inverse image of the singleton containing its initial value is a nonempty clopen subset of the interval, hence the whole interval.

At the two parameter endpoints $f_0(z_0)=o$ and $f_1(z_0)=b(1)$. The triangle inequality gives

$$
1=d(o,b(1))\le d(o,q)+d(q,b(1))
 \le 2\sup_{t\in[0,1]}\sup_{x\in X}d(g_t(x),f_t(x)).
$$

In fact one of the two endpoint discrepancies is at least $1/2$. This proves the gap for $X$.

### The path-connected cone.

Realize the cone as

$$
Z=\{[x,s]=(s x_1,s x_2,s):x\in X,\ 0\le s\le1\}\subset\mathbb R^3.
$$

The parametrization $(x,s)\mapsto[x,s]$ is continuous and onto from the compact space $X\times[0,1]$, so $Z$ is compact. It is a quotient map since the target is Hausdorff. The curve $r\mapsto[x,rs]$, $0\le r\le1$, joins the apex to $[x,s]$. Any two points thus lie in one path component. Above height zero the labels are unique and the projection $\ell(a,b,s)=(a/s,b/s)$ into $X$ is continuous.

For any continuous self-map $u$ of $X$, write $Cu([x,s])=[u(x),s]$. This is well-defined, including at the apex. It is continuous because its composition with the quotient parametrization is continuous. If $u$ is a homeomorphism, $Cu$ is a homeomorphism with inverse $C(u^{-1})$. Furthermore

$$
d(Cu([x,s]),Cv([x,s]))=s\,d(u(x),v(x))\le d_{\mathrm{unif}}(u,v).
$$

Thus $u\mapsto Cu$ is 1-Lipschitz for the uniform metrics. In particular $F_t=Cf_t$ is a continuous path in $C(Z,Z)$, and applying $C$ to the individual approximants proves each $F_t$ a near-homeomorphism. Each is also onto, because every label has a preimage under $f_t$ and the height is unchanged.

It remains to identify a restriction on the image of the point $p=[z_0,1/2]$ under *any* homeomorphism of $Z$, not merely those extending base homeomorphisms.

Say a point of $Z$ has property $\mathcal R$ if an open neighborhood of it admits a continuous injection into $\mathbb R$. The property is homeomorphism-invariant by composition with the inverse. The point $p$ has $\mathcal R$: the set of positive-height points with label $z_0$ is open, since the label projection is continuous at positive heights and $z_0$ is isolated in $X$. On that set height is a continuous injective function.

No point of the cone over $J$, including the apex and the boundary of this planar triangle, has property $\mathcal R$. To see this, suppose $U\subset Z$ is an open neighborhood of such a point with a continuous injection $\phi:U\to\mathbb R$. Pull back $U$ via the parametrization

$$
[0,1]^2\longrightarrow Z,\qquad (a,s)\longmapsto[b(a),s].
$$

The preimage is a nonempty relatively open subset of the square, so contains a product $[a_0,a_1]\times[s_0,s_1]$ of nondegenerate closed intervals with $s_0>0$. The parametrization is injective there by positive-height label recovery. Its composition with $\phi$ would therefore be a continuous injection of this rectangle into $\mathbb R$. This is impossible by a short intermediate-value argument. Inside the rectangle take three line segments meeting only at a common interior point, two horizontal halves and one vertical half, with endpoints distinct from the common point. Their three images under a continuous injection must each contain the real interval between the image of the common point and its endpoint. Two of the endpoints are on the same side of the common image. The nearer one's image must then occur on the other segment, by the intermediate value theorem, contradicting injectivity because that endpoint lies off the other segment.

It follows that any point with $\mathcal R$ has positive height and its label belongs to $D$. For arbitrary continuous $G_t\in H(Z,Z)$, the image $G_t(p)$ has $\mathcal R$ for every $t$, and $t\mapsto\ell(G_t(p))$ is a continuous path into $D$. It is constant; denote its common label by $x$, and write $u=x_1\in[0,1]$.

We can give an explicit uniform gap without needing uniform continuity of the label projection on a height-truncated compact domain. Suppose both endpoint errors at $p$ are less than $1/8$. For $t=0,1$, let $s_t$ be the height of $G_t(p)$. Since $F_t(p)=[b(t),1/2]$, the maximum-coordinate metric gives

$$
|s_t u-t/2|<1/8,\qquad |s_t-1/2|<1/8.
$$

Using $0\le u\le1$,

$$
\tfrac12|u-t|\le |s_tu-t/2|+|s_t-1/2||u|<1/4.
$$

At $t=0$ this gives $u<1/2$, and at $t=1$ it gives $u>1/2$, a contradiction. Thus one of the endpoints has error at least $1/8$, which proves the second assertion.

∎

## Related work
The compact-manifold case with interval parameter is affirmative, as Boyland, de Carvalho and Hall point out [1, arXiv v1, p. 2]. It follows from local contractibility of the homeomorphism group (Černavskiĭ [3, section 1.14, Theorem 1, p. 290, and section 1.11]; Edwards–Kirby [4, Corollary 1.1, proof p. 77], who credit the independent proof on p. 64). The uniform metric on homeomorphisms is right-invariant under composition. A small identity neighborhood contracts inside any prescribed neighborhood. Choose close approximating homeomorphisms at a fine partition of the interval and join consecutive ones within small right-translated neighborhoods to obtain simultaneous approximation. The later weak-unwrapping case is discussed by Boyland, de Carvalho and Hall [2], [arXiv v3, Definition A.4 and Remark A.5, p. 76](https://arxiv.org/pdf/1704.06624v3#page=76). It does not assert the general compact metric case. Our examples are not manifolds, and we make no assertion about locally connected continua. Nor does this counterexample contradict the parameterized Brown theorem [1, arXiv v1, Theorem 2.2, p. 4], which assumes a near-isotopy. No firstness claim is made.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/65f648a669bfa7dc3b408e3b8cb985a945e4c73f/results/topology/boyland-de-carvalho-hall-near-isotopy-counterexample/lean) uses the actual compact subspaces of $\mathbb R^2$ and $\mathbb R^3$, with the maximum-coordinate metric, and the uniform metrics on continuous maps. It verifies compactness, path-connectedness of the cone, continuity and surjectivity, and the homeomorphism approximants at each parameter. The gaps $1/2$ and $1/8$ exclude both paths from the uniform closure of continuous families of homeomorphisms. The Euclidean comparison and the compact-manifold result are not used in Lean. No external theorem parameters are needed (grade A). All nine accepted modules independently replayed successfully; the 19 audited statements depend only on standard Lean axioms.

## AI Usage
OpenAI Dot developed the grid and cone constructions, the finite permutation approximation and the obstruction to continuous approximation. The revision gives explicit row choices and a local-injection argument for the cone.

## AI Reviewers
A separate OpenAI Dot review reconstructed the matched proof, checked the exact original question and the prior compact-manifold results, and independently replayed all accepted Lean modules. This is AI review.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/topology/boyland-de-carvalho-hall-near-isotopy-counterexample/note.pdf) introduced the same grid and cone with finite near-origin choices and a small-circle obstruction on the cone. The revision makes the maximum-coordinate metric, row selection and continuity estimates explicit, and uses the local tripod obstruction to give the cone gap $1/8$.

## References

[1] Philip Boyland, André de Carvalho, and Toby Hall. Inverse limits as attractors in parameterized families. *Bulletin of the London Mathematical Society*, 45(5):1075–1085, 2013.
[doi:10.1112/blms/bdt032](https://doi.org/10.1112/blms/bdt032) [arXiv:1205.5660v1](https://arxiv.org/abs/1205.5660v1)

[2] Philip Boyland, André de Carvalho, and Toby Hall. Natural extensions of unimodal maps: virtual sphere homeomorphisms and prime ends of basin boundaries. *Geometry & Topology*, 25(1):111–228, 2021.
[doi:10.2140/gt.2021.25.111](https://doi.org/10.2140/gt.2021.25.111) [arXiv:1704.06624v3](https://arxiv.org/abs/1704.06624v3)

[3] A. V. Černavskiĭ. Local contractibility of the group of homeomorphisms of a manifold. *Mathematics of the USSR-Sbornik*, 8(3):287–333, 1969.
[doi:10.1070/SM1969v008n03ABEH001121](https://doi.org/10.1070/SM1969v008n03ABEH001121)

[4] Robert D. Edwards and Robion C. Kirby. Deformations of spaces of imbeddings. *Annals of Mathematics*, 93(1):63–88, 1971.
[doi:10.2307/1970753](https://doi.org/10.2307/1970753)
