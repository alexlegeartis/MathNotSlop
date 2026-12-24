# Proof

# Question

A monotone map between continua is a continuous surjection with
connected fibers. Nikiel asks whether each $n$-dimensional locally
connected metric continuum for $n>1$ is an inverse limit of a sequence
of $n$-dimensional polyhedra with monotone surjections; see the author's
21 April 1989 question published as Problem 207, p. 395, in the Houston
Problem Book [@hpb]. The question is also catalogued as
TBE-OP-1604 [@tbe].

::: theorem
For each integer $n\ge2$ there exists an $n$-dimensional Peano continuum
which is not an inverse limit of finite polyhedra of any dimensions with
monotone surjective bonding maps.
:::

# The Knaster dyadic continuum

Let $W\subset\mathbb R^2$ be the union of the base segment
$I=[0,1]\times\{0\}$ and the upper semicircles whose diameters are all
the closed dyadic subintervals of $I$. This is the classical Knaster
dyadic continuum, a known regular but not totally regular curve
discussed by Nikiel [@nikiel §3.4]. Its compactness follows because the
diameters of newly added arcs tend to zero, and it is connected because
every semicircle meets the base. The countable closed sum theorem for
covering dimension gives $\dim W=1$.

Every point has arbitrarily small relative open neighborhoods with
finite boundary. At a base point choose small rectangles with vertical
sides at dyadic coordinates (allow coordinates just outside the base at
its endpoints) and upper horizontal side at positive height. Such a
vertical line meets only finitely many semicircle interiors, because at
fine enough depth it passes through only endpoints of dyadic intervals
or misses them. The horizontal line also meets finitely many arcs, by
their shrinking diameters. Away from the base, a small neighborhood
meets only one open semicircle. Upper semicircle interiors are pairwise
disjoint.

Any subcontinuum $A\subset W$ inherits this finite-boundary neighborhood
basis since relative boundaries are contained in the intersections with
boundaries in $W$. It follows that every subcontinuum is locally
connected: given $x\in A$ and a proper neighborhood, take a relatively
open $V$ around $x$ of finite relative boundary with closure inside the
neighborhood. Every component of $\overline V$ meets its boundary in
$A$. Otherwise the coincidence of components and quasicomponents in
compact Hausdorff spaces yields a clopen subset of $\overline V$
containing a component but avoiding the finite boundary. This subset is
contained in $V$ and is open and closed in $A$, impossible by
connectedness. Thus $\overline V$ has finitely many components, each
clopen in $\overline V$; the component of $x$ is a connected
neighborhood inside the original neighborhood. Hence $W$ is hereditarily
locally connected.

::: lemma
Every monotone map from $W$ onto a finite connected graph is constant on
$I$.
:::

::: proof
*Proof.* Let $D$ be the set of dyadic base points. Each open semicircle
interior is clopen in $W\setminus D$, with both endpoints removed. A
connected fiber avoiding $D$ must therefore lie wholly in one such open
semicircle, or in $I\setminus D$, which is totally disconnected. In the
latter case the fiber is a singleton.

Suppose that $h(s)\ne h(t)$ for two base points $s<t$. Choose a small
open path-metric ball $V$ in the finite graph around $h(s)$ whose
closure excludes $h(t)$, with boundary avoiding the countable set
$h(D)$. The boundary is finite: on each edge the distance to the center
is the minimum of finitely many affine distance branches, so a positive
radius level has finitely many points. The ball radius can be chosen to
avoid all distances to $h(D)$. Write $U=h^{-1}(V)$. Its boundary lies in
the finite union of fibers over $\partial V$, none of which meets $D$.
Its base boundary is therefore finite.

On the segment $[s,t]$, $U$ changes from containing a neighborhood of
$s$ to excluding a neighborhood of $t$. There must be a crossing base
point $z\in\partial U\cap(s,t)$, with adjacent open subintervals lying
inside $U$ and outside $\overline U$ respectively. Since $z\notin D$, at
every sufficiently fine dyadic depth there is a unique dyadic
subinterval containing $z$ in its interior. Its endpoints lie on
opposite sides of this crossing. The corresponding semicircle has an
interior point on $\partial U$. Infinitely many distinct semicircle
interiors thus meet the boundary, contradicting that its points lie in
finitely many fibers, each of which is confined to at most one open
semicircle or a singleton base point. ◻
:::

# Higher-dimensional obstruction

For $n\ge2$ take the wedge $X=W\vee[0,1]^n$ obtained by identifying one
base endpoint of $W$ with one vertex of the cube; let $x_0$ denote the
identified point. This is a compact metrizable locally connected
continuum of dimension exactly $n$ by the closed sum theorem. Suppose
$g:X\to P$ is a monotone surjection onto a finite polyhedron. Set
$A=g(W)$, $B=g([0,1]^n)$ and $p=g(x_0)$. They are compact and cover $P$,
with $A\cap B=\{p\}$: a connected fiber meeting both wedge lobes must
meet the wedge point. Moreover the restriction $g|_W$ is monotone, since
the wedge retraction onto $W$ sends each connected fiber meeting $W$ to
its intersection with $W$.

The image $A$ is hereditarily locally connected. Indeed for any of its
subcontinua $C$ the inverse image under this monotone restriction is
connected and compact, hence locally connected by the preceding property
of $W$; its continuous image $C$ is a locally connected continuum. Here
we use the standard fact that a continuous image of a compact locally
connected metric continuum is locally connected (equivalently, a Peano
continuum is a continuous image of the interval).

Triangulate $P$ with $p$ as a vertex. The set $A\setminus\{p\}$ is
clopen in $P\setminus\{p\}$, so each open simplex interior other than
$p$ belongs entirely to $A$ or its complement. Closedness makes $A$ a
subcomplex. It cannot contain a simplex of dimension at least two, as
such a simplex contains a compact connected non-locally-connected comb.
Thus $A$ is a finite connected graph or one point. The lemma shows that
$g$ identifies every base point of $W$ with the same image.

If $X$ were an inverse limit of finite polyhedra under monotone
surjections, all coordinate projections would be monotone surjections
(their fibers are inverse limits of nonempty compact connected fibers).
They separate the points of the inverse limit, yet by the above
obstruction each must identify the same whole base interval. This is a
contradiction.

#### Prior and scope.

The Knaster example and the failure of the analogous one-dimensional
representation are known [@nikiel]. Our contribution is the
higher-dimensional wedge obstruction and the direct nonseparation
argument. The exact higher-dimensional question is answered negatively
for every dimension, without claiming a new one-dimensional example or a
Lean verification.

#### AI Usage.

OpenAI Dot derived the wedge reduction and monotone-graph-fiber
argument.

#### AI Reviewers.

Independent mathematical and primary-source review checked the
finite-boundary topology, graph lemma, and inverse-limit separation.
