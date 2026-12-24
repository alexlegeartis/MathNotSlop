# The question

A topological disk is a set homeomorphic to a closed disk. Richter's
class $\mathcal D^k$ consists of topological disks whose boundaries are
finite unions of regular closed $C^k$ arcs. A dissection is finite and
exact, with pairwise disjoint interiors; common boundary points are
allowed. Two disks are $(\mathrm{Aff},\mathcal D^k)$-congruent by
dissection if their respective pieces of this class can be matched by
invertible affine maps.

Richter [@richter02 p. 442] asked:

> What is the largest $k\in\{2,3,\ldots,\infty\}$ such that a square and
> a circular disc are $(\mathrm{Aff},\mathcal D^k)$-congruent by
> dissection?

Hertel and Richter [@hertelrichter03] obtained $k=2$. Richter
[@richter07 Theorem 2] proved the result for all finite integers
$k\ge2$, with a construction depending on $k$, and explicitly
conjectured on p. 425 that no single such dissection has pieces in every
$\mathcal D^k$, in particular $\mathcal D^\infty$.

::: theorem
**Theorem 1**. *A square and a circular disk admit finite dissections
whose pieces all belong to $\mathcal D^\infty$ and are matched by
orientation-preserving affine maps. Thus the answer to the 2002 question
is $k=\infty$, and the 2007 endpoint conjecture is false.*
:::

# An interval exchange with slowly shrinking wandering intervals

We use a specific consequence of Bressaud, Hubert and Maass [@bhm10
Sections 4 and 6, Lemmas 22--23 and Proposition 24]: there exists a
bijection $T:[0,1)\to[0,1)$, increasing affine on each of finitely many
half-open intervals, and a nonempty open interval $I_0$, such that all
$I_n=T^n(I_0)$, $n\in\mathbb Z$, are pairwise disjoint open intervals.
Each interval lies in one affine branch of $T$, which maps it affinely
onto $I_{n+1}$, and $$\log\lambda_n=o(n),\qquad
 \lambda_n=|I_n|/|I_0|,\quad n\to+\infty.
 \tag{1}$$ Here and below continuity of a branch at its endpoints means
its affine extension, not continuity of the entire exchange.

For clarity, the estimate (1) follows directly from their construction.
Choose the $n=2$ instance of the family in their Proposition 24. Its
row-count substitution matrix is $$M=\begin{pmatrix}
 1&0&0&1\\1&2&2&2\\1&3&6&2\\1&2&3&2
 \end{pmatrix},$$ which is primitive because $M^2$ is positive. Its
characteristic polynomial is $x^4-11x^3+21x^2-11x+1$. Dividing by $x^2$
and setting $t=x+x^{-1}$ gives $t^2-11t+19$, with two roots larger than
$2$. There are thus positive eigenvalues $\theta_1>\theta_2>1$, with
$\theta_1$ the Perron eigenvalue and $\theta_2$ its algebraic conjugate:
the quartic has no integral linear factor, and a factorization into
monic integral quadratics would have constants both $1$ or both $-1$;
the former would require two integers with sum $-11$ and product $19$,
and the latter gives opposite cubic and linear coefficients.

The construction of [@bhm10 Section 4] blows up a bi-infinite coded
orbit into the intervals $I_n$. In particular, the length ratio for
$n\ge0$ is $\lambda_n=\exp(-\gamma(x_0\cdots x_{n-1}))$, where
$\gamma(w)$ denotes the sum over the letters of the word $w$ of the
weights from the $\theta_2$ right eigenvector. The affine-branch
construction there gives the entire wandering orbit, including the
endpoint coding cases.

To see the stated subexponential bound, for the associated substitution
$\sigma$ we have $\gamma(\sigma^j(a))=\theta_2^j\gamma(a)$. The lengths
$|\sigma^j(a)|$ are uniformly comparable to $\theta_1^j$ by primitivity.
Given a word of length $N$ in the substitution language, choose the
least $j$ for which all level-$j$ substitution blocks have length
greater than $N$. The word lies across at most two consecutive such
blocks in a sufficiently high substitution word. Decomposing at their
partial ends down to level zero uses only a bounded number of complete
blocks at each level. Its weight is therefore
$O(\sum_{r=0}^j\theta_2^r)=O(N^{\log\theta_2/\log\theta_1})=o(N)$. This
establishes (1). Existence of the affine exchange and the summability
needed to blow up the orbit are the results of [@bhm10].

# A smooth graph with finite affine transport

Richter [@richter07 Lemma 3, pp. 429--431] supplies a smooth seed graph
$f_0$ on a closed interval, with every derivative of order $\ge2$ zero
at its endpoints. Join its two endpoints and four successive internal
marked points by a polygonal chain $L_0$. The five regions between graph
and chord, in order, lie strictly below, below, above, below, and above
the respective chords in their open horizontal ranges. Call the
below-chord disks $M_1,M_2,M_0$ and the above-chord disks $P_1,P_2$. The
lemma supplies orientation-preserving affine matchings $M_1\to P_2$ and
$M_2\to P_1$, and identifies $M_0$ with a circular segment cut off by a
$120^\circ$ arc, also by an orientation-preserving affine map. The
strict signs follow from the actual graph construction in that lemma.
Rescale this seed and its chain by a positive affine map to the closure
of $I_0$.

For $n\ge0$ let $A_n$ be the increasing affine extension of
$T^n|_{I_0}$. Its slope is $\lambda_n$, and $A_0$ is the identity. Fix
$c=1/2$ and put $$E_n(y)=
 \begin{cases}
 c^n\lambda_n^{-2} f_0''(A_n^{-1}y),&y\in I_n,\\
 0,&y\notin I_n .
 \end{cases}$$ The endpoint flatness of the second and higher
derivatives means that $E_n$ is globally $C^\infty$. For every fixed
nonnegative integer $r$, $$\|E_n^{(r)}\|_\infty\le
 c^n\lambda_n^{-r-2}\|f_0^{(r+2)}\|_\infty .$$ By (1) this is summable
in $n$ for every $r$. It follows by uniform convergence of all the
derivative series that $E=\sum_{n\ge0}E_n$ is globally $C^\infty$,
including at all accumulation points of the wandering intervals. Take a
twice antiderivative $F$ of $E$, with its two additive affine constants
chosen so that $F=f_0$ on $\overline{I_0}$.

Let $s_J>0$ denote the slope of $T$ on any branch $J$. Whenever
$Tx\notin I_0$, away from branch endpoints, $$s_J^2 F''(Tx)=c F''(x).
 \tag{2}$$ Indeed, on $I_n$, $n\ge0$, this follows from
$A_{n+1}=T|_{I_n}\circ A_n$ and the definition of $E_n$. Off their union
both sides vanish, by bijectivity and the bi-infinite interval orbit.
Also $F''=0$ on $I_{-1}$.

Now define $G$ to be $L_0$ on $\overline{I_0}$ and $F$ elsewhere; this
is a continuous piecewise smooth graph. Subdivide the finitely many
branches at the preimages of the six seed endpoints and chord vertices.
Their closed extensions give intervals $J$ with pairwise disjoint
interiors; the respective affine image intervals $J'=T_J(J)$ also tile
$[0,1]$ with pairwise disjoint interiors. Set $$d_J(x)=G(T_Jx)-cF(x).$$
This is affine on $J$. If the image interval lies outside $I_0$, use (2)
to see its second derivative vanishes. Otherwise the image lies in one
chord and $F''$ vanishes on the preimage in $I_{-1}$. Continuity on each
closed extension gives endpoint equality. Consequently
$$\Phi_J(x,y)=(T_J x,cy+d_J(x))
 \tag{3}$$ is an orientation-preserving affine map, of determinant
$cs_J>0$, transporting the portion of the graph of $F$ over $J$
precisely to that of $G$ over $J'$.

# An actual finite dissection gadget

Choose $M$ large enough that $|F|,|G|<M/4$ on $[0,1]$ and
$(1-c)M>\max_J\|d_J\|_\infty$. Put $W=[0,1]\times[-M,M]$. Denote its
portion below $F$, split into vertical pieces over $J$, by $A_J$, and
its portion above $\max(F,G)$ by $U$. These are all closed topological
disks of positive thickness between continuous graphs. Their upper or
lower graph boundaries are finite unions of smooth regular arcs, since
the only switches occur among the finite seed chord endpoints. The five
regions from the seed have the same boundaries as before.

The source $W$ is partitioned into $A_J$ for all $J$, $U$, and the three
$M_i$, which fill the regions $F<y<G$. The target $W$, on the other
hand, is partitioned into its portion below $G$, $U$, and the two $P_i$,
which fill the regions $G<y<F$. By (3), the below-$G$ portion over $J'$
contains exactly $\Phi_J(A_J)$ above the affine lower graph
$$q_J(T_J x)=-cM+d_J(x).$$ Indeed $q_J>-M$ by the choice of $M$, and
$G(T_J x)-q_J(T_J x)=c(F(x)+M)>0$. The remainder over $J'$ is a
positive-height trapezoid $Q_J$ between $y=-M$ and $q_J$. Thus the
target $W$ consists exactly of $\Phi_J(A_J)$, all $Q_J$, $U$ and both
$P_i$, with disjoint interiors.

Enlarge the source $W$ to the rectangle
$W_{\rm ext}=[0,1]\times[-M,M+1]$, placing one reserve rectangle above
it. Triangulate each $Q_J$ into two triangles and the reserve rectangle
into the same total number of triangles (start with two, and repeatedly
split one). Match these triangles by orientation-preserving affine maps,
$A_J$ by $\Phi_J$, $U$ by the identity, and $M_1,M_2$ by the seed's
affine matchings to the $P_i$. This uses all source pieces except $M_0$,
which maps to a separate $120^\circ$ circular segment.

We have therefore constructed an actual dissection of one rectangle into
another rectangle and a circular segment, all pieces being members of
$\mathcal D^\infty$. There is no cancellation in a scissors monoid: the
additional source rectangle supplies every polygonal filler explicitly.
The infinitely many curvature bumps lie in a single globally smooth
graph, so the number of pieces is finite.

# Assembling the disk

In the desired circular disk inscribe an equilateral triangle $D$. The
disk is the union of $D$ and three circular segments cut off by
$120^\circ$ arcs, with disjoint interiors. Place three disjoint small
rectangles $W_i$ strictly inside $D$, each independently an
orientation-preserving affine image of $W$.

Partition the source square into four vertical rectangles. In each of
the first three insert an affine image of the entire source gadget
$W_{\rm ext}$, and use its finite piece matching to fill $W_i$ and the
corresponding circular segment. The remaining polygonal portion of $D$
is triangulated by extending the horizontal and vertical sides of the
$W_i$ into a finite grid, intersecting the grid cells with $D$,
excluding cells inside the rectangles, and triangulating the resulting
positive-area convex cells. The closures cover precisely the remainder,
allowing shared boundaries. Triangulate the fourth source rectangle into
the same number of nondegenerate triangles and match them by
orientation-preserving affine maps.

Every source and target piece is a closed Jordan disk bounded by
finitely many smooth regular graph or straight arcs. All interiors are
disjoint, and the unions are exactly the square and the circular disk.
This proves the theorem. $\square$

# Scope

The proof uses Richter's earlier smooth seed and the wandering affine
interval transformation theorem of Bressaud--Hubert--Maass. The new
geometric construction transports curvature with an exponentially
decaying vertical factor along intervals whose lengths shrink only
subexponentially; this permits all derivative orders simultaneously. A
targeted literature search found no matching $C^\infty$ endpoint result.
We make no claim about achieving Richter's finite-order piece counts,
about arbitrary pairs of smooth disks, or about dissections using
isometries rather than affine maps.
