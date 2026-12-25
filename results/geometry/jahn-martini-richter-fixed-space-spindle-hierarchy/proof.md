# The historical question

The ball hull $\operatorname{bh}_C(F)$ is the intersection of unit-ball translates containing $F$, or the entire space if none exists. A set is $k$-spindle convex if it contains the ball hull of every subset of at most $k$ points, and $*$-spindle convex if the same holds for all finite subsets. On p. 313 of (Jahn, Martini, and Richter 2017) the authors ask specifically about a finite level in an arbitrary fixed norm. This is separate from the consecutive-level question, previously answered by a rational polytope and full-dimensional simplex in varying dimension in SLOP. We give one norm for all levels, with lower-dimensional witnesses permitted by the original definitions.

# One norm

Write $D$ for the closed Euclidean unit disk and use coordinates $(x,y)\in\mathbb R^2\times\mathbb R^2$. For each $k\ge2$, choose $k+1$ unit vectors $u_{k,l}$ with $0$ in the interior of their convex hull and with all representatives and antipodes distinct from each other, from $A=\{\pm e_1,\pm e_2\}$, and from previous groups. This can be done recursively by small angular perturbations of a regular $(k+1)$-gon, avoiding finitely many angles. Put $$P_k=\{\pm u_{k,l}:1\le l\le k+1\},\qquad
 B_k=\operatorname{conv}(A\cup P_k).$$ Then $\tfrac12D\subset B_k\subset D$, and by strict convexity $B_k\cap\partial D=A\cup P_k$. Let $\sigma_k>0$ be the minimum distance between distinct points of $P_k$, $\delta_k=\min(1/4,\sigma_k^2/32)$, and $$K_{k,l}=B_k\cap\{x:|u_{k,l}\cdot x|\le1-\delta_k\}.$$ Each fiber contains $\tfrac12D$. The excluded cap pairs $B_k\setminus K_{k,l}$ are disjoint over $l$: a point $x\in D$ with $s\cdot x>1-\delta_k$ for $s\in P_k$ lies at distance less than $\sqrt{2\delta_k}\le\sigma_k/4$ from $s$.

Enumerate the pairs $(k,l)$ by positive integers $j$. Assign to each an open arc $I_j=\{e^{i\theta}:2^{-j}<\theta<1.5\cdot2^{-j}\}$ on the $y$-circle and its antipode. All arcs are disjoint and their endpoints do not lie in any other arc. Let $W_0$ be the closed complement of their union on the circle. Define $K(w)=K_{k,l}$ on its designated pair of arcs and $K(w)=D$ for $w\in W_0$. Let $$C=\operatorname{conv}\{(x,w):w\in\partial D,\ x\in K(w)\}.$$ The generating graph is compact: within an open arc its fiber is constant, and at a complementary point the full disk is allowed. It is centrally symmetric, and $C$ contains $\tfrac12D\times D$ since every fiber contains $\tfrac12D$. Hence $C$ is a symmetric full-dimensional norm unit ball, with both coordinate projections equal to $D$.

At boundary $y=w\in\partial D$, the fiber of $C$ is exactly $K(w)$, because strict convexity of $D$ forces every positively weighted $y$ coordinate in a convex representation to equal $w$. Dually, at $p\in\partial D$ the $y$-fiber is $\operatorname{conv}W_p$, where $W_p=\{w:p\in K(w)\}$. This set is compact and contains $W_0$. Writing $H=\operatorname{conv}W_0$, the default fibers imply $D\times H\subset C$ and $0\in H$.

# Circular caps

For each special arc $I$, let its unit midpoint be $m_I$, its angular half-length $\alpha_I<\pi/2$, and define $L_I=\{y:m_I\cdot y\le\cos\alpha_I\}$. Then $$H=D\cap\bigcap_I L_I.$$ The forward inclusion is immediate. Otherwise take $y\in D\setminus H$ and a unit separating direction $v$ with $v\cdot y>a=h_H(v)\ge0$ (symmetry). The nonempty open circular cap $v\cdot w>a$ is connected and disjoint from $W_0$, hence lies in one special arc $I$. On the line $v\cdot w=v\cdot y$, the point $y$ is a convex combination of the two circular endpoints (or the sole endpoint at level one); both lie in $I$. Thus $m_I\cdot y>\cos\alpha_I$. This establishes the identity for infinitely many arcs.

# Strictness at every level

Fix $k$ and put $S_k=B_k\times\{0\}$. For any $F\subset S_k$ with at most $k$ points, disjointness of the $k+1$ cap pairs implies that one fiber $K_{k,l}$ contains all their $x$ coordinates. Choose $w\in I_j$ indexed by $(k,l)$. Both translates $C\pm(0,w)$ contain $F$; their projected $y$-disks intersect only at zero, and their intersection is exactly $K_{k,l}\times\{0\}$ by the exposed-fiber identity. Hence $\operatorname{bh}_C(F)\subset S_k$.

Conversely, take $F_k=\{(u_{k,l},0):1\le l\le k+1\}$. For any covering translate $C+(c,d)$ its $x$ projection gives $\|u_{k,l}-c\|^2\le1$, or $\|c\|^2\le2u_{k,l}\cdot c$. Averaging with convex coefficients representing zero yields $c=0$. Thus $-d\in\operatorname{conv}W_p$ for every representative $p=u_{k,l}$. Every special arc excludes some such representative: on a matching group arc this follows from its cap, and on every other group arc from $B_{k'}\cap\partial D=A\cup P_{k'}$. For this representative $W_p\subset L_I$, so $-d\in L_I$ for every arc $I$. Also $-d\in D$. The circular-cap identity gives $-d\in H$. As $D\times H\subset C$, every covering translate contains $D\times\{0\}$. In fact the ball hull is exactly this disk, since $C\pm(0,w)$ for any $w\in W_0$ intersect in it. The disk is larger than the finite polygon $B_k$. Therefore $S_k$ is not $(k+1)$-spindle convex, hence not $*$-spindle convex.

One and the same $C$ works for all $k$. No claim is made for optimal dimension, strict convexity or full-dimensional witnesses; the previous varying-dimension consecutive-level example addresses a different strengthening.

# AI Usage

OpenAI Dot selected and screened the historical question and developed the countably many arc fibers and circular-cap argument.

# AI Reviewers

The root independently checked the original definition, compact graph and exposed fibers, disjoint cap pairs, separating circular chord identity and all-level covering-center argument. No human peer review or formal verification is claimed.

<div id="refs" class="references csl-bib-body hanging-indent" entry-spacing="0">

<div id="ref-jmr" class="csl-entry">

Jahn, Thomas, Horst Martini, and Christian Richter. 2017. “Ball Convex Bodies in Minkowski Spaces.” *Pacific Journal of Mathematics* 289: 287–316. <https://doi.org/10.2140/pjm.2017.289.287>.

</div>

</div>
