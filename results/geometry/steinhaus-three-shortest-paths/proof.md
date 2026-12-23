# Original question

Croft, Falconer, and Guy consider sufficiently smooth convex surfaces and ask, following Steinhaus (Croft, Falconer, and Guy 1991, A35(iii), p. 44):

> “Is there always some $x$ on $C$ with three such paths?” *[*Unsolved Problems in Geometry*](https://doi.org/10.1007/978-1-4612-0963-8), A35(iii), p. 44 (1991)*

Here the paths run from $x$ to an intrinsically farthest point. Zamfirescu (Zamfirescu 1995, 3514) explicitly interprets the question as asking for an $x$ admitting such a farthest point, not requiring that it be unique, and gives generic results. Vîlcu (Vîlcu 2000, Proposition 1) disproves the unrestricted nonsmooth extension and explicitly leaves the smooth case open on p. 269. Steinhaus’s [1959 Problem 291](https://doi.org/10.4064/cm-7-1-107-111) (printed p. 110) concerns the different symmetric unique-farthest-map characterization (A35(ii)), not the question here.



**Theorem 1**. *Let $S$ be the smooth boundary of a compact convex body with nonempty interior in $\mathbb R^3$. There exist $x,y\in S$ such that $y$ is intrinsically farthest from $x$ and at least three distinct minimizing geodesics join them.*



# Farthest directions form pairs

Suppose no farthest pair has three minimizing geodesics. At a farthest point $y$ from $x$, the initial unit directions at $y$ of minimizing paths toward $x$ cannot lie in an open semicircle, by first variation: otherwise one could move $y$ away from all of them and increase the distance. Thus each farthest pair has exactly two minimizing segments, with opposite tangent directions at $y$.

These pairs are noncollapsing in limits. If $x_j\to x$ and $y_j$ is farthest from $x_j$, pass to a subsequence so that $y_j\to y$. The farthest-distance function is $1$-Lipschitz, so $y$ is farthest from $x$. The two geodesics have subsequential limits by compactness of the unit tangent bundle and continuity of geodesic flow over their convergent lengths. They remain distinct because their terminal directions are opposite. Their initial directions therefore converge to the full unordered pair for $x,y$.

At a fixed $x$, two distinct farthest points yield four distinct initial directions, with the two pairs not alternating around the unit tangent circle. A minimizing segment has a unique prefix to each interior point: a different shortest prefix followed by its tail would be a minimizing broken geodesic, hence smooth with the same tangent and therefore the same path. Thus the four arcs have disjoint interiors. The two paths to one farthest point form a Jordan curve on the sphere, and both paths to the other farthest point start on the same side, giving nonalternation.

# Local orders and their signs

We use the cut-locus arcs of Zamfirescu (Zamfirescu 1997, Lemma 1 and Theorem 2). If $x$ has more than one farthest point, all of them lie on the arc $J_{ab}$ between two farthest points $a,b$. Each interior point of $J_{ab}$ can be reached by two minimizing paths whose directions lie one in each of two closed angular arcs on the tangent circle. With the four endpoint directions in cyclic order $a_1,a_2,b_2,b_1$, the arcs in the proof of Lemma 1 connect $a_1$ to $b_1$ and $a_2$ to $b_2$, respectively, with disjoint interiors. The endpoints are all distinct, so the arcs are disjoint including endpoints. Under the assumed two-path bound, every farthest pair has exactly one direction in each arc. If there is a single farthest point, use two singleton arcs.

Join one point from each complementary gap by a chord of the unit circle. Its line strictly separates the two closed arcs. Hence a normal $w\in T_xS$ can be chosen so that $$\langle w,u-v\rangle>0$$ for every farthest pair ordered with $u$ in the first block and $v$ in the second. Extend $w$ as a continuous local field. For nearby base points all farthest pairs still meet both of two slightly enlarged, disjoint blocks in a local tangent trivialization, and the same strict inequality persists for their ordered differences. Otherwise a sequence of violating pairs would have a noncollapsed limit pair at $x$. Thus each such neighborhood carries a test field inducing an order on all its pairs.

Any two orders induced by disjoint blocks at the same point differ at most by simultaneously reversing all pairs. Indeed, restrict attention to any two distinct pairs. For the four nonalternating endpoints, switching just one pair makes the two first endpoints alternate with the two second endpoints, which cannot be separated into disjoint angular blocks. This gives the stated uniqueness, including trivially when there is only one pair.

The comparison signs of the local test fields are locally constant on overlaps. If a sequence approaching an overlap point had the wrong sign, choose one ordered farthest pair at each point of the sequence and take a noncollapsed limit. Both test fields are nonzero on the limiting ordered difference, so their signs must agree with their signs along the sequence, a contradiction. The comparison signs obey the overlap cocycle since they describe the two orders of the same family. They define a two-sheeted covering of $S$. Since $S$ is homeomorphic to $S^2$, the cover is trivial. Choose one sheet and adjust the signs of the local fields accordingly.

A partition of unity now combines the adjusted test fields into a continuous tangent field which pairs positively, at every $x$, with any of its coherently ordered differences $u-v$. Hence the field is nowhere zero. This contradicts the hairy-ball theorem and proves the result.

# Two paths can still occur

Our theorem asserts existence of a pair with at least three paths, not that every smooth farthest pair has three. Vîlcu explicitly leaves the smooth case open on p. 269 and later uses a broader three-segment sentence on p. 271 in a locally flat tetrahedron argument. The broader sentence does not apply to all smooth farthest pairs. Here is a smooth control.

Make a surface of revolution parametrized by meridian arclength $s\in[0,\pi]$, with radius $r=\sin s(1+\sin^2s/12)$ and height derivative $$z'(s)=-\sin s\sqrt{\tfrac12+\tfrac{7}{16}\sin^2s+\tfrac{1}{16}\sin^4s}.$$ Then $r'^2+z'^2=1$, $r''<0$ in the interior, and $d^2r/dz^2=r''/(z')^4<0$. At each pole $r$ is odd with unit first derivative in distance from the pole, while $z$ is analytic and even; this gives smooth convex poles and a smooth convex body. The metric $ds^2+r^2d\varphi^2$ dominates the unit round metric with the same polar coordinates, strictly for angular motion off the poles. For opposite equatorial points the distance is therefore $\pi$, attained by the two meridians via the poles. No other minimizing path attains equality in the metric comparison. Every target is at most $\pi$ from either equatorial point by a path via the nearer pole. Thus these are farthest points with exactly two paths.

# AI Usage

OpenAI Dot developed the noncollapsing direction-pair argument, the ordering double cover, and the tangent-field obstruction. The proof uses Zamfirescu’s published cut-locus theorem, not a computational or formal certificate.

# AI Reviewers

An independent OpenAI reviewer checked the source scope, two-block description, noncollapse, overlap signs, and tangent-field contradiction.





Croft, Hallard T., Kenneth J. Falconer, and Richard K. Guy. 1991. *Unsolved Problems in Geometry*. Springer. <https://doi.org/10.1007/978-1-4612-0963-8>.





Vîlcu, Costin. 2000. “On Two Conjectures of Steinhaus.” *Geometriae Dedicata* 79: 267–75. <https://doi.org/10.1023/A:1005265910153>.





Zamfirescu, Tudor. 1995. “Points Joined by Three Shortest Paths on Convex Surfaces.” *Proceedings of the American Mathematical Society* 123 (11): 3513–18. <https://doi.org/10.2307/2161100>.





———. 1997. “Farthest Points on Convex Surfaces.” *Mathematische Zeitschrift* 226: 623–30. <https://doi.org/10.1007/PL00004360>.




