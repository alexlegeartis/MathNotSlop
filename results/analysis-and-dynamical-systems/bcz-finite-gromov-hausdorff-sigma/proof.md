# The question

Banakh, Cauty and Zarichnyi (Banakh, Cauty, and Zarichnyi 2007, Question 1063) ask:

> *Is the subspace of the Gromov-Hausdorff hyperspace consisting of all finite metric spaces homeomorphic to $\sigma$?*

Denote this subspace by $\mathcal F$. We use the finite-support Hilbert model for $\sigma$: the linear span $\ell_2^f$ of the standard orthonormal basis of real $\ell_2$, with its norm topology.



**Theorem 1**. *$\mathcal F$ is homeomorphic to $\ell_2^f$.*



We apply Mogilski’s recognition theorem (Mogilski 1984), in the form of (Koshino 2016, Thm. 2.2): a strongly countable-dimensional, $\sigma$-compact separable metric absolute retract is homeomorphic to $\ell_2^f$ if it is strongly universal for finite-dimensional compacta and its finite-dimensional compact subsets are strong $Z$-sets.

# Local contractions

For fixed $n,m$, labeled $n$-point distance arrays of diameter at most $m$ and minimum separation at least $1/m$ form a compact subset of $\mathbb R^{\binom n2}$. Its permutation quotient is homeomorphic to its image in $\mathcal F$: matching vertices bounds the GH distance by half the maximum discrepancy. The quotient is finite-dimensional, since the finite list of coefficients, in $Z,T$, of $$\prod_{\pi\in S_n}\bigl(Z-\langle\pi v,T\rangle\bigr)$$ separates the orbits of arrays $v$ by unique factorization. The resulting compacta together with the point space exhaust $\mathcal F$. Scaling distances to zero contracts $\mathcal F$ to the point space.

Recall that twice $d_{\mathrm{GH}}$ is the infimum of distortions of correspondences (relations projecting onto both spaces). Fix $A\in\mathcal F$ with at least two points. Choose $\varepsilon>0$ with $5\varepsilon$ smaller than its minimum separation and than every positive distortion of a permutation of $A$. For $Y\in B(A,\varepsilon)$ a correspondence of distortion $<2\varepsilon$ defines a surjection $\pi_Y:Y\to A$. Two choices, compared at the same points of $Y$, determine a self-correspondence of $A$ of distortion $<4\varepsilon$. It identifies no two points in either direction, hence is the graph of a permutation, necessarily an isometry. Thus $p_Y=\pi_Y^*d_A$ is canonical. The metrics $$(1-u)d_Y+up_Y,\qquad 0\le u\le1,$$ with zero distances quotiented out, contract the ball inside itself by the same correspondence. For nearby $Y,W$ a correspondence $R$ of distortion $<\varepsilon$ induces a self-correspondence of $A$ of distortion $<4\varepsilon+\operatorname{dis}R$. Hence the two labels agree along $R$ up to an isometry, and $p_Y,p_W$ agree there exactly. This proves continuity in $Y$; joint continuity in $u$ follows from the uniform diameter bound. Balls around the point space contract by scaling. Haver’s theorem (Haver 1973) now gives the absolute neighborhood retract property, and a contractible metric absolute neighborhood retract is an absolute retract.

# A finite factor that can be recognized

For compact $C\subset\mathcal F$ and $r>0$, write $P_C(r)$ for the supremum of the cardinalities of $r$-separated sets in members of $C$. This is finite: take a finite cover by GH balls of radius $r/8$ with finite centers; each such separated set maps injectively to a center along a sufficiently good correspondence.

Let $K$ be a finite-dimensional compact metric space and embed it in $[0,1]^d$. Write $s_j=2^{-j}$ for $j\ge1$. Choose increasing integers $n_j\ge3$ with $n_j>P_C(s_j/4)$ and $\binom{n_1}2\ge d+1$. Construct a metric $D_j(a)$ on $n_j$ points for each $a\in K$. Give one edge length $1$; on $d$ other edges encode separate coordinates by increasing affine maps into pairwise disjoint compact subintervals of $(1,1.4)$. Give the remaining edges length $1.49$. All triangle inequalities are strict. Even up to similarity the multiset of lengths determines $a$: normalize by the minimum length and read the distinguished intervals.

For $0<t\le1/2$ let $h_j(t)$ be the piecewise-linear hat which equals $1$ at $s_j$ and $0$ at the other nodes. At most two hats are positive and they sum to one. With sums of coordinate distances, define $$T(Y,a,t)=Y\times\prod_{j:\,h_j(t)>0}s_jh_j(t)D_j(a),\qquad
 T(Y,a,0)=Y .$$ This construction is continuous: product correspondences add distortions; at a node the zero-size factor collapses. At zero, projection bounds $2d_{\mathrm{GH}}(T,Y)$ by the sum of factor diameters, at most $3t$ since active $s_j\le2t$. For $t>0$ at least one active $j$ has $h_j(t)\ge1/2$, giving $n_j$ points at separation $\ge s_j/2$ in its fiber.

# The recognition conditions

Given an open cover, choose a continuous positive function $t(Y)\le1/2$ such that $B(Y,3t(Y))$ lies in a cover member. For example take a tenth of $\sup_U\min(1,d(Y,\mathcal F\setminus U))$, using infinite distance to the empty set. To avoid a compact set $C$, use the construction above with one-point parameter space. If $T(Y_i,*,t(Y_i))$ converged to $c\in C$, pass to a subsequence on which $t(Y_i)$ has a limit. A zero limit would give $Y_i\to c$ and $t(c)>0$. For a positive limit some significant index $j$ repeats; then $c$ contains $n_j$ points at separation $\ge s_j/4$, a contradiction. This constructs a cover-close approximation to the identity whose image closure misses $C$: every compact set is a strong $Z$-set.

Finally let $f:K\to\mathcal F$ be continuous and injective on a closed set $B\subset K$. Use $C=f(K)$, and choose a continuous $t:K\to[0,1/2]$ bounded by the cover allowance at $f(a)$ and vanishing exactly on $B$. Set $g(a)=T(f(a),a,t(a))$. The map is cover-close to $f$ and equals it on $B$.

In any finite metric join distinct points $x,y$ by an edge when there is no third point $z$ with $d(x,y)=d(x,z)+d(z,y)$. For a sum product this graph is the Cartesian product of the graphs of the factors: two changed coordinates give an intermediate point, and one changed coordinate forces any intermediate to fix all others. A clique containing an edge lies in a single factor fiber, since a third vertex adjacent to both ends must vary in that same coordinate. Thus each strict-metric marker fiber is a maximal clique.

Suppose $g(a)$ is isometric to $g(b)$ with $a\notin B$. A significant marker fiber at $a$ maps to a maximal clique at $b$. Its $n_j$ separated vertices cannot fit in a base fiber $f(b)$ by the packing bound. Its image therefore fills a marker fiber, whose size identifies $j$ and whose normalized lengths identify $a=b$. On $B$ injectivity was given. Compactness makes $g$ an embedding; its compact image is a strong $Z$-set. This verifies relative strong universality and completes the proof.

# Related Work

Ishiki (Ishiki 2026) treats all compact metric spaces (Question 1062); this ambient homeomorphism does not identify which points correspond to finite spaces. Neither statement here asserts a homeomorphism of pairs. Fixed-cardinality local models and dimension results are surveyed in (Ishiki 2026). The hyperspace of finite subsets of one fixed ambient space, discussed in (Koshino 2016), is a different object.

# AI Usage

OpenAI Dot developed the local distance interpolation, the scaled marker construction, and the proof using Mogilski’s theorem, and drafted the note.

# AI Reviewers

An independent OpenAI Dot review checked the source question, the recognition and retract theorems, label invariance and continuity, recovery of the marker clique, and the strong $Z$ argument. No human or proof-assistant verification is claimed.





Banakh, Taras, Robert Cauty, and Michael Zarichnyi. 2007. “Open Problems in Infinite-Dimensional Topology.” In *Open Problems in Topology II*, edited by Elliott Pearl, 601–24. Elsevier. <https://doi.org/10.1016/B978-044452208-5/50056-9>.





Haver, William E. 1973. “Locally Contractible Spaces That Are Absolute Neighborhood Retracts.” *Proceedings of the American Mathematical Society* 40: 280–84. <https://doi.org/10.1090/S0002-9939-1973-0331311-X>.





Ishiki, Yoshito. 2026. “The Topology of Gromov–Hausdorff Space.” <https://arxiv.org/abs/2609.09639>.





Koshino, Katsuhisa. 2016. “Topological Structures of Hyperspaces of Compact/Finite Sets.” *RIMS Kôkyûroku* 1987: 55–66. <https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1987-09.pdf>.





Mogilski, J. 1984. “Characterizing the Topology of Infinite-Dimensional $\sigma$-Compact Manifolds.” *Proceedings of the American Mathematical Society* 92: 111–18.




