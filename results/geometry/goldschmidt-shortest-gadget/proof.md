# The question

Adhikari and Pitman proved that the shortest single planar arc of width one has length $2.27829\ldots$. They also record a conjecture suggested by David Goldschmidt: if the wire may be cut and rejoined into a connected union of arcs,

> “what is the shortest length from which you can make a gadget of width 1?” *Adhikari and Pitman, [Berkeley Technical Report No. 113](https://digicoll.lib.berkeley.edu/record/85594/files/113.pdf#page=25), PDF p. 25 (September 1987)*

The proposed gadget was the equilateral three-arm tree. The report became the authors’ 1989 Monthly article (Adhikari and Pitman 1987, 1989); Croft, Falconer, and Guy restated the question in maximum-width form (Croft, Falconer, and Guy 1991, A28, p. 38).

For a bounded set $E\subset\mathbb R^2$, put $w_E(u)=\sup_{x\in E}u\cdot x-\inf_{x\in E}u\cdot x$ for each unit direction $u$, and $w(E)=\min_u w_E(u)$. Length is one-dimensional Hausdorff measure, so the bound also holds when repeated pieces of wire are counted with multiplicity.



**Theorem 1**. *If $E$ is a nonempty connected planar set of finite length $L=\mathcal H^1(E)$, then $w(E)\le L/2$. If $L>0$, equality holds exactly when the closure of $E$ is an equilateral three-arm tree. In particular the shortest compact connected gadget of width one has length $2$ and is unique up to isometry.*



# Two of three paths

Let $T$ be a finite straight-edged tree and $L_T$ its total edge length. Rotate an ordered triple $u_1,u_2,u_3$ of unit vectors at successive angles $120^\circ$. For each $i$, choose the path $P_i$ directed from a minimizing vertex to a maximizing vertex for projection onto $u_i$. Call two paths opposed if they share an edge and run in opposite directions on their common path.

If $P_i,P_j$ are not opposed, every edge charges at most its length to $w_T(u_i)+w_T(u_j)$. An edge traversed once contributes its projection along $u_i$ or $u_j$. A shared edge, traversed in the same direction, contributes its projection along $u_i+u_j=-u_k$, also a unit vector. Unused edges contribute nothing. Thus $$w_T(u_i)+w_T(u_j)\le L_T.
\tag{1}$$

Suppose for contradiction that all permissible triples at every rotation are pairwise opposed. Three pairwise intersecting paths in a tree share a vertex: choose a vertex in each pair intersection, and the junction of the three connecting arcs lies on all three original paths. The triple intersection cannot contain an edge, because three directions of traversal along one edge cannot be pairwise opposite. Thus the paths have exactly one common vertex $z$. Each pair shares one branch at $z$, and these three branches are distinct. Indeed a pair sharing two branches would force a common edge when the third path meets either of its members in an edge. Assign the triple a sign by whether $P_1$ runs toward or away from $z$ on its branch shared with $P_2$.

Changing a single endpoint of one path cannot change this sign, provided both triples remain pairwise opposed. To see this, hold the other two paths $Q,R$ fixed. Their intersection $I$ is a nontrivial path. The moving path must join the two distinct arms of $Q,R$ outside $I$ at their common vertex $z$, which is an endpoint of $I$. Its unchanged endpoint therefore determines $z$: the unique path from that endpoint to $I$ first meets $I$ at $z$. At the resulting fixed $z$, the sign is determined by the unchanged arms and their orientations. For example, if $P_1$ moves, its shared arm with $P_2$ is the arm of $P_2$ outside $P_2\cap P_3$, and its orientation is opposite to $P_2$’s. If $P_2$ moves, use the fixed analogous arm of $P_1$. If $P_3$ moves, both paths defining the sign are fixed.

There are only finitely many angles at which distinct vertex positions can tie in one of the projected orders. If any positions coincide, choose one representative vertex per position throughout. Rotate from a generic angle by a half-turn. At each exceptional angle both limiting sets of endpoint choices are permissible. They can be exchanged one endpoint at a time, even at simultaneous ties, so the sign cannot change. But at the end all directions are reversed, so all three paths reverse, their common vertex is unchanged, and the sign flips. This contradiction proves that some rotation has a nonopposed pair. By (1), $w(T)\le L_T/2$.

# Passage to connected sets

A connected set of finite $\mathcal H^1$ is bounded, since projecting the set onto a line through any two of its points fills the interval between them. Its closure is connected, has the same widths, and has the same length (Paolini and Stepanov 2013, Lemma 2.6), so we may assume that $E$ is compact. A finite $\epsilon$-net $F\subset E$ has a Euclidean Steiner tree $T$ of total length at most $L$, since $E$ itself is a connected competitor for the finite terminal set (Pluda and Pozzetta 2023, sec. 1). For every unit $u$, $w_E(u)\le w_F(u)+2\epsilon\le w_T(u)+2\epsilon$. Apply (1) and let $\epsilon$ tend to zero. The equilateral triangle of circumradius $r$ has minimum width $3r/2$, its altitude, and is the convex hull of a three-arm tree of length $3r$. This gives attainment.

# Equality

Assume $E$ is compact and $w(E)=L/2>0$. For the Steiner trees on $1/n$-nets, choose the nonopposed pairs furnished above. Write $u_n,v_n$ for their directions and $L_n$ for the tree length. Their width sum is at most $L_n$ and at least $L-4/n$; therefore $L_n\to L$, both selected widths tend to $L/2$, and the deficit $\delta_n=L_n-w_T(u_n)-w_T(v_n)$ tends to zero.

The two paths decompose into a shared portion and four exclusive portions before and after the shared portion. If disjoint, split them at the endpoints of their unique connecting path, whose length is at most $\delta_n$, and take the shared length to be zero. Every unused edge contributes its length to $\delta_n$, so the whole tree is within $\delta_n$ of the two paths. On each used edge with length $\ell$ and oriented vector $d$, its deficit is $\ell-a\cdot d$ for a unit vector $a=u_n,v_n$ or $u_n+v_n$, fixed on each portion. The identity $$|d-\ell a|^2=2\ell(\ell-a\cdot d)$$ and Cauchy–Schwarz show that replacing each portion by a straight segment in the prescribed direction, beginning at its original start and parametrized by the same arclength, incurs uniform error at most $\sqrt{2L_n\delta_n}$. Pass to a subsequence of the directions, endpoints and lengths, which are uniformly bounded. The trees converge in Hausdorff distance to a union $Q$ of five segments: a central one of length $c$ in direction $e=u+v$, initial arms in directions $-u,-v$, and terminal arms in directions $u,v$. The five lengths sum to $L$; zero lengths are allowed. The nets imply $E\subset Q$, and the selected widths of $Q$ are $L/2$ and are realized by the corresponding whole paths.

Set $e=(1,0)$, $u=(1/2,\sqrt3/2)$, $v=(1/2,-\sqrt3/2)$, and let the central segment run from $0$ to $ce$. Each path has total exclusive length $a=(L-c)/2$, by its attained width. Write $p,q$ for the lengths of its initial arms, so the final arms have lengths $a-p,a-q$. The horizontal width is $c+(a+|p-q|)/2$. Since all widths are at least $L/2=a+c/2$, we have $c\ge a-|p-q|$. If $c=0$ then $|p-q|=a>0$, but the vertical width in either of those two configurations is $\sqrt3 a/2<a$. Thus $c>0$.

The minimum width in direction $u$ cannot be realized by two unique supporting vertices: locally the width would be the positive projection of a fixed chord, whose angular second derivative is strictly negative. The $u$-path realizes the supports. The only possible distinct tie at the low support comes from the terminal end of the $v$-path, while at the high support it comes from the initial end of the $v$-path. Projecting these two endpoints gives, respectively, $$a-q=c+2p\quad\text{or}\quad q=c+2(a-p).$$ Interchanging $u,v$ gives $a-p=c+2q$ or $p=c+2(a-q)$. One first choice and one second choice are incompatible; for example they would give $p=3c+4p$. If both first choices hold, $p=q=(a-c)/3$. If both second choices hold, reverse the central segment and interchange the initial and final lengths to reduce to the first case. Now $c\le a$, and the horizontal bound gives $c\ge a$. Thus $c=a$, and $p=q=0$ after reversal if needed. The limit $Q$ is an equilateral three-arm tree. In each outward arm direction, the tip is the unique maximizer and the width is $L/2$. A compact subset $E\subset Q$ with the same minimum width must contain all three tips. By connectedness it contains each path joining them, so $E=Q$.

# Scope

This resolves the deterministic shortest connected gadget, not the separate stochastic optimization of crossing probability at subcritical length, and not the higher-dimensional arc problem. Our argument uses classical Steiner approximation, not the single-arc caliper proof. Targeted searches did not locate an intervening exact answer to the gadget question; we make no absolute priority claim.

# AI Usage

OpenAI Dot developed the rotating projection and tree-path argument, the passage to connected sets, and the vanishing-deficit equality proof, and drafted this note.

# AI Reviewers

A separate OpenAI review checked the exact primary question, the opposite-path and simultaneous-tie arguments, the finite-terminal and closure steps, the limiting five-segment configuration, and the equality equations.





Adhikari, Ani, and Jim Pitman. 1987. “The Shortest Planar Arc of Width 1.” 113. Department of Statistics, University of California, Berkeley. <https://digicoll.lib.berkeley.edu/record/85594/files/113.pdf>.





———. 1989. “The Shortest Planar Arc of Width 1.” *American Mathematical Monthly* 96 (4): 309–27. <https://doi.org/10.1080/00029890.1989.11972188>.





Croft, Hallard T., Kenneth J. Falconer, and Richard K. Guy. 1991. *Unsolved Problems in Geometry*. New York: Springer. <https://doi.org/10.1007/978-1-4612-0963-8>.





Paolini, Emanuele, and Eugene Stepanov. 2013. “Existence and Regularity Results for the Steiner Problem.” *Calculus of Variations and Partial Differential Equations* 46: 837–60. <https://doi.org/10.1007/s00526-012-0505-4>.





Pluda, Alessandra, and Marco Pozzetta. 2023. “Minimizing Properties of Networks via Global and Local Calibrations.” *Bulletin of the London Mathematical Society* 55 (6): 3029–52. <https://doi.org/10.1112/blms.12908>.




