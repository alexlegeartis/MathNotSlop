> Can the possibility of approximating a given polytope arbitrarily closely in Hausdorff distance by realizations of a prescribed type be decided from the two combinatorial types alone? *Paraphrase of Grünbaum and Shephard (Grünbaum and Shephard 1969, sec. 3.1, p. 280), November 1969. Their formulation asks for a criterion in terms of the combinatorial type of the given target.*

#### Theorem.

There are combinatorially equivalent rational $4$-polytopes $P_+,P_-$, both with $83$ vertices, and an $83$-vertex $4$-polytope type $T$, such that $P_+$ belongs to the Hausdorff closure of the realizations of $T$ but $P_-$ does not.

# The sign change in a cube facet

Use coordinates $(x,y,z,s)$ in $\mathbb R^4$. In $s=0$ put $$F_t=\{\,0\le x,y\le1,\quad 0\le z\le1+tx\,\},
  \qquad t=\pm1/10.$$ Both realizations have the cube face lattice. Label the vertices by bits $(i,j,k)\in\{0,1\}^3$, at $(i,j,k(1+ti))$ in base coordinates. Abbreviate five labels by their coordinates: $$a=(0,0,0),\quad b=(1,0,0),\quad c=(0,1,1),\quad
 d=(1,1,1+t),\quad e=(0,1,0).$$ The plane $abc$ is $z=y$. The vertices $d,e$ are on opposite sides for $t>0$, and on the same side for $t<0$. The tetrahedra $abcd$ and $abce$ are nondegenerate in both pictures.

# An intrinsic marking of the eight vertices

To *stack* on a facet, add a vertex strictly beyond that facet and strictly beneath every other facet, and take the convex hull. All other facets remain; the chosen facet is replaced by the pyramids from the new vertex over its ridges. The new vertex is adjacent to precisely the vertices of the chosen facet, and the old edges remain. These are the standard properties of coning the boundary of the single visible facet. All choices below can be rational: take a point sufficiently near a relative interior point of the chosen facet, in the indicated open region. We never stack on $F_t$; every other vertex is in $s>0$.

Start with a $4$-pyramid over $F_t$, with apex $A$ in $s=1$. Stack on each of its six nonbase square-pyramid facets. For a cube face $S$ let $u_S$ be the new vertex on that side. The stack replaces the side by the square pyramid over $S$ with apex $u_S$, and one tetrahedron $\{v,w,A,u_S\}$ for each edge $vw$ of $S$.

There are four base edges changing the $x$-bit. For each such edge use its two incident square faces to select one of the new tetrahedra at each endpoint: at the endpoint of $x$-bit zero use the $y$-constant face, and at the endpoint of $x$-bit one use the bottom or top face with the fixed $z$-bit. The eight tetrahedra thus designated are distinct. For each base vertex $v$, stack on its designated tetrahedron using a new vertex $y_v$. In this stack, omitting the other endpoint of the $x$-bit edge gives a private tetrahedron $\{v,A,u_S,y_v\}$. It contains no other base vertex. Every designated facet not being stacked on remains a facet.

There are now $23$ vertices. Every base vertex has degree $9$: its three cube neighbors and $A$, the three side markers, and the two prep markers from its $x$-bit edge. For $v$ indexed by $i_v=4i+2j+k$, perform $J_v=4+i_v$ further stacks starting on its private tetrahedron. At every step retain $v$, omit the oldest nonbase vertex of the active tetrahedron, and use the replacing tetrahedron with the just-added vertex. Fix an arbitrary order of the three initial nonbase vertices. Other runs are unaffected. There are $\sum_v J_v=60$ new vertices, giving $83$ in total. This defines $P_t$. All stacking incidences are combinatorial, so $P_+=P_{1/10}$ and $P_-=P_{-1/10}$ have the same labeled face lattice.

The eight terminal vertices of the runs are the only degree-four vertices. Each other new vertex of a run gains a neighbor at the next step; each prep marker gains one at the first step; the side markers started with degree five, and the old apex with degree eight. A terminal’s neighbors are its base vertex $v$, of degree $9+J_v\ge13$, and the previous three fresh vertices of its own run, possible since $J_v\ge4$. Each of the latter has degree at most seven: four neighbors at creation and at most three later. Finally, the number of nonbase neighbors of $v$ is exactly $6+J_v$.

# One nearby type and a limit obstruction

At $t=1/10$ put the base vertices at heights $s=\varepsilon h_v$, keeping all other coordinates and vertices fixed. Take $h_a=h_b=h_c=h_d=0$, $h_e=1$, and $h_v=10$ for the other three base vertices. Every affine determinant of five points is affine in $\varepsilon$, since only one coordinate varies. Its sign is constant for sufficiently small $\varepsilon>0$. These signs determine the facets and their vertex sets, hence the labeled type $T$. The original vertices remain vertices by strict exposure. The convex hulls converge to $P_+$.

The two sets $\sigma=abcd$ and $\tau=abce$ are genuine lower tetrahedral facets. The respective supporting planes are $s=0$ and $s=-\varepsilon(z-y)$. In the second, $d$ lies strictly above because $z-y=t>0$, and the height-$10$ vertices are strictly above because $|z-y|\le1.1$ on the base. The fixed nonbase vertices are strictly above both planes for small $\varepsilon$.

We record how the graph changes. Any old edge persists: a functional exposing exactly its two endpoints has a strict gap to the other vertices; project it onto the perpendicular space of the perturbed edge to keep the tie and the gap. A pair appearing as a new edge along a sequence $\varepsilon\to0$ is cofacial in $P_+$, by taking a limit of its unit exposing normals. Any pair cofacial in a tetrahedral facet is already an edge. The only nonsimplicial facets left in $P_+$ are $F_{1/10}$ and the six square pyramids over its base squares. The apex-to-base pairs in each such pyramid are already edges. Thus all new edges of $T$ join two base vertices. The terminals, their four neighbors and the base vertices’ nonbase neighbor counts are unchanged.

Suppose some sequence of realizations of $T$ converged to $P_-$. The vertex counts are equal, and the vertices of $P_-$ have disjoint small neighborhoods that must each eventually receive an approximating vertex, by exposure and Hausdorff convergence. There is therefore a vertex matching tending to the limit positions. Pass to a subsequence with a fixed correspondence of abstract labels. By edge persistence the matching injects all limit edges into the edge graph of $T$.

In this matching the eight degree-four vertices of $T$ can only be matched to the eight degree-four vertices of $P_-$, so terminals match terminals. The base neighbor of a limit terminal has degree at least thirteen and must map to the only neighbor of the corresponding $T$ terminal of such degree, its base neighbor. Thus the base is matched bijectively to the base. If $v$ in $P_-$ matches $w$ in $T$, its nonbase neighbors give $6+J_v\le6+J_w$. The two multisets are the same and contain no repeated values, so summation forces equality term by term and $w=v$. In particular all five critical labels have been pinned.

For large indices both $\sigma$ and $\tau$ are lower facets of the approximating realization. Their nondegenerate base projections ensure their facet planes are graphs tending to $s=0$, and a vertex converging to a nonbase point is strictly above both. But their projected fourth vertices tend to $d$ and $e$ on the *same* strict side of $abc$. This persists for large indices, so the two projected tetrahedra have overlapping interiors: a point a sufficiently short distance from the relative interior of $abc$ toward this side lies in both. The lower boundary is single-valued over each projected point. On an open overlap the two affine facet graphs would thus agree and give the same supporting hyperplane, contradicting their being distinct facets. $\square$

# Related Work

The face-number conditions cited in (Grünbaum and Shephard 1969, footnote 76) cannot distinguish these targets. We concern fixed realizations, not closure between types, and claim no minimum.

# AI Usage

OpenAI Dot constructed the facet sign change, label markers and limit proof without computer calculation.

# AI Reviewers

An independent OpenAI reviewer checked the source, stacking, terminal recognition, label matching and lower-boundary obstruction.





Grünbaum, Branko, and Geoffrey C. Shephard. 1969. “Convex Polytopes.” *Bulletin of the London Mathematical Society* 1 (3): 257–300. <https://doi.org/10.1112/blms/1.3.257>.




