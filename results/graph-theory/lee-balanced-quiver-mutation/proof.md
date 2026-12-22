# Lee's Balanced Mutation Conjecture (2015)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

## Original question

The 2015 Barbados Graph Theory Workshop records Lee’s question:

> Is the balanced mutation class of a quiver always finite? *[Lee, Problem 4.4 (2015), p. 3](https://web.math.princeton.edu/~pds/barbados2015/probs.pdf#page=3).*

Here quivers have no loops or oriented $2$-cycles; parallel arrows are allowed. Write $b_{uv}$ for the signed arrow count from $u$ to $v$. A mutation at $i$ is balanced if there is a directed two-edge path $u\to i\to v$ whose endpoint multiplicity $|b_{uv}|$ strictly increases if and only if there is such a path whose endpoint multiplicity strictly decreases. The balanced mutation class consists of the quivers reachable using only such steps (Barbados Graph Theory Workshop 2015, Problem 4.4, p. 3). The workshop notes report a positive result for at most four vertices.

## Related Work

The term *balanced* is also used for a frequency condition on infinite mutation sequences (Burcroff and Neville 2026, Definition 2.20). Lee’s condition instead compares arrow multiplicities at a single step.



**Theorem 1**. *There is a five-vertex quiver with infinitely many pairwise nonisomorphic members in its balanced mutation class.*



## Proof

Take vertices $1,2,3,x,y$, with one arrow on each of $$1\to2,\quad 1\to3,\quad 2\to3,\quad
  x\to1,\quad 3\to x,\quad y\to1,\quad y\to2,$$ and no other arrows. Mutate successively at $1,2,3$ and repeat. The current mutation vertex is a source in the subquiver on $1,2,3$, though not in the whole quiver. Thus the mutation reverses the arrows of this triangle incident with the mutation vertex and leaves its remaining arrow unchanged. The triangle returns to its initial orientation after each round.

For $w\in\{x,y\}$ put $r_j=b_{wj}$ for $j=1,2,3$, and set $[a]_+=\max(a,0)$. At a source $i$ of the triangle, Fomin–Zelevinsky mutation sends $$r_i\longmapsto-r_i,\qquad
    r_j\longmapsto r_j+[r_i]_+ \quad (j\ne i).$$ Indeed, every arrow $i\to j$ in the triangle has multiplicity one, so only paths $w\to i\to j$ can add to $b_{wj}$, with cancellation already included in the signed count. These row updates do not depend on the arrow count between $x$ and $y$.

The $x$-row follows the exact cycle $$(1,0,-1)\xrightarrow{1}(-1,1,0)
 \xrightarrow{2}(0,-1,1)\xrightarrow{3}(1,0,-1).$$ Before each step the pivot entry is $1$, and the two other entries are $0$ and $-1$. The two paths from $x$ through the pivot to the other vertices of the triangle therefore witness opposite strict changes: the two absolute endpoint multiplicities move from $0$ to $1$ and from $1$ to $0$, respectively. Every step is balanced.

Starting a round with $y$-row $(a,b,c)$, if $a$, $a+b$, and $2a+b+c$ are positive, the three pivot entries are exactly those numbers. The row at the end of the round is $$(2a+2b+c,\ a+c,\ -2a-b-c).$$ It follows by induction from the initial row $(1,1,0)$ that after $k$ rounds the row is $(1+3k,1,-3k)$: at the start of the next round the three pivot entries are $1+3k$, $2+3k$, and $3+3k$, so the formula applies once more. In particular $|b_{y1}|$ is unbounded. The largest arrow multiplicity in a quiver is invariant under relabeling, so only finitely many isomorphism types cannot account for this orbit.

## AI Usage

OpenAI Dot found the construction by looking for a periodic signed row that certifies both changes at every mutation, and used a second row to derive the unbounded orbit. The proof uses no computational step.

## AI Reviewers

A separate OpenAI Dot review checked the exact workshop formulation, the source order, the two strict witnesses, the all-round growth recurrence, and independently replayed the signed matrix mutations.

## References




Barbados Graph Theory Workshop. 2015. “Open Problems.” Workshop problem list, Problem 4.4 presented by Sang-Il Oum, p. 3. <https://web.math.princeton.edu/~pds/barbados2015/probs.pdf#page=3>.





Burcroff, Amanda, and Scott Neville. 2026. “Eventual Sign Coherence.” arXiv:2605.12865. <https://arxiv.org/abs/2605.12865>.
