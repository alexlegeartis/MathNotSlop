# The conjecture

For a finite $T\subset\mathbb Z^3$, let $C(T)$ be the union, over
elementary unit lattice cubes, of the convex hulls of their corners in
$T$. In (Kong, Litherland, and Rosenfeld 1990, Definitions 3.1, 3.5 and
3.6), $T$ is collapsible to $T'$ if there is a geometric simplicial
complex triangulating $C(T)$ with a subcomplex triangulating $C(T')$ to
which it collapses. A point $v\in T$ is simple if $C(T\setminus\{v\})$
is a deformation retract of $C(T)$. Conjecture 1, problem 545 in the
collection (p. 383), asks whether for every collapsible pair of finite
sets $S'\subseteq S$ there is a sequence of simple-point deletions from
$S$ to $S'$. We refute this statement.


**Theorem 1**. *There exist $S'\subset S\subset\mathbb Z^3$ with
$|S|=8$, $|S'|=6$, such that $S$ is collapsible to $S'$, but neither of
the two points in $S\setminus S'$ is simple in $S$.*


# Eight points

Use the following coordinates: $$\begin{array}{c|rrrrrrrr}
 &a&b&c&d&e&f&p&q\\ \hline
 x&0&1&1&2&2&3&1&2\\
 y&1&0&2&0&2&1&1&1\\
 z&1&1&2&1&0&1&1&1
\end{array}$$ Let $S$ consist of all eight points and
$S'=\{a,b,c,d,e,f\}$. The maximal sets of black corners lying in
elementary cubes can be found by the coordinatewise span test: a subset
lies in one cube iff its range in each coordinate is at most one. For
this configuration the maximal corner sets are
$$abp,\ acp,\ bdpq,\ cpq,\ dfq,\ efq,\ epq.$$ Here juxtaposition denotes
a set of vertices. They are six triangles and the single coplanar square
$bdpq$ in $z=1$; all other cube hulls are faces. Triangulate the square
along $dp$, giving the eight maximal triangles
$$abp,\ acp,\ bdp,\ dpq,\ cpq,\ dfq,\ efq,\ epq.
\tag{1}$$ This is a geometric simplicial complex: the hulls from
adjacent cubes intersect in the hull of the shared black corners of
their common face, and the diagonal is internal to the square. The
six-point complex $C(S')$ is the path $c-a-b-d-f-e$, a subcomplex of
(1).

# A collapse which is not a thinning

The following pairs are successive elementary collapses of (1), with the
free face on the left and its unique proper coface on the right:
$$\begin{array}{lllll}
(cq,cpq)&(ep,epq)&(eq,efq)&(fq,dfq)&(dq,dpq)\\
(dp,bdp)&(cp,acp)&(bp,abp)&(q,pq)&(p,ap).
\end{array}$$ Inspecting the maximal triangles (1) at each step
establishes freeness; deleting the pair leaves precisely the five edges
of $C(S')$ at the end. Thus the pair satisfies the authors’
collapsibility definition.

Nevertheless neither permitted first point deletion preserves topology.
Repeating the elementary-cube span test after removing either point
gives $$\begin{array}{c|l|rrr|r}
T & \text{maximal corner sets}&V&E&F&\chi\\ \hline
S&\text{triangles (1)}&8&15&8&1\\
S\setminus\{p\}&ab,ac,bdq,cq,dfq,efq&7&10&3&0\\
S\setminus\{q\}&abp,acp,bdp,df,ef,ep&7&10&3&0
\end{array}$$ The first row counts the triangulated square as two
triangles. In each remaining row the maximal corner sets are already
simplices. Euler characteristic is invariant under deformation
retraction, so neither $p$ nor $q$ is simple in $S$. A sequence deleting
points until $S'$ is reached must begin by deleting one of $p,q$, which
is impossible.

The argument uses only the stated coordinate table, the span test and
the displayed elementary collapses. The included script independently
enumerates elementary cubes and checks all collapses; the finite
computation is not needed beyond those explicit lists.

# Related work and scope

The source proves the analogous planar assertion and distinguishes
three-dimensional deformation from collapsibility; our example concerns
relative three-dimensional collapsibility exactly as defined there.
Pearl’s 2004 survey (Pearl 2004) still lists the chapter’s problems as
open. No claim is made about arbitrary relative homotopy equivalences,
alternative digital adjacency models, or the existence of thinnings to a
different subset.

# AI Usage

OpenAI Dot found the finite configuration and extracted the geometric
collapse proof.

# AI Reviewers

Independent OpenAI review checked the primary definitions and exact
conjecture, the elementary-cube enumeration, every collapse step and the
Euler characteristic obstruction. A fresh exact-question Left to Solve
check found no match.

## References

Kong, T. Y., R. Litherland, and A. Rosenfeld. 1990. “Problems in the
Topology of Binary Digital Images.” In *Open Problems in Topology*,
edited by Jan van Mill and George M. Reed, 376–84. North-Holland.
<https://staff.fnwi.uva.nl/j.vanmill/papers/papers1990/opit.pdf>.



Pearl, Elliott. 2004. “Open Problems in Topology.” *Topology and Its
Applications* 136: 37–85.


