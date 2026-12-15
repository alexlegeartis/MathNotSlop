# A Counterexample to the Necessity of Grünbaum’s Translated-Patch Condition

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

For every integer $m\ge 1$ we construct a nonconvex polyhedral ball that tiles space by lattice translations, has no two coplanar faces, and requires exactly $4m+6$ boundary patches when the patches must occur in translated pairs. A periodic perturbation leaves each face with a unique parallel mate. For $m=3$ the minimum is 18, whereas the five convex types in Grünbaum’s conjecture allow at most 14.

## The condition and the counterexample
A *parallelohedron* here is a polyhedron whose translates tile $\mathbb{R}^3$. For a sphere-like polyhedron with no two coplanar faces, Grünbaum [1, p. 105] proposed the following criterion. Partition the faces of its boundary into contiguous patches, grouped into pairs of translates. The patches must form a cell complex equivalent to the boundary of one of Fedorov's five convex parallelohedra. The conjecture asserts that such a partition exists if and only if the polyhedron is a parallelohedron.

The five complexes have $6,8,12,12,14$ faces [1, Fig. 1]. We drop the condition on the complex and ask for the least number of patches in a partition into translated pairs. A patch is a union of whole faces; patches may meet along their boundaries. In the partitions we construct, every patch is a closed disk.

**Theorem 1.** For each integer $m\ge1$ there is a nonconvex polyhedral ball $P$ with rational vertices and triangular faces, no two coplanar, such that $P+\mathbb{Z}^3$ tiles $\mathbb{R}^3$ and the minimum number of patches in a partition into translated pairs is $4m+6$. Allowing disconnected patches does not lower this minimum.

Thus the necessity direction on p. 105 of [1] fails. Grünbaum himself considered semicrosses, but noted that coplanar faces prevent them from being counterexamples [1, pp. 105–106]. We remove coplanarity while preserving every translation that identifies two sides of an interface in a lattice tiling.

## A tile with many contacts
Let $h(x,y)=m\min(x,y)$ and set

$$
 P_0=\{(x,y,z): 0\le x,y\le 1,\ h(x,y)\le z\le h(x,y)+1\}.
$$

The map $(x,y,t)\mapsto(x,y,t+h(x,y))$ takes the unit cube homeomorphically onto $P_0$. Over the interior of each translated unit square in the horizontal plane, the translates with that footprint tile every vertical line by intervals of length one. The closed tiles cover the column boundaries as well, and distinct tiles have disjoint interiors.

For $0\ne d\in\mathbb{Z}^3$ write $C_d=P_0\cap(P_0+d)$. The contacts of positive area are precisely those with

$$
 d\in D=\{\pm(0,0,1)\}\;\cup\;
 \{\pm(1,0,k),\,\pm(0,1,k): k=0,\ldots,m\}.
$$

Indeed, if both horizontal coordinates shift by nonzero integers, the footprints intersect in at most one point. If neither shifts, the only contacts are the bottom and top graphs. For a shift in just one horizontal coordinate, symmetry and reversal reduce the problem to $d=(1,0,k)$. On the wall $x=1$ the contact is the polygon

$$
 0\le y\le1,\qquad my\le z\le my+1,\qquad k\le z\le k+1.
$$

It has positive area exactly when $|my-k|<1$ for some $0<y<1$, that is, $0\le k\le m$ for integral $k$. Each such polygon is a disk. These contacts and the two graphs cover the boundary, have disjoint relative interiors and satisfy $C_{-d}=C_d-d$. They give $4m+6$ patches. To prove that no smaller partition works after deformation, we must rule out translations unrelated to this particular tiling.

## A periodic perturbation
Subdivide space by the planes

$$
 x,y,z\in\tfrac18\mathbb{Z},\qquad
 x-y\in\mathbb{Z},\qquad z-mx\in\mathbb{Z},\qquad z-my\in\mathbb{Z},
$$

where the first entry denotes three families of coordinate planes. This locally finite arrangement is invariant under $\mathbb{Z}^3$. Its cells refine every translate of $P_0$: the diagonal planes separate the two formulas for the height, and the other planes contain the walls and graph pieces. Take the barycentric subdivision of this cell complex. It is a periodic tetrahedral mesh with rational vertices, finitely many simplex orbits and simplex diameters at most $\sqrt3/8<1/3$. Each tile and each contact is a subcomplex.

Every boundary triangle $F$ of $P_0$ lies between two tetrahedra, one in $P_0$ and one in a unique $P_0+d$ with $d\in D$. No other tile can contain $F$: every tile is a union of closed tetrahedra, and a tetrahedron containing a relative interior point of $F$ must have $F$ as a face. Hence the only other triangle in the lattice orbit of $F$ on $\partial P_0$ is $F-d$. We call it the mate of $F$.

**Lemma 2.** There are arbitrarily small periodic piecewise affine deformations of the mesh, by homeomorphisms of space, with the following properties on the deformed boundary: no two triangles are coplanar, and two distinct triangles are parallel only if they are mates. The deformed vertices may be chosen rational.

*Proof.* Give the vertices of each lattice orbit a common displacement, chosen independently for different orbits. Extend the displacement $v$ affinely on each tetrahedron. For sufficiently small choices the linear part on every tetrahedron has norm less than $1/2$, by finiteness modulo translations. Subdividing any segment at simplex boundaries gives $\operatorname{Lip}(v)\le 1/2$. Thus $\Phi(x)=x+v(x)$ is injective with Lipschitz inverse on its image. It is onto: for any $y$ the contraction $x\mapsto y-v(x)$ has a fixed point. Periodicity gives $\Phi(x+d)=\Phi(x)+d$ for $d\in\mathbb{Z}^3$.

Label each vertex by its orbit. A triangle has three distinct labels by the diameter bound. If two triangles have the same three labels, translate them to align one corresponding vertex. Their other corresponding vertices then differ by lattice vectors of length less than $2/3$ and hence agree. Consequently any two distinct boundary triangles that are not mates have different label sets.

For such a pair choose a label of the first triangle absent from the second. Moving that vertex with the other vertices fixed varies the plane through the opposite edge while leaving the second plane fixed. Parallelism, expressed by the vanishing of the cross product of the two normals, is therefore a proper algebraic condition on the displacements. For mates $F,F-d$ parallelism is automatic, but coplanarity would require

$$
 ((q-p)\times(r-p))\cdot d=0,
$$

where $p,q,r$ are the deformed vertices of $F$. This too is a proper polynomial condition, since the three vertices vary independently and $d\ne0$. Only finitely many pairs occur on $\partial P_0$. The complement of these exceptional sets is open and dense, so it contains arbitrarily small rational choices. ∎

## Why the pairings are forced
*Proof of Theorem 1.* Take $\Phi$ from Lemma 2 and put $P=\Phi(P_0)$. It is a polyhedral ball with rational vertices, and equivariance preserves the lattice tiling. We can ensure nonconvexity: the midpoint of $(0,1,0)$ and $(1,0,0)$ lies at positive distance from $P_0$. If $\sup|v|$ is less than half this distance, the midpoint of their images is outside $P$.

All boundary triangles are now actual faces, since no two are coplanar. The patches $\Phi(C_d)$ are unions of these faces and remain disks, with $\Phi(C_{-d})=\Phi(C_d)-d$. This proves the upper bound.

Conversely, suppose two patches $A,B$ in any such partition satisfy $A+t=B$, and let $F$ now denote a deformed face in $A$. Write $F-d$ for its mate. The plane of $F+t$ meets each face in $B$ in at most a line unless that face lies in the plane. The finitely many lines cannot cover a triangle. The only possible face in this plane is $F-d$, since $F$ itself does not belong to $B$ and no other face is parallel to $F$. Hence $F+t$ lies in $F-d$ up to a set of area zero. The two closed triangles have equal area and are closures of their interiors, so they coincide. A bounded nonempty triangle has no nonzero translation symmetry, and therefore $t=-d$.

Every $d\in D$ occurs on some face, since its contact has positive area and is a subcomplex. Each patch can realize only one directed translation to its mate, even if disconnected. The partition thus has at least $|D|=4m+6$ patches. ∎

## Scope
The conclusion concerns the general statement in [1]. In the companion paper [2, parts (iii)–(iv)], Grünbaum discusses a restriction to polyhedra with congruent rhombic faces. The present examples do not address that restriction, the sufficiency direction, or a condition on adjacency alone without paired translations. Indentations of the rhombic triacontahedron [3, Figs. 14–15] and the ten-face zone examples of [4] concern a different assertion in [2, part (iii)(d)].

## AI Usage
OpenAI Dot developed the construction and proof and drafted the note. Alexey Kravatskiy directs the OpenSmallProblems project and curates its results.

## References

1. B. Grünbaum, [Tilings by some nonconvex parallelohedra](https://faculty.washington.edu/moishe/branko/BG283%20Tiling%20nonconvex%20parallelohedron.pdf#page=6), *Geombinatorics* 19 (2010), 100–107.
2. B. Grünbaum, [The Bilinski dodecahedron and assorted parallelohedra, zonohedra, monohedra, isozonohedra, and otherhedra](https://doi.org/10.1007/s00283-010-9138-7), *The Mathematical Intelligencer* 32 (2010), 5–15.
3. M. Senechal and J. E. Taylor, [Parallelohedra, old and new](https://doi.org/10.1107/S2053273323001444), *Acta Crystallographica A* 79 (2023), 273–279.
4. DICTO, [Ten Faces in Every Zone: Grünbaum’s Question at $k=10$](https://aixiv.online/pdf/2611.02950), aiXiv:2611.02950, version 3, 24 November 2026.
