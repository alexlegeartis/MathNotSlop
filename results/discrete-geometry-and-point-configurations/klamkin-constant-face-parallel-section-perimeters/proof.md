# The question

Problem 5 of the 1980 Canadian Mathematical Olympiad asked for a polyhedron other than a parallelepiped having the property that every section parallel to one of its faces has the same perimeter as that face. Klamkin's edited solutions [@cmo80 pp. 243--244] give the regular octahedron, with credit to Altshiller-Court. Thus the original existence question was resolved in 1980. In his 1990 solution to Problem 1323 in *Mathematics Magazine*, Klamkin [@klamkin90 pp. 191--192] recalled that problem and explicitly asked whether any further examples exist. The exact follow-up is also reproduced in his collected articles (collection p. 196).

::: theorem
Let $P$ be a convex polyhedron with nonempty interior in $\mathbb R^3$. Suppose that for every facet $F$ and every nondegenerate section parallel to $F$, the section perimeter equals the perimeter of $F$. Then $P$ is either a parallelepiped or an affine octahedron, i.e., an invertible affine image of a regular octahedron. Both families satisfy the condition.

The same conclusion holds for a compact polyhedral solid $P=\overline{\operatorname{int}P}$ with connected interior and an ordinary finite embedded polyhedral boundary whose maximal planar faces are convex polygons. For this initially nonconvex category, use the sum of the lengths of all section boundary components.
:::

In particular $\operatorname{conv}\{\pm e_1,\pm 2e_2,\pm 3e_3\}$ supplies a nonregular explicit answer to the 1990 follow-up. The proof reduces the full classification to the existing concept of a 2-level polytope; we include the short elementary three-dimensional argument for completeness.

# The condition implies convexity

We work in the second category of the theorem. Fix a face $F$ and its plane $H$. Suppose that $H$ does not support $P$. There are then interior points of $P$ on both sides of $H$, and connectedness of the open interior provides a path joining them. Thus some $x\in H\cap\operatorname{int}P$ lies outside the boundary face $F$. Choose a closed ball of radius $r>0$ about $x$ inside $\operatorname{int}P$, with $r<\operatorname{dist}(x,F)/4$.

Let $n$ be the local inward unit normal on the relative interior of $F$, and let $F_\varepsilon\subset\operatorname{relint}F$ be concentric homothetic inner shrinks tending to $F$. By compactness and the local planar boundary structure, for each $\varepsilon>0$ and all sufficiently small $t>0$, $F_\varepsilon+tn\subset\operatorname{int}P$. The section by $H+tn$ also contains in its relative interior the radius-$r/2$ disk $D_t$ about $x+tn$. Choose $t$ generic, avoiding the finitely many heights of the vertices, so the section is a finite union of polygonal domains.

The perimeter of a connected planar polygonal domain is at least that of its convex hull: the outer boundary surrounds the domain, and its projected total variation in each direction is at least twice the corresponding width. Integrating gives the Cauchy perimeter bound. If $F_\varepsilon+tn$ and $D_t$ are in the same component, the section perimeter is therefore at least $$\operatorname{per}\bigl(\operatorname{conv}(F_\varepsilon\cup D_0)\bigr),$$ which tends to a number strictly exceeding $\operatorname{per}(F)$ as $\varepsilon\to0$. Here strictness follows from strict containment of convex bodies and the Cauchy support-function formula. If they are in different components, the perimeter is at least $\operatorname{per}(F_\varepsilon)+\pi r$, again strictly exceeding $\operatorname{per}(F)$ for small $\varepsilon$. Either contradicts the hypothesis. Hence every facet plane supports $P$.

It follows that $\partial P\subseteq\partial\operatorname{conv}P$. If $P\ne\operatorname{conv}P$, there is a point of $\operatorname{int}\operatorname{conv}P$ outside $P$, by closedness; its segment to a point of $\operatorname{int}P$ meets $\partial P$ inside $\operatorname{int}\operatorname{conv}P$, a contradiction. This proves convexity.

# Every facet defines two vertex levels

For a facet of a convex polyhedron $P$, normalize the affine height $t$ between its two parallel supporting planes to $[0,1]$, and translate the sections $A_t$ into a common plane. Then $$A_t\supseteq(1-t)A_0+tA_1 .$$ The endpoint limits of sections hold in the Hausdorff metric, by this inclusion and compactness. For compact convex planar sets, perimeter is continuous, additive under Minkowski sum and strictly increasing under proper inclusion, as follows from the support-function integral. Use the continuous convention that the perimeter of a segment is twice its length and that of a point is zero. The hypothesis therefore implies $\operatorname{per}(A_0)=\operatorname{per}(A_1)=\operatorname{per}(A_t)$. The inclusion above must be equality, since both sides have the same perimeter. Thus $P$ is the convex hull of its two opposite end faces. Every vertex lies on one of the two support planes for each facet of $P$. Such polytopes are called *2-level*.

# Classification in dimension three

Choose three linearly independent facet normals, which exist by boundedness and full dimension. Mapping their pairs of support planes to the coordinate levels zero and one is an invertible affine map. Thus $P$ maps to the convex hull of some subset of the eight cube vertices. Write $N$ for the number of its vertices.

The tetrahedron ($N=4$) is excluded by the opposite singleton of each facet. If $N=5$ and there is a quadrilateral facet, its opposite support plane also consists of a singleton. Otherwise all facets are triangles; Euler's formula gives nine edges, hence the graph is $K_5$ minus one edge $ab$. The six faces contain one of $a,b$ and two of the other three vertices $v_1,v_2,v_3$: since every edge incident to an apex belongs to two triangular faces, these faces are forced. The plane through $v_1,v_2,v_3$ separates $a,b$ (otherwise this triangle would support a face). Let $(1-t)a+tb$ be in this plane, $0<t<1$. For each top facet opposite $v_i$, the 2-level affine height is zero on the facet and one at $b,v_i$. Its restriction to the plane is the $i$th barycentric coordinate. Their sum at the intersection point gives $3t=1$. Applying the same reasoning to the bottom facets gives $3(1-t)=1$, impossible.

For $N=6$, the two omitted cube vertices have Hamming distance one, two or three.

-   Distance one gives an affine triangular prism. In the original metric, a side parallelogram generated by a base edge vector $v\ne0$ and prism vector $w$ has perimeter $2(|v|+|w|)$. Its opposite exposed face is a parallel edge of length $|w|$, contradicting equality of endpoint perimeters.

-   Distance two gives, up to cube symmetries, the four vertices at $z=0$ and the two vertices $(0,0,1),(1,1,1)$. The triangular facet $x-y+z=1$ has three different vertex levels $1,0,-1$, contradicting the 2-level property.

-   Distance three means the two omitted vertices are opposite, e.g. $000,111$. The six remaining vertices form three independent opposite pairs about the cube center, giving an affine octahedron.

For $N=7$, omit the origin without loss of generality. The triangular facet $x+y+z=1$ has vertex levels $1,2,3$, again impossible. Finally $N=8$ gives an affine cube, hence a parallelepiped. This elementary enumeration is consistent with the known classification of 2-level polytopes in dimension three [@bohn19]; we do not claim that underlying enumeration as a new result.

Conversely both parallelepipeds and affine octahedra are centrally symmetric and 2-level. For any facet their two opposite exposed faces are centrally reflected copies, so their perimeters are equal. Sections between them are Minkowski interpolants, because the only vertex levels are the two endpoints. Minkowski additivity of perimeter proves the condition in every facet direction. $\square$

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot identified Klamkin's follow-up and developed the support-plane argument and the metric reduction to 2-level polytopes.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent OpenAI reviewer checked the exact collected 1990 statement, the preliminary convexity proof, endpoint section limits, strict perimeter monotonicity, and the three-dimensional classification and converse.
