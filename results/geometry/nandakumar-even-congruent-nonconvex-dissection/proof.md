# Question

Nandakumar asked in 2020 whether allowing nonconvex pieces helps to partition a convex polygon into congruent simple polygonal pieces. Elkies gave a pentagon partitioned by a staircase and a glide reflection (Elkies 2020). In an addition dated 15 March 2024, Nandakumar asked about even-sided polygons (Nandakumar 2020).

> Does a convex polygon with an even number of sides admit two congruent simple polygonal pieces but no pair of congruent convex pieces? (Paraphrased.) *[Nandakumar, MathOverflow 370302, addition of 15 March 2024](https://mathoverflow.net/questions/370302/a-claim-on-partitioning-a-convex-planar-region-into-congruent-pieces)*

Congruence may reverse orientation. Parts are closed polygonal regions with disjoint interiors and no area left over.



**Theorem 1**. *Such a polygon exists for every even number of sides at least six.*



# A rational hexagon

Our six vertices, in counterclockwise order, are $$L=(12,1),\quad D=(30,0),\quad E=(40,0),\quad F=(39,18),
 \quad S=(10,30),\quad K=(0,30).$$ Each directed side has all other vertices strictly to its left, as follows directly by taking determinants. The following staircase joins $D$ to $S$, with its interior strictly inside the hexagon: $$D,\ (30,10),\ (20,10),\ (20,20),\ (10,20),\ S .$$ Indeed, all four intermediate corners are strictly to the left of the six directed sides; convexity then gives the assertion for the intervening segments. It cuts off a simple polygon $A$ bordered by the staircase and the outer arc $S,K,L,D$. The glide reflection $$g(x,y)=(40-y,\,30-x)$$ sends the ordered vertices $L,D,(30,10),(20,10),(20,20),(10,20),S,K$ to $$F,E,D,(30,10),(20,10),(20,20),(10,20),S.$$ Thus $g(A)$ is the other piece, and both have reflex corners. This modifies Elkies’s staircase by tilting a matched pair of outer edges: the formerly straight join at $D$ becomes a sixth vertex.





# No convex pair

A partition into two convex bodies is separated by a line, so the two parts would be precisely the two halves of a straight chord. The original interior angles, calculated by the cross and dot products of the forward and backward incident rays, give $$(510,-245),\ (10,-180),\ (180,10),\ (510,-245),\
 (120,-290),\ (290,120).$$ The cross products are positive, and the dot/cross ratios are distinct except at $L,F$. Thus only these two original angles are equal.

If neither chord endpoint is a vertex, the six original angles survive, and there are four new angles, with sum $2\pi$. The four original angles at $D,E,S,K$ are unique, so each must match a new one in the other half. This would give their sum as $2\pi$, whereas it is $4\pi-2\angle L>2\pi$. If exactly one endpoint is a vertex, the two halves have nine corners between them, so they cannot have equal corner counts. If both endpoints are vertices, equal counts force an opposite diagonal. The diagonal $LF$ gives doubled areas $513$ and $1107$. For $DS$ the cyclic squared edge lengths, starting with the diagonal in each quadrilateral, are $(1300,100,325,985)$ and $(1300,100,985,325)$. For $EK$ they are $(2500,325,985,100)$ and $(2500,985,325,100)$. In each pair the length of the diagonal occurs only once, and the cyclic lists differ under both readings starting at it. Thus no opposite diagonal gives a congruent pair either.

# Adding pairs of sides

Among full-dimensional compact convex sets, having *no* congruent convex bipartition is open for Hausdorff distance. To see this, suppose $P_j\to P$ and each $P_j$ has one, separated by a line. Pass to a subsequence of line normals and offsets converging to a line. The clipped areas converge by dominated convergence of indicators away from $\partial P$ and that line. Hence both limiting areas are half the area of $P$, and positive. The clipped bodies converge in Hausdorff distance as well: limit points are in the corresponding clipped set, and points strictly inside both its half-plane and $P$ eventually belong and are dense in it. The congruences between the two clipped sets have a convergent subsequence, since their orthogonal parts are compact and both sets lie in a bounded ball. Their limit gives a congruence of the two limiting halves.

Now replace the outer edge $LK$ by a shallow outward convex chain with $k$ new corners, keeping its endpoints; replace $FS$ by its image under $g$. For instance in edge coordinates use equally spaced samples on a graph of outward height $\epsilon t(1-t)$, $0\leq t\leq1$. Strict curvature of this graph gives strict turns at the new vertices, and the old turns remain strict for small $\epsilon$. The two thin caps over the original edges stay disjoint, the new simple boundary is convex, and the two pieces are augmented by congruent caps. They keep the same staircase and remain simple. The polygon now has $6+2k$ genuine sides, and for small enough $\epsilon$ has no congruent convex bipartition by the openness just proved. This does not decide the corresponding quadrilateral question.

# AI Usage

OpenAI Dot found the parity-changing glide construction from Elkies’s staircase, derived the angle-count obstruction and computed the exact diagonal checks. It also proved the stability argument for adding pairs of sides.

# AI Reviewers

An independent OpenAI review checked the cut endpoint cases, the opposite-diagonal lengths and areas, and the compactness and paired cap arguments.





Elkies, Noam D. 2020. “Answer to Nandakumar’s Congruent Partition Question.” MathOverflow, answer 370565. <https://mathoverflow.net/a/370565>.





Nandakumar, R. 2020. “A Claim on Partitioning a Convex Planar Region into Congruent Pieces.” MathOverflow, question 370302. <https://mathoverflow.net/questions/370302/a-claim-on-partitioning-a-convex-planar-region-into-congruent-pieces>.




