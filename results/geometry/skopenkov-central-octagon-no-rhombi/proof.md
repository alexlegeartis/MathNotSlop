# Skopenkov's central polygon with a triangle tiling but no rhombus tiling

 First verified posing: Mikhail Skopenkov, *Open problems in discrete field theory and geometry*, dated 2017, §4 no. 7, p. 9, https://math.hse.ru/data/2017/09/11/1172347485/problems.pdf#page=9 . Direct English wording: “Is there a centrally-symmetric polygon which can be tiled by regular triangles but cannot be tiled by rhombi with a 60° angle?” The same question is §5 no. 8 in the dated 2018 HSE version https://www.hse.ru/data/2018/09/07/1172347485/problems.pdf#page=11 and §12 no. 8 in the dated 2021 revision https://users.mccme.ru/mskopenkov/skopenkov-pdf/problems.pdf#page=13 . This is one original question. It does not require convexity. It asks an example, not the adjacent classification question. Standard finite tiling uses closed tiles with pairwise disjoint interiors; alignments need not be edge-to-edge and tile sizes need not be equal.

**Answer yes.** The following simple centrally symmetric octagon is the edge-to-edge union of ten congruent equilateral triangles, but has no finite tiling even by arbitrary convex centrally symmetric polygons (hence not by rhombi of any angles or sizes, nor by parallelograms).

## A one-direction obstruction stable under arbitrary subdivisions

For a polygonal region R orient all boundary curves with interior on the left. Fix a real threshold t. Define B_t(R) by summing the *signed* lengths of the horizontal boundary segments below height t: right-going contributes positive length and left-going contributes negative length. Ignore nonhorizontal segments. Equivalently use all oriented horizontal edges at height y<t. This sum is independent of subdivision of an edge. For a finite polygonal dissection into R_i it is additive: overlay all tile and host edges and split at all endpoints/intersections. On every positive-length interior segment, the two incident tile interiors are on opposite sides (discard finitely many subdivision points); contributions cancel. On a boundary segment exactly one tile contributes with the host orientation. This proof permits T-junctions, rotations, and unequal sizes.

For each convex centrally symmetric tile, there either are no horizontal edges, or there are two opposite horizontal support faces at levels b<a whose lengths are an equal ℓ>0. Its lower edge is right-going and its upper edge left-going. Thus its contribution is ℓ(1_{b<t}−1_{a<t})≥0, for each threshold t. Every polygon admitting such a tiling must have B_t≥0 for all t, in every choice of horizontal direction. Central symmetry of the host merely forces B_t=0 once t is above all edges, not the intermediate inequalities.

## Exact witness

Set e=(1,0), f=(1/2,√3/2), h=√3/2, and let
T=conv{0,2e,2e−2f},
R=conv{0,e,e+f,f},
T'=e+f−T.
The set P=T∪R∪T' is centrally symmetric about (e+f)/2. The pieces are contained respectively in heights ≤0, [0,h], ≥h; T∩R=[0,e] and R∩T'=[f,e+f], both positive-length complete edges of the middle piece and proper subedges of the adjacent bases. The interiors are disjoint. Their boundary after canceling the two gluing edges is the simple octagon
0, 2e−2f, 2e, e, e+f, 3f−e, f−e, f
in counterclockwise order. Simplicity follows from the height strips and the distinct consecutive seam endpoints; equivalently glue three disks along those two disjoint boundary arcs. The large triangles T,T' are equilateral of side 2, so four unit triangles each by joining midpoints. R splits along [e,f] into two unit triangles. The seam matches unit edges.

The only horizontal edges of ∂P are [2e,e] at height 0 with length 1 directed left, and [f−e,f] at height h with length 1 directed right. For 0<t<h, B_t(P)=−1, contradicting the inequality. No orientation propagation or common lattice for hypothetical rhombi is assumed.

Classical parallel-side chains in convex subdivisions are credited (Prasolov, Problems in Plane Geometry, Chapter 25, §4). The signed prefix obstruction addresses arbitrary finite nonconvex host tilings, not merely a fixed mesh. Research led by OpenAI Dot (Astra 6.2); independent root mathematical review passed. No external or formal verification.
