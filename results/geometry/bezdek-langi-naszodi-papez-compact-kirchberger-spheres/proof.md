# Proof summary

The strict bounded-radius sphere separation theorem of Bezdek–Lángi–Naszódi–Papez, 2007, extends from finite to arbitrary compact point sets.

Use the compact disjoint union of the two sets tagged inside/outside. Every tuple of n+2 tagged points has a sphere of radius at most R with positive minimum signed squared-distance margin. Continuity and a finite subcover of the compact tuple space give a single positive margin δ for all such tuples.

In the n+1-dimensional parameter space (c,s), s=r²−‖c‖², the upper radius constraint is s+‖c‖²≤R², a convex sublevel set. Inside/outside margin constraints are affine halfspaces. Every n+2 of these convex sets have nonempty intersection, hence finite Helly gives the finite intersection property. Including any one inside point makes the radius-constrained parameter set compact, so every constraint is met by a single point. The positive margin gives a ball of positive radius at most R and strict separation.

The regular-simplex-plus-centroid example shows n+2 is minimal: no convex ball contains all simplex vertices while excluding its centroid, but each proper subfamily is strictly separable by a unit sphere after scaling the simplex sufficiently small.

Full proof and priority context: [note.tex](note.tex), [note.pdf](note.pdf). The original weak minimum-radius finite witness is not claimed to extend. The finite theorem itself is explicitly credited.