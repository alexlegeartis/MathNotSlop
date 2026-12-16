# A Hexagonal Sheet with Folded Volume Above 0.07004 (2002)

For the general convex-sheet problem, the existing upper bound is \(1/(3\sqrt{8+2\pi})<0.08820\). The earlier rectangle gave volume above \(0.06674101\).

# The sheet and its gluing

Let \(d=391/1000,\ c=441/1000,\ s=\sqrt{1-c^2},\ a=41/250,\ b=17/125\). Start with the parallelogram having vertices
\[
 A=(0,0),\quad B=(1,0),\quad D=d(c,s),\quad C=B+D.
\]
Remove the triangle at \(A\) whose two legs along \(AB\) and \(AD\) have lengths \(a\) and \(b\), respectively, and do the same at the opposite corner \(C\). The six retained corners in counterclockwise order are
\[
 v_0=(a,0),\quad v_1=B,\quad v_2=C-b(c,s),\quad
 v_3=C-(a,0),\quad v_4=D,\quad v_5=b(c,s).
\]
The area is \((d-ab)s\). Its halving poles are \(p_0=(217/500,0)\) and its half-turn mate \(p_1=B+D-p_0\). If \(m_j\) is the perimeter reflection mate of \(v_j\), the ordered marked boundary is
\[
  v_5,v_0,p_0,m_0,m_5,v_1,m_4,v_2,v_3,p_1,m_3,m_2,v_4,m_1.
\]
The zero-based triples of the 12 planar triangles are
\[
 \begin{gathered}
(0,1,13),\ (1,2,13),\ (2,11,13),\ (2,10,11),\ (2,9,10),\ (2,3,9),\\
(3,4,9),\ (4,6,9),\ (4,5,6),\ (6,8,9),\ (6,7,8),\ (11,12,13).
\end{gathered}
\]
The checker verifies the cyclic order, orientation of every triangle, all 14 boundary incidences and the two opposite incidences for every interior chord. It checks that each interior chord has its midpoint strictly inside the hexagon and that no two chords have alternating endpoints. These checks certify a triangulation of the sheet. The source midpoint arclengths are computed exactly from the repeated side triple \(1-a,d-b,\sqrt{a^2+b^2-2abc}\). Each identified seam interval joins its two true arclength mates.

The eight folded vertex labels, in the same order as the 14 marks, are
\[
 6,0,4,0,6,1,3,7,2,5,2,7,3,1.
\]
The planar net is invariant under adding 7 to the marked index modulo 14, the source half-turn. The resulting spatial pairs are \(0\leftrightarrow2\), \(1\leftrightarrow3\), \(4\leftrightarrow5\), \(6\leftrightarrow7\). Put the first pair on the first coordinate axis in the plane of third-coordinate value zero, and write their coordinates as \((\pm x_1,0,0)\). Use \((\pm x_2,\pm x_3,x_4)\), \((\pm x_5,\pm x_6,x_7)\), \((\pm x_8,\pm x_9,x_{10})\) for the other three pairs. Then it suffices to solve the ten equations matching an edge-square from each half-turn orbit to its prescribed source value.

The line-by-line checker uses signed BigInt intervals with denominators \(2^{104}\). A proposed numerical center \(x_*\), approximate inverse \(A\), and coordinate box \(U\) of radius \(2^{-26}\) are not trusted as results. For the exact length residual \(F\), it checks
\[
 E=I-A\,DF(U),\qquad \|E\|_\infty<1,\qquad
 x_*-AF(x_*)+E(U-x_*)\subset\operatorname{int}(U).
\]
The first bound makes \(A\) invertible and the inclusion gives an exact root by contraction. Every candidate triangle is strictly supporting for every \(x\in U\), checked directly by oriented determinants against every other spatial label. The hull has at most \(2\cdot8-4=12\) facets by Euler’s formula; the 12 distinct supporting triangles therefore exhaust its boundary. The aligned boundary pairs have exactly the same side lengths by arclength reflection, and the half-turn identifies all remaining edge-length tests. The triangulated boundary is consequently isometric to the glued sheet and is its convex realization by Alexandrov’s uniqueness theorem. Finally the checker sums absolute tetrahedral determinants to the spatial vertex centroid and divides by six and by the source area to power \(3/2\), giving the stated interval. Both displayed decimal endpoints are checked as rationals.

# Reproducing the certificate

Replay: `node verify_beveled_hexagon_strong.js`. The package certifies this explicit construction, not optimality among hexagons or arbitrary sheets.


# References

Joseph Malkevitch, [Perimeter-Halving Volume Maximization, TOPP Problem 62](https://topp.openproblem.net/p62), 2002.

Erik D. Demaine and Joseph O’Rourke, *Geometric Folding Algorithms: Linkages, Origami, Polyhedra*, Cambridge University Press, 2007.

[Earlier rectangle construction and general upper bound](https://mathnotslop.github.io/notes/topp62-rectangle-volume-lower-bound/).

