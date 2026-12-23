# Cut line and punch point

Demaine and O’Rourke ask whether a flat fold aligning a polygon’s edges to a line can also send all its vertices to a common point (Demaine and O’Rourke 2007, sec. 17.2.8, p. 278). Literal alignment, without an exclusion at the common point, can already be obtained from a fold-and-cut state: fold all layers on the perpendicular bisector of the extreme remaining vertex images until those images coalesce. This can also send unwanted edge points to the common point. We require both preimages to be exact in one folded state.



**Theorem 1**. *Let $P$ be a simple polygon strictly inside a rectangular sheet $S$, with vertex set $V$. There is a noncrossing flat folded state of $S$ with folded map $f:S\to\mathbb R^2$, a line $\ell$, and a point $q\in\ell$ such that $$f^{-1}(\ell)=\partial P,\qquad f^{-1}(\{q\})=V.$$*



Restriction gives the result also for polygon-shaped paper. Asao et al. prove the independent fold-and-punch theorem for arbitrary prescribed finite point sets (Asao et al. 2017); their theorem does not impose a simultaneous cut-line preimage. This note treats simple polygons, not arbitrary complexes in the broader question of (Demaine and O’Rourke 2007, sec. 26.2, p. 438). The result is a static flat folded state with a valid layer order, not a continuous motion from the unfolded sheet.

# Prescribing the corner radii

We use the *corrected* disk-packing fold-and-cut construction in (Demaine and O’Rourke 2007, secs. 17.2.1–17.2.6). Bern, Demaine, Eppstein, and Hayes introduced the disk packing and matched ribbon sectors (Bern et al. 2001, sec. 2 and 5, Figure 7). For layer order we use the 2007 correction, whose same-direction molecules and sink folds avoid the older opposed-molecule obstruction (Demaine and O’Rourke 2007, 263, footnote 2).

Choose $R>0$ so small that radius-$R$ disks at the vertices are mutually disjoint, avoid nonincident polygon edges and the sheet boundary, and leave positive uncovered length on each polygon edge. After deleting the two endpoint radii, the remaining closed segments on different edges are disjoint. Partition each into sufficiently short intervals and use their diameter disks. Their radii are all strictly less than $R$. Finiteness and separation give strict noncontact between disks on different edge chains and between each chain and nonincident corner disks; the intended contacts along an edge are tangencies. The radii of these disks cover every polygon edge. Choose the sheet-boundary packing separately, as in the usual construction.

Take an offset ribbon of half-width $\varepsilon>0$. At a face sector of angle $\alpha$, the miter shifts along the bisector by $\varepsilon/\sin(\alpha/2)$. The longitudinal shift on either incident edge is the signed $\varepsilon\cot(\alpha/2)$. Replace the corner disk by the sector centered at that miter with radius $R-\varepsilon\cot(\alpha/2)$; the two tangencies stay at the perpendicular translates of their original marks. The opposite side uses angle $2\pi-\alpha$. An ordinary edge disk is simply translated perpendicularly and cut into the appropriate half disks. A marked straight vertex, if present, uses zero longitudinal shift. For small enough $\varepsilon$ the radii remain positive, the ribbon is embedded, and all strict packing clearances persist. Thus this is admissible matched boundary data for the usual completion of gaps and molecule construction. Gap filling leaves the protected boundary radial intervals unchanged.

# The horizontal coordinate is exact

Recall the relevant geometry of the corrected construction. The perpendicular creases from the tangencies of any one molecule fold to its common vertical spine. The two radii along a molecule edge point away from this spine in the same direction after flattening. Gluing along such an edge aligns its tangency and therefore the spine axes. Attaching the ribbon extends the inner armpit edges below by $2\varepsilon$ for the outer attachment, retaining a common spine axis. See (Demaine and O’Rourke 2007, sec. 17.2.4, Figure 17.17, and Section 17.2.5 Part 2, pp. 272–273). In the folded coordinates $(X,Y)$ choose the axis $X=0$ and lower and upper ribbon bases $Y=0$ and $Y=2\varepsilon$. Exterior sink folds keep those bases fixed and bring the exterior molecule interiors below the cut line at $Y=\varepsilon$; the interior molecules are above it. Thus the cut-line preimage is exactly $\partial P$, as in the original construction.

Consider one radius interval of the original polygon edge and the ribbon cell between its two offset copies. In source coordinates $(s,t)$, $s$ is distance along the edge from its tangency into that radius, and $t$ is the signed normal coordinate, positive toward the interior. This cell is the convex trapezoid between the two bases $t=\pm\varepsilon$; the tangency join is perpendicular, and the opposite join is either perpendicular or a miter. Its two positive-length bases are already mapped by the same plane isometry $$T(s,t)=(s,t+\varepsilon).$$ Indeed their tangencies both have horizontal coordinate zero, and their corresponding radii point in the same horizontal direction. This forces the map on the whole cell, without assuming the absence of an internal crease. Every point of the trapezoid is on a chord joining the two bases. If $a,b$ are the ends of any such chord, the folded distance $\lvert f(a)-f(b)\rvert=\lvert a-b\rvert$ is preserved. The folded map is 1-Lipschitz along the chord because each piece is mapped isometrically. Equality in the triangle inequality forces the map on that chord to be $T$. This also treats the part of a miter cell where a perpendicular segment would miss the short base.

Consequently, on the cut line the image of each original radius interval has $X$ equal to distance from its tangency. The largest $X$ is $R$, and it is attained exactly at original vertices: auxiliary diameter disks have radius strictly less than $R$, open corner radii have smaller distance than their corner endpoints, and no point outside the polygon boundary maps onto the cut line. Hence $\ell=\{Y=\varepsilon\}$ and $q=(R,\varepsilon)$ have the asserted preimages.

# AI Usage

OpenAI Dot developed the synchronized corner-radius prescription, the exact ribbon-coordinate argument, and the written proof. The noncrossing layer order is the cited corrected construction, not a new or computationally certified folding algorithm.

# AI Reviewers

An independent OpenAI reviewer checked the primary figures and construction, the offset-sector matching, the shared-axis and trapezoid arguments, and the scope of the exact-preimage claim.





Asao, Yasuhiko, Erik D. Demaine, Martin L. Demaine, Hideaki Hosaka, Akitoshi Kawamura, Tomohiro Tachi, and Kazune Takahashi. 2017. “Folding and Punching Paper.” *Journal of Information Processing* 25: 590–600. <https://doi.org/10.2197/ipsjjip.25.590>.





Bern, Marshall, Erik D. Demaine, David Eppstein, and Barry Hayes. 2001. “A Disk-Packing Algorithm for an Origami Magic Trick.” In *Origami 3: Proceedings of the Third International Meeting of Origami Science, Math, and Education*, edited by Thomas Hull, 17–28. A K Peters. <https://erikdemaine.org/papers/OSME2001b/paper.pdf>.





Demaine, Erik D., and Joseph O’Rourke. 2007. *Geometric Folding Algorithms: Linkages, Origami, Polyhedra*. Cambridge University Press. <https://doi.org/10.1017/CBO9780511735172.019>.




