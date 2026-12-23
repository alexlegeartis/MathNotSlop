# The questions

O’Rourke introduced inside-out dissections by asking that the perimeter of a polygon be moved to internal cuts in a congruent copy (O’Rourke 2014). On November 6, 2014, Chow asked whether the construction of Abbott et al. (Abbott et al. 2012) could be strengthened to yield a dissection *simultaneously hinged and inside-out* (Chow 2014). In June 2021 Nandakumar asked what changes if *no* point on one outer boundary can remain on the other, specifically for the Wallace–Bolyai–Gerwien theorem and Tarski circle squaring (Nandakumar 2021); his 2023 post also suggested the strict existence assertion for a prescribed equal-area polygonal pair (Nandakumar 2023).

We answer the polygonal question even with hinges and exact continuous planar motion. The prior congruent-copy construction of Akpanya, Rivkin and Stock is unhinged and excludes common boundary segments, not all common boundary points (Akpanya, Rivkin, and Stock 2025). Eppstein’s hinged mirror dissections address a distinct family (Eppstein 2001). We do not require *every* seam to become exterior or the hinges to lie on the two perimeters, as in the reversibility problem (Akiyama, Langerman, and Matsunaga 2016), and we do not optimize the piece count.



**Theorem 1**. *Two closed simple polygonal disks of equal positive area have a common finite polygonal dissection by vertex-hinged pieces, with continuous planar motion between the two assemblies keeping the interiors disjoint. Every piece meeting the outer boundary of one assembly lies wholly in the interior of the other.*



# Exchange the collars

Let the two disks be $P$ and $Q$. Construct a simple polygonal collar inside each boundary. For example, triangulate the disk by diagonals, reproduce their combinatorial pattern on a regular polygon, and use the affine homeomorphism on each template triangle. The resulting finite piecewise affine homeomorphism is Lipschitz. In the template, take the collar between the polygon and its homothetic inward copy of ratio $1-\delta$, and divide it radially at subdivisions of the outer edges of length at most $\delta$, including the corners. The image is a collar tiled by $O(\delta^{-1})$ simple polygonal cells of diameter $O(\delta)$. The inner interface of every cell has a straight subsegment of positive length, and the closed inner disk is strictly interior to the original polygon.

For each collar tile $K$, attach a small triangular tab $U$ on the inner-disk side of a subsegment of that inner interface, choosing the base away from the interface endpoints. Mark a point $a$ in the relative interior of the base. Choose the tabs mutually disjoint and of diameter $O(\delta)$. In the collar’s home disk, $K\cup U$ is a simple polygonal module. The same module will have a foreign position strictly inside the other disk. To place all foreign modules, fix a small interior square in each disk and choose $\delta$ small. The square has $\Omega(\delta^{-2})$ separated square slots of side a sufficiently large fixed multiple of $\delta$, and there are only $O(\delta^{-1})$ modules, each fitting in one slot by a translation. The slots are disjoint from the home collars and tabs.

Temporarily exclude both the collar tiles and their tabs. The remaining closed polygonal cores before tab restoration have equal areas and connected interiors: the foreign modules leave separated interior holes, whereas the home tabs leave disjoint triangular notches along the inner contour. The Wallace–Bolyai–Gerwien theorem gives a common orientation-preserving polygonal dissection of these remainders. To reduce domains with holes to the ordinary form of the theorem, triangulate both domains, cut the ordered triangle-area lists at the same cumulative breakpoints, then use the ordinary theorem for each matched equal-area cell.

Restore the tabs, but not the collar tiles. Each core is now strictly inside its ambient disk and the two cores have the same labelled pieces, including intact tabs. The piece-adjacency graph through positive-length edges in each core is connected. Indeed the core is an inner disk with finitely many separated foreign tile holes, so a curve in its connected interior can cross its finite subdivision transversely away from vertices. Choose a spanning tree and hinge adjacent pieces at distinct relative interior points of shared side segments, treating these points as flat vertices. No hinge is chosen at one of the marked base points $a$. We will attach the collar tiles to their tab points only *after* making a common refinement of the two cores.

# Keep the attachment points in the hinged refinement



**Lemma 1**. *Let $F_0,F_1$ be two tree-like hinged figures on the same oriented labelled polygonal pieces. Mark finitely many relative interior side points of these coarse pieces, away from all hinge sites of $F_0$ and $F_1$. There is a common refinement in which, for every mark, a specified material vertex has that marked coarse position in both refining maps. The marked vertices can be left free of mechanical hinges.*





*Proof.* Use the sequence of rooted movements in Lemma 4 of Abbott et al. (Abbott et al. 2012, 158–60). The two moves in each step use only current and prescribed target hinge sites, so no movement hinge or scan endpoint is a mark. Use the actual refinement construction of their Lemma 5, specifically Section 3.4.3. We explain the additional local choice needed to safeguard the marked vertices.

In their Step 2 the coarse contour arc in the parent subtree pulls back to edges in the refined pieces. The maximal consecutive portions $S_j$ of the actual contour are formed from those edges. Each traversed edge can be subdivided into arbitrarily short segments; a pair of shallow isosceles triangles is shaved along the two halves of each segment. The triangles form chains, attached to the stationary part at the last vertices of the $S_j$. The small triangle sweeps occur at the first vertices of the $S_j$ after the first portion, and at preimages of the moved hinge in Step 3. Arbitrarily small half-edge lengths and base angles allow these sweeps and the subsequent corner cuts to be localized arbitrarily closely to their sites. The alternate placement exchanges chains, not the stationary remainders (Abbott et al. 2012, 166–68).

Before the first scan through a mark, keep a small relative neighborhood of it in its original material. Cuts of that piece not based at the mark can be chosen shallow or small enough to leave such a neighborhood. If the coarse contour first passes through the mark, both its local sides lie in the same actual piece, because this neighborhood is still intact. Declare the mark itself to be an extra flat vertex *before* subdividing the edges in the scan. The mark lies strictly inside one $S_j$, not at a sweep site, a jump between actual pieces, or an end where the strip chain is attached to the stationary part. The two shallow triangles at the mark leave a positive-angle stationary wedge between their oblique sides. The wedge’s vertex is the same material point, at the same position in the coarse piece in both refining maps. The strip chain may have an internal hinge at the mark’s geometric position, but it does not attach to this stationary vertex there.

On later scans the stationary wedge supplies no traversed edge incident to this vertex: near the mark it meets the coarse side only at the vertex itself. An isolated preimage vertex creates neither an $S_j$ edge nor an endpoint of an edge portion. Thus no strip, sweep or new hinge is based at this stationary vertex. Cuts elsewhere can again be chosen to avoid a small neighborhood. This works at all finitely many marks by choosing disjoint neighborhoods in each affected material piece and taking the smallest admissible free-region constants. A mark never traversed can finally be declared a flat vertex. This preserves the marked material vertex and leaves it mechanically unhinged throughout. ◻



Apply the lemma to the core trees and their tab marks. Attach each collar tile as a new leaf at the safeguarded material vertex of its tab. The two prescribed core configurations then extend to the full $P$ and $Q$ assemblies. Each added hinge is between exactly two pieces and introduces no cyclic-order choice. The collar pieces are absent during all boundary scans; in particular, we did not assume that a depth-first contour in a hinged tree can skip an attached leaf.

Every $P$-boundary point lies only on pieces of the home $P$ collar, whose positions are wholly inside $Q$, and conversely. This includes shared endpoints because the cores are compactly interior and the foreign slots have positive clearance. Finally apply Theorem 9 of Abbott et al. (Abbott et al. 2012, 168) to the fixed augmented figure. It refines that one figure to allow continuous motion without interior overlap. Its two imposed configurations are obtained by the same physical subdivision of each piece of the augmented figure. The smaller pieces therefore inherit the same boundary separation. This proves the theorem.

# Strictly inside-out circle squaring



**Theorem 2**. *A closed disk and a closed square of equal positive area admit a strict inside-out equidecomposition by finitely many translations. Each piece is Jordan measurable and a Boolean combination of $F_\sigma$ sets.*





*Proof.* For the disk use a thin annulus divided into $O(\delta^{-1})$ sectors of diameter $O(\delta)$, and for the square use its polygonal collar. Assign shared cut points by a finite half-open convention so that each original boundary point belongs to just one collar piece. Translate the pieces of each collar into separated interior square slots in the other shape, as before, now without tabs or hinges. The remaining sets have the same positive area. They are finite Boolean combinations of open and closed sets (so are both $F_\sigma$ and $G_\delta$), and their boundaries are contained in finitely many line segments and circles. Thus both boundaries have upper Minkowski dimension at most $1$.

Apply Máthé–Noel–Pikhurko’s general translational equidecomposition theorem to these two residual sets (Máthé, Noel, and Pikhurko 2026, Theorem 1.3(a,b) and the discussion immediately following it). It gives pieces of boundary upper Minkowski dimension less than $2$ and Borel complexity a Boolean combination of $F_\sigma$ sets. The collar pieces already have these properties, and their translations move every point of each outer boundary into the opposite interior. Combining the two collar exchanges with the residual equidecomposition gives the result. No hinges, Jordan-domain pieces, or positivity of the area of each piece are asserted in this circle-squaring result. ◻



# AI Usage

OpenAI Dot developed the collar exchange, matched tabs, and protected-point refinement of the rooted-movement construction, and applied the residual equidecomposition theorem to the strict circle-squaring question. There is no numerical search or formal verification in the proof.

# AI Reviewers

An independent OpenAI reviewer checked the collar and core geometry, the first and later scans at a protected vertex against the original refinement construction, the preservation of boundary separation under continuous refinement, and the Borel and boundary-dimension hypotheses for the residual circle squaring.





Abbott, Timothy G., Zachary Abel, David Charlton, Erik D. Demaine, Martin L. Demaine, and Scott Duke Kominers. 2012. “Hinged Dissections Exist.” *Discrete & Computational Geometry* 47 (1): 150–86. <https://doi.org/10.1007/s00454-010-9305-9>.





Akiyama, Jin, Stefan Langerman, and Kiyoko Matsunaga. 2016. “Reversible Nets of Polyhedra.” In *Discrete and Computational Geometry and Graphs, JCDCGG 2015*. <https://arxiv.org/abs/1607.00538>.





Akpanya, Reymond, Adi Rivkin, and Frederick Stock. 2025. “Inside-Out Dissections of Polygons and Polyhedra.” In *Proceedings of the 37th Canadian Conference on Computational Geometry*. <https://cccg.ca/proceedings/2025/CCCG2025-Proceedings.pdf#page=82>.





Chow, Timothy Y. 2014. “Comment on O’Rourke, Inside-out polygonal dissections.” MathOverflow, November 6. <https://mathoverflow.net/questions/186332/inside-out-polygonal-dissections>.





Eppstein, David. 2001. “Hinged Kite Mirror Dissection.” arXiv:cs/0106032. <https://arxiv.org/abs/cs/0106032>.





Máthé, András, Jonathan A. Noel, and Oleg Pikhurko. 2026. “Circle Squaring with Pieces of Small Boundary and Low Borel Complexity.” *Advances in Mathematics* 484: 110685. <https://doi.org/10.1016/j.aim.2025.110685>.





Nandakumar, R. 2021. “Further Queries on Inside-Out Polygonal Dissections.” MathOverflow question 394823. <https://mathoverflow.net/questions/394823/further-queries-on-inside-out-polygonal-dissections>.





———. 2023. “Inside-Out Dissections of Polygons: A Generalization.” MathOverflow question 442965. <https://mathoverflow.net/questions/442965/inside-out-dissections-of-polygons-a-generalization>.





O’Rourke, Joseph. 2014. “Inside-Out Polygonal Dissections.” MathOverflow question 186332. <https://mathoverflow.net/questions/186332/inside-out-polygonal-dissections>.




