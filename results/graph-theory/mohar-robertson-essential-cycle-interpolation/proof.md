# The question

> If a graph admits cellular orientable embeddings in genera $h$ and $g$ each containing two vertex-disjoint essential cycles, does it admit such an embedding at every intermediate genus? *Mohar and Robertson (1998 archive), (Mohar 1998). Paraphrased.*

The second conjecture in Mohar’s entry on interpolation of essential cycles in the 1998 Archdeacon archive asks: if a graph embeds in orientable surfaces of genera $h$ and $g$ with two disjoint essential cycles in each embedding, must it have such an embedding at every intermediate genus? (Mohar 1998) We use the usual cellular interpretation of genus interpolation for finite connected graphs. A cycle is an embedded circle, and essential means noncontractible. If embeddings are not required to be cellular, one can simply add handles away from the lower-genus embedded graph; compression back preserves essentiality of its original cycles. This is not the first conjecture in the same archive entry, about prescribed separating genera in a single fixed embedding.



**Theorem 1**. *If a connected finite graph has a cellular orientable embedding containing two vertex-disjoint essential cycles, then the genera of all such embeddings form an upper interval ending at its maximum orientable genus.*

*For any fixed vertex-disjoint family of cycles that can be simultaneously nonseparating, the genera of embeddings in which that family is simultaneously nonseparating also form an upper interval ending at the maximum orientable genus.*



# 1. From essential to nonseparating cycles

An essential separating circle in a closed orientable surface has positive genus on both sides, since a genus-zero side with one boundary component is a disk. For a graph cycle bounding such a side, the closed side is a union of cells of the embedding and its graph 1-skeleton surjects on its first homology. Its first homology injects into that of the whole surface: the boundary circle has trivial first homology image in either side, so this follows from Mayer–Vietoris. Consequently a graph 1-cycle on the side represents a nonzero ambient class. Decomposing that mod-2 graph cycle into simple cycles gives a nonseparating graph cycle on the side.

If one of two disjoint essential cycles separates and the other does not, use the closed side of the separating cycle away from the other and replace the separating cycle there. If both separate, the two closed outer sides, each chosen away from the other cycle, are disjoint and have positive genus. Replace both cycles there. Thus the two-cycle property is equivalent to the existence of two disjoint nonseparating cycles in the same embedding. We use this reduction only for two cycles.

# 2. Rotation changes and intersection forms

Write $V=H_1(G;\mathbb F_2)$ for the graph cycle space. A rotation system $R$ provides a cyclic order of darts (half-edges) at each vertex. Thickening vertices to disks and edges to untwisted bands, then capping the boundary circles, gives a cellular oriented surface $S_R$. Let $B_R$ be the mod-2 alternating intersection form on $V$ pulled back from $H_1(S_R;\mathbb F_2)$. The cellular inclusion induces a surjection on $H_1$, so $\operatorname{rank} B_R=2g(R)$. A graph cycle $c$ is nonseparating precisely when its row $B_R(c,\cdot)$ is nonzero.

Each dart $d$ has an edge-coordinate covector $\ell_d\in V^*$. The two darts of a loop give the same covector. At each vertex the incident covectors sum to zero by the graph cycle condition. An edge has zero covector precisely when it is a bridge.

Swapping adjacent darts $d,e$ at a vertex changes $B_R$ by $$\ell_d\wedge\ell_e,\qquad
  (u\wedge v)(x,y)=u(x)v(y)+v(x)u(y).$$ Indeed, represent two graph 1-cycles in the edge bands by parallel copies where both use the same edge. In the vertex disks pair the endpoints of each color in any fixed pairing and draw their chords. The resulting curves represent the specified graph 1-cycles, and their intersection parity inside each disk is the sum of alternating-endpoint tests on pairs of opposite-color chords. The adjacent transposition switches two clusters of endpoints, preserving their internal orders. It changes parity once for every opposite-color pair of endpoints switched, hence by $x_dy_e+y_dx_e$. Nothing else changes. In particular a swap changes rank by at most two and genus by at most one.

We will also use a rank fact. Suppose $B'=B+u\wedge v$ and a zero row at $c$ for $B$ becomes nonzero for $B'$. After changing basis in the plane of covectors we may take $u(c)=1$ and $v(c)=0$, so $B'(c,\cdot)=v$. The restrictions of $B$ and $B'$ to $\ker v$ coincide. Restricting an alternating form to a hyperplane can decrease its rank by at most two. For $B'$ the decrease is exactly two: $\ker v$ is the orthogonal hyperplane of $c$, and a vector $z$ with $v(z)=1$ splits off the symplectic plane $\langle c,z\rangle$. Thus $\operatorname{rank}B'\ge
\operatorname{rank}B$.

# 3. Interpolation for fixed nonseparating cycles

Fix vertex-disjoint cycles that are nonseparating in both endpoint rotations. At each vertex of one such cycle, choose a distinguished cycle dart $a$; write its cyclic list as $(a,L,b,R)$, where $b$ is the other cycle dart, and $L,R$ list the off-cycle darts on the two sides. Each off-cycle dart carries its side as a bit. Reordering within a side does not change the cycle row, by the swap formula. To toggle a dart’s bit, place it next to $a$ by within-side swaps and then move it past $a$. This changes the row by the dart’s covector, since $\ell_a(c)=1$ and the dart itself is off the cycle. No operation at this vertex affects the rows of the other fixed cycles.

Process the side bits that differ between the current and target rotations, one cycle at a time. If the current row is $r\ne0$, any remaining bit with covector $e\ne r$ can be toggled individually without making the row zero. If none can be toggled individually, the remaining covectors all equal $r$ and their count is even, since the target row is nonzero. Toggle two such bits in one step. At distinct vertices, after preparation the total change of form is $(\ell_{a_1}+\ell_{a_2})\wedge r$, of rank at most two. At the same vertex with the two darts on one side, place them consecutive next to $a$ and move $a$ past both; the wedge changes cancel. If they start on opposite sides, prepare the three consecutive darts $x,a,y$ and reverse their order to $y,a,x$. The total change is $\ell_a\wedge(\ell_x+\ell_y)+\ell_x\wedge\ell_y=0$, because $\ell_x=\ell_y$.

The endpoint rotations of each step therefore retain all the nonzero rows and differ in genus by at most one. After the bits match, sort the lists within each side and restore the target orders at vertices on none of the fixed cycles. Those moves preserve the rows as well. The resulting sequence of rotations realizes every genus between the endpoints for the same family.

# 4. Activation in a maximum-genus rotation

Take a fixed cycle that is nonseparating in some rotation but has zero row in the current one. There must be a nonzero off-cycle dart covector at one of its vertices. Otherwise no transposition anywhere could change its row: outside the cycle the row change is zero; on the cycle all off-cycle covectors would be zero and the two cycle covectors would be equal by incident parity. Adjacent transpositions connect all rotations, contradicting the existence of a nonzero row elsewhere.

At a vertex with such a dart, take the first nonzero off-cycle covector from a cycle dart on either side. Move it next to that cycle dart across the intervening zero covectors. These swaps leave the form unchanged. Swap it past the cycle dart to make the row nonzero. By the rank fact this does not lower genus, and no disjoint cycle’s row is affected. Thus, starting from a maximum-genus rotation, one can activate all the fixed cycles in turn without changing genus. Interpolation to that maximum proves the upper-interval statement for the fixed family, and Section 1 gives the result for the original essential-cycle question.

# Related Work

Duke proved unconstrained orientable genus interpolation (Duke 1966). Mohar and Robertson characterized the toroidal maps that contain two disjoint essential circuits (Mohar and Robertson 1993). These results concern, respectively, unmarked interpolation and a fixed genus-one map. Here the local change of the intersection form permits both cycle constraints to persist throughout the genus interval.

# AI Usage

OpenAI developed the reduction to disjoint nonseparating cycles, the intersection-form argument for activating them at maximum genus, and the paired swaps giving interpolation at arbitrary vertex degree.

# AI Reviewers

A separate OpenAI graph-theory reviewer checked the shared-dart intersection calculation, paired swaps at the same or different vertices, the rank argument, and the reduction to positive-genus sides. No computation is required.





Duke, Richard A. 1966. “The Genus, Regional Number, and Betti Number of a Graph.” *Canadian Journal of Mathematics* 18: 817–22.





Mohar, Bojan. 1998. “Interpolation Conjectures on Separating Cycles in Embedded Graphs.” Second conjecture, in Dan Archdeacon’s *Problems in Topological Graph Theory*, 1998 archive.





Mohar, Bojan, and Neil Robertson. 1993. “Disjoint Essential Circuits.” In *Graph Structure Theory*. Vol. 147. Contemporary Mathematics.




