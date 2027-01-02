Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 550

# Genus interpolation with two disjoint essential cycles (1998 archive)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First published 22 December 2026; revised 2 January 2027.

## Abstract

We prove the cellular orientable version of Mohar and Robertson's second cycle interpolation conjecture in the 1998 problem archive. For a finite connected graph, the cellular orientable genera admitting two vertex-disjoint essential cycles, if nonempty, form an upper interval ending at the maximum orientable genus. The same holds for any fixed vertex-disjoint family of cycles that can all be nonseparating in one embedding. Each cycle is required to be nonseparating individually, not the complement of the entire family.

In the problem archive conventionally dated 1998, Mohar and Robertson [9] ask whether, if a graph embeds in orientable surfaces of genera $h$ and $g$ each with two disjoint essential cycles, it has such an embedding at every intermediate genus. We address their second conjecture, not the first about prescribed separating genera within an embedding. By a cycle we mean an embedded graph circle, including a loop or a two-edge cycle in a multigraph; essential means noncontractible.

The source does not explicitly require cellularity. Without it, the claim follows by attaching handles inside a disk disjoint from the lower-genus embedded graph. A continuous map to the original surface, identical outside that disk and extending the boundary map across the attached surface with one boundary, preserves the graph. For instance, use a collar to contract the boundary map within the original disk and send the rest to its center. A contraction of an original essential cycle in the new surface would give one in the original surface. The substantive question concerns cellular embeddings, where this operation is not allowed.

**Theorem 1.** Let $G$ be a finite connected graph, allowing loops and parallel edges. Among its cellular embeddings in closed connected orientable surfaces, the genera admitting two vertex-disjoint essential cycles form, if nonempty, an interval of integers ending at the maximum cellular orientable genus of $G$.

For any fixed vertex-disjoint family of graph cycles, the genera of cellular orientable embeddings in which each of these cycles is nonseparating also form such an upper interval, provided at least one such embedding exists.

A cellular embedding into a connected surface already requires the graph to be connected, since disks attached along boundary walks cannot join disconnected graph components. A connected edgeless graph is a point, with only cellular genus zero; the two-cycle property is impossible and the empty-family assertion trivial. We assume an edge in the proof below.

**Proof.** *Rotations and the intersection form.*
Let $D$ be the set of darts (edge ends) of $G$, and let $V$ be the mod-two cycle space, consisting of the binary edge vectors satisfying even incidence at every vertex, with both ends of a loop counted. Each dart $d$ carries the edge-coordinate covector $\ell_d\in V^*$, and we write $x_d=\ell_d(x)$ for $x\in V$. At each vertex the incident covectors sum to zero.

A rotation system $R$ specifies a cyclic list of darts at each vertex. The rotation principle of Heffter (1891) and Edmonds (1960), as presented in [5, Section 3.2.4, Theorem 3.2.3, p. 113], identifies these systems with cellular orientable embeddings: thicken vertices to discs and edges to ribbons, then cap the boundary components. Their face walks are the orbits of reversing the dart and taking the next one in the rotation [6, Proposition 2.2]. If $S_R$ is the resulting closed connected oriented surface, the Euler formula gives its genus

$$
2g(R)=2+|E(G)|-|V(G)|-\#\{\text{face orbits}\}.
$$

Here $V(G)$ is the vertex set, distinct from the vector space $V$. In particular, the right side is a nonnegative even integer.

On $V$ define the bilinear form over $\mathbb F_2$

$$
B_R(x,y)=\sum_v\sum_{d<_{R_v}e}x_d y_e+
                 \sum_{f\in E(G)}x_fy_f.
 \tag{1}
$$

The first sum at $v$ uses any starting point of the cyclic list. Moving the first dart $d$ to the end changes the local sum by

$$
x_d\sum_{e\ne d}y_e+y_d\sum_{e\ne d}x_e=0
$$

by even incidence at $v$. Thus the form is independent of the starting points. It is alternating: if $x$ selects $2m$ ends at a vertex then the local diagonal term is $\binom{2m}{2}=m$ modulo two. Summing these halves of selected incidences counts each selected edge once, exactly canceled by the edge term.

This form is the pullback of the mod-two intersection form of $S_R$. Here is the local calculation, using the usual perturbation of cycles along common paths [4, Crossing Numbers]. Represent each of the two graph cycles $x,y$ by strands of one color running along the selected ribbons; on a shared edge take parallel strands. Pair the even number of endpoints of each color inside each vertex disc by chords. These closed strands represent the original mod-two cycles. Two chords of different colors cross with odd parity exactly when their endpoints alternate around the disc. If the endpoints of the first chord are $a<b$ and of the other $c<d$ in the linear boundary order, this parity is

$$
[a<c]+[a<d]+[b<c]+[b<d]\pmod 2,
$$

where brackets denote the indicators of the comparisons. Summing over the chords gives precisely the first sum of (1) for distinct darts. When both colors occupy the same ribbon, their tiny parallel strands have opposite boundary orders at its two ends, so exactly one same-dart comparison per shared edge contributes the second sum. This also applies when the edge is a loop. The strands do not cross in the ribbons themselves; all these contributions are counted within the discs. Hence (1) computes the actual geometric intersection parity.

Cellular homology gives the surjective cycle map

$$
p_R:V\longrightarrow H_1(S_R;\mathbb F_2).
$$

Its target is the quotient of the graph cycle space by the boundaries of the faces [7, Section 2.2]. This homology has dimension $2g(R)$ [7, Example 2.36, p. 141], and its intersection form is perfect by Poincaré duality over the field $\mathbb F_2$ [7, Theorem 3.30, p. 241]. Since $B_R$ is the pullback of this form under the surjection, we have

$$
\operatorname{rank} B_R=2g(R).
 \tag{2}
$$

Mohar [8, Theorem 3.1, p. 137 and the homology remark on p. 138] already relates genus to the rank of the overlap matrix associated with a spanning tree and identifies its row space with first homology. He credits Goldstein–Turner (1979) for the orientable case. We use the pairing on the entire cycle space so that the changes due to marked dart exchanges can be read directly from (1).

A simple graph circle $c$ is separating exactly when $p_R(c)=0$: if it separates, it bounds the sum of the faces on one side, whereas if it does not, a transverse closed curve can be drawn crossing it once. In particular $c$ is nonseparating exactly when its row $B_R(c,-)$ is nonzero [4, Separating Cycles].

Swapping adjacent darts $d,e$ changes $B_R$ by $\ell_d\wedge\ell_e$, where

$$
(u\wedge w)(x,y)=u(x)w(y)+w(x)u(y).
$$

Only the corresponding ordered terms in (1) change. The wedge has rank at most two, and adding it changes rank by at most two by rank subadditivity in both directions. By (2) a swap changes the genus by at most one.

*Replacing essential separating circles.*
Cut along any simple graph circle. In the rotation data the regions of the cut surface correspond exactly to the components obtained by joining face orbits across edges not in the circle. Every region contains face interiors; paths in a region can be perturbed away from vertices and cross only uncut edges. When the cut separates, the closures of the two regions have one boundary circle each, with the corresponding vertices, edges and faces as cells. Boundary edges and vertices appear in the cell counts of both sides. A separating circle is essential precisely when neither closed side has Euler characteristic one: by the surface classification, a connected orientable surface of genus $s$ with one boundary component has Euler characteristic $1-2s$, and is a disk when $s=0$ [3, Section 7.6]. A nullhomotopic simple circle bounds a disk [2, Theorem 1.7, p. 85]. A nonseparating circle is automatically essential.

Suppose two essential circles are disjoint and one of them separates. The other lies in only one cut region, since it is connected and disjoint from the cut boundary. Choose the closed side away from it. That side has positive genus and hence nonzero first homology. The boundary circle has zero homology class on each side, as the boundary of the sum of its faces. Mayer–Vietoris for the two side subcomplexes [7, Section 2.2, pp. 149–150] therefore makes the first homology of either side inject into ambient homology. The side's graph 1-skeleton surjects onto its first homology by cellular homology. An even subgraph is a union of edge-disjoint simple circles, obtained by following unused edges until a circle closes, removing it, and repeating [4, Cycles and Boundaries]. Thus at least one circle supported on the chosen side has nonzero ambient class. It is nonseparating and vertex-disjoint from the other original circle. Replace the first by it. If the other still separates, apply the same argument again relative to this replacement. We now have two vertex-disjoint nonseparating circles in the same embedding. The converse is immediate, so the two existential properties are equivalent in each cellular embedding.

*Interpolation for a fixed family.*
Fix a vertex-disjoint family of circles, each with a nonzero row in both endpoint rotations. Such a family is finite because its members have nonempty disjoint vertex sets. At a vertex on a marked circle distinguish its two cycle darts $a,b$, and start the cyclic list after $b$, writing it as $L,a,R,b$ with lists $L,R$ of off-cycle darts. Every off-cycle covector there vanishes on all marked circles; at an unmarked vertex all covectors vanish on the marks. Thus within-side adjacent swaps, and swaps at unmarked vertices, preserve all marked rows.

At a marked vertex the variable part of the row $B_R(c,-)$ for that mark is the sum of the covectors of the off-cycle darts in $R$: in the first sum of (1), only $a,b$ have nonzero coefficient at $c$, and $b$ has empty suffix, while the contribution of the other cycle dart is fixed. Summed over the vertices of the mark, the row difference between two layouts is therefore the sum of the covectors of the darts whose side has changed.

Process one mark at a time. Let $r\ne0$ be its current row. If a dart with wrong side has covector $w\ne r$, move it across $a$; the row becomes $r+w\ne0$. If all the remaining wrong-side covectors equal $r$, their number must be even, because the target row is nonzero. Move any two of them at once. In either operation first reorder within each side to bring the selected darts next to $a$. Locally the list now has form $P,L',a,R',Q,b$, with selected lists $L',R'$. Exchange $L',R'$ across $a$, preserving the orders within those lists. The ordered comparisons in (1) give the change

$$
\ell_a\wedge(U+W)+U\wedge W,\qquad
 U=\sum_{d\in L'}\ell_d,\quad W=\sum_{d\in R'}\ell_d .
 \tag{3}
$$

Indeed, the only reversals are between the selected left and right darts and between them and $a$. All selected covectors equal a common $w$, so $U\wedge W=0$. The change is a single wedge against $w$. When the two darts are at different vertices, their changes also sum to a single wedge against $w$. Hence between the retained rotations the genus changes by at most one. For a paired move the intermediate single swaps need not retain the nonzero row and are not included in the retained chain. The row changes by $w$ in a single move or by $w+w=0$ in a paired move, while all other marked rows stay fixed.

Each step strictly reduces the number of wrong-side darts, and the operations at this mark leave all other marks' layouts unchanged. Once all sides match their targets, sort each side and each unowned vertex list by adjacent swaps. The entire finite chain retains every marked row and successive genera differ by at most one. Thus every integer between the endpoint genera occurs; the chain need not be monotone.

*Activation at maximum genus.*
The rotation set is finite and nonempty, so there is a maximum-genus rotation. Fix a marked family having all rows nonzero in some known rotation and begin at a maximum-genus one. If a marked row is zero, comparison with the known rotation by the side-difference formula gives some off-cycle dart $d$ with wrong side and nonzero covector $w=\ell_d$. Move it across $a$ to the opposite side, immediately adjacent to $a$ there. The intervening block along the list includes $a$ and otherwise only off-cycle darts; its covector sum $u$ has value one on the marked cycle. The ordered comparison formula gives $B'=B+u\wedge w$. Since $w(c)=0$ for this mark $c$, its row becomes $w\ne0$. Every other marked row is unchanged.

This activation cannot decrease rank. More generally, suppose $B'=B+u\wedge w$ and a zero row at $c$ for $B$ becomes nonzero for $B'$. At least one of $u(c),w(c)$ is nonzero; interchange the covectors if necessary to obtain $u(c)=1$. The linear map

$$
P(x)=x-u(x)c
$$

takes values in $\ker u$. Pulling $B'$ back by $P$ gives $B$, since the wedge vanishes on the projected vectors and $c$ lies in the radical of the alternating form $B$. Therefore

$$
\operatorname{rank} B\le\operatorname{rank}B'.
$$

Since the starting rotation had maximum genus, (2) shows that the genus is unchanged. Activating missing marks one by one produces a maximum-genus rotation in which every marked circle is nonseparating. The interpolation argument with this rotation proves the upper-interval assertion for the fixed family. For the two-essential-circle property choose nonseparating replacements of the two circles from any feasible embedding and apply the family assertion. In either case the least feasible genus exists because genera are nonnegative integers. This proves both interval statements and the original cellular interpolation. □

## Related work

Duke [1, Theorem 3.2, p. 819] proved unconstrained orientable genus interpolation for finite connected simple graphs. Mohar and Robertson's toroidal-map classification [10] ([author preprint](https://www.sfu.ca/~mohar/Reprints/1993/BM93_DSDMTC9_Robertson_ToroidalMaps.pdf)) and later structural results for disjoint essential cycles [11] address restrictions on a given embedding or graphs for which the cycles are unavoidable. The upper-interval assertion here keeps cycle constraints in changing embeddings. No firstness claim is made.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/60361c4db19fe6056f982b4aa2659f307a8a1ddf/results/graph-theory/mohar-robertson-essential-cycle-interpolation/lean) proves the concrete dart, rotation, face and cut-side model, all pairing-algebra and rank estimates, the replacement of the separating pair, the finite paths and the two upper-interval statements relative to one explicit classical topology input, `GeometryInput`. It requires, for each valid rotation of a finite connected graph with an edge, the following data in homology coordinates $H=\mathbb F_2^{2g(R)}$.

First, a linear surjection $p:V\to H$ and a perfect pairing $J$ on $H$, with $B_R(x,y)=J(px,py)$ for all $x,y$; and, for every graph circle $c$, $pc=0$ if and only if its cut separates. The rotation theorem, cellular homology and Poincaré duality supply $p,J$ and perfection; the chord calculation (1) gives the stated pullback, and the boundary/transverse-curve criterion gives separation.

Second, for each separating circle and closed cut side whose Euler characteristic is not one, let $U$ be the span of the graph-circle vectors with vertices in the side's vertex set. The input requires some positive integer $s$ and an injective linear map

$$
j:\mathbb F_2^s\longrightarrow H,\qquad
 \operatorname{im}j\subseteq p(U).
$$

The side classification and Mayer–Vietoris argument above supply this inclusion of its nonzero first homology. The side 1-skeleton generates its homology by cellular surjectivity and graph-cycle decomposition. Its circles are among those defining $U$, even if the vertex-set condition includes extra edges. The needed disjointness of the side away from the other circle is proved in the finite cut model, not an extra assumption.

These specializations of classical surface topology, with references in the proof, justify all the data on paper; the geometric surface realization and its homology are not constructed in Lean. No interpolation or safe-swap theorem is assumed. The connected edgeless case is checked separately, and the noncellular handle observation is paper-only. All 20 accepted modules were independently replayed and the 32 named axiom checks use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the intersection-form and cycle-replacement argument, revised the proof and formalized its finite algebraic and combinatorial core.

## AI Reviewers

A separate OpenAI Dot review reconstructed the proof, checked the classical topology inputs and original source scope, and independently replayed the 20 accepted modules. This is AI review.

## Revision history

The revision makes the absolute pairing formula explicit, groups paired exchanges, uses a projection for rank activation, and applies the essential-circle replacement sequentially. The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/graph-theory/mohar-robertson-essential-cycle-interpolation/note.pdf) remains accessible.

## References

[1] Richard A. Duke. The genus, regional number, and Betti number of a graph. *Canadian Journal of Mathematics*, 18:817–822, 1966.
[doi:10.4153/CJM-1966-081-6](https://doi.org/10.4153/CJM-1966-081-6)

[2] D. B. A. Epstein. Curves on 2-manifolds and isotopies. *Acta Mathematica*, 115:83–107, 1966.
[doi:10.1007/BF02392203](https://doi.org/10.1007/BF02392203)

[3] Jeff Erickson. [Surface Classification](https://jeffe.cs.illinois.edu/teaching/comptop/2017/chapters/07-surface-classification.pdf). Computational topology lecture notes, 2017.

[4] Jeff Erickson. [Systems of Cycles and Homology](https://jeffe.cs.illinois.edu/teaching/comptop/2023/notes/22a-homology.html). Computational topology lecture notes, 2023.

[5] Jonathan L. Gross and Thomas W. Tucker. [*Topological Graph Theory*](https://www.cs.columbia.edu/~tim/teaching/cs4203/TGT-RotationSystems.pdf). Wiley-Interscience Series in Discrete Mathematics and Optimization. Wiley, New York, 1987.

[6] Jonathan L. Gross and Thomas W. Tucker. Enumerating graph embeddings and partial-duals by genus and Euler genus. *Enumerative Combinatorics and Applications*, 1(1):S2S1, 2021.
[doi:10.54550/ECA2021V1S1S1](https://doi.org/10.54550/ECA2021V1S1S1)

[7] Allen Hatcher. [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/ATpage.html). Cambridge University Press, 2002.

[8] Bojan Mohar. An obstruction to embedding graphs in surfaces. *Discrete Mathematics*, 78(1–2):135–142, 1989.
[doi:10.1016/0012-365X(89)90170-2](https://doi.org/10.1016/0012-365X(89)90170-2)

[9] Bojan Mohar. [Interpolation conjectures on separating cycles in embedded graphs](https://users.fmf.uni-lj.si/mohar/Problems/INTCYCLE.HTM). Dan Archdeacon's Problems in Topological Graph Theory archive, 1998.

[10] Bojan Mohar and Neil Robertson. Disjoint essential circuits in toroidal maps. In William T. Trotter, editor, *Planar Graphs*, volume 9 of *DIMACS Series in Discrete Mathematics and Theoretical Computer Science*, pages 109–130. American Mathematical Society, Providence, RI, 1993.
[doi:10.1090/dimacs/009/10](https://doi.org/10.1090/dimacs/009/10)

[11] Bojan Mohar and Neil Robertson. Disjoint essential cycles. *Journal of Combinatorial Theory, Series B*, 68(2):324–349, 1996.
[doi:10.1006/JCTB.1996.0073](https://doi.org/10.1006/JCTB.1996.0073)
