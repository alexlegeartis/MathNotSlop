# Odd boundaries and minimal obstructions to word-representability

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

Recognizing a minimal forbidden induced subgraph for word-representability is $\mathrm{DP}$-complete, even on four-colorable graphs of maximum degree five. On the same class, recognizing word-representable graphs is NP-complete. We prove both assertions by encoding clauses with triangular prisms. For assemblies of complete graphs on four vertices joined by strips of prisms, we characterize word-representability and minimal obstructions by signs on triangular faces. For all finite graphs, a criterion using addition and parity-corrected halving of cycle boundaries generates a forbidden induced family, not a structural catalogue of all minimal graphs.

## The question

A finite simple graph is word-representable if some word using every vertex as a letter has the following property: two distinct letters alternate after all other letters are erased if and only if their vertices are adjacent.

Kitaev [1, §9] asked for a characterization by forbidden subgraphs. We give an induced-obstruction calculus: its three initial pieces and two arithmetic rules generate a forbidden family without testing orientations or words. The family is redundant. It does not give an explicit structural list of all minimal obstructions, a problem also discussed in [3]. Theorem 2 gives a two-parameter family of minimal obstructions. Theorems 3 and 4 classify a broader class built from triangular prisms. Theorem 5 shows that even recognizing the minimal obstructions is computationally hard.

## Generating forbidden induced subgraphs

Take a finite collection of pieces of the following types. A hole means a chordless cycle of length at least four. A diamond is $K_4$ minus one edge.

- A triangle, with boundary its three-cycle and cost $1$.
- A hole of length $k$, with boundary its cycle and cost $k-4$.
- A diamond, with boundary its outer four-cycle and cost $0$.

Choose either traversal of each boundary. Identify vertices in any way that keeps the vertices of each piece distinct and respects all of its required edges and nonedges. Thus every piece is induced. Complete the unspecified pairs arbitrarily. A piece can be used more than once.

A boundary is an integral circulation $Z$ on the resulting graph: fix reference directions on the edges, count each traversal with sign, and use coordinatewise arithmetic. Write $\epsilon(Z)=\sum_e Z_e\bmod 2$, independent of the reference directions. A record consists of a boundary $Z$ and a nonnegative integer cost $b$ of parity $\epsilon(Z)$.

- **Add:** from $(Z,b)$ and $(Z',b')$ form $(Z+Z',b+b')$.
- **Halve:** if all coefficients of $Z$ are even, form $(Z/2,c)$, where $c$ is the largest integer at most $b/2$ with parity $\epsilon(Z/2)$.

Stop just before a halving would give negative cost: the record has the form $(2W,0)$ with $\epsilon(W)=1$. Include every completed graph admitting such a finite derivation in the forbidden family. Equivalently, generate finite trees of these operations on the pieces, making compatible identifications and discarding trees failing an arithmetic test. No word or graph orientation is used to generate this family.

**Theorem 1.** A finite simple graph is word-representable if and only if it contains no induced copy of a graph in this family.

**Example.** In an odd wheel with rim length at least five, write $T_i$ for the triangular sectors, traversed consistently around the hub. Consecutive sectors have a diamond as union, so $T_i+T_{i+1}$ is available at cost zero. Summing around the wheel gives twice the odd rim at cost zero.

## The local orientation conditions

We use the theorem of Halldórsson, Kitaev and Pyatkin [2]: word-representability is equivalent to an acyclic orientation in which every directed path whose ends are adjacent spans a clique. Such orientations are called semi-transitive.

Write $s_e=1$ if an orientation follows the reference direction and $s_e=-1$ otherwise. We claim it is semi-transitive exactly when every initial record satisfies

$$
s\cdot Z\le b .
$$

Both traversals occur. A triangle requires acyclicity, and a hole or a diamond boundary requires at least two edges in each direction around it. These conditions are necessary. For sufficiency, a shortest directed cycle would be chordless, contradicting a triangle or hole test. In the acyclic orientation take a shortest directed path $v_0,\ldots,v_k$ with adjacent ends whose vertices do not span a clique. If the resulting cycle has no chord, it violates a hole test. Otherwise a chord $v_iv_j$, $i<j$, points forward. Both the interval from $i$ to $j$ and the path obtained by replacing that interval by its chord span cliques by minimality. A missing edge must join a vertex strictly inside the interval to one strictly outside. These two vertices and $v_i,v_j$ induce a diamond whose outer cycle has three edges in one direction, a contradiction.

The two rules preserve the displayed inequality for any such $s$, since $s\cdot W$ has parity $\epsilon(W)$. Records occur in opposite pairs by reversing every initial traversal in a derivation, so the record forces $s\cdot W=0$ despite odd parity. An induced embedding preserves every required edge and nonedge and carries all boundary equations along unchanged. This proves the exclusion direction.

The cycle tests themselves are local forms of the usual shortcut conditions; one can encode them directly as Boolean constraints on the edge directions. Reversing every incident edge at a source does not change any signed cycle sum, as one entrance and one exit exchange roles. See [4,5] for prescribed circulations and [6] for proofs by forced orientations and branching. Here the certificates instead combine integral cycles. The arithmetic is a restricted cutting-plane argument in the spirit of [7], with no divisions except by two. Four-cycle parity alone also occurs in a recent line-graph argument [10]. The examples in Theorem 2 pass even the stronger zero-sum equations on all nonclique four-cycles.

## Recovering an orientation

Let $L$ be the integral cycle lattice. Seek an additive map $f:L\to\mathbb Z$ with

$$
f(Z)\equiv\epsilon(Z)\pmod 2,\qquad f(Z)\le b
$$

on initial records, requiring parity on all of $L$. For any simple cycle $C$, one has $|f(C)|\le |C|-2$: split along a chord until only holes and triangles remain, cancelling each chord. Splitting a length $k$ cycle gives lengths $k_1+k_2=k+2$, so the bound follows by induction in both traversals.

Here is the flow-difference realization argument, in the setting of Pretzel and Youngs [4]. Choose a spanning forest; orient each fundamental circuit $C_i$ along its nonforest edge in the reference direction. These circuits are a basis of $L$, since subtracting the matching nonforest coefficients leaves a circulation on a forest, necessarily zero. Assign odd weights $a_e=1$ on forest edges, and on each remaining edge choose the unique weight giving $a\cdot C_i=f(C_i)$. It is odd by parity.

For each reference edge $u\to v$, impose

$$
p_v-p_u\le (1-a_e)/2,\qquad p_u-p_v\le (1+a_e)/2 .
$$

The resulting directed length constraints have no negative cycle: a simple cycle has length $(|C|-f(C))/2$, and going out and back on one edge costs one. Shortest distances from a new source with zero-length arcs to all vertices give integral potentials. Thus $a_e+2(p_v-p_u)$ is odd and between $-1$ and $1$. These signs realize $f$, since the potential terms cancel. The local conditions give a semi-transitive orientation.

## Completeness of the two rules

Use integer variables $x_i$ defined by $f(C_i)=|C_i|+2x_i$. If $Z=\sum m_iC_i$, a record is now the inequality

$$
\sum_i m_ix_i\le \frac{b-\sum_i m_i|C_i|}{2}.
$$

Its right side is integral. A circulation is even on every edge exactly when every $m_i$ is even, by the nonforest coordinates. Thus addition is ordinary addition, and halving divides all coefficients by two and rounds the right side down. The cycle decomposition above gives explicit upper and lower bounds on each variable by addition alone, using both signs of the circuit.

We prove directly that any finite integer system with such bounds and no integer point yields $0\le-1$ or stronger by addition and rounded halving. In this paragraph temporarily allow negative record costs. Induct on the number of variables. With none there is already a negative constant inequality. Otherwise let $x_1\le t$ be its current integer upper bound. Substitute $t$ for $x_1$. The smaller system is infeasible with the other bounds intact. Take its finite contradiction by induction.

Lift every line $A\le b'$ of that derivation to a line

$$
A+h(x_1-t)\le b'
$$

with integral $h$. Original lines lift by restoring the removed term. Sums lift by addition. Before a halving, add $x_1-t\le0$ once if $h$ is odd. Since the new coefficient is even and $t$ integral, ordinary rounded halving now gives exactly a lift of the projected line. The final inequality has the form $h(x_1-t)\le-c$ with $c\ge1$. If $h\le0$, adding copies of the upper bound brings its coefficient to zero. Otherwise increase $h$ to a power of two the same way, then halve repeatedly. This gives an integer upper bound at most $t-1$. Repeat with the actual new bound until it contradicts the lower bound. This is finite.

Back in the record system the final constant contradiction has negative cost. The first negative cost cannot come from addition. Halving an even boundary can first make the cost negative only when the original cost is zero and the halved boundary has odd parity. This gives exactly the required record before that step.

If a graph is not word-representable, realization shows the integer system is infeasible. Take a derivation and retain only the vertices in its initial pieces. Those pieces with their actual identifications and all remaining adjacencies inherited from the graph generate a forbidden induced subgraph. This proves Theorem 1.

**A finite cutoff.** For $n\ge3$ vertices and $r$ nonforest edges it suffices to generate trees of height at most $n+(6n)^r$, counting operations on a longest branch. Indeed the initial coefficients in circuit coordinates belong to $\{-1,0,1\}$. Regard the two derived bounds on each variable as extra leaves, of coefficient size one. The bounds from a cycle of length $\ell$ permit at most $\ell-1$ integer values. Substitution retains both properties for the remaining variables.

Let $D_0=0$. If projected proofs have height at most $D$, a lift, treating the current upper bound as a leaf, has height at most $2D$. Its coefficient satisfies $|h|\le 2^{2D}$, since at each level addition at most doubles the maximum absolute coefficient. The copies needed to cancel $h$ or raise it to a power of two can be summed in a balanced tree of height at most $2D$. Adding this sum and doing at most $2D$ halvings increases the height over the current bound by at most $4D+1$. There are at most $n$ successive upper bounds to eliminate before a last addition of the lower bound. Thus $D_r=n(4D_{r-1}+1)+1$ suffices and $D_r\le(6n)^r$. Expanding the original box bounds adds at most $n$ levels. For a cutoff depending only on $n$, one may replace $r$ by $\binom n2$. This bound is for exhaustive generation, not for efficiency.

## A two-parameter family of minimal obstructions

Write $uvw$ for the oriented triangle $u\to v\to w\to u$ as an integral chain. In the complete graph on $a,b,c,d$ put

$$
F_0=abc,\quad F_1=acd,\quad F_2=adb,\quad
F=bcd=F_0+F_1+F_2 .
$$

A strip of length $s$ from one ordered triple to another has $s+1$ triangular layers numbered $0,\ldots,s$. Between successive layers add just the three edges joining corresponding positions. Identify the end layers with the prescribed triples, in the indicated order. All internal vertices are new and distinct. Let $H_{s,t}$ be the graph obtained by adding to this $K_4$ a strip of length $s$ from $F_0$ to $F_1$ and a strip of length $t$ from $F_0$ to $F_2$. No other edges are added.

**Theorem 2.** For all integers $s,t\ge5$, the graph $H_{s,t}$ is a minimal forbidden induced subgraph for word-representability. Moreover, the zero-sum equations on all four-cycles not spanning a clique admit an odd integer edge assignment. In particular these graphs have no obstruction built by addition alone from the initial pieces.

**Proof.** Each side square of a strip is induced. Sum its three oriented side squares between each pair of consecutive layers, cancelling the vertical edges. Summing along each strip produces $D_i=F_0-F_i$ of cost zero for $i=1,2$. Consequently

$$
4 F_0=F_0+F+D_1+D_2
$$

has cost two. Halving gives $2F_0$ of cost zero, since its parity is even. As $F_0$ has odd length, Theorem 1 excludes word-representability.

To identify all relevant four-cycles, contract each triangular layer to a point and the entire central clique to a single point. The vertical edges project to two cycles of lengths $s$ and $t$ meeting at that point; horizontal edges give stationary steps. In a simple four-cycle, the projection after removing stationary steps is a closed walk of length at most four in this graph of girth at least five. With four vertical steps there must be immediate reversal, impossible since each strip interface is a matching. With two vertical steps one must traverse the same interface twice, with a horizontal step in each layer, giving exactly a side square. With none, the four-cycle lies in the clique.

Now give weight $+1$ to the directions from $a$ to the other three core vertices and around $b\to c\to d\to b$, with reverse directions negated. Each end triangle has weight sequence $(1,1,-1)$ along the designated traversal. Use the same sequence on every internal layer and weight $+1$ on all vertical edges toward the far end. Every side square sums to zero. Thus adding zero-cost initial pieces cannot produce twice an odd chain: its value would be both zero and twice an odd integer. These weights are not required to satisfy the triangle constraints; indeed $F$ has value three.

**A coloring criterion.** A proper coloring by $0,1,2,3$ with two ascents around every four-cycle not spanning a clique gives a semi-transitive orientation. Direct edges toward the larger color. There is no directed path with four edges. A shortcut would have three edges and its closing edge would give a nonclique four-cycle with three ascents.

**Strip interpolation.** A full layer has an ordered triple of distinct colors. Its sign is positive if the three colors occur in cyclic order on $0,1,2,3$, negative otherwise. Two triples are compatible if corresponding colors differ and each side square has two ascents. Compatibility is symmetric. It is preserved by rotating colors modulo four: each occurrence of the largest color that becomes the smallest loses one ascent and gains one. It is also preserved by reflection, which reverses ascents, and by simultaneous permutation of the three positions.

Each sign has twelve triples. For $012$ the following seven positive triples are compatible, by direct inspection:

$$
120,\quad123,\quad130,\quad201,\quad230,\quad231,\quad301 .
$$

The symmetries above carry any triple to $012$ and preserve equality of signs. Thus each triple has at least seven compatible triples of its own sign. Any two triples of the same sign have a common compatible triple since $7+7>12$. They can therefore be joined by a strip of any length at least two: for longer strips take arbitrary same-sign steps until two steps remain.

If just two colored positions remain in a layer, it has a compatible full neighbor of either prescribed sign. By symmetry the pair is $01$ or $02$. In either case put $13$ opposite it in the next layer. Both squares have two ascents. The opposite colors $1,3$ leave the choices $0,2$ in the third position, one for each sign. This argument applies with the incomplete layer on either side.

**All vertex deletions.** Suppose first that an internal vertex is deleted. Color the central clique in increasing order $a,b,c,d$ when the intact strip ends at $F_1$, and in increasing order $a,d,b,c$ when it ends at $F_2$. In each case the intact strip has end triples of the same sign, so fill it by interpolation.

In the damaged strip, let the distances of the incomplete layer from its ends be $p\le q$, reversing the strip if necessary. We have $p\ge1$ and $q\ge3$. From the closer end take $p$ compatible full steps of the same sign and erase the deleted position in the last layer. Choose a compatible full neighbor toward the farther end with the sign of that end. There remain $q-1\ge2$ steps, so interpolation completes the strip.

If a core vertex is deleted, color the remaining core triangle with any three distinct colors. The union of the two end triples of each strip is the whole core. Thus **each** strip has one or two incomplete ends. If one end is full, prescribe its sign; if neither is full, choose either sign. Choose a compatible full layer next to each incomplete end with that prescribed sign. At least three transitions remain between the prescribed full layers, which may be filled independently in the two strips.

Deleting a vertex creates no new cycles and does not change edges on surviving vertices. Hence all surviving nonclique four-cycles have the required ascents. The coloring criterion applies, and heredity under deleting letters from a representing word proves minimality. This proves Theorem 2. The family is infinite: its graphs have $3(s+t)-2$ vertices.

## Arbitrary assemblies of complete graphs and strips

Start with disjoint copies of $K_4$, called blocks. Give the four triangular faces of each block coherent traversals: their sum as integral chains is zero. For example on $a,b,c,d$ take $abc,acd,adb,bdc$. Join any pairs of faces by strips of lengths at least five. At each end map the three positions bijectively to the chosen face, in any order. The two ends may lie in the same block, even on the same face. Repeated connections are allowed. Internal vertices are always fresh, and there are no additional edges.

Assign a sign $x_P\in\{-1,1\}$ to each face $P$. At an end on $P$, put $\delta=1$ if the position order agrees cyclically with its coherent traversal, and $-1$ otherwise. Consider the following constraints:

- On each block, exactly two of its four signs are positive.
- For each strip from $P$ to $Q$ with end signs $\delta,\delta'$, require $\delta x_P=\delta' x_Q$.

**Theorem 3.** An assembly is word-representable if and only if its sign system is feasible. It is a minimal forbidden induced subgraph if and only if the system is infeasible, dropping any one strip equation makes it feasible, and each block has at least two distinct faces used by strips.

**Proof.** Contract each block and each internal layer to a point and replace each matching between consecutive layers by a single edge. The resulting graph is a subdivision of a multigraph, with each original edge replaced by a path of length at least five. Even an original loop becomes a cycle of length at least five, and parallel edges have disjoint path interiors. Thus the projected graph is simple and has no cycle of length at most four. A closed walk with one or three nonstationary steps is impossible. Four such steps would require an immediate reversal, forcing a repeated vertex of the original cycle because an interface is a matching. With two such steps, a simple four-cycle has one horizontal step on each side of that same matching, giving a strip square. The corresponding triangle case is impossible, as a reversal is then immediate. Thus all triangles lie inside blocks or layers and the only four-cycles not spanning cliques are the strip squares. This argument uses no restriction on the bijections or the number of strips meeting a face.

In a semi-transitive orientation, the signed edge sum around a coherently traversed face is $1$ or $-1$. These values sum to zero on each block. Summing the square equations along any strip shows that its two end sums in position order are equal. This proves necessity.

Conversely, each balanced sign pattern on one block is realized by a coloring of its vertices with four distinct colors, with edges directed toward the larger color. Indeed any such coloring gives two positive signs. Permuting the four vertices permutes the four faces and either preserves every coherent traversal or reverses all of them. The even permutations act transitively on pairs of faces: if necessary, swap the two target faces to make a given permutation even. Hence all six patterns occur. The sign of the colored triple in position order is its signed edge sum, so the constraints allow interpolation along every strip as in Theorem 2. The resulting coloring satisfies the coloring criterion.

For minimality, deleting any internal vertex breaks a single strip. A semi-transitive orientation after this deletion yields a solution of all constraints except possibly that strip equation. Also, a block with at most one used face prevents minimality. Delete the vertex outside that face, or any vertex in an unused block. All strips remain intact. Any solution read from a semi-transitive orientation after deletion would extend to a solution before deletion, since a single prescribed sign always extends to two positive and two negative signs.

For sufficiency suppose the three minimality conditions hold. If an internal vertex is removed, use a solution omitting its strip equation, fill all intact strips and fill the damaged strip by the interpolation at an incomplete internal layer in Theorem 2. If a block vertex is removed, at least one strip has a damaged end: only one face of the block avoids this vertex. Choose any such strip and a solution omitting only its equation. Color all blocks according to this solution and restrict to surviving vertices. Every strip with two full ends still satisfies its equation, even if it is attached to the damaged block. For every other strip, impose the sign of the full end if present, and otherwise choose either sign. At each incomplete end the surviving pair admits a compatible full neighbor of this prescribed sign. At least three transitions remain, so interpolate. This construction changes no surviving block color. In particular it works simultaneously at all strips incident to the deletion, including strips damaged at both ends. The coloring criterion now proves minimality.

## Recognition on these assemblies

**Theorem 4.** On assemblies of maximum degree at most five, word-representability can be decided in polynomial time. With maximum degree at most six the problem is NP-complete, even if every strip has length five and every equation is an equality of coherent face signs.

**Proof.** The decomposition can be recovered in polynomial time. The components of the edges lying in triangles are precisely the blocks and the internal triangular layers. After contraction and removal of the block vertices, the internal layers of each strip form a separate path. Restore the two block ends of each path and read off the position matchings along it. These tests can also check that a proposed construction has no extra edges.

Any three faces of a block, with repetitions allowed, have a common vertex. Three incident strip ends would raise its degree to at least six, since each end supplies a distinct neighbor outside the block. With maximum degree five, at most two faces per block are constrained. Every assignment to these faces extends to a balanced block. It remains to test equality and negation constraints, which takes one signed propagation from an arbitrary starting sign in each connected component of the graph of face equations.

For hardness use Schaefer's not-all-equal satisfiability problem [8, NP2]: two-color a set system with sets of size at most three so that every set contains both colors. Repeat an element to pad a smaller set to a triple; an empty set can be replaced by three copies of a fresh element, an impossible constraint. Make one block per triple and use three distinct faces for the three positions. A fourth sign can complete the balance precisely when the three position signs are not all equal.

For each element make a separate block for each occurrence, designating just one face in that block. Join these designated faces in a path, and join each to its own position face in its triple block. Use strips of length five with matching coherent orders throughout. The path propagates one common sign. The other three faces of each occurrence block can be filled freely subject to balance. Thus a solution is equivalent to a two-coloring of the set system. Each block has at most three incident strip ends, so the maximum degree is at most six. The construction is linear in the number of occurrences, and a feasible sign assignment is an NP certificate by Theorem 3.

All these assemblies are four-colorable even without feasibility. Color the blocks arbitrarily with four distinct colors each. Fill strips independently, coloring successive layers with distinct colors avoiding the preceding layer in corresponding positions. When just one layer remains, each position has at least two allowed colors, and together the three lists contain at least three colors: otherwise every forbidden pair would be the same, impossible since the preceding triple has three distinct colors. Distinct representatives therefore exist. This last coloring need not have balanced squares.

The degree distinction in Theorem 4 is for this class of assemblies. General recognition was already known to be NP-complete, including on triangle-free graphs [2]. The finite color checks used in these proofs are also reproduced by the accompanying Python script.

## Minimal obstructions at maximum degree five

Membership and minimal nonmembership are different decisions. Write $\mathrm{DP}$ for the class of languages expressible as the intersection of an NP language and a coNP language.

**Theorem 5.** Recognizing minimal forbidden induced subgraphs for word-representability is $\mathrm{DP}$-complete. Recognizing word-representable graphs is NP-complete even at maximum degree at most five. Both hardness results hold for four-colorable graphs of maximum degree at most five.

We prove both assertions with one linear-size construction. Unlike Theorem 4, we now allow a graph on eleven vertices in place of a complete block.

**A clause with three terminals.** Write $\operatorname{NAE}$ for the relation that its arguments are not all equal. The clause graph $J$ has vertices $a,b,c,d,A,B,C,R,D,X,Y$. Its edges are exactly the union of

$$
K_4[a,b,c,d],\qquad ABC,\quad ARD,\quad XBC,\quad YRD,
\qquad aA,\quad bB,\quad cC,\quad cR,\quad dD,
$$

where triples denote triangles. Its ordered terminals are $XBC,YRD,adb$. Each can receive one strip while keeping the maximum degree at most five: the terminal vertices are distinct and have degree at most four, and $c,A$ have degree five.

**Lemma 1.** In a semi-transitive orientation the signed sums on the three terminals of $J$ satisfy $\operatorname{NAE}$. Conversely every such pattern is realized by a proper four-coloring with two ascents around every nonclique four-cycle. Upon deletion of any one vertex, every pattern on the surviving full terminals is realizable in the same sense.

**Proof.** The two prisms from $abc$ to $ABC$ and from $acd$ to $ARD$ preserve signed sums by their square equations. The diamonds on $A,B,C,X$ and $A,R,D,Y$ give the same equality from $ABC$ to $XBC$ and from $ARD$ to $YRD$. Thus the terminal sums are those of $abc,acd,adb$. They cannot be equal since the fourth coherent face $bdc$ must balance them.

For the converse, color the central clique for the desired three signs as in Theorem 3. Give $A,B,C,R,D$ the colors of $a,b,c,c,d$, respectively, increased by one modulo four, and put $X,Y$ in the color of $A$. This is proper. The nonclique four-cycles, up to reversal and rotation, are
$$
ABba,\quad ACca,\quad BCcb,\quad ARca,\quad ADda,\quad DRcd,
\quad ABXC,\quad ADYR,\quad ACcR.
$$
Indeed, a cycle containing $X$ or $Y$ has only the listed way to return via a common neighbor. Removing both, a crossing cycle uses two joining edges with adjacent ends on both sides or the two incident with $c$ and a return via $A$. No four joining edges form a cycle, and the two upper triangles meet only at $A$. The first six squares have two ascents by the common color shift: for colors $i\ne j$, the cyclic list $i,j,j+1,i+1$ modulo four has two ascents, as one sees by rotating $i$ to zero. The others have equal opposite colors. All prescribed signs are preserved.

Deletion at a terminal leaves two full terminals, whose signs always extend to $\operatorname{NAE}$. For the two other deletions only the constant sign patterns need checking. The following proper colorings give three positive signs, listing colors in the displayed vertex order:
$$
\begin{array}{c|c|c}
\text{deleted}&\text{surviving order}&\text{colors}\\ \hline
c& abdABCRDXY&3212313022\\
A& abcdBCRDXY&3210133102
\end{array}
$$
Substitution in the surviving squares above gives two ascents each. Reversing the color order gives three negative signs.

**Realizing systems by graphs.** Use disjoint triangles for Boolean variables, with a fixed traversal for each. A strip can equate two variable signs. For a not-all-equal triple, use a separate $J$ and join each terminal by one strip to its variable triangle. A negative occurrence reverses the terminal order. Use length five throughout. Each variable triangle may have at most three incident strip ends. We use no triangle without an incident strip.

A semi-transitive orientation gives a satisfying assignment by Lemma 1 and the square equations. Conversely a satisfying assignment gives a coloring as in Lemma 1 on every clause graph. Color the variable triangles for their assigned signs and interpolate along each strip. The contraction argument of Theorem 3 still applies to four-cycles meeting a strip: contract all of each $J$, and note that the three attachments at a strip end still form a triangle. Thus this coloring gives word-representability. Even for an infeasible system, a proper four-coloring exists by ordinary interpolation as in Theorem 4.

Dropping a strip equation means allowing the signs at its ends to be unrelated. We use three facts about deletion:

- If one strip equation is dropped and all remaining equations and triples hold, a deletion inside that strip is handled by interpolation through the incomplete layer as in Theorem 2.
- If a variable triangle loses a vertex, choose a solution dropping just one incident strip equation. Keep all other triangle and clause colors. Color the two surviving vertices distinctly and complete each damaged strip independently: its full end prescribes its sign and its incomplete end allows a neighbor of that sign. These choices do not alter the surviving pair.
- If one clause graph loses a vertex and a solution exists omitting its triple, take that solution on all other pieces. Use Lemma 1 with the required signs of all still full terminals. Fill the strips at these terminals as usual. Each incomplete terminal allows interpolation from its opposite end, leaving all its surviving colors unchanged.

In each case every remaining nonclique four-cycle is inherited from an intact or damaged piece or strip, so the coloring criterion applies. For the ordinary membership question we may already reduce Schaefer's problem [8] by putting the occurrences of each element on a path of distinct variable triangles linked by equality strips, one triple incidence per triangle. This establishes the NP-hardness assertion of Theorem 5, since NP membership is known from [2].

## Preserving minimal unsatisfiability

We reduce from minimal unsatisfiability of CNF formulas [9]: the formula is unsatisfiable but becomes satisfiable upon deleting any one clause. We may use nonempty three-literal clauses. We describe the construction for any list $C_1,\ldots,C_m$ of nonempty clauses, $m\ge1$. An occurrence is a position, so repeated literals present no ambiguity.

**Lemma 2.** A relation $\operatorname{NAE}(u_1,\ldots,u_k)$, $k\ge3$, can be expressed using a chain of not-all-equal triples with fresh auxiliary variables, each used twice. Dropping any single triple makes the projection onto all original positions unrestricted, even if positions repeat literals or contain complementary literals.

**Proof.** For $k=3$ there is nothing to prove. Otherwise split into
$$
\operatorname{NAE}(u_1,u_2,z),\qquad
\operatorname{NAE}(\neg z,u_3,\ldots,u_k)
$$
and recursively split the second relation. When the first two values agree, $z$ must be their opposite and the second relation gives exactly the original test. When they differ, $z$ can be chosen to satisfy the second relation. If the first triple is dropped, choose $z$ for the second relation alone. If the dropped triple is farther along, choose $z$ to satisfy the first triple; the remaining part extends by induction for any fixed values. The argument treats every assignment to the original positions, without independence assumptions.

**The sign system.** Use Boolean values for signs, with complementation reversing a sign. For every original variable make one variable triangle per occurrence. Link these triangles by an equality path in which all positive occurrences precede the negative ones. In $C_i$ use each occurrence's own value with its original polarity.

Introduce pairs $p_i,q_i$ for $0\le i\le m$. Require $p_0=q_0$ by one strip. For $0\le i<m$ impose the two triples
$$
\operatorname{NAE}(p_i,q_i,\neg p_{i+1}),\qquad
\operatorname{NAE}(p_i,q_i,\neg q_{i+1}).
$$
For $1\le i\le m$ impose the relation
$$
\operatorname{NAE}(\text{literals of }C_i,p_i,q_i)
$$
using Lemma 2, with private auxiliaries. A pair of equal values forces the next pair to equal the same value. An unequal pair places no restriction on the next pair, and also makes its own clause relation automatic. With all equalities and triples present, simultaneous complementation lets us take the common value to be false. The clause relations are then exactly the original disjunctions.

For $0<i<m$, use two equal-linked triangles for $p_i$: one for the incoming triple and its clause occurrence, the other for the two outgoing triples. Do the same for $q_i$. Use one triangle per value at $i=0,m$ and one per auxiliary. Thus every variable triangle has at most three strip ends, as required. This completes the graph construction.

**Proof of minimality.** Suppose the CNF is minimally unsatisfiable. The graph is not word-representable. We show that omitting any one not-all-equal triple or dropping any one strip equation allows a solution.

- Omitting a triple in the chain for $C_i$ removes precisely that clause by Lemma 2. All pairs can stay false.
- Omitting one transition triple from $i$ to $i+1$ allows the unconstrained member of the next pair to be true while its mate stays false. Keep all pairs unequal thereafter. Only the prefix through $C_i$ still requires satisfaction; use an assignment satisfying the CNF without $C_{i+1}$.
- Dropping an incidence strip of any triple frees that one input. Use the solution omitting the triple and complete its other two inputs by a free third sign. This works even if the same variable occurs elsewhere in the triple.
- Dropping the initial equality allows all pairs to be unequal. Dropping a link between the two triangles for $p_i$ or $q_i$ allows its outgoing copy alone to be true while the pairs used for clauses through $i$ stay false. The two outgoing tests now allow unequal pairs throughout the remaining suffix. Again satisfy the prefix by omitting $C_{i+1}$.
- Dropping a link on an original variable path separates a nonempty side of occurrences all having the same polarity. Pick an occurrence there in $C_j$. Start from a satisfying assignment without $C_j$ and set the variable on that whole side to make all these literals true. No other clause loses a true literal, and $C_j$ is now true. Keep all pairs false.

The three deletion facts above now cover every graph vertex. Conversely, if the CNF is satisfiable the graph is word-representable. If it is unsatisfiable but not minimal, choose $C_j$ whose removal leaves it unsatisfiable. Delete one internal vertex of a strip incident with a triple in the chain for $C_j$. In a semi-transitive orientation of the remaining graph the original variable paths, all pair links and every transition remain intact. Thus the other clause chains would satisfy the CNF without $C_j$, a contradiction. This proves the reduction in both directions.

Finally, non-word-representability is in coNP, while the existence of word-representations after all single-vertex deletions is in NP: a list of semi-transitive orientations of those graphs is a polynomial certificate [2]. Their intersection is precisely minimal non-word-representability. This proves Theorem 5.

## AI Usage

OpenAI Dot developed the boundary rules and the prism-strip reductions, checked the proofs and drafted this note. Alexey Kravatskiy directs the OpenSmallProblems project and curates its results.

## References

1. S. Kitaev, [A comprehensive introduction to the theory of word-representable graphs](https://arxiv.org/pdf/1705.05924). DLT 2017, §9.
2. M. M. Halldórsson, S. Kitaev and A. Pyatkin, [Semi-transitive orientations and word-representable graphs](https://doi.org/10.1016/j.dam.2015.07.033). Discrete Applied Mathematics 201 (2016), 164–171.
3. B. G. Kenkireth, G. Sajith and S. Sasidharan, [Word-representability and comparability: Minimal forbidden induced subgraphs and cover number bounds](https://arxiv.org/pdf/2502.06979). arXiv:2502.06979, v5 (2026).
4. O. Pretzel and D. Youngs, [Cycle lengths and graph orientations](https://doi.org/10.1137/0403047). SIAM Journal on Discrete Mathematics 3 (1990).
5. J. Propp, [Lattice structure for orientations of graphs](https://doi.org/10.37236/9474). Electronic Journal of Combinatorics 32 (2025), P4.26.
6. S. Kitaev and J. Zhong, [Algorithms for short human-verifiable proofs of non-word-representability](https://arxiv.org/pdf/2611.08553). arXiv:2611.08553 (2026).
7. V. Chvátal, [Edmonds polytopes and a hierarchy of combinatorial problems](https://doi.org/10.1016/0012-365X(73)90167-2). Discrete Mathematics 4 (1973), 305–337.
8. T. J. Schaefer, [The complexity of satisfiability problems](https://www.khoury.northeastern.edu/home/lieber/courses/csg260/f06/materials/papers/max-sat/p216-schaefer.pdf). STOC 1978, 216–226, problem NP2.
9. C. H. Papadimitriou and D. Wolfe, [The complexity of facets resolved](https://doi.org/10.1016/0022-0000(88)90042-6). Journal of Computer and System Sciences 37 (1988), 2–13.
10. schello, [Four-cycle parity obstructions for the degree-four planar line-graph conjecture](https://mathdb.com/p/g100e67820d3/the-degree-four-planar-line-graph-conjecture). MathDB community solution, December 2026, §1.
