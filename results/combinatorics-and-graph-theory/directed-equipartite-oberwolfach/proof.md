# Uniform directed equipartite Oberwolfach factorizations (2023)

Note 211

Alexey Kravatskiy  
Research led by OpenAI Dot

First published 15 December 2026; revised 1 January 2027

## Abstract

We prove the uniform-cycle conjecture of Francetić and Šajna (2023) for complete symmetric equipartite digraphs. Their reduction and the earlier triangle theorem leave the case in which the odd prime cycle length equals the part size. We solve it using affine developments of short words of permutations, voltage constructions for five-cycles, and filling Kirkman frames. Lacaze-Masmonteil and Traetta (2026) give another proof of the classification.

Write $K^*_{n[m]}$ for the digraph with $n$ parts of $m$ vertices each, with both arcs between every two vertices in different parts and no arcs within a part. A directed $t$-cycle factor is a spanning union of disjoint directed cycles of length exactly $t$. A factorization partitions the arcs into factors. Francetić and Šajna [2, Problem 1.3, preprint p. 2] ask for the uniform-cycle classification. Their conjecture, stated in the nontrivial range of part counts and cycle lengths, is the following.

**Theorem 1.** For $m\ge1$ and $n,t\ge2$, the digraph $K^*_{n[m]}$ admits a directed $t$-cycle factorization if and only if

$$
t\mid mn,\qquad n=2\ \Longrightarrow\ t\ \text{is even},\qquad
  (m,n,t)\notin\{(1,6,3),(1,4,4),(1,6,6)\}.
$$

This is Conjecture 10.1 of [2, preprint p. 37]; see the [original statement](https://arxiv.org/pdf/2303.04308v1#page=37). The source reduction allows us to focus on the odd prime case and then on a few small incomplete designs and two types of frames.

*Proof.* Every factor contains one outgoing arc at each vertex, hence the number of factors is exactly $(n-1)m$. Equivalently, on the vertex set $[n]\times[m]$ there must be $(n-1)m$ successor maps, each defined on the full vertex set and with least return time $t$ on that support, and every directed arc occurring for exactly one map. For a partial factor omitting specified groups, restrict its support to the complementary vertices; the same return-time criterion applies there. A map with return time $t$ on its support is a permutation there (its inverse is its $(t-1)$st iterate), and the least-period condition ensures the desired cycle length. Thus the successor-map formulation describes exactly the required factorization.

Necessity is immediate from the cycle lengths and bipartiteness, with the three exceptions for complete symmetric digraphs established in [2, Theorem 1.2 and §3]. For sufficiency, we use the reduction in [2, §10, after Conjecture 10.1]. Their remaining cases are $(m,n,t)=(t,2p,t)$ for primes $p\ge5$ and odd prime $t$, and $(m,6,3)$ for prime $m\ge41$. The triangle theorem of Wang–Li–Tian [7, Theorem 1.7] covers both residual cases with $t=3$. It suffices to prove that $K^*_{n[t]}$ has a factorization for every $n\ge3$ and prime $t\ge5$. By [2, Theorem 1.5], this is already known when $n$ is odd, $4\mid n$, or $6\mid n$. Indeed, if $t\mid n$ then $\gcd(n,t)=t\notin\{1,3\}$; if not, use the parity or congruence clauses. We will treat $n=10,14,22$ and every $n=6u+h$, $u\ge4$, $h\in\{2,4\}$. This includes every remaining $n$: the integers not already covered by $n$ odd, $4\mid n$ or $6\mid n$ are $10,14,22$ or are at least $26$ and congruent to $2$ or $4$ modulo $6$.

**Affine development.**

For a symmetric loopless digraph $G$ on part labels $L$, let $G[t]$ be obtained by replacing each label by $t$ independent vertices and each arc by all $t^2$ arcs in its direction between the corresponding parts. Fix supports $S_i\subset L$. For each of $b$ phases specify permutations $p_{j,i}$ of $S_i$ whose arcs partition $G$ in each phase, and require that the composition of all $b$ permutations in each column is the identity. If $b\le t$ and $t-b$ is even, append the first phase and its inverse in pairs. Because $G$ is symmetric, the inverse phase also partitions its arcs; the appended pairs do not change the return map. We have therefore obtained $t$ phases.

Let $t$ be prime. Choose $a_u,b_u\in\mathbb F_t$ for each label $u$, with $a_u\ne0$ and

$$
a_u b_v-a_v b_u\ne0\qquad (u\to v\text{ an arc}).
$$

For every column $i$ and translation parameter $c\in\mathbb F_t$, use stage-$j$ vertex $(u,a_u j+b_u c)$, where $j\in\mathbb F_t$. The next vertex is $(p_{j,i}(u),a_{p_{j,i}(u)}(j+1)+b_{p_{j,i}(u)}c)$. The levels partition every lifted support since each $a_u$ is nonzero. The map advances the level by one and is injective: the level and the preceding label can be recovered using the injectivity of the phase maps. It returns after $t$ applications on level zero by the identity return. For any other level, advance to level zero first; injectivity allows the resulting equality to be cancelled back. A smaller strictly positive return time is impossible because the level advances by one modulo $t$.

For an actual arc $(u,x)\to(v,y)$ between distinct base labels joined by an arc, solve

$$
a_u j+b_u c=x,\qquad a_v j+b_v c=y-a_v.
$$

The nonzero determinant makes $(j,c)$ unique. The phase-$j$ partition then supplies the unique column $i$. This proves both arc coverage and disjointness. In particular, if $W$ is an independent set of labels, take $(a_u,b_u)=(1,0)$ on $W$ and $(r,1)$ for moving labels of distinct slopes $r\in\mathbb F_t^\times$ across arcs. The determinants are nonzero. For the frame applications we can similarly fix an entire group, and use one distinct nonzero slope for each other group. This proves the affine development, including the original fixed/moving formulation, without an orbit-counting argument.

**Incomplete designs and filling a frame.**

Let $U,W$ contain $a,h$ labels, respectively. Delete all arcs between two labels of $W$. An incomplete design on the blow-up has $at$ full factors and $(h-1)t$ factors on $U[t]$. The following three phase words provide incomplete designs for every prime $t\ge7$. Each row is a phase; a string is the list of images in the corresponding permutation, with labels numbered from zero and ordinary labels first. The first $a$ strings have length $a+h$, the remaining $h-1$ length $a$. All use inverse-pair padding to length $t$ and slopes $1,\ldots,a$ with $W$ fixed. The displayed words partition the base arcs at every phase, have identity return in each column, and have invertible first phases; these finite conditions can be checked directly on the displayed strings. The numbers of distinct admissible arcs in each phase are $18,54,78$, respectively.

For $(a,h)=(3,2)$:

    23401 34120 40312 | 120
    23401 34120 40312 | 120
    23401 34120 40312 | 120
    23410 34102 40321 | 120
    32401 14320 43012 | 201

For $(6,2)$:

    32576401 63127045 54713620 76051234 40365712 27640153 | 154023
    20461735 34670251 47526103 65713024 53107642 76352410 | 120453
    75641302 64752031 50427613 36170425 27563140 12306754 | 430152

For $(6,4)$ the full columns at every phase are

    2487693150 3576982041 6940875312 9851764203 8769021534 7698130425

and the five successive rows of partial columns are

    103254 420531 531420
    123450 430521 501234
    430521 501234 123450
    501234 123450 430521
    521430 130524 403251

The $(6,2)$ and $(6,4)$ designs at $t=5$ will be supplied below.

The following gluing argument is the directed counterpart of Liu and Lick's construction [4, Construction 2.7, p. 319]. Suppose a frame partitions the arcs between $u$ groups of $a$ labels into factors, with $at$ factors omitting each fixed group, and each such factor covering exactly the other groups. Add $h$ common labels $W$. Put an incomplete local design on each group with $W$, except on one distinguished group where we put a full local design with $at$ factors designated as full companions to the frame factors, and $(h-1)t$ additional full factors. Combine each frame factor with the corresponding full local factor on the omitted group and $W$. Then combine equal-index remaining factors on all local groups, using the distinguished full design on its group and $W$, and the partial design on every other group. In both operations the vertex supports are disjoint and cover the required full vertex set. The arc sets of all pieces are disjoint: the frame uses intergroup arcs, the local designs use arcs involving their own group, and the distinguished design alone uses arcs between labels of $W$. They exhaust all arcs. The result is a full factorization on $ua+h$ labels. A full local design can also be formed from an incomplete one by gluing the partial factors to a factorization on $W[t]$. When $h=1$, the complete and incomplete definitions coincide; there are no remaining factors.

**Frame construction and the remaining orders.**

For $u\ge4$ a Kirkman frame of type $6^u$ exists by Stinson [6, Theorem 4.5], as restated by Rees and Stinson [5, Lemma 3.1, p. 8]. Its triples partition all unordered pairs between groups. Each partial parallel class omits one group and partitions its complement. A point has $6(u-1)$ neighbors, so it belongs to $3(u-1)$ triples and thus $3(u-1)$ classes. The total number of classes is $3u$ (count blocks and note that each class contains $2(u-1)$ triples). Hence there are exactly three classes omitting each group. On the three labels of each triple use a full directed $t$-factorization of $K^*_{3[t]}$, supplied by [2, Corollary 3.2]. Its $2t$ factors are combined across the triples of each class using equal indices; this gives $6t$ factors omitting each group. Since each pair of labels from different groups belongs to one triple, the lifted frame partitions every intergroup arc exactly once. For $n=6u+2$ fill using the incomplete $(6,2)$ design and one full $K^*_{8[t]}$ design. For $n=6u+4$ use the incomplete $(6,4)$ design and the $K^*_{4[t]}$ design on the common labels; the latter can first fill one local hole. Both full designs are known by [2, Theorem 1.5] (also Lemmas 6.3 and 6.4).

For $n=10$ use the incomplete $(6,4)$ design and fill its hole with $K^*_{4[t]}$. For $n=14$ and $t\ge7$, form a triangle frame of type $3^4$ from the four oriented tetrahedral faces on labels $0,1,2,3$, taken cyclically as $(1,2,3),(0,3,2),(0,1,3),(0,2,1)$. Each face omits one group and, on replacing each old label by three labels, its three shifted triangle factors use coordinates $j,j+r,j+2r$ around the face for $r\in\mathbb Z_3$. The twelve factors partition every directed intergroup arc exactly once. Use their successor maps three times as the initial phase word and pad with inverse pairs to length $t$. Apply affine development with one fixed group and three moving slopes. Fill the resulting frame with two common parts, the incomplete $(3,2)$ design, and a full $K^*_{5[t]}$ design from [2, Corollary 3.2].

For $n=22$ and $t\ge7$, use the triangle frame of type $3^7$ on labels $(i,j)\in\mathbb Z_7\times\mathbb Z_3$. The six directed triangles

    10 20 31 | 11 51 40 | 21 60 41 | 12 32 61 | 22 50 62 | 30 52 42

are translated by every $(g,c)\in\mathbb Z_7\times\mathbb Z_3$. Each factor omits group $g$, and the 21 factors partition the intergroup arcs. Use the triangle successor maps three times as before and pad to $t$ phases. Apply affine development with group zero fixed and slopes $1$ to $6$. When $t=5$ use the concrete five-cycle lift below. In either case fill the frame with one common part and local full $K^*_{4[t]}$ designs (there are no partial factors).

**The finite five-cycle cases.**

The following deterministic construction supplies the four concrete five-cycle certificates. On a directed triangle or pentagon of base labels assign a voltage $\delta(u,v)\in\mathbb F_5$ to each forward arc, with $\delta(v,u)=-\delta(u,v)$ on its opposite base arc. To this base cycle allot all forward lifted arcs of coordinate difference other than $\delta(u,v)$, and the reverse lifted arcs of difference $-\delta(u,v)$. The opposite base occurrence therefore receives exactly the complementary arcs in each direction. For a pentagon whose voltage sum is zero, start from the model with exceptional difference zero and replace coordinate $x$ at $u$ by $x+\beta_u$, where $\beta_v-\beta_u=\delta(u,v)$. Such $\beta_u$ exist because the sum is zero. In the normalized model the backward matching of difference zero and each of the four forward matchings of nonzero constant difference form five spanning pentagon factors: five steps return to the same part and coordinate, and no earlier positive return is possible. Transport these factors to the actual coordinates. For a triangle with cyclic labels $u,v,w$ and nonzero voltage sum $D=\delta(u,v)+\delta(v,w)+\delta(w,u)$, instead start from exceptional difference $-1$ and replace coordinate $x$ at label $u$ by $\alpha x+\beta_u$, where $\alpha=-D/3$ and $\beta_v-\beta_u=\delta(u,v)+\alpha$. The scalar $\alpha$ is nonzero, and the increments of $\beta$ sum to zero. Hence the affine map is a bijection on each part. A normalized forward difference $-1$ becomes the actual exceptional difference $-\alpha+\beta_v-\beta_u=\delta(u,v)$, and other differences map bijectively to the others; likewise for reverse arcs. Thus the inverse map takes the actual graph to the normalized graph.

The five factors of this normalized triangle are:

    00 12 03 11 22 | 01 13 21 04 20 | 02 10 23 14 24
    00 11 21 03 14 | 01 22 04 12 23 | 02 13 24 10 20
    00 10 21 02 23 | 01 12 20 11 24 | 03 13 04 14 22
    00 13 20 03 24 | 02 14 21 12 22 | 01 11 23 04 10
    00 21 01 14 20 | 03 10 22 13 23 | 02 12 24 04 11

Here $ux$ denotes label $u$ with coordinate $x$ and each string is a directed cycle. This lists each required arc of the normalized directed triangle lift once; transporting each normalized factor through these affine bijections to the actual coordinates gives the five factors for each actual triangle. Combine equal-index factors across the cycles of each base factor.

For the $(6,2)$ incomplete design use six translates of the factor $(0,1,4),(2,7,5,6,3)$ by addition to labels $0,\ldots,5$ modulo six, fixing labels $6,7$, and the final partial factor $(0,4,2),(1,5,3)$. For $(6,4)$ use the translates by $0,2,4$ of the two full factors $(0,2,8,5,9),(1,4,6,3,7)$ and $(0,3,6,2,7),(1,5,8,4,9)$, with labels $6,\ldots,9$ fixed, followed by partial factors $(0,1,2),(3,5,4)$; $(1,3,2),(4,5,0)$; $(2,3,4),(5,1,0)$. The two incomplete base designs partition their $54$ and $78$ allowed directed arcs, respectively, as can be checked directly from the cycles; they have six full and one or three partial factors. For the $t=5$ frame on 21 base labels use the preceding type-$3^7$ triangle frame. The underlying undirected $(6,2)$ starter and its partial factor are those of Liu and Lick [4, Lemma 2.5, p. 318] up to orientation. Their Lemma 2.6 (pp. 318--319) gives a related $(6,4)$ incomplete design, with different full starters. The directed orientation, complementary voltages and prime-field development are needed here; the undirected multiplicity-two decomposition alone does not give a directed arc partition.

To choose voltages in these three finite examples, join two base cycles when they contain opposite arcs, using one edge per unordered base pair. In the first example the component has eight triangles and six pentagons; in the second the two components have respectively six triangles and six pentagons, and six pentagons; in the third the component has 126 triangles. Assign zero sum to pentagons and assign $1,-1$ in pairs to triangles in each component (the counts are even here). On each component choose a spanning tree and set off-tree voltages to zero. Eliminate leaves one at a time: assign the voltage on its incident edge to give its prescribed sum, adjusting the desired sum at the neighboring node. The zero sum of all prescriptions ensures the last vertex is satisfied. This supplies all required voltages. The construction yields, respectively, 40 vertices with 35 factors, 50 vertices with 45 factors, and 105 vertices with 105 partial factors. Among the first two designs the first 30 factors are full; the rest cover the first 30 vertices (the ordinary part labels). In the third each group has 15 vertices and each factor omits exactly the group prescribed by its index.

For $K^*_{14[5]}$ take the five directed paths on $\mathbb Z_{65}$

    33 43 62 6 | 29 5 45 22 | 35 57 20 4 | 30 42 10 41 | 48 64 36 37

and nine directed pentagons

    1 25 23 38 58 | 16 18 8 0 47 | 12 26 9 15 60
    54 59 50 39 3 | 27 24 17 53 31 | 61 21 28 46 11
    55 49 52 56 44 | 2 34 7 51 32 | 13 40 63 19 14

whose vertices partition $\mathbb Z_{65}$ and whose successive differences exhaust the nonzero residues not divisible by $13$, each once (for paths, only the three actual internal edges are used). Close the five paths by five distinct new vertices, and translate by every residue of $\mathbb Z_{65}$, fixing the added vertices. Partition the old vertices by residue modulo $13$ and use the five new vertices as the fourteenth part. Each old directed arc has a unique difference and translation. Arcs incident with any new vertex have one representative in either direction and likewise all translates exactly once. This gives the 65 full factors.

For each of the six finite graphs, one can directly verify the successor table and its inverse arc-to-factor lookup. Every supported successor stays supported and is an admissible arc; the $t$th iterate returns and no smaller positive iterate returns; each supported successor is assigned its own factor by the lookup; and every admissible arc is represented by that factor. These identities prove the exact cycle factorization. For $t=5$, return in five steps and no loops imply least period five. The four five-cycle graphs have $1350,1950,9450,4550$ arcs, respectively; the triangle frames have $108,378$. The formal proof checks these finite identities directly, and the unbounded constructions use no search.

All remaining $n$ and $t$ are now covered. The original source reduction gives sufficiency in the entire stated range, and necessity is established in the source. This completes the proof. □

## Related work and scope

Liu and Lick [4, Lemmas 2.5–2.6, Construction 2.7, Theorem 2.8, pp. 318–319] use the same undirected frame-filling split into $6u+2$ and $6u+4$ for mixed triangle and pentagon factorizations of $2K_{2q}$. The $(6,2)$ starter is the same unoriented design, but our construction requires compatible arc orientations and prime-field lifts. Wang, Li and Tian [7, Constructions 5.2–5.3] fill directed triangle designs by adjoining local incomplete designs to a holey Mendelsohn frame and matching classes; their holes meet every original group. Existence of our two base triangle frames follows from Bennett, Wei and Zhu's theorem [1], restated in [3, Theorem 3.4]; the given starters are direct certificates.

Lacaze-Masmonteil and Traetta [3, Theorems 1.6–1.7] also settle the classification using modified cross-products and transversal-design frames. Both proofs use the four oriented tetrahedral faces (their Theorem 4.1), with different lifts, and the two cyclic starters for $K^*_{14[5]}$ differ. Their first version ([arXiv v1](https://arxiv.org/abs/2612.30204v1), submitted 18 December) announces the complete classification, but its starter on p. 23 repeats $36,34,10,33$. The [second version](https://arxiv.org/abs/2612.30204v2) (21 December) corrects those entries and covers all odd $t\ge5$ for $K^*_{2n[t]}$, $n\ge5$. Our first recorded repository version, 15 December 2026, precedes both submission dates; the proof uses neither, and we make no claim about priority of circulation or dependence.

The theorem concerns only $m\ge1$ and $n,t\ge2$. It does not assert a classification of nonuniform directed cycle lengths or of degenerate loop or empty-graph conventions.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/eb6c88cd8762583053d4c94379cfd941676c53a5/results/combinatorics-and-graph-theory/directed-equipartite-oberwolfach/lean) verifies the complete classification of actual finite equipartite digraphs through successor permutations on their specified supports and exact unique coverage of all allowed arcs. It proves affine development, local designs, frame assembly and large-order reduction; the six concrete small designs are checked by finite successor and lookup identities. The normalized-to-actual voltage identities are verified, but the generic spanning-tree assignment is explanatory prose, not a separately exported formal theorem.

There are five established mathematical inputs, stated explicitly as theorem premises:

1.  Necessity, including the three complete symmetric digraph exceptions [2, Theorem 1.2 and §3];

2.  the reduction to the two residual families [2, §10, after Conjecture 10.1];

3.  the directed triangle criterion of Wang, Li and Tian [7, Theorem 1.7], with $n\ge3$, $3\mid mn$ and $(m,n)\ne(1,6)$;

4.  the known prime-size cases when $n\ge3$, $t\ge5$ is prime and $n$ is odd or divisible by four or six [2, Theorem 1.5];

5.  the existence of Kirkman frames of type $6^u$ for $u\ge4$ [6, Theorem 4.5], also restated in [5, Lemma 3.1].

The applications, omitted-group multiplicities and residual cases are proved in Lean. All 43 modules were independently replayed successfully; the 14 reported declarations use only standard Lean axioms. The earlier finite-table checker is supplementary, not relied on by the kernel.

Related Lean work in PaperLib already proves the [orientation-doubling bridge](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Combinatorics/Digraph/DirectedOberwolfach.lean#L310) and the [even-cycle classification for complete symmetric digraphs](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Combinatorics/Digraph/DirectedOberwolfach.lean#L614) (part size one). Its [undirected equipartite classification](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Combinatorics/SimpleGraph/OberwolfachPillars.lean#L314) is an explicitly assumed literature pillar, not a proved theorem in that development; its [combined even-cycle and odd-order criterion](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Combinatorics/Digraph/DirectedOberwolfach.lean#L678) uses that pillar. The related [even-cycle bipartite case](https://github.com/google-deepmind/formal-papers-2022/blob/52d0e0da7256318b16298f175e93b54a529e2bbd/arxiv/2209.14588/Papers/arxiv_2209_14588/Defs.lean#L587) also has a prior formalization. An [odd-size three-part construction](https://github.com/google-deepmind/formal-papers-2022/blob/52d0e0da7256318b16298f175e93b54a529e2bbd/arxiv/2209.14588/Papers/arxiv_2209_14588/OddCycles.lean#L101) in that development similarly uses the unproved undirected pillar. These cover earlier ingredients, not the general directed equipartite classification, and are not imported here.

## AI Usage

OpenAI Dot developed the directed affine and voltage lifts, constructed and checked the finite designs, revised the exposition and implemented the Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the question, mathematical proof, earlier results and formal correspondence, and independently replayed Lean. This is not human peer review.

## Revision history

The affine proof now solves the equations for stage and translation; finite cases use verified successor and inverse lookup tables; the normalized-to-actual voltage direction is explicit. Conclusions are unchanged. Earlier constructions, the December 2026 alternative proof and the five formal premises are credited. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/4df37f189a0ee2176728ba226a5af3c5928414f0/results/combinatorics-and-graph-theory/directed-equipartite-oberwolfach/note.pdf).

## References

[1] F. E. Bennett, R. Wei, and L. Zhu. Resolvable Mendelsohn triple systems with equal sized holes. *Journal of Combinatorial Designs*, 5(5):329–340, 1997. [doi:10.1002/\(SICI\)1520-6610\(1997\)5:5<329::AID-JCD2>3.0.CO;2-H](https://doi.org/10.1002/%28SICI%291520-6610%281997%295%3A5%3C329%3A%3AAID-JCD2%3E3.0.CO%3B2-H)

[2] Nevena Francetić and Mateja Šajna. On the directed Oberwolfach problem for complete symmetric equipartite digraphs and uniform-length cycles. *Journal of Combinatorial Designs*, 31(11):604–641, 2023. [doi:10.1002/jcd.21913](https://doi.org/10.1002/jcd.21913) [arXiv:2303.04308v1](https://arxiv.org/abs/2303.04308v1)

[3] Alice Lacaze-Masmonteil and Tommaso Traetta. Completing the solution of the uniform Oberwolfach problem for the complete equipartite symmetric digraph. Preprint, 2026. [arXiv:2612.30204v2](https://arxiv.org/abs/2612.30204v2)

[4] Jiuqiang Liu and Don R. Lick. On λ-Fold Equipartite Oberwolfach Problem with Uniform Table Sizes. *Annals of Combinatorics*, 7(3):315–323, 2003. [doi:10.1007/s00026-003-0188-9](https://doi.org/10.1007/s00026-003-0188-9)

[5] Rolf Rees and D. R. Stinson. [On the existence of Kirkman triple systems containing Kirkman subsystems](https://cs.uwaterloo.ca/~dstinson/papers/J87.pdf). *Ars Combinatoria*, 26:3–16, 1988.

[6] D. R. Stinson. Frames for Kirkman triple systems. *Discrete Mathematics*, 65(3):289–300, 1987. [doi:10.1016/0012-365X(87)90060-4](https://doi.org/10.1016/0012-365X(87)90060-4)

[7] Lidong Wang, Yanping Li, and Zihong Tian. The spectrum of resolvable holey Mendelsohn triple systems and holey Mendelsohn frames with block size three. *Discrete Mathematics*, 344(12):112596, 2021. [doi:10.1016/j.disc.2021.112596](https://doi.org/10.1016/j.disc.2021.112596)
