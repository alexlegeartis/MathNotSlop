# Corner-peelable classes without minimum-degree corner peelings (2012)

Alexey Kravatskiy  
Research led by OpenAI Dot  
Note 2434. First published 30 December 2026; revised 1 January 2027.

**Abstract.** We prove that a convex-realizable ample concept class of VC dimension three can admit a corner peeling but no peeling in which every removed corner has minimum degree in the remaining class. Two three-dimensional cubes are joined through a vertex which has uniquely minimum degree but is not a corner. This answers the general-class question explicitly posed by Rubinstein and Rubinstein in 2012, not its restriction to maximum classes.

A binary concept on a finite ground set is identified with the subset of its positive coordinates. Two concepts are neighbors in the one-inclusion graph if they differ in exactly one coordinate. A cube in a class is a family obtained by varying a set of coordinates independently and fixing the others. According to Rubinstein and Rubinstein [8, Definition 13, p. 1231], a corner lies in a unique cube of greatest dimension among the cubes through that vertex, and this cube contains all its neighbors. A corner peeling successively removes corners until the class is empty. A min-peeling successively removes a vertex of minimum degree in the remaining graph, the minimum being taken over all remaining vertices, not only corners.

Rubinstein and Rubinstein [8, Example 13, p. 1238] distinguish corner peeling by a monotone sweep from min-peeling. They ask whether corner-peelability implies the existence of a min-peeling that is also a corner peeling (Question 50, p. 1258). Earlier versions list related questions [7, Question 46] and [8, arXiv v1, Question 47, p. 34]. The explicit conditional on [p. 1238](https://www.jmlr.org/papers/volume13/rubinstein12a/rubinstein12a.pdf#page=18) requires neither maximum classes nor a monotone sweep. We refute it without deciding the maximum-class restriction.

A set of coordinates is shattered if every subset of it occurs as its intersection with a concept. The VC dimension is the size of the largest shattered set. A class is ample, or shattering-extremal, when its number of shattered sets equals its cardinality. A maximum class of VC dimension $d$ on $n$ coordinates instead has cardinality $\sum_{j=0}^d\binom nj$.

**Theorem.** There is an ample concept class of VC dimension three, with 17 concepts on eight coordinates, realized by the sign patterns of a nonempty open convex region, which admits a corner peeling but no simultaneous corner peeling and min-peeling.

**Proof.** Write a binary concept as the subset of its positive coordinates. Two concepts are neighbors when they differ in exactly one coordinate. For a class $D$ and vertex $v$, let $N_D(v)$ be the set of coordinates $i$ for which $v\triangle\{i\}$ also belongs to $D$. The degree of $v$ is $|N_D(v)|$. A coordinate cube through $v$ with free set $S$ is
\[
 \mathcal Q(v,S)=\{v\triangle U:U\subseteq S\}.
\]
In particular a face of dimension $|S|$ lies in $D$ precisely when $\mathcal Q(v,S)\subseteq D$.

We use the following equivalent form of the criterion in [8, Definition 13]. A vertex $v\in D$ is a corner if and only if $\mathcal Q(v,N_D(v))\subseteq D$. Indeed, each free coordinate of any cube through $v$ gives a neighbor, so its free set is contained in $N_D(v)$. A cube containing all the neighboring vertices must have every element of $N_D(v)$ as a free coordinate. Conversely, if the cube with that entire free set exists, every other cube through $v$ has a subset of its free coordinates. It is the unique greatest-dimensional cube through $v$, containing all the neighbors, as required.

Let $P,Q$ be disjoint triples and let $a,b$ be two further coordinates. Define
\[
 C=\{\varnothing\}\cup\{\{a\}\cup U:U\subseteq P\}
                  \cup\{\{b\}\cup V:V\subseteq Q\}.
\]
Each marked subfamily is a full three-dimensional cube. These two cubes and the empty concept are pairwise disjoint, giving $1+8+8=17$ concepts. The markers attach the cubes to the empty vertex individually, without creating an edge between the cubes. Taking dimension three rather than two ensures that their vertices have strictly greater degree than the connecting vertex.

The empty concept has exactly the two neighbors $\{a\}$ and $\{b\}$. It is not a corner: the cube through it with free set $\{a,b\}$ would contain $\{a,b\}$, which does not belong to $C$. Every concept in either marked cube has at least three neighbors inside that cube, obtained by toggling one of its three free coordinates. Thus the empty concept is the unique minimum-degree vertex. A simultaneous minimum-degree and corner peeling therefore cannot make a first deletion.

A corner peeling does exist. In the $a$-cube remove the concepts $\{a\}\cup U$ for nonempty $U$ in decreasing order of $|U|$, breaking ties arbitrarily. When a concept $\{a\}\cup U$ is removed, all its proper subsets of the form $\{a\}\cup W$ with $W\subset U$ remain, and all its strict supersets have been removed. There is no neighbor in the other marked cube; deleting the marker $a$ would give a nonempty unmarked subset of $P$, which is absent. So the neighbor directions are precisely $U$, and their cube consists of the still present concepts $\{a\}\cup W$ with $W\subseteq U$. The corner criterion applies at each deletion. When only $\{a\}$ remains in this cube, its one neighbor is the empty concept, so it too is a corner. Repeat in the $b$-cube, then remove the isolated empty concept, which has a zero-dimensional cube. For concreteness label $a=0,b=1,P=\{2,3,4\},Q=\{5,6,7\}$. One such order, writing each vertex as the string of its members, is
\[
 0234,023,024,034,02,03,04,0,\quad
 1567,156,157,167,15,16,17,1,\quad \varnothing.
\]
This ordering is a certificate with 17 steps; the argument for the neighbor-direction criterion checks each step in the same way.

We next show that the class is ample, meaning that the number of shattered coordinate subsets equals its cardinality. A set is shattered when each of its subsets occurs as the intersection with a concept. The subsets of $P$ and of $Q$ are shattered, and both singleton markers are shattered. No pair meeting distinct parts of the partition $P,Q,\{a\},\{b\}$ can be shattered. For a pair $\{a,p\}$ with $p\in P$, the trace $\{p\}$ is missing because the marker is mandatory whenever $p$ occurs; similarly for $\{b,q\}$ with $q\in Q$. Every other cross-part pair is missing the trace with both coordinates present. Since every subset of a shattered set is shattered, any shattered nonempty set lies entirely within one of the four parts. The exact shattered family is therefore
\[
 2^P\cup 2^Q\cup\{\{a\},\{b\}\}.
\]
Its cardinality is $8+8-1+2=17$, and its largest member has cardinality three. Thus the class is ample and has VC dimension exactly three. It is not maximum: a maximum class of VC dimension three on eight coordinates would have $\sum_{j=0}^3\binom8j=93$ concepts.

Finally, in $\mathbb R^8$ consider the region
\[
 K=\{x:x_a+x_b<0,\quad x_p<x_a\ (p\in P),\quad
 x_q<x_b\ (q\in Q)\}.
\]
This intersection of open halfspaces is open and convex. Off the coordinate hyperplanes, the positive coordinates form an element of $C$: at most one marker can be positive, and each positive coordinate in a triple forces its marker to be positive.

Conversely, the empty pattern is attained with $x_a=x_b=-1$ and the remaining coordinates $-2$. For the pattern $v=\{a\}\cup U$ with $U\subseteq P$, choose $x_a=1$, $x_b=-2$, $x_p=1/2$ for $p\in U$, $x_p=-1$ for $p\in P\setminus U$ and $x_q=-3$ for all $q\in Q$. These nonzero coordinates satisfy all inequalities and realize the pattern. Interchanging the markers and triples gives the $b$-marked patterns. Thus $K$ realizes precisely $C$.

□

## Related work and scope

Rubinstein, Bartlett and Rubinstein [6, §5, Theorem 43 and Corollary 44, [author PDF](https://www.bipr.net/papers/RBR07-JCSS.pdf)] construct classes with minimum degree greater than VC dimension. These have no corner, since all the neighbor directions of a corner form a shattered set. The maximum class without corners of Chalopin, Chepoi, Moran and Warmuth [2, Theorem 4.5, arXiv v2], using Hall's partial-shelling example, also fails the antecedent.

Lawrence [5, Theorem 1] proved that convex orthant patterns are lopsided; for open regions, open and closed orthants give the same patterns. Ampleness is the equivalent shattering condition [2, §3.1, arXiv v2]. Bandelt, Chepoi, Dress and Koolen [1, Theorem 4] study weakly convex realization. Knauer and Marc [4, Proposition 5.5, arXiv v3] generalize Hall's peelability result for realizable lopsided sets to realizable complexes of oriented matroids with ordered corner chunks, not minimum-degree single-vertex deletions.

Rubinstein and Rubinstein [10, Theorem 4.4 and Corollary 4.7] use extensions for compression of intersection-closed classes, not simultaneous peeling of the original class. Guan [3, Theorem 4.3] (also [formalized in Lean](https://github.com/keverage-guan/ample3/blob/4343b0a6e260a2e0e151ad60ad7cd3d8e4e651fd/lean/Ample3/Main.lean#L131)) proves proper unlabeled compression for nonempty ample classes of VC dimension at most three without requiring such a deletion order. The result here concerns deletions. The full text of Rubinstein's 2013 chapter [9] was unavailable.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/3a42ca6407cfcbbc51784d68977d5d57abf7ce1b/results/combinatorics/rubinstein-rubinstein-minimum-degree-corner-peeling/lean) verifies the entire theorem, including the 17-step peeling, corner criterion and sign realization. No additional premises or native evaluation are used. All six modules were independently replayed; 12 reported declarations use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the construction, revised the proof and implemented the Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, prior work and formal correspondence, and independently replayed Lean. This is not human peer review.

## Revision history

We retained the construction, made the corner criterion and peeling certificate explicit, and added formal verification and related-work credit. See the [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/5841adb5b8f88c8bc2f7be7cd77c96ebc6794bc5/results/combinatorics/rubinstein-rubinstein-minimum-degree-corner-peeling/note.pdf).

## References

1. Hans-Jürgen Bandelt, Victor Chepoi, Andreas Dress and Jack Koolen. *Geometry of ample/lopsided sets*. 2026. [arXiv:2603.27835v1](https://arxiv.org/abs/2603.27835v1)
2. Jérémie Chalopin, Victor Chepoi, Shay Moran and Manfred K. Warmuth. *Unlabeled sample compression schemes and corner peelings for ample and maximum classes*. Journal of Computer and System Sciences, 127:1–28, 2022. [doi:10.1016/j.jcss.2022.01.003](https://doi.org/10.1016/j.jcss.2022.01.003) [arXiv:1812.02099v2](https://arxiv.org/abs/1812.02099v2)
3. Kevin Guan. *Ample classes of VC dimension 3 have unlabeled sample compression schemes of size 3*. 2026. [arXiv:2612.41877v1](https://arxiv.org/abs/2612.41877v1)
4. Kolja Knauer and Tilen Marc. *Corners and simpliciality in oriented matroids and partial cubes*. European Journal of Combinatorics, 112:103714, 2023. [doi:10.1016/j.ejc.2023.103714](https://doi.org/10.1016/j.ejc.2023.103714) [arXiv:2002.11403v3](https://arxiv.org/abs/2002.11403v3)
5. Jim Lawrence. *Lopsided sets and orthant-intersection by convex sets*. Pacific Journal of Mathematics, 104(1):155–173, 1983. [doi:10.2140/pjm.1983.104.155](https://doi.org/10.2140/pjm.1983.104.155)
6. Benjamin I. P. Rubinstein, Peter L. Bartlett and J. Hyam Rubinstein. *Shifting: One-inclusion mistake bounds and sample compression*. Journal of Computer and System Sciences, 75(1):37–59, 2009. [doi:10.1016/j.jcss.2008.07.005](https://doi.org/10.1016/j.jcss.2008.07.005)
7. Benjamin I. P. Rubinstein and J. Hyam Rubinstein. [*Geometric & topological representations of maximum classes with applications to sample compression*](https://colt2008.cs.helsinki.fi/papers/88-Rubinstein.pdf). Proceedings of the 21st Annual Conference on Learning Theory, pp. 299–310, 2008.
8. Benjamin I. P. Rubinstein and J. Hyam Rubinstein. [*A geometric approach to sample compression*](https://www.jmlr.org/papers/v13/rubinstein12a.html). Journal of Machine Learning Research, 13(42):1221–1261, 2012. [arXiv:0911.3633v1](https://arxiv.org/abs/0911.3633v1)
9. Hyam Rubinstein. *Some of Hyam's favourite problems*. In Craig D. Hodgson, William Jaco, Martin Scharlemann and Stephan Tillmann (eds.), Geometry and Topology Down Under, Contemporary Mathematics 597, pp. 165–175. AMS, 2013. [doi:10.1090/conm/597/11778](https://doi.org/10.1090/conm/597/11778)
10. J. Hyam Rubinstein and Benjamin I. P. Rubinstein. *Unlabelled sample compression schemes for intersection-closed classes and extremal classes*. Advances in Neural Information Processing Systems, 35:13078–13090, 2022. [doi:10.52202/068431-0950](https://doi.org/10.52202/068431-0950) [arXiv:2210.05455v1](https://arxiv.org/abs/2210.05455v1)
