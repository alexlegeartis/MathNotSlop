# Compact factors in free topological groups (2015)

Note 2314. First published 29 December 2026; revised 2 January 2027.

Alexey Kravatskiy  
Research led by OpenAI Dot.

**Abstract.** We prove that the free topological group of every compact metrizable space is the product of a compact set of words of length at most two and a zero-dimensional, $\sigma$-compact subspace. This answers the metrizable variant of Arhangel'skii and van Mill's Problem 4.24 (2015).

[Arhangel'skii and van Mill](https://staff.science.uva.nl/j.vanmill/papers/papers2015/1-s2.0-S016686411400340X-main.pdf#page=8) [2, Problem 4.24, p. 12] ask whether the Markov free topological group $F(X)$ of a compact (metrizable) space $X$ admits a factorization $KY$, where $K$ is compact and $Y$ is zero-dimensional. Here zero-dimensional means having a base of clopen sets, not just having singleton connected components. We answer the metrizable variant, without treating the unrestricted compact case or Problems 4.23 and 4.25.

The main idea is to prepend two negative letters to a reduced word. The first records a Cantor parameter and the second is chosen from two markers so that neither prefix letter cancels. Multiplying back by the two positive letters recovers the original word.

**Theorem 1.**
For every compact metrizable space $X$, there exist subsets $K,Y\subset F(X)$ such that $K$ is compact and all its elements have reduced word length at most two, $Y$ is $\sigma$-compact with a clopen base in its subspace topology, and $F(X)=KY$.

**Proof.**
*The free group model.*
First work with the abstract free group on $X$, endowed with any Hausdorff group topology for which its generator map is continuous. The factorization holds for every such topology, and therefore for the Markov topology. We verify the canonical model below.

If $X$ is countable then $F(X)$ is countable, since all words are finite lists of signed generators. A Hausdorff topological group is completely regular. In a countable completely regular space, for $z$ in an open set $U$ choose a continuous $g$ into $[0,1]$ with $g(z)=0$ and $g=1$ off $U$. A level in $(0,1)$ outside the countable image of $g$ gives a clopen strict sublevel set containing $z$ inside $U$. Thus $Y=F(X)$ has a clopen base and is a countable union of singletons; take $K=\{1\}$. This includes $X=\varnothing$.

*Compact families of reduced words.*
Suppose $X$ is uncountable. Being compact metrizable, it contains a continuous one-to-one image of Cantor space $C=\{0,1\}^{\mathbb N}$ [5]. Write $c:C\to X$ for its parametrization, choose distinct $a,b\in X$, and put

$$
K=\{a\,c(q):q\in C\}\cup\{b\,c(q):q\in C\},
$$

regarding points of $X$ as free generators. Both ranges are compact by continuity of multiplication and of the generator map. Each word has two positive letters, so its reduced length is two.

For $n\ge0$, signs $s=(s_1,\ldots,s_n)\in\{-1,1\}^n$ and a marker $t\in\{a,b\}$, let $G_{n,s,t}$ be the tuples $x\in X^n$ satisfying

$$
x_i\ne x_{i+1}\text{ whenever }s_i\ne s_{i+1},
 \qquad x_1\ne t\text{ if }n>0\text{ and }s_1=1.
$$

Then the word $w(x)=x_1^{s_1}\cdots x_n^{s_n}$, as well as $t^{-1}w(x)$, is already reduced. For $n=0$, the empty tuple has word $1$. The conditions define an open subset of the compact metrizable space $X^n$: they are finite intersections of inverse images of complements of closed diagonals or points. Each $G_{n,s,t}$ is thus locally compact and second countable, hence has a countable compact cover

$$
G_{n,s,t}=\bigcup_{k\ge0}D_{n,s,t,k}.
$$

The word map on the full product is continuous, since it is a finite product of generators and their inverses. Every group element is represented in some family: take its reduced form and choose $t$ different from its first generator if that letter is positive (either marker is allowed otherwise). This includes the identity.

Fix one compact set $D=D_{n,s,t,k}$. If it is empty, assign the empty piece. Otherwise the Hausdorff–Alexandroff theorem [5] gives a continuous surjection $h:C\to D$. Define

$$
f(q)=c(q)^{-1}t^{-1}w(h(q)),\qquad Y_D=f(C).
\tag{1}
$$

The first two letters of this word are negative; they cannot cancel each other, and the definition of $D$ excludes a cancellation of the second with the next letter. All remaining letters are already reduced. Equality of two outputs of $f$ identifies their first letters, hence $c(q)$ and $q$. The map $f$ is continuous and injective; compactness of $C$ and Hausdorffness of the group make $Y_D$ a compact subspace homeomorphic to Cantor space, in particular zero-dimensional. For each $x\in D$, choose $q$ with $h(q)=x$. Then

$$
w(x)=\bigl(t\,c(q)\bigr)\bigl(c(q)^{-1}t^{-1}w(h(q))\bigr)\in KY_D.
\tag{2}
$$

Define $Y$ to be the union of all pieces. The indexing set is countable: the word length is natural, the sign vector and the marker have finite choice, and the index in each compact cover is natural. Thus $Y$ is $\sigma$-compact, and (2) proves $KY=F(X)$, not merely density of that product.

*The clopen base of the union.*
Being a subspace of a completely regular Hausdorff group, $Y$ is regular; $\sigma$-compactness makes it Lindelöf and therefore normal. The following elementary argument supplies a clopen basis directly.

Suppose a normal Hausdorff space $Z$ is the union of countably many compact zero-dimensional subspaces $D_0,D_1,\ldots$. Fix $z\in U$ with $U$ open. Begin with disjoint closed sets $A_0=\{z\}$ and $B_0=Z\setminus U$. Given disjoint closed sets $A_i,B_i$, cover $A_i\cap D_i$ by clopen neighborhoods in $D_i$ avoiding $B_i\cap D_i$. Compactness gives a finite subcover, so their union $V$ is clopen in $D_i$, contains $A_i\cap D_i$, and avoids $B_i\cap D_i$. The expanded closed sets

$$
A_i\cup V,\qquad B_i\cup(D_i\setminus V)
$$

are disjoint; the added pieces are compact and hence closed in $Z$. By normality these two sets have open neighborhoods with disjoint closures. Indeed, take an open neighborhood of the first whose closure misses the second, then an open neighborhood of the second whose closure misses the first closure. Let the two closures be $A_{i+1},B_{i+1}$. In particular,

$$
A_i\subset\operatorname{int} A_{i+1},\qquad
 B_i\subset\operatorname{int} B_{i+1},\qquad
 D_i\subset\operatorname{int} A_{i+1}\cup\operatorname{int} B_{i+1}.
$$

By nesting, sets from the two families are disjoint even at different indices. It follows that

$$
L=\bigcup_{i\ge0}\operatorname{int}A_i,\qquad
 R=\bigcup_{i\ge0}\operatorname{int}B_i
$$

are disjoint open sets whose union is all of $Z$. In particular $L$ is clopen and $z\in L\subset U$. Applied in $Z=Y$ to the compact Cantor pieces of (1), this proves the required clopen base.

*The canonical Markov topology.*
For completeness we justify the model used in this argument. The finest group topology on the abstract free group for which the generator map is continuous is the topology generated by the union of all group topologies with this property. Finite intersections of their open sets form a basis, so both group operations and the generator map remain continuous. A continuous map from $X$ into a topological group extends uniquely to an algebraic homomorphism. The topology induced by that homomorphism is itself an eligible group topology, so the extension is continuous in the finest topology.

To show Hausdorffness we use the earlier separation argument from *Topology by Example* [7], based on a Hartman–Mycielski group [4]. Its test group consists, for a group $H$, of functions on the real line with values in $H$, equal to the identity off $[0,1)$ and locally constant from the right. Equip this group with pointwise operations and the metric given by the outer Lebesgue measure of the disagreement set in $[0,1)$. Two distinct functions disagree on a nondegenerate interval, so their distance is positive. The triangle inequality and continuity of multiplication and inversion follow from containment of disagreement sets in unions of the corresponding sets for factors. A pulse of value $h\in H$ on $[0,r)$ and identity elsewhere depends continuously on $r\in[0,1]$, because the distance between two such pulses is bounded by the absolute difference of the lengths.

Complete regularity of $X$ permits a continuous interpolation of arbitrary prescribed values at time zero on any finite set of generators. Inductively, to prescribe a value $h$ at a new generator $x$, take a continuous $u:X\to[0,1]$ vanishing at $x$ and equal to one at the preceding generators. Given the old interpolant $g$ into the test group, multiply it on the left by the pulse of value $h\,g(x)(0)^{-1}$ and length $1-u$. The new interpolant is continuous, fixes the previous values at time zero, and takes the prescribed value there at $x$.

Take $H$ to be the free group on a countable alphabet, assign distinct letters to the finitely many generators used by two distinct reduced words, and lift the resulting interpolant to the abstract free group via the universal property. Evaluation at zero is algebraically a homomorphism; relabelling the assigned letters back to the original generators recovers both words. Evaluation need not be continuous for this distinction. Thus distinct words are separated by a continuous homomorphism into a metric topological group, establishing Hausdorffness. Since $X$ is compact and its generator map is injective and continuous, the generator map is a closed embedding. This checks the usual Markov model, including the empty space, and completes the proof. $\square$

## Related work
Uspenskii [6, proof of Theorem 4, pp. 567–568] establishes for dyadic compact $X$ a dense zero-dimensional $\sigma$-compact subgroup of $F(X)$ generated by the image of the finite-support part of a Cantor cube. Here we cover every word with one compact factor. For related compact factors and dimension questions, see [1, 3]. The clopen argument gives the compact-piece case of the zero-dimensional countable closed sum principle used in [2, proof of Theorem 4.5, p. 10]. No priority claim is made.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/3ea7f5a836906bdb68899b31c649005a146e0f5f/results/topology/arhangelskii-van-mill-compact-metrizable-free-group-factorization/lean) verifies the canonical Markov factorization for every compact metrizable $X$, including the countable and empty cases, and the generic theorem for any Hausdorff group topology on that free group with continuous generators. No external theorem parameters occur. It uses the library's [Cantor embedding](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/MetricSpace/Perfect.lean#L135) and [Hausdorff–Alexandroff](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/MetricSpace/HausdorffAlexandroff.lean#L78) theorems [5], with the compact family, prefix and clopen-union arguments proved in the development.

The retained **Step.lean** is an attributed port of prior test-group and separation code [7]: [GeneralLayer037](https://github.com/DRMacIver/topology-by-example/blob/16f1181da0896437276f1d9c0ffdaf970d9a39ce/lean/TopologyByExample/Theorems/Consolidated/GeneralLayer037.lean) and [MarkovFreeSeparation](https://github.com/DRMacIver/topology-by-example/blob/16f1181da0896437276f1d9c0ffdaf970d9a39ce/lean/TopologyByExample/Theorems/MarkovFreeSeparation.lean), 19 December 2026. The [MarkovFree](https://github.com/DRMacIver/topology-by-example/blob/16f1181da0896437276f1d9c0ffdaf970d9a39ce/lean/TopologyByExample/Theorems/MarkovFree.lean) model is also prior. Copyright, AI provenance, modification notices and the Apache-2.0 license are preserved. Neither this model nor the test group is claimed as new. All ten accepted modules independently replayed successfully; the 89 audited statements use only standard Lean axioms or none.

## AI Usage
OpenAI Dot developed the two-marker factorization and its Lean proof. The test-group and separation proof are prior work by Topology by Example.

## AI Reviewers
An independent OpenAI reviewer checked the proof, source scope, adapted-code attribution and license, and replayed the accepted Lean sources. This is AI review.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/topology/arhangelskii-van-mill-compact-metrizable-free-group-factorization/note.pdf) used metric thresholds and a Tietze extension argument. The markers and factorization remain; this revision uses compact covers of open sets and closed-pair recursion, and includes the attributed Markov model.

## References

[1] A. V. Arhangel'skii. [Perfect mappings in topological groups, cross-complementary subsets and quotients](https://cmuc.karlin.mff.cuni.cz/pdf/cmuc0304/arhange.pdf). *Commentationes Mathematicae Universitatis Carolinae*, 44(4):701–709, 2003.

[2] A. V. Arhangel'skii and J. van Mill. Topological groups with a $bc$-base. *Topology and its Applications*, 179:5–12, 2015. [doi:10.1016/j.topol.2014.08.012](https://doi.org/10.1016/j.topol.2014.08.012)

[3] A. V. Arhangel'skii and J. van Mill. Some aspects of dimension theory for topological groups. *Indagationes Mathematicae*, 29(1):202–225, 2018. [doi:10.1016/j.indag.2016.11.024](https://doi.org/10.1016/j.indag.2016.11.024)

[4] S. Hartman and J. Mycielski. On the imbedding of topological groups into connected topological groups. *Colloquium Mathematicum*, 5(2):167–169, 1958. [doi:10.4064/cm-5-2-167-169](https://doi.org/10.4064/cm-5-2-167-169)

[5] The mathlib community. [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). Lean mathematical library, commit 0df444a3, 2026.

[6] V. V. Uspenskii. Topological groups and Dugundji compacta. *Mathematics of the USSR-Sbornik*, 67(2):555–580, 1990. [doi:10.1070/SM1990v067n02ABEH002098](https://doi.org/10.1070/SM1990v067n02ABEH002098)

[7] Lucas Wiman, Evgenii Pavlov, David R. MacIver, et al. [Topology by Example](https://github.com/DRMacIver/topology-by-example/tree/16f1181da0896437276f1d9c0ffdaf970d9a39ce). Lean development, commit 16f1181d, 19 December, 2026.
