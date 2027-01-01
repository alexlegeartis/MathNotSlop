# The convergent sequence as an open and closed image (2006)

Note 2511. First published 30 December 2026; revised 1 January 2027. Alexey Kravatskiy. Research led by OpenAI Dot.

## Abstract

We prove that the usual convergent sequence is simultaneously an open and closed continuous image of a relatively locally finite Hausdorff space, answering Ellen Mir's 2006 question. The domain is separable, has cardinality continuum, and has finite isolated nonzero fibers and a closed discrete noncompact zero fiber. The target is not relatively locally finite, refuting Pareek's 2010 preservation theorem. The map also contradicts his lifting lemma on the original sequence indices. Sparse ultrafilter cores and eventually disjoint finite blocks give the construction.

A subset $A$ of a space $X$ is *finitely located* if every subset of $A$ closed in the ambient space $X$ is finite. A Hausdorff space is *relatively locally finite* if each point has a finitely located neighborhood [2, Definition 1.1, p. 342]. Finite location is inherited by subsets, so one may require the neighborhoods to be open. Let $Y=\{0\}\cup\{1/n:n\ge1\}$ have its usual topology. Arhangel'skii and Gordienko's closed continuous image result [1], as reported by Mir [2, pp. 342, 347], and Mir's open continuous image result [2, Theorems 3.2 and 3.3] establish the two mapping properties separately. On p. 347 Mir asks whether a single map can be both open and closed. Pareek's later preservation claim [3, Theorem 3, p. 95] would give a negative answer. Our construction answers Mir affirmatively and contradicts that claim.

**Theorem 1.** There is a separable relatively locally finite Hausdorff space $X$ of cardinality $\mathfrak c$ and a continuous surjection $f:X\to Y$ which is both open and closed. Every nonzero fiber is finite and consists of isolated points. The fiber over zero is closed, discrete and noncompact. The target itself is not relatively locally finite.

**Proof.** Every infinite set of isolated points will have at least two remainder points in its closure, whereas each basic neighborhood contains at most one remainder point. At each point mapping to zero, every neighborhood must also meet all sufficiently late levels. Sparse ultrafilter cores give the first property and eventually disjoint blocks give the second.
## The selected ultrafilters
Use positive integers $\mathbb N=\{1,2,\ldots\}$ as levels. Let

$$
D=\bigsqcup_{n\ge1}D_n,\qquad
D_n=\{n\}\times\{0,1\}^n\times\{1,\ldots,n\}.
$$

Each level is finite, and $D$ is countable. A set is *sparse* if it meets each level in at most one point. Every infinite $T\subset D$ contains the range of a sequence $s:\mathbb N\to T$ with strictly increasing levels: after any chosen point, the union of levels no later than its level is finite, so another point of $T$ can be selected at a strictly later level.

Fix a free ultrafilter $u$ on $\mathbb N$, obtained by extending the cofinite filter. For each sequence $s$ with strictly increasing levels, let $p_s=s_*(u)$ be its pushforward ultrafilter on $D$. It is free since $s$ is injective, and contains its sparse range. Let $P=\{p_s:s\text{ is such a selector}\}$ be the set of distinct selected ultrafilters. For every $p\in P$, choose a representing selector and write $S_p$ for its range, so $S_p$ is sparse and belongs to $p$.

Every infinite $T\subseteq D$ belongs to at least two distinct members of $P$. Indeed, choose an increasing-level selector in $T$; the subsequences with even and odd indices have disjoint ranges and are again increasing-level selectors. Their pushforwards both contain $T$ and are distinct because no ultrafilter contains two disjoint sets.

The selected range $P$ has at most continuum elements because the indexing selectors form a subset of the countable product $D^{\mathbb N}$, of cardinality continuum. This bound is for the selected range, not all ultrafilters on a countable set. Conversely, for each binary infinite word $t$, use the selector $(n,t|_n,1)_{n\ge1}$. Distinct words eventually differ in their prefixes, so these selectors have finite intersection of ranges. Their free ultrafilters are distinct. Thus $|P|=\mathfrak c$.

Choose an injection $p\mapsto c(p)$ into the infinite binary words and put

$$
 F_{p,n}=\{n\}\times\{c(p)|_n\}\times\{1,\ldots,n\}.
$$

This block has $n$ points; blocks of distinct ultrafilter points are disjoint at all sufficiently late levels.

## Topology and separation

Take the disjoint union $X=D\sqcup P$, with points of $D$ isolated. At $p\in P$ use the neighborhoods

$$
 U(p;A,N,L)=\{p\}\cup A\cup
       \bigcup_{n\ge N}\left(F_{p,n}\setminus\bigcup_{B\in L}B\right),
$$

where $A\in p,\ A\subseteq S_p$, $N\in\mathbb N$, and $L$ is a finite list of sparse subsets of $D$. The list may be empty. There are basic neighborhoods at each point. At a fixed $p$, intersections contain a basic neighborhood obtained by replacing the cores by their intersection, the thresholds by their maximum, and the lists by their concatenation. Different ultrafilter points' basic neighborhoods meet only in isolated points. Thus these sets and the singletons of $D$ form a base for a topology.

For any $L$ of length $k$, at most $k$ points per level are deleted from the corresponding block. Hence whenever $n\ge N$ and $n>k$, its retained part is nonempty. This elementary count is the retained-block estimate we need.

The space is Hausdorff. Isolated points separate one another. To separate $p$ from $d\in D$, choose $A=S_p\setminus\{d\}\in p$ and $L=(\{d\})$; this neighborhood misses $d$. For $p\ne q$ choose a set $B\in p$ with $D\setminus B\in q$, using distinct ultrafilters. Put $A_p=S_p\cap B$ and $A_q=S_q\setminus B$. The cores are disjoint sparse sets with $A_p\in p$ and $A_q\in q$. Choose $N$ beyond which the blocks are disjoint. The neighborhoods with the choices $A_p,L=(A_q)$ at $p$ and $A_q,L=(A_p)$ at $q$, using this common $N$, are disjoint: each block tail avoids the opposite core, and the tails themselves are disjoint.

## Relative local finiteness

For infinite $T\subseteq D$, choose two distinct $p,q\in P$ containing $T$. The core of any basic neighborhood at either point belongs to its ultrafilter, so intersects $T$. Hence the closure of $T$ contains both $p,q$.

A basic neighborhood contains exactly one point of $P$. If an infinite closed subset of it existed, its intersection with $D$ would be infinite and the preceding fact would give two points of $P$ in its closure. Closedness would force both into the neighborhood, a contradiction. So every basic neighborhood is finitely located in $X$; the isolated singletons also are. This proves relative local finiteness.

## One map with both properties

Define $f(d)=1/n$ for $d\in D_n$, and $f(p)=0$ for $p\in P$. Every level is nonempty and $|P|=\mathfrak c$, so $f$ is surjective. The nonzero fibers are precisely the finite sets $D_n$, all isolated. For continuity at a point $p$ over zero, remove the finitely many isolated points in levels $n<N$ from $S_p$, which leaves a member of its free ultrafilter; use that core, the threshold $N$ and the empty list. This neighborhood maps into zero and the tail starting at $N$. Continuity at isolated domain points is immediate.

An open set missing $P$ maps to isolated points of $Y$, hence has open image. An open set meeting $P$ contains a basic neighborhood at some such point. Its retained blocks are nonempty in every sufficiently late level, so the image contains zero and a full tail, and is open.

A closed set meeting $P$ maps to a set containing zero; every such subset of $Y$ is closed. If a closed set misses $P$, it cannot be infinite by the external accumulation result. Its finite image is closed in $Y$. Thus $f$ is also closed.

Every basic neighborhood at an ultrafilter point has a nonempty core in the countable set $D$. Hence $D$ is dense and $X$ separable. Since $|P|=\mathfrak c$, $|X|=\mathfrak c$. Finally any neighborhood of zero in $Y$ contains zero together with a whole infinite tail, a closed subset of $Y$; hence $Y$ is not relatively locally finite. The zero fiber is precisely $P$, closed by continuity and discrete in its subspace topology because a basic neighborhood meets $P$ only at its center. It is infinite, hence not compact.
$\square$

## Pareek's preservation and lifting claims
Pareek [3, Definitions 1–2, p. 93 and Theorem 3, p. 95] uses the same relative local finiteness condition, in the Hausdorff setting. His theorem asserts preservation under every continuous open and closed surjection, without a compact-fiber restriction. The map just constructed is therefore a counterexample to his Theorem 3.

On p. 94 the proof of Theorem 1 asserts that a convergent net with a tail in a finitely located neighborhood has finite range on some tail. Finite location concerns ambient-closed subsets; net tails need not be closed. Theorem 2 uses this reasoning to characterize relative local finiteness by eventual constancy of all convergent nets. Every $p\in P$ is nonisolated by the nonempty cores. Direct its open neighborhoods by reverse inclusion and choose a point different from $p$ in each. The resulting net converges to $p$ but is not eventually constant, by uniqueness of Hausdorff limits. This contradicts Theorem 2.

Pareek [3, Definition 5 and Lemma 1, pp. 94–95] also asserts a convergent lift of each convergent net on its original directed index set, not merely a lift of a subnet. The choice of lifts in neighborhoods does not justify a convergent lift on that same set of indices. In our example the injective sequence $(1/n)_{n\ge1}$ converges to zero in $Y$. Any lift on the same natural-number indices is injective, by the distinct image values. No injective sequence can converge in a relatively locally finite Hausdorff space: were it to converge to $x$, a sufficiently late tail together with $x$ would be an infinite compact set inside a finitely located neighborhood of $x$. In a Hausdorff space this compact set is ambient-closed, a contradiction. Hence there is no convergent lift on the original indices, refuting Lemma 1 independently of the failure of Theorem 2.

## Related work and scope
Arhangel'skii and Gordienko [1], as credited by Mir [2, pp. 342, 347], used the Katětov extension for their closed map. Yasui [4, § 1 and Theorem 2, p. 353] uses selections of accumulation points and characterizes relative local finiteness via infinitely many accumulation points of infinite subsets in suitable neighborhoods, including external ones. Mir [2, Lemma 3.1 and Theorems 3.2–3.3] uses selections in the Stone–Čech remainder. We use these earlier mechanisms. We have not consulted the full 1994 article, so Pareek's attribution to its Question 10 remains indirect. We address only Mir's simultaneous-map question and make no firstness claim.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/bb95e975340b06cfed4e0db644230542ff09e223/results/topology/mir-open-closed-relatively-locally-finite-sequence/lean) constructs the actual ultrafilters, domain topology, selected family of cardinality continuum and map onto the specified real subspace. The formal levels start at zero with value $1/(n+1)$. All the theorem's properties and the counterexamples to Pareek's Theorem 3 and Lemma 1 are proved. The nonisolation of $P$ is proved, but the general neighborhood-indexed net diagnosis of Theorem 2 is paper-level only. There are no additional mathematical theorem premises. All fourteen modules were independently replayed and the seventeen Main axiom reports contain only standard Lean axioms.

## AI Usage
OpenAI Dot developed the construction and proof and led the formalization; Alexey Kravatskiy directed and curated the work.

## AI Reviewers
Independent AI review covered the sources, proof, formal correspondence and replay. No human peer review is claimed.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/d692182e271a978579c272686bd2a015f2ec64f0/results/topology/mir-open-closed-relatively-locally-finite-sequence/note.pdf) used sparse-set ultrafilter extensions and density-ratio blocks. We use selector pushforwards and finite sparse deletions, clarify cardinality, add Pareek's omitted claims and their counterexamples, and record the verification. The original answer is unchanged.

## References

[1] A. V. Arhangel’skii and I. Yu. Gordienko. [Relatively locally finite Hausdorff spaces](https://zbmath.org/549562). *Questions and Answers in General Topology*, 12(1):15–25, 1994.

[2] Ellen Mir. [Images of relatively locally finite Hausdorff spaces](https://topology.nipissingu.ca/tp/reprints/v30/tp30123.pdf#page=8). *Topology Proceedings*, 30(1):341–349, 2006.

[3] Chandra Mohan Pareek. On a problem of A. V. Arhangelskii & I. Yu. Gordienko related to images of relatively locally finite space. *Questions and Answers in General Topology*, 28(1):93–95, 2010. [doi:10.82665/qagt.28.1_93](https://doi.org/10.82665/qagt.28.1_93)

[4] Yoshikazu Yasui. [On problems of A. V. Arhangel’skiĭ and I. Yu. Gordienko](https://topology.nipissingu.ca/tp/reprints/v19/tp19024.pdf#page=6). *Topology Proceedings*, 19:349–354, 1994.
