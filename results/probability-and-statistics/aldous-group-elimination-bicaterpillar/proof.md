# Uniform Bicaterpillars and the Group-Elimination Property (1996)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

In §3, pp. 8–9, of [*Probability Distributions on Cladograms*](https://www.stat.berkeley.edu/~aldous/Papers/me69.pdf#page=8), David Aldous requires a family of random rooted binary trees $T_n$, whose leaves are labeled by $[n]=\{1,\dots,n\}$, to be exchangeable and to satisfy the following condition: for each $1\le k<n$, given that $\{k+1,\dots,n\}$ is the group of descendant leaves of an internal vertex, restriction to $\{1,\dots,k\}$ has the distribution of $T_k$. This is the original group-elimination property. After identifying the Yule model, the uniform labeled cladogram model (PDA), and the uniformly labeled deterministic comb, he states [Conjecture 2 (p. 9)](https://www.stat.berkeley.edu/~aldous/Papers/me69.pdf#page=9):

> The three families above are the only families satisfying (i)-(ii).

The formal chapter year is 1996, [doi:10.1007/978-1-4612-0719-1_1](https://doi.org/10.1007/978-1-4612-0719-1_1); the proceedings hardcover appeared in December 1995. Zhu, Degnan and Steel repeat the conjecture in §7, p. 226, of their 2011 [journal article](https://doi.org/10.1016/j.tpb.2011.03.002) and [January preprint, p. 15](https://arxiv.org/pdf/1101.1311v1#page=15).

A **clade** is the set of descendant leaves of a vertex; a proper clade differs from the whole leaf set. Restricting a rooted tree to a nonempty subset of its leaves means retaining their connecting subtree, rooting it at their most recent common ancestor and suppressing vertices with only one retained child. Restriction to one leaf gives the one-leaf tree.

For a list of distinct labels $a_1,\dots,a_m$, the comb $C(a_1,\dots,a_m)$ is defined recursively: for $m=1$ it is the one-leaf tree, and for $m>1$ it has the leaf $a_1$ and the smaller comb $C(a_2,\dots,a_m)$ as root children. A *bicaterpillar* is a rooted binary tree whose two immediate root subtrees are combs, allowing either to be a singleton, as defined by Rosenberg (2007).

**Theorem.** For every $n\ge2$, let $T_n$ have the uniform distribution on non-plane rooted binary leaf-labeled bicaterpillars on $[n]$. Define $T_1$ as the one-leaf tree. The family is exchangeable and sampling consistent. Moreover, for every specified $A\subsetneq[n]$, with $2\le b=|A|\le n-1$,



$$
\mathbb P(A\text{ is a clade of }T_n)
=\frac{2}{\binom{n+1}{b}},
\qquad
\mathcal L(T_n|_{[n]\setminus A}\mid A\text{ is a clade})
=\mathcal L(T_{n-b}),
$$



after identifying the complementary labels with $[n-b]$ by any bijection. This family differs from all three named by Aldous, so the conjecture is false.

## 1. Marker construction

For a nonempty finite set $I$ of leaf labels choose a uniform permutation of $I\cup\{*\}$, with $*$ an additional distinguished symbol. If both sides of $*$ are nonempty, give the root two children: the comb on the labels left of the marker in reverse order, and the comb on its right in their displayed order. This means peeling labels from the marker towards the corresponding end of the permutation. When one side is empty use just the other comb without an extra root. Forget the ordering of the root children and denote the resulting tree by $F(I)$. For example, $a,b,*,c,d,e$ gives the root joining $C(b,a)$ and $C(c,d,e)$.

**Restriction lemma.** For every nonempty $J\subseteq I$, the restricted tree $F(I)|_J$ equals the tree obtained by deleting the labels in $I\setminus J$ from the permutation, retaining the marker, and applying the construction.

Indeed, restricting a comb to a nonempty subsequence of its leaves gives the comb on that subsequence in the original peeling order. This follows by induction from its recursive definition: the parent of a deleted peeled singleton is suppressed, whereas if no leaves of the smaller comb remain, the single surviving peeled leaf is the entire restriction. If both sides retain at least one leaf their common root remains; if one side becomes empty, the restricted tree is just the other comb, as in the construction. This proves the lemma.

All orders can be chosen jointly by sampling independent uniform marks on $(0,1)$ for each of the countably many leaf labels and the distinguished marker, and sorting the chosen finite set of marks. Ties occur with probability zero. The restriction lemma proves sampling consistency for every fixed subset. Exchangeability follows from the symmetry of the independent leaf marks.

**Uniformity lemma.** For $n=|I|\ge3$, every labeled bicaterpillar on $I$ has eight preimages under the marker construction; for $n=2$ there is one tree.

When both root children have at least two leaves, there are two ways to designate the left and right comb, and two choices of the final cherry order in each of these combs. This gives $2\cdot2\cdot2=8$ preimages. Otherwise one child is a singleton and the entire tree is a comb. A nonextreme marker then gives two orientations and two choices of final cherry order of the other comb, four orders. An extreme marker gives two possible ends and two choices of final cherry order of the full comb, four additional orders. These cases exhaust all possible marker positions producing the tree. At $n=2$ the unique tree has all six orders as its preimages.

Thus $F(I)$ is uniform on the $(n+1)!/8$ labeled bicaterpillars for $n\ge3$, and uniform on the singleton tree space for $n=2$. Equivalently, one can root a uniform unrooted labeled caterpillar on $n+1$ leaves at the neighbor of a prescribed outgroup leaf and delete that leaf, which is the marker. This differs from choosing uniformly over all root edges of an $n$-leaf caterpillar.

## 2. Conditional deletion of a clade

Fix $I$ with $n$ leaves and $A\subsetneq I$ with $2\le b=|A|\le n-1$. Put $B=I\setminus A$. A proper clade cannot span the two nonempty root subtrees, since the only common ancestor of leaves on both sides is the root whose descendant set is $I$. A nonsingleton clade contained in the left comb is a suffix of that comb's reversed peeling order, so an initial block of the full permutation. A clade contained in the right comb is similarly a terminal block. This includes a whole nonempty side when the other side is nonempty; when the marker is extreme, the sole comb also has exactly its corresponding extreme blocks as proper nonsingleton clades.

Therefore $A$ is a clade if and only if either the first $b$ symbols or the last $b$ symbols of the permutation are exactly the labels of $A$. These events are disjoint because the two position sets differ and each symbol occurs once. Each event has probability



$$
\frac{b!(n+1-b)!}{(n+1)!}
=\frac{1}{\binom{n+1}{b}}.
$$



Thus the clade probability is $2/\binom{n+1}{b}>0$.

Conditional on the first-block event, any given order of the $n+1-b$ remaining symbols $B\cup\{*\}$ has exactly $b!$ completions, so is uniform. The same holds for the last-block event, hence also for their disjoint union. The restriction and uniformity lemmas now give



$$
\mathcal L(F(I)|_B\mid A\text{ is a clade})=\mathcal L(F(B)).
$$



This proves the original external group-elimination identity for all nontrivial proper groups. If the definition includes singletons, their clade event is certain and ordinary sampling consistency gives the identity; when $|B|=1$, the complementary law is the deterministic singleton.

## 3. Distinction from the three classical families

For $n=4$, the balanced shape has root subtree sizes $2$ and $2$, and arises exactly when $*$ is third among the five symbols. Its probability is $1/5$. The comb model gives probability zero. Under the Yule model at three leaves there is one singleton root child, so splitting a uniformly chosen leaf gives the balanced tree precisely when that singleton splits, with probability $1/3$. Our family differs from both.

The four-leaf balanced probability under PDA is also $1/5$. To distinguish PDA consider the five-leaf labeled tree with root children leaf $5$ and the balanced quartet $((1,2),(3,4))$. It is impossible under the marker model, since all its proper nonsingleton clades are combs. Under PDA the exact tree has probability $1/(2\cdot5-3)!!=1/105$. Our family differs from PDA as well, completing the proof.

## Related work and scope

Rosenberg's [*Counting coalescent histories*](https://doi.org/10.1089/cmb.2006.0109) (2007), p. 361 and Figure 1, defines bicaterpillars, and Theorem 3.10 and Corollary 3.11 (pp. 371–372) include combs and count coalescent histories. The shape class is not new; the contribution is the conditional deletion identity for this distribution.

Forman, Haulk and Pitman's general exchangeable hierarchy representation was established in [*A representation of exchangeable hierarchies by sampling from random real trees*](https://doi.org/10.1007/s00440-017-0799-4) (2018), Theorem 5, p. 6 of [arXiv:1101.5619v4](https://arxiv.org/pdf/1101.5619v4#page=6). Their Example 3(ii), p. 11, samples from the Lebesgue interval with an endpoint root. Choosing an independent uniform interior root gives the present marker hierarchy in their framework. The representation by itself is not a proof of the conditional external group-elimination property. Hollering and Sullivant's [2022 paper](https://doi.org/10.1017/jpr.2021.28) characterizes exchangeability and ordinary sampling consistency, not this conditional identity.

Aldous introduces Markov branching separately in §4 of the original source. Both general beta-splitting and [Ford's alpha models](https://arxiv.org/abs/math/0511246v1) use the same smaller-tree model in their branches. Our model deliberately differs: each proper clade of size 4 contains a comb with probability one, whereas $T_4$ is balanced with positive probability. Hence this proof does not establish a conditional law for the *inside* of a clade, nor a Markov branching law, nor any identity after contracting the selected clade to one retained leaf. In particular, Bauman and Rosenberg call an inside-clade conditional statement under Yule group elimination in Theorem 5.1, p. 8, of [arXiv:2610.40894v1](https://arxiv.org/abs/2610.40894v1) (2026), whose indexed primary text supplies that statement. They use a different property from Aldous's original external deletion. Steel's [root-invariance theorem](https://doi.org/10.1016/j.ympev.2012.06.022) (2012) treats sampling consistency with uniform conditional rooting on edges, not external group elimination.

McKenzie's [2000 doctoral thesis](https://doi.org/10.26021/1542), per its abstract, verifies group elimination for the three classical models and obtains sampling-consistency bounds. Its full text was inaccessible for inspection. The later exact reprise by [Zhu, Degnan and Steel, 2011, §7](https://arxiv.org/pdf/1101.1311v1#page=15) cites the same three known families and restates Aldous's conjecture. The present note resolves one original question, not a classification of all exchangeable group-elimination laws or a biological model. No absolute priority is asserted.

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

An independent OpenAI Dot researcher verified the mathematical proof, the exact original question and the related literature within the stated scope. No formalization or human review is claimed.
