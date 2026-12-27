::: slopquestion
Does the joint law of the random subtree-length sequence uniquely determine the law of a random tree with a fixed number of leaves, either for weighted simple trees or combinatorial trees?
:::

::: theorem
**Theorem 1**. *For every $n\ge3$ there are two tree laws with disjoint supports but identical joint distributions of the lengths $W_2,\ldots,W_n$ of the subtrees spanned by the first $k$ uniformly ordered distinct leaves. This holds for weighted simple trees on any prescribed topology, including general-position weights, and for unweighted combinatorial trees with a common vertex count. For $n=2$ these laws are identifiable.*
:::

# Parity coupling

Fix any simple unrooted topology with $n$ leaves, no degree-two vertices, and temporary leaf labels $i=1,\ldots,n$. Let $e_i$ denote the pendant edge of leaf $i$; these edges are distinct when $n\ge3$. Give all other edges fixed positive integer weights. For each permutation $\pi$ of $0,\ldots,n-1$ assign $$w_\pi(e_i)=n(i-1)+1+\pi(i).$$ Here the notation $\pi(i)$ gives the value at position $i$. The pendant-weight intervals are disjoint, so any weighted-tree isomorphism must preserve each temporary leaf index, and hence the permutation. Distinct permutations therefore give nonisomorphic weighted trees. Let $\mu_+$ and $\mu_-$ be uniform on even and odd permutations respectively. Their supports are disjoint. Conditional on any fixed order $(i_1,\ldots,i_n)$ of the leaf labels, interchange $\pi(i_1)$ and $\pi(i_2)$, leaving everything else fixed. This is a bijection from even to odd permutations. For each $k\ge2$ the subtree spanned by the first $k$ leaves includes both of these pendant edges, whose sum of weights remains unchanged. All other edge weights in that fixed subtree are unchanged too. Thus every coordinate $W_k$ is preserved, proving equality of the conditional joint observation laws. Averaging over the independent uniform ordering proves the claim without relying on any labeling in the observation.

# Two strengthenings

Replace each integer-weight edge by a path of that many unit edges. Subdivision leaves the leaf set and all subtree lengths unchanged. Conversely suppressing degree-two vertices restores the original weighted isomorphism type, as the original topology had none. Since total length is constant across the permutations (the offset sum is $n(n-1)/2$), the subdivisions all have the same number of vertices. Their two laws again have disjoint support. For general-position weights, assign a different integer exponent $j\ge1$ to every edge. Use base weight $M^j$ with integer $M>n^2+2$, retaining the same pendant offsets. The parity coupling still works and pendant intervals are disjoint. Two different subsets of edges have a base-weight difference of magnitude at least $M^j-\sum_{h<j}M^h\ge M$, where $j$ is the largest differing exponent. Their total offset difference has magnitude at most $n(n-1)<M$. Distinct subsets therefore have distinct lengths, exactly the source's general-position assumption. Thus even a prior supported on deterministically identifiable individual trees need not be identifiable.

# A three-leaf example and sharpness

For a three-leaf star, the even law is uniform on pendant-length triples $$(1,5,9),\quad(2,6,7),\quad(3,4,8),$$ and the odd law on $$(2,4,9),\quad(1,6,8),\quad(3,5,7).$$ Each law has total length 15 and the last sampled pendant length is uniform on $\{1,\ldots,9\}$, giving the same $W_2$ uniform on $\{6,\ldots,14\}$ and $W_3=15$. The subdivisions have 16 vertices. When $n=2$ a simple weighted tree is a single edge and a combinatorial tree is a path. In either case $W_2$ determines the sole length and hence the law. This completes the exact question, without contradicting the source's deterministic results or positive special-family mixture results.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the parity switch coupling and general-position/subdivision strengthenings. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked the original mixture formulation, parity bijection, conditional joint law, weighted isomorphism and subdivision argument.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
