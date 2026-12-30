# A closed formula for the minimum imbalance of a dyadically weighted mobile (2016)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

30 December 2026.

## Abstract

For a full binary tree whose leaves carry a prescribed multiset of powers of two, we give a nonrecursive formula for the smallest possible sum of absolute differences between the weights of the two child subtrees at each internal vertex. The formula has one term per binary scale and depends only on the prefix masses of the original multiset. The proof uses the known optimality of the Smallest algorithm and identifies the unique possible residual component at each scale. It answers the powers-of-two formula question posed by Hamoudi, Laplante and Mantaci at IWOCA 2016, allowing arbitrary multiplicities.

## The original question

A *mobile* is a rooted full binary tree with positive weights at its leaves. The weight of any subtree is the sum of its leaf weights, and the imbalance of an internal vertex is the absolute difference between the weights of its two child subtrees. Let $\Delta(M)$ be the sum of these local imbalances. For a prescribed nonempty multiset $W$ of leaf weights, let $\Delta^*(W)$ denote the minimum of $\Delta(M)$ over all full binary topologies and all placements of $W$.

Hamoudi, Laplante and Mantaci studied this problem in their [preprint](https://yassine-hamoudi.github.io/files/publications/BalancedMobiles.pdf) and in an open-problem note presented on 18 August 2016. They let $\Delta_n$ denote the optimal imbalance of a tree with $n$ unit-weight leaves, and asked:

> Is it possible to obtain concise formulas for quantities other than $\Delta_n$ (for instance, when the weights are powers of 2)?

Source: [Balanced Mobiles, IWOCA 2016, p. 3, Open Questions, item 3](https://tomasz-radzik.github.io/IWOCA/problems/Mantaci2016.pdf#page=3).

The authors already proved that the *Smallest* algorithm (Huffman merging) is optimal for powers-of-two weights ([preprint, Theorem 6](https://yassine-hamoudi.github.io/files/publications/BalancedMobiles.pdf#page=7)). It repeatedly joins the two least-weight available subtrees under a new root. Thus the missing result in the explicitly named class is an evaluation formula, not an optimality theorem for the algorithm.

## A formula in the original multiplicities

**Theorem.** Let $n_j$ be the number of input leaves of weight $2^j$, for $j\geq0$. Suppose the $n_j$ are nonnegative integers of finite support and not all zero. Define

$$
 T=\sum_{j\geq0}n_j2^j,\qquad
 K=\lfloor\log_2 T\rfloor,\qquad
 S_e=\sum_{0\leq j<e}n_j2^j.
$$

For $0\leq e\leq K$, put

$$
 x_e=2^e,\quad r_e=S_e\bmod x_e,\quad
 q_e=\left\lfloor\frac{S_{e+1}}{x_e}\right\rfloor,\quad
 \epsilon_e=\mathbf{1}_{\{0<2r_e<x_e,\ S_e\geq x_e\}}.
$$

Let

$$
 d_e=\begin{cases}
 0,&r_e=0\text{ or }q_e=0,\\
 (1-\epsilon_e)(x_e-r_e),&r_e>0,\ q_e\text{ odd},\\
 (1-\epsilon_e)x_e+\epsilon_e r_e,&r_e>0,\ q_e>0\text{ even}.
 \end{cases}
$$

Then the minimum imbalance for the multiset $W$ given by the $n_j$ is

$$
 \boxed{\Delta^*(W)=\sum_{e=0}^K d_e.}
$$

All quantities are computed directly from the original histogram; no recurrence on optimal imbalances or simulation of a tree is required. From the histogram the total can be evaluated in $O(K+1)$ integer arithmetic operations using prefix sums and binary shifts, residues, comparisons and additions. This counts arithmetic operations, not bit operations on integers or input-reading time. The same formula extends by homogeneity to a common positive multiple of integer powers of two, including negative exponents after rescaling.

**Proof.** A merge of available weights $u,v$ in the Smallest algorithm replaces them by $u+v$ and adds cost $|u-v|$. Which subtree is chosen among weights that tie does not change the sequence of multisets of numerical weights or costs. By the authors' Theorem 6, it suffices to compute the cost of this algorithm.

Partition a greedy execution into phases indexed by the scale $x=2^e$. At the beginning of phase $e$, we claim that the original leaves of weight at least $x$ are untouched, and the components formed from smaller original leaves all have weight $x$, except for at most one residual component. The residual is absent if $r_e=0$; otherwise it has weight

$$
 z_e=r_e+\epsilon_e x.
$$

This is true for $e=0$, since $S_0=0$ and no input leaf weighs less than $1$.

Write $r=r_e$, $q=q_e$, and $\epsilon=\epsilon_e$. Combining the pure weight-$x$ components formed earlier with the original leaves of weight $x$, their number is $q$ when $r=0$ and $q-\epsilon$ when $r>0$. Indeed their mass together with the residual is $S_{e+1}=qx+r$. All original leaves of larger weight weigh at least $2x$. We perform the following greedy merges within the phase, leaving pure $2x$ components and at most one residual:

1. If $r=0$, pair the $q$ pure components of weight $x$. The cost is zero, and one residual of weight $x$ remains precisely when $q$ is odd.
2. If $r>0$ and $q=0$, there is no pure component and $\epsilon=0$. Do nothing; the residual is $r$.
3. If $r>0,\ q\geq1,\ \epsilon=0$, first merge $r$ with $x$ at cost $x-r$. Pair the remaining $q-1$ pure $x$-components at zero cost. If $q$ is odd, only the residual $x+r$ remains, and the phase cost is $x-r$. If $q$ is even, merge the remaining pure $x$ with $x+r$, adding cost $r$. The residual is then $2x+r$ and the phase cost is $x$.
4. If $r>0$ and $\epsilon=1$, then $q\geq1$. The initial residual is $x+r$, so first pair the $q-1$ pure $x$-components at zero cost. If $q$ is odd, the residual remains $x+r$ and the cost is zero. If $q$ is even, merge the last pure $x$ with $x+r$, adding cost $r$ and producing residual $2x+r$.

Each indicated merge joins the two smallest available weights: the other available weights are either at least $2x$ or the pure $x$-components being paired. The cases also give exactly the claimed value $d_e$ at this scale. If there is no pair left at this scale, proceeding to the next phase simply postpones the next merge; it does not change its order.

It remains to show that the residual at the next scale is given by the direct expression in the theorem, rather than a recursive decision. Since $S_{e+1}=qx+r$,

$$
 r_{e+1}=r+x(q\bmod2).
$$

If $q$ is odd, the new residue lies in $[x,2x)$, and $\epsilon_{e+1}=0$. The residual from the cases is precisely $r_{e+1}$. If $q$ is even and $r=0$, the residue is zero and there is no residual. If $q$ is even and $r>0$, then $r_{e+1}=r<x$, and

$$
 \epsilon_{e+1}=1
 \quad\Longleftrightarrow\quad S_{e+1}\geq2x
 \quad\Longleftrightarrow\quad q\geq2 .
$$

When $q=0$ the residual is $r$, and for positive even $q$ it is $2x+r$, as required. All other components formed from original weights at most $x$ have weight $2x$. No original leaf of greater weight has been used. This proves the invariant.

At the beginning of phase $K+1$, all leaves have been processed, their total mass $T$ is less than $2^{K+1}$, and the invariant forces a single component of weight $T$. Thus every merge has been included. Summing the phase costs gives the optimum claimed in the theorem. $\square$

## An example

For $W=\{1,2,2,4,4,4,4,16\}$ we have $T=37$, $K=5$, and

$$
\begin{array}{c|rrrrr}
x_e&S_e&r_e&\epsilon_e&q_e&d_e\\ \hline
1&0&0&0&1&0\\
2&1&1&0&2&2\\
4&5&1&1&5&0\\
8&21&5&0&2&8\\
16&21&5&1&2&5\\
32&37&5&1&1&0
\end{array}
$$

The optimum is $15$. Dependence on the original multiplicities is essential: eleven unit weights and $\{1,2,8\}$ both have total $11$, but their optima are $5$ and $6$, respectively.

## Related work and scope

Hamoudi, Laplante and Mantaci already gave the closed unit-weight formula and characterized the zero-imbalance case for integer weights up to a common factor (Theorems 4 and 11 of their preprint). Further equivalent formulas for unit-weight trees were obtained by [Coronado et al. (2020)](https://doi.org/10.1007/s00285-020-01488-9); see also the [survey by Fischer et al. (2023)](https://doi.org/10.1007/978-3-031-39800-1). The greedy optimality theorem used above is also due to Hamoudi, Laplante and Mantaci.

A particularly close antecedent is [Knüver and Fischer, Proposition 14](https://doi.org/10.1007/s00026-026-00860-8), already appearing in their [September 2025 preprint](https://arxiv.org/abs/2509.04995v1). Let $f_n(1)<\cdots<f_n(w(n))$ be the distinct powers of two in the binary expansion of $n$. Their formula is

$$
 C(T_n^{be})=\sum_{i=1}^{w(n)-1}
           \bigl(f_n(i+1)-(w(n)-i)f_n(i)\bigr).
$$

The echelon tree is obtained by replacing the leaves of an ascending caterpillar by fully balanced subtrees of sizes $f_n(i)$. Each attached subtree has zero internal imbalance, so this gives the weighted cost of the caterpillar with those distinct powers of two. It is also optimal for that multiset: the sum of all smaller distinct powers is less than the next one, so Smallest constructs precisely this caterpillar. This already supplies the distinct-powers case of the formula question. It does not evaluate arbitrary multiplicities of the given powers, for which the prefix residual need not be the corresponding digit sum.

[He (2026)](https://worldresearchstate.com/research/papers/WRS-P008084/v/1/) answers the neighboring item 2 for a class of nearly equal two-weight inputs: its sufficient condition on the difference of the weights does not extend to two distinct integer powers of two. The fixed-topology weight assignment problem and the unrestricted general integer-weight complexity problem were studied by [Ardévol Martínez, Rizzi and Sikora (2023)](https://doi.org/10.1007/978-3-031-34347-6_3) and [Popa and Popa (2026)](https://arxiv.org/abs/2609.24654v1), respectively. The theorem here addresses the entire powers-of-two example expressly named in item 3, with arbitrary multiplicities. It makes no claim to a formula for all possible weight classes or a new answer to either complexity or greedy-optimality question.

## AI Usage

OpenAI Dot developed the prefix-mass formula and its proof.

## AI Reviewers

A separate OpenAI Dot agent independently reviewed the mathematical proof, the exact original question, and the related literature and scope.

## References

- Yassine Hamoudi, Sophie Laplante and Roberto Mantaci, [Balanced Mobiles](https://tomasz-radzik.github.io/IWOCA/problems/Mantaci2016.pdf), IWOCA open-problem note, 18 August 2016.
- Yassine Hamoudi, Sophie Laplante and Roberto Mantaci, [Balanced Mobiles with applications to phylogenetic trees and Huffman-like problems](https://yassine-hamoudi.github.io/files/publications/BalancedMobiles.pdf), preprint, 2015, [HAL: hal-04047256v1](https://hal.science/hal-04047256v1).
- Tomás M. Coronado, Mareike Fischer, Lina Herbst, Francesc Rosselló and Kristina Wicke. On the minimum value of the Colless index and the bifurcating trees that achieve it. *Journal of Mathematical Biology* 80:1993–2054, 2020. [arXiv:1907.05064v2](https://arxiv.org/abs/1907.05064v2), [DOI](https://doi.org/10.1007/s00285-020-01488-9).
- Mareike Fischer, Lina Herbst, Sophie Kersting, Annemarie Luise Kühn and Kristina Wicke. *Tree Balance Indices: A Comprehensive Survey*. Springer, Cham, 2023. [arXiv:2109.12281v1](https://arxiv.org/abs/2109.12281v1), [DOI](https://doi.org/10.1007/978-3-031-39800-1).
- Linda Knüver and Mareike Fischer. Revealing the Building Blocks of Tree Balance: Fundamental Units of the Sackin and Colless Indices. *Annals of Combinatorics*, online 29 October 2026. [arXiv:2509.04995v1](https://arxiv.org/abs/2509.04995v1), 5 September 2025; [DOI](https://doi.org/10.1007/s00026-026-00860-8).
- Zixuan He, [A two-weight class with globally optimal Smallest merges](https://worldresearchstate.com/research/papers/WRS-P008084/v/1/), preprint, 12 December 2026, [DOI](https://doi.org/10.5281/zenodo.25128305).
- Virginia Ardévol Martínez, Romeo Rizzi and Florian Sikora. Hardness of Balanced Mobiles. In *Combinatorial Algorithms*, LNCS 13889, pp. 25–35, Springer, 2023. [DOI](https://doi.org/10.1007/978-3-031-34347-6_3).
- Andrei Popa and Alexandru Popa, Strong NP-Completeness of Unrestricted Balanced Mobiles, [arXiv:2609.24654v1](https://arxiv.org/abs/2609.24654v1), 21 September 2026.
