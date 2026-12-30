# Positive-genus partition posets need not be EL-shellable (2006)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## Abstract

The refinement poset of genus-one partitions of eight elements, augmented by a bottom and a top, contains an interval with exactly two maximal chains of length three and no common internal element. Both chains would have to be increasing in any EL-labeling, which is impossible. The same obstruction occurs in every positive genus on sufficiently large ground sets. This answers a question posed by Yip in 2006.

## Original question and theorem

Let $\Pi_n^g$ be the set of genus-$g$ partitions of $[n]=\{1,\ldots,n\}$, ordered by ordinary refinement: each block of the smaller partition is contained in a block of the larger one. For each partition $P$, let $\alpha_P$ have the blocks of $P$ as cycles written in increasing order, and put $\sigma_n=(1\ 2\ \cdots\ n)$. Write $b(P)$ for the number of blocks and $c(P)$ for the number of cycles of $\delta_P=\alpha_P^{-1}\sigma_n$, including fixed points. With right-to-left composition the genus is
$$
g(P)=\frac{n+1-b(P)-c(P)}2.
$$
These are the conventions of Yip [1, Definition 2.4 and §4.2]. Genus zero gives the usual noncrossing partition poset. Write $\widehat{\Pi}_n^g=\Pi_n^g\cup\{\widehat0,\widehat1\}$ for the bounded augmentation.

After discussing analogues of noncrossing partition results for higher genus, Yip [1, §4.6, p. 79] asks whether $\widehat{\Pi}_n^g$ is EL-shellable.

> Is $\Pi_n^g\cup\widehat0\cup\widehat1$ also EL-shellable?

**Theorem.** The poset $\widehat{\Pi}_n^g$ does not admit an EL-labeling if $g=1$ and $n\ge8$, or if $g\ge2$ and $n\ge2g+8$. In each case it contains an interval with exactly two maximal chains of length three, with no common internal element.

## Proof

Use the following two partitions of $[8]$, where juxtaposed digits denote a block:
$$a=13\mid26\mid4\mid5\mid7\mid8,\qquad b=1236\mid47\mid58.$$
In the ordinary partition lattice $a\le b$. Every partition in the closed interval $[a,b]$ arises by independently choosing which of three pairs of original blocks to merge:
$$x:\{1,3\},\{2,6\},\qquad
y:\{4\},\{7\},\qquad
z:\{5\},\{8\}.$$
Indeed a partition between $a$ and $b$ cannot split an $a$-block or mix different $b$-blocks, and each $b$-block consists of exactly two $a$-blocks. Thus the whole ordinary interval is the Boolean lattice on these three merges. Let $P_S$ denote the partition obtained by the subset $S\subseteq\{x,y,z\}$, so $P_\varnothing=a$ and $P_{xyz}=b$. Its genus is given by the following direct cycle certificate. In the third column every cycle of $\delta_{P_S}$ is listed, including singletons. Each entry can be checked by the rule “send $i$ to the circular predecessor of $i+1\pmod8$ within its block,” where $8+1$ means $1$.

| $S$ | Blocks | Cycles of $\delta_{P_S}$ | $b(P_S)$ | $c(P_S)$ | $g(P_S)$ |
|---|---|---|---:|---:|---:|
| $\varnothing$ | $13\mid 26\mid 4\mid 5\mid 7\mid 8$ | $(1\ 6\ 7\ 8\ 3\ 4\ 5\ 2)$ | 6 | 1 | 1 |
| $x$ | $1236\mid 4\mid 5\mid 7\mid 8$ | $(1)(2)(3\ 4\ 5)(6\ 7\ 8)$ | 5 | 4 | 0 |
| $y$ | $13\mid 26\mid 47\mid 5\mid 8$ | $(1\ 6\ 4\ 5\ 2)(3\ 7\ 8)$ | 5 | 2 | 1 |
| $xy$ | $1236\mid 47\mid 5\mid 8$ | $(1)(2)(3\ 7\ 8\ 6\ 4\ 5)$ | 4 | 3 | 1 |
| $z$ | $13\mid 26\mid 4\mid 58\mid 7$ | $(1\ 6\ 7\ 5\ 2)(3\ 4\ 8)$ | 5 | 2 | 1 |
| $xz$ | $1236\mid 4\mid 58\mid 7$ | $(1)(2)(3\ 4\ 8\ 6\ 7\ 5)$ | 4 | 3 | 1 |
| $yz$ | $13\mid 26\mid 47\mid 58$ | $(1\ 6\ 4\ 8\ 3\ 7\ 5\ 2)$ | 4 | 1 | 2 |
| $xyz$ | $1236\mid 47\mid 58$ | $(1)(2)(3\ 7\ 5)(4\ 8\ 6)$ | 3 | 4 | 1 |

Consequently the interval in the genus-one refinement poset is exactly
$$P_\varnothing<P_y<P_{xy}<P_{xyz},\qquad
P_\varnothing<P_z<P_{xz}<P_{xyz},$$
with no other elements or order relations except transitivity. For instance $\{y\}$ and $\{x,z\}$ are incomparable as subsets, and likewise $\{z\}$ and $\{x,y\}$. All displayed adjacent pairs are covers since they were already covers in the ordinary partition lattice. The added artificial bottom and top are outside this closed interval, so do not change it.

An EL-labeling, as in Björner and Wachs [3], labels the covers (Hasse edges) so that every interval has exactly one increasing maximal chain, with an additional lexicographic condition. Only uniqueness and existence of increasing chains are needed. Both usual conventions (strict or weak increase) yield the same obstruction. On each displayed maximal chain $a<u<v<b$, the length-two intervals $[a,v]$ and $[u,b]$ have exactly one maximal chain. Hence each corresponding pair of adjacent edge labels must be increasing. It follows that all three edge labels along $a<u<v<b$ are increasing. Applying this reasoning separately to the two displayed chains gives two increasing maximal chains in $[a,b]$, contradicting uniqueness. This proves non-EL-shellability. The order complex of the open interval is also a pair of disjoint edges, which is not shellable. The edge-label argument requires no global purity assumption.


## Extension to larger genera and ground sets


For partitions $P$ of $[m]$ and $Q$ of $[r]$ with $m,r\ge1$, let $P\sqcup Q$ be their union on consecutive disjoint ground sets, using the shift of $Q$ by $m$. No block crosses the cut. In the same notation $b(P\sqcup Q)=b(P)+b(Q)$ and $\alpha_{P\sqcup Q}=\alpha_P\oplus\alpha_Q$. Before joining the two circular orders, let $\sigma'=(1\ \cdots\ m)(m+1\ \cdots\ m+r)$. The long cycle is $\sigma_{m+r}=\sigma'(m\ m+r)$: right multiplication by that transposition joins the two successor cycles. Thus
$$\alpha_{P\sqcup Q}^{-1}\sigma_{m+r}
=(\delta_P\oplus\delta_Q)(m\ m+r),$$
where symbols for $Q$ are shifted. Because $m$ and $m+r$ lie in different cycles of $\delta_P\oplus\delta_Q$, the transposition joins their two cycles, and
$$c(P\sqcup Q)=c(P)+c(Q)-1.$$
Substitution into the genus formula gives $g(P\sqcup Q)=g(P)+g(Q)$.

For any $g\ge2$, take $Q$ on $[2g]$ with its two blocks the odd and the even positions. Directly, $\delta_Q$ is cyclic predecessor on $[2g]$: for even or odd $i$, the predecessor within the block containing its cyclic successor $i+1$ is $i-1$ modulo $2g$. Hence $c(Q)=1$, $b(Q)=2$, and $g(Q)=g-1$. This alternating maximal-genus partition already appears in Yip's Proposition 2.6 [1, p. 15]. For the same fixed $Q$ in the two endpoints, the ordinary interval $[a\sqcup Q,b\sqcup Q]$ is isomorphic to $[a,b]$: no block can mix the two ground sets under the upper endpoint, and the restriction to the second ground set must be exactly $Q$, since the two endpoints have identical restriction there. Genus is additive, so its genus-$g$ induced interval is precisely the same two-chain obstruction. This proves the claimed result at $n=2g+8$. Appending any number of fixed singleton blocks gives the corresponding interval for each larger $n$ by the same additivity calculation (a one-point partition has genus zero). For genus one simply append singleton blocks to the base example. This completes the extension.

## Related work and scope

Yip had already established rank symmetry, nonselfduality for $n\ge6$ in genus one (Proposition 4.6), and a symmetric chain decomposition (Theorem 4.9). None of these properties decides EL-shellability. The classical EL-labeling theory of Björner and of Björner–Wachs [2, 3] provides the general rising-chain criterion used here.

Cori and Hetyei [4] settled Yip's enumerative Conjecture 3.15, which is different from the question about shellability. Their Lemma 3.4 uses a related cycle-splitting argument. Their later work [5, Lemmas 2.2–2.3] establishes that inserting or removing a singleton preserves genus. The generating functions studied by Zuber [6], Coquereaux and Zuber [7], and Hock [8] concern fixed-genus enumeration, not EL-shellability. In the present argument the key contribution is the six-element interval and its two forced increasing chains. No formula for the general Möbius function or classification of the small exceptional values of $n$ and $g$ is claimed.

## References

1. M. Yip, *Genus one partitions*, MMath thesis, University of Waterloo, 2006. [Institutional repository](https://hdl.handle.net/10012/2933), [p. 79](https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/69e39b2b-d10e-4ec9-924d-8f74d77cb886/content#page=87).
2. A. Björner, *Shellable and Cohen–Macaulay partially ordered sets*, Trans. Amer. Math. Soc. 260 (1980), 159–183. [DOI](https://doi.org/10.1090/S0002-9947-1980-0570784-2).
3. A. Björner and M. L. Wachs, *Shellable nonpure complexes and posets. I*, Trans. Amer. Math. Soc. 348 (1996), 1299–1327. [DOI](https://doi.org/10.1090/S0002-9947-96-01534-6), [author PDF](https://www.math.miami.edu/~wachs/papers/nonpure1.pdf).
4. R. Cori and G. Hetyei, *Counting genus one partitions and permutations*, Sém. Lothar. Comb. 70 (2014), B70e. [Journal PDF](https://www.emis.de/journals/SLC/wpapers/s70corihet.pdf), [arXiv:1306.4628](https://arxiv.org/abs/1306.4628). Conference version: *Genus one partitions*, FPSAC 2014, [DOI](https://doi.org/10.46298/dmtcs.2404).
5. R. Cori and G. Hetyei, *Counting partitions of a fixed genus*, Electron. J. Combin. 25(4) (2018), P4.26. [DOI](https://doi.org/10.37236/7632), [arXiv:1710.09992](https://arxiv.org/abs/1710.09992).
6. J.-B. Zuber, *Counting partitions by genus. I. Genus 0 to 2*, Enumer. Comb. Appl. 4(2) (2024), S2R13. [DOI](https://doi.org/10.54550/ECA2024V4S2R13), [arXiv:2303.05875](https://arxiv.org/abs/2303.05875).
7. R. Coquereaux and J.-B. Zuber, *Counting partitions by genus: a compendium of results*, J. Integer Seq. 27 (2024), 24.2.6. [Journal PDF](https://cs.uwaterloo.ca/journals/JIS/VOL27/Coquereaux/coque5.pdf).
8. A. Hock, *Genus permutations and genus partitions*, Enumer. Comb. Appl. 5(1) (2025), S2R5. [DOI](https://doi.org/10.54550/ECA2025V5S1R5), [publisher PDF](https://ecajournal.kms-ks.org/Volume2025/ECA2025_S2A5.pdf).

## AI Usage

OpenAI Dot developed the counterexample, proof, and exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original question, the mathematical proof, and related literature.
