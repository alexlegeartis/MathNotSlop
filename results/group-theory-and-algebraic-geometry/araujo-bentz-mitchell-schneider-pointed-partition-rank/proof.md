# The rank of a transformation monoid preserving a partition and its section (2014)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## Original question and prior work

Let $X$ be a nonempty finite set, $\mathcal P$ a partition and $S$ a cross-section containing one marked point in each block. Let $M=T(X,\mathcal P,S)$ consist of all transformations preserving the partition and mapping $S$ into itself. It is the centralizer of the idempotent that sends each point to the marked point of its block.

Araújo, Bentz, Mitchell and Schneider [2014 preprint, §5, Problems 5.1–5.3, p. 11](https://arxiv.org/pdf/1404.1598v1#page=11) ask for its generator rank when the partition is uniform and the monoid regular, for all uniform partitions, and for all regular monoids, respectively. Their Problem 5.4 repeats the regular-case wording in the 2014 version, although it is introduced as the unrestricted analogue.

**Prior uniform case.** If the $m$ blocks have size $b+1$, deleting the marked points identifies $M$ with $\mathcal{PT}_b\wr\mathcal T_m$: every block has a partial transformation on its unmarked points, with the block index retained even when this partial map is empty. Cicalò, Fernandes and Schneider [2012 preprint, Theorem 4.1](https://arxiv.org/pdf/1210.4775v1#page=7) give rank 5 for $b,m\ge2$. When $b=1$, their Lemma 3.1 gives the quotient $\mathcal{PT}_m$ and the upper argument on p. 8 obtains its known rank by adding just one coordinate deletion to the embedded $\mathcal T_m$. The one-block and singleton-block cases are classical. Consequently the uniform Problems 5.1 and 5.2 follow from earlier results. The contribution is the remaining nonuniform regular case of Problem 5.3 and the general formula for arbitrary partitions.

## Theorem

Write the distinct numbers of unmarked points in a block as

$0\le b_1<\cdots<b_r,$

with multiplicities m_j≥1. Put N=|X|, n=Σ_j m_j (the number of blocks). Let G be the group of units of M=T(X,P,S). Then

$\begin{aligned}\operatorname{rank} M={}&\operatorname{rank}G+\binom r2+\#\{j:m_j\ge2\}\\&+\sum_j(\mathbf 1_{b_j\ge1}+\mathbf 1_{b_j\ge2})+\#\{j<r:b_{j+1}-b_j\ge2\}.\tag{1}\end{aligned}$

Here rank uses nonempty products as in the original semigroup definition; the identity alone generates the trivial group. For the group term, writing S_d for the symmetric group on d letters (trivial for d=0,1),

$G\cong\prod_{j=1}^r(S_{b_j}\wr S_{m_j}).$

A factor with b_j≤1 is S_{m_j}, and a factor with m_j=1 is S_{b_j}. Let k count the factors with both b_j≥2 and m_j≥2, and u count the remaining nontrivial symmetric factors. If G is trivial or isomorphic to S_2 then rank G=1. Otherwise rank G=max(2,2k+u) by the original paper's Theorem 2.5 (the ordinary symmetric/wreath group generation theorem). This is an explicit closed formula.

The known regularity characterization gives two nonuniform regular families. For $m\ge1$ doubletons and $t\ge1$ singletons, the formula is $\operatorname{rank}(S_m\times S_t)+2+\mathbf1_{m\ge2}+\mathbf1_{t\ge2}$. For one block of size $b+1\ge3$ and $t\ge1$ singleton blocks it is $\operatorname{rank}(S_b\times S_t)+4+\mathbf1_{t\ge2}$. These answer the nonuniform residual of Problem 5.3. The unrestricted theorem does not require the regularity characterization. Uniform partitions recover the earlier Cicalò–Fernandes–Schneider result.

## Proof

Composition acts from left to right. We distinguish transformation image size |im f| from generator rank. Label each block P_i by points (i,0),...,(i,c_i), where c_i=b_j for its size type, and label 0 is the section point. An element f determines the block map \bar f:[n]→[n]. Its restriction to P_i is a pointed map to P_{\bar f(i)}, meaning the root 0 goes to root 0. A unit exactly permutes blocks within each size type and maps each block bijectively and root-preservingly, proving the displayed unit-group expression.

Let A⊆M consist of f whose block map is a permutation. Then G⊆A⊆M, and complements M\A and A\G (also M\G) are ideals: block image size and point image size cannot increase under multiplication on either side. Consequently, with usual relative rank rank(V:U)=min{|D|: <U∪D>=V},

$\operatorname{rank}M=\operatorname{rank}G+\operatorname{rank}(A:G)+\operatorname{rank}(M:A).\tag{2}$

Indeed, in an arbitrary generating set of M, any word representing an element of A has all factors in A, and any word representing a unit has only units as factors. This proves lower additivity, while joining relative generating sets proves upper additivity.

### 1. The block-permutation part

Define

$L=\sum_j(\mathbf1_{b_j\ge1}+\mathbf1_{b_j\ge2}),\qquad H=\#\{j<r:b_{j+1}-b_j\ge2\}.$

We prove rank(A:G)=L+H.

#### Lower bound: two distinct local kernel types

For each present size b≥1 fix a block with b unmarked points and a local map d carrying its label 1 to 0 and fixing all other points. For b≥2 also use a local map u carrying its label 2 to 1 and fixing all other points. Both belong to A and have point image size N−1. The unique non-singleton kernel class of d consists of a root and a leaf; that of u consists of two leaves. We call these deletion and merger types.

In a generating word for one of these witnesses over G, let a be the first nonunit factor. Its prefix is a unit v and |im a|≥N−1. Since a is not a unit, |im a|=N−1. Its unique non-singleton kernel class must map under v^{-1} to the witness kernel class, because equality at an intermediate stage is preserved by subsequent maps and both final and intermediate kernels have N−1 classes. As a∈A its unique collapsed pair lies within one block; v preserves sizes and roots. Thus a has its unique kernel pair in a block of the witness size and of the same deletion or merger type. Distinct present sizes and these two different root incidences require distinct generators, yielding L.

#### Lower bound: adjacent gaps greater than one

Fix two consecutive distinct capacities a<b with Δ=b−a≥2. Take a witness z swapping one block of capacity a with one of capacity b, with the smaller block mapping canonically injectively to the larger (preserve labels), and the larger mapping surjectively to the smaller (labels above a go to 0), fixing all other points. In particular |im z|=N−Δ and z is injective on the original smaller block.

In any word from generators of A over G for z, trace the original smaller block through the successive block permutations. At every prefix its image has exactly a+1 elements, because its final map is injective. The capacity of the current block is therefore ≥a, starts at a, and ends at b. At the first step taking it to a capacity >a, call the factor w. The source block of that step has capacity exactly a. If the target capacity is c≥b, the image of w already omits at least c−a points in that target block: w's block map is a permutation, so this source block is the only contributor. As |im w|≥|im z|=N−Δ, we have c−a≤Δ, forcing c=b, |im w|=N−Δ, and all image deficiency in that particular target block. On all other target blocks w is surjective, so no other source block increases capacity. Conservation of the multiset of capacities under the block permutation now forces exactly one b→a move and every remaining move within a size type. To see the last assertion directly, count moves across each cut between consecutive distinct capacities: for a permutation the number moving upwards across a cut equals the number moving downwards. The sole upward move crosses precisely the a,b cut, so precisely one downward move crosses that cut and none cross another. Thus w has the specified adjacent swapped size types. It is not a unit and is not one of the N−1 generators counted above. For different gaps this property of the block permutation is different, so at least H additional distinct generators are necessary. This argument adapts the adjacent-size crossing principle of ABMS 2014 Lemma 4.1 but is spelled out here for pointed maps and the disjoint rank requirements. Hence rank(A:G)≥L+H.

#### Upper bound: economical canonical swaps and local maps

For every consecutive pair of distinct present capacities a<b include a pointed swap of representative blocks as in the lower-bound witness: upward inclusion and downward deletion of excess labels, all other blocks fixed. For every b≥1 having no present capacity b−1, include the local deletion d at one block of that size. For each b≥2 include the local merger u at one block of that size. Together with units these give all such swaps for any chosen pair of blocks of the specified sizes, and the local elementary maps at any block of the specified size, by conjugation. If b−1 is present, the square of the swap between b−1 and b fixes the smaller block pointwise, fixes block indices, and deletes exactly the last leaf of the larger one. Hence its unit conjugates give d at every block of capacity b without another generator. The number of selected generators is exactly L+H: every gap contributes one swap; for gaps of size one it replaces a deletion counted by L, and gaps greater than one do not replace a deletion.

These elementary maps and units generate all pointed maps supported in any one block (identity outside). Indeed choose one representative from each kernel class of a pointed map, choosing the root as representative of its root kernel class. Sending each other point directly to its class representative using a deletion or a merger produces a pointed idempotent with exactly that kernel. Representatives are fixed in this product, so the order is immaterial. A permutation fixing the root can then carry the representatives bijectively to the desired distinct image points. Products of such one-block maps realize every f with identity block permutation.

It remains to show that we can realize all block permutations with enough internal image size. Order the blocks by nondecreasing capacities, and use the label convention above. An **adequate lift** of a permutation σ is the pointed block map with local rule (i,ℓ)↦(σ(i),ℓ) if ℓ≤min(c_i,c_{σ(i)}) and otherwise ↦(σ(i),0). We prove that the selected swaps and units generate these exact lifts.

Adjacent swaps of equal sizes are units; adjacent different sizes are among the canonical swaps or conjugates. For arbitrary positions i<j, use the adjacent-swap palindrome

$s_{j-1}s_{j-2}\cdots s_i\,s_{i+1}\cdots s_{j-2}s_{j-1},$

where s_k interchanges positions k and k+1 with the canonical label rule. At the block level this is the transposition (i j). Intermediate tokens move one position up and then back, never below their original capacity. The original upper token moves down to i, and original lower token moves up to j. A label survives exactly when it is ≤ the minimum capacity along that token's path; label 0 never changes. It follows that the word is exactly the adequate lift of (i j). This also holds with ties.

For a cycle σ=(i_0 i_1 ... i_h) written so i_0 has least capacity among its entries, let σ'=(i_1 ... i_h), fixing i_0. With left-to-right composition σ=σ'(i_0 i_1), including h=1 with σ' the identity. By induction the adequate lift of σ' is available. The only modified source tokens in composing with (i_0 i_1) are i_0, now sent upward to i_1, and i_h, now sent to i_0 through i_1. Since c_{i_0}≤ both c_{i_h} and c_{i_1}, the latter token retains exactly the labels ≤ c_{i_0}, as required. All other source tokens have unchanged adequate lifts. Thus the product gives the exact adequate lift for σ. Disjoint cycles compose without affecting each other's tokens, so every permutation has its adequate lift. This is a label-explicit pointed analogue of ABMS 2014 Lemma 4.4.

Now let f∈A with block permutation σ. For each source block P_i, the adequate lift of σ has the largest possible pointed image, of size min(c_i,c_{σ(i)})+1. If c_i≤ c_{σ(i)}, choose a root-preserving permutation of the target block carrying the first c_i unmarked labels into a set containing every unmarked point in f(P_i); more explicitly choose the image of these first c_i labels to be any set of size c_i containing f(P_i)\{root}. Each source block has a distinct target, so choices are independent and combine into a unit. If c_i>c_{σ(i)}, the adequate lift already surjects to the target block, and use the identity target permutation. Each desired pointed restriction can now be obtained by precomposition with a pointed endomorphism of its source block (choose a preimage at each point, root preimage root). Combining the precompositions, the adequate lift, and the post-unit gives f. Hence rank(A:G)≤L+H, proving equality.

### 2. The remaining block mergers

Set B=binom(r,2)+#{j:m_j≥2}. We prove rank(M:A)=B.

For every pair of sizes a≤b realized by two distinct blocks (two blocks required when equal), choose a pointed injection of a block of capacity a into one of capacity b, and map that source block into the target according to the injection, fixing every point outside the source block. Call this an elementary block merger. Its block image has n−1 blocks and a unique pair of blocks sharing an image. It is injective on each individual original block.

If this merger is a word over A and any relative generating set, its prefix before the first factor w∉A must be in A. In fact the prefix is a unit: it has a block permutation, and is injective on each original block since the final restriction to that block is injective; different original blocks map to different image blocks, so it is globally injective. On the quotient of blocks the first singular factor w must have n−1 image blocks, because the final witness does and image size cannot increase. Its unique collapsed pair of block indices, pulled back by the unit prefix, must be the original collapsed pair. As units preserve the two capacity types, for each such unordered pair of capacities a relative generator with that collapsed type is necessary. Different types require different generators. There are exactly B types, proving the lower bound. This is the pointed analogue of the block-merger lower bound in ABMS 2014 Lemmas 3.1–3.2 and Theorem 3.3.

Choose one merger per such capacity pair. Conjugation by units gives all mergers from any chosen smaller-or-equal block into any chosen larger-or-equal block via any pointed injection (root maps to root; unit permutations on the unmarked points extend all such injections). We show that A together with all these mergers generate M, using the largest-block fiber argument of ABMS 2014 Theorem 3.3, retaining the roots throughout.

It suffices to prove the assertion with A and all pointed elementary block mergers on every finite collection of blocks, by induction on the number n of blocks. The assertion is trivial if n=1. Let f∈M and order the blocks by increasing capacity, with L=P_n a largest block. Write R=P_ℓ for f's image block of L, and D for the union of all source blocks mapped by f into R. Choose a pointed injection h:R→L. For each source P_i⊆D with i≠n, choose a pointed injection h_i from the image f(P_i) back into P_i (root maps to root; possible because f(P_i) has size at most |P_i|). On P_i presuppose the local pointed map x↦h_i(f(x)). On the set h_i(f(P_i)) prescribe the pointed injection φ_i to L by φ_i(h_i(y))=h(y). This is well-defined and injective; extend it to all of P_i by a pointed injection into L, possible because L is largest and the prescription includes the roots. On L use instead the local pointed map x↦h(f(x)). Let p be the simultaneous local map just prescribed on D, fixing points outside D. Then p∈A. Follow p by the chosen pointed mergers φ_i from each P_i⊆D\{L} into L, keeping every other point fixed. Their products do not change already merged images in L. The resulting map g sends x∈D to h(f(x)), and is the identity outside D. It is generated by the claimed family.

Now choose a block permutation v moving L=P_n to R=P_ℓ, and shifting each P_i with ℓ≤i<n to P_{i+1}, fixing other blocks. Lift it by pointed injections on these upward moves, the identity on fixed blocks, and on L by any pointed map inverse to h on h(R) (send excess to root). This v∈A. Then g'=gv agrees with f on D, and maps all original blocks outside D injectively into pairwise distinct blocks other than R. In particular, if g'(x)=g'(y) then f(x)=f(y); if g'(x),g'(y) lie in the same block, their desired f-images lie in the same block.

Define a residual pointed map q on R to be the identity. On the image g'(X) outside R set q(g'(x))=f(x), a well-defined prescription by the previous paragraph, mapping each occupied block into a fixed block not R. In every occupied block other than R, its root belongs to g'(X) because g' is pointed and maps some whole source block to that block. The prescription sends that root to the prescribed target root. Extend q arbitrarily on the other points of that block into the target block. On any totally unused block other than R, choose any target block other than R and send all points to its root. Hence q preserves the partition and the section everywhere, is identity on R, maps the complement of R to itself, and g'q=f. By induction the restriction of q to the complement of R is a product of its block-permutation maps and pointed elementary mergers. Extend each such factor by the identity on R: the extended factors belong to A or are pointed elementary mergers on the original blocks. Therefore q, and hence f, is generated. This completes the upper bound rank(M:A)≤B.

Substituting the two relative ranks into (2) proves (1).


## Relation to the literature

Araújo–Schneider's uniform unpointed rank and the ABMS group-rank, adjacent-swap and largest-fiber techniques are explicitly used. The section-preserving condition requires the additional root-sensitive distinction in the local rank-$N-1$ lower bound and matching generators. The result determines the generator rank; it does not determine the idempotent rank or enumerate minimal generating sets.

## References

- J. Araújo, W. Bentz, J. D. Mitchell, and C. Schneider. The rank of the semigroup of transformations stabilising a partition of a finite set. *Math. Proc. Cambridge Philos. Soc.* 159(2), 339–353 (2015). [doi:10.1017/S0305004115000389](https://doi.org/10.1017/S0305004115000389), [arXiv:1404.1598v1](https://arxiv.org/abs/1404.1598v1).
- S. Cicalò, V. H. Fernandes, and C. Schneider. Partial transformation monoids preserving a uniform partition. *Semigroup Forum* 90(2), 532–544 (2015). [doi:10.1007/s00233-014-9629-5](https://doi.org/10.1007/s00233-014-9629-5), [arXiv:1210.4775v1](https://arxiv.org/abs/1210.4775v1).
- J. Araújo and C. Schneider. The rank of the endomorphism monoid of a uniform partition. *Semigroup Forum* 78(3), 498–510 (2009). [doi:10.1007/s00233-008-9122-0](https://doi.org/10.1007/s00233-008-9122-0), [arXiv:0807.1214](https://arxiv.org/abs/0807.1214).
- J. Araújo and J. Konieczny. Semigroups of transformations preserving an equivalence relation and a cross-section. *Communications in Algebra* 32(5), 1917–1935 (2004). [doi:10.1081/AGB-120029913](https://doi.org/10.1081/AGB-120029913).
- J. André, J. Araújo, and J. Konieczny. Regular centralizers of idempotent transformations. *Semigroup Forum* 82, 307–318 (2011). [doi:10.1007/s00233-010-9274-6](https://doi.org/10.1007/s00233-010-9274-6).

## AI Usage
Research led by OpenAI Dot, including the mathematical construction and proof.

## AI Reviewers
An independent OpenAI Dot researcher verified the proof, original question and scoped literature search, and identified the earlier uniform-partition result credited above. No human or formal kernel verification is claimed.
