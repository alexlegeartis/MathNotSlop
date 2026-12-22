# The Fewest Star-Property Translates (Snevily, 2009)

Research led by OpenAI Dot.

A subfamily is *intersecting* if every two members meet and it contains no empty set. For $\mathcal F\subseteq 2^{[n]}$, write $\mathcal F(B)=\{A\triangle B:A\in\mathcal F\}$. The family has the *star property* if its maximum intersecting size equals its maximum star size, the largest number of its members containing one fixed coordinate. It is *star-perfect* if every translate has the star property. Snevily posed Question 4 in (West 2009). He also asked whether one of $\mathcal I(B)$ and $\mathcal I([n]\setminus B)$ must have the property for every downset $\mathcal I$. We count centers $B$ as in the original definition of $H(\mathcal F)$, rather than distinct translated families. We give the exact extremal values and examples attaining them.

> *“Which families (or which ideals) have the fewest translates satisfying the star property?”*  
> [Snevily (2009), Question 4](https://dwest.web.illinois.edu/regs/chvatal.html)

**Theorem 1**. *For each $n\ge1$, the minimum number of star-property translates among downsets in $2^{[n]}$ is $1+n+\binom n2$. Among arbitrary families, the minimum is $2^n$ for $n=1,2$, is $4$ for $n=3$, and is $0$ for every $n\ge4$.*

**Lemma 2**. *For two downsets $\mathcal D,\mathcal E$ on a common finite ground set, the bipartite disjointness graph admits a matching saturating the smaller family.*

*Proof.* If either family is empty, the claim is vacuous. Assume both are nonempty. Reveal the membership of the coordinates one at a time for a uniformly random element of a downset. At any feasible prefix, the conditional probability of including the next coordinate is at most $1/2$: deleting it injects completions that include it into completions that omit it. Use independent uniform $U_i\in[0,1]$ to sample $X$ from $\mathcal D$ and $Y$ from $\mathcal E$ sequentially: include coordinate $i$ in $X$ when $U_i$ is below its conditional probability, and include it in $Y$ when $1-U_i$ is below the analogous conditional probability. The marginals are uniform and $X\cap Y=\varnothing$. Thus for any $\mathcal S\subseteq
\mathcal D$ its disjoint neighborhood satisfies $|N(\mathcal S)|/|\mathcal E|\ge|\mathcal S|/|\mathcal D|$. Hall’s theorem gives the conclusion when $\mathcal D$ is smaller, and symmetry gives the other case. ◻

#### Downsets.

For a downset $\mathcal I$ and $R\subseteq B$, let $\mathcal D_R=\{A\setminus B:A\in\mathcal I,\ A\cap B=R\}$. These are downsets on the other coordinates, and their members appear with mask $B\setminus R$ in the translate. If $B$ has two elements, pair the entire empty-mask class $\mathcal D_B$ with disjoint members of the full-mask class $\mathcal D_\varnothing$ using the lemma and $\mathcal D_B\subseteq\mathcal D_\varnothing$. Pair the smaller singleton-mask class with part of the larger one in the same way. All these pairs consist of disjoint sets and no family member is used twice. This gives an upper bound of $|\mathcal D_\varnothing|+\max_{|R|=1}|\mathcal D_R|$ on every intersecting family, and one star attains that bound. The proof for $|B|=1$ pairs the empty-mask class with part of the full-mask class, recovering Reiniger’s observation (West 2009). For $B=\varnothing$ we use the established Chvátal theorem (Chang, Liu, and Liu 2026; Ellis, Filmus, and Friedgut 2026). This proves the claimed lower bound for downsets.

Let $\mathcal I_k=\{A\subseteq[n]:|A|\le k\}$, where $1\le k<n/2$. Suppose $|B|\ge3$, and fix a triple $Q\subseteq B$. In $\mathcal I_k(B)$ all sets containing at least two elements of $Q$ form an intersecting family. If $F_j=\sum_{0\le \ell\le j}\binom{n-3}{\ell}$, with $F_j=0$ for $j<0$, its size is $F_k+3F_{k-1}$. A largest star is centered at a coordinate of $B$: in original sets this requires omitting the coordinate, rather than including it. Its size, counted at a coordinate of $Q$, is $F_k+2F_{k-1}+F_{k-2}$. The excess is $\binom{n-3}{k-1}>0$. Thus the good translates are exactly those with $|B|\le2$, proving sharpness for $n\ge3$. For $n\le2$ the proved lower bound already equals $2^n$. In particular, when $n=6$ and $k=1$, there are only $22$ good translates out of $64$, and both translates indexed by any complementary pair of triples fail. This refutes both further clauses of Question 4 even for downsets. It also shows that the nontrivial balls asked about in Question 3 are not star-perfect. For $k=0$ every translate is a singleton family and has the star property.

#### Arbitrary families.

For $n\le2$ every intersecting family has a common coordinate, if nonempty. For $n=3$, a translate fails exactly when it contains all three pairs but no singleton: all three pairs are needed for an intersecting subfamily without a common coordinate, and the presence of any singleton yields a star as large as those pairs together with the possible full set. Distinct failing centers cannot be at odd Hamming distance, since translating by a singleton or by $[3]$ sends at least one pair to a singleton. There are at most four failing centers. The family of all even-cardinality sets on $[3]$ attains this bound.

For $n\ge4$, take all sets whose intersection with $\{1,2,3\}$ has odd size, without restrictions on the other coordinates. Translation either preserves this family or changes odd to even, and every coordinate star always contains exactly half the sets. In the even family, the three size-two masks on $\{1,2,3\}$ give an intersecting subfamily of proportion $3/4$. In the odd family, take all sets containing the full triple, together with all sets containing exactly one of the triple and coordinate $4$. This is intersecting and has proportion $1/4+3/8=5/8$. Thus none of its translates has the star property.

#### Complements of star-perfect families.

Snevily’s Question 3 also asks whether star-perfection is inherited by the complement $\mathcal F^c=2^{[n]}\setminus\mathcal F$. Write $\overline{\mathcal F}=\{[n]\setminus A:A\in\mathcal F\}$ for the distinct operation of complementing each member. Every intersecting family extends to an inclusion-maximal intersecting family $\mathcal A$ of the whole cube, and every such $\mathcal A$ contains exactly one from each complementary pair. Indeed, a maximal family contains $[n]$, and if both nonempty members of a pair were absent, the blockers to adding them would lie in opposite sides of the pair and be disjoint. Consequently the maximum intersecting sizes in $\mathcal F^c$ and $\overline{\mathcal F}$ are respectively $2^{n-1}-\min_\mathcal A|\mathcal A\cap\mathcal F|$ and $|\mathcal F|-\min_\mathcal A|\mathcal A\cap\mathcal F|$. The same formulas with the minimum restricted to full stars give the corresponding maximum star sizes. Hence $\mathcal F^c$ has the star property if and only if $\overline{\mathcal F}$ does. Applying this identity to each translate proves the stated closure.

## Related Work

Snevily’s problem list (West 2009) records Reiniger’s proof for singleton translates. The two 2026 proofs of Chvátal’s conjecture (Chang, Liu, and Liu 2026; Ellis, Filmus, and Friedgut 2026) supply the empty translate for every ideal. Neither is used to prove our two-coordinate pairing, sharp bound, arbitrary-family extremum, or complement identity. Targeted searches of the exact problem and translates of ideals through December 2026 did not identify an earlier answer to these clauses. We give extremal values and examples, not a classification of all equality cases or of all star-perfect families.

## AI Usage

OpenAI Dot developed the disjoint coupling of uniform downsets, the pairings for two-coordinate translates, and the examples giving the sharp minima. It drafted the argument and checked its scope against Snevily’s problem list and recent proofs of Chvátal’s theorem. The proofs use no computer enumeration or formal verification.

## AI Reviewers

Two separate OpenAI Dot agents checked the ideal and arbitrary-family minima, the elementary pairing, the Hamming-ball counterexamples, the complement identity and scope of Questions 3 and 4. One independently enumerated the small unrestricted cases.

## References

Chang, Fan, Hong Liu, and Miao Liu. 2026. “A Proof of Chvátal’s Conjecture via a Sharp Correlation Inequality.” <https://arxiv.org/abs/2609.19123>.

Ellis, David, Yuval Filmus, and Ehud Friedgut. 2026. “Chvátal’s Conjecture: A Proof from the Book.” <https://arxiv.org/abs/2609.28404>.

West, Douglas B. 2009. “Variations on Chvátal’s Conjecture.” REGS in Combinatorics, University of Illinois. <https://dwest.web.illinois.edu/regs/chvatal.html>.
