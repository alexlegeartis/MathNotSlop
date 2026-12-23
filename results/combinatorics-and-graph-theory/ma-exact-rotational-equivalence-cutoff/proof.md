#### Original question.

Ma (Ma 2018, sec. 3.1, p. 7; §5, p. 14), also (Ma 2020), proved that the $m$-rotational equivalence has two nontrivial classes for $c<n<t$ and one for $n\ge t$, for some $t\le2c-1$ when $c=|m|$ is even. The author then conjectured:

> $t=2c-1$ if and only if $m$ is alternating.

The relation allows rotating a contiguous window of length $c$ whose standardization is a cyclic rotation of $m$. Kuszmaul and Zhou (Kuszmaul and Zhou 2013) introduced the relation and proved the upper bound of two classes for $n>c$. The earlier claim that the count was independent of $n$ was already refuted by Ma. Here we determine the exact crossover for every even template.



**Theorem 1**. *Let $m$ have even length $c\ge2$. Let $L(m)$ be the largest $1\le\ell<c$ for which two cyclic factors of $m$ of length $\ell$, starting at opposite index parities, have the same relative order. Then the merger threshold for $n>c$ is $$t(m)=2c-L(m).$$ In particular $t(m)=2c-1$ exactly when $m$ is cyclically alternating.*





*Proof.* We use Ma’s two-class theorem for pseudo-permutations (Ma 2018, Theorem 3.11 and Lemma 3.7). Collapsing an eligible window into a marker produces a pseudo-permutation. Its representative expands the marker using $m$ on the missing values, and is equivalent to the original permutation by rotation of the selected window. For $n>c$, the pseudo-permutations have exactly two pseudo-rotation classes, one of each pseudo-parity, and all representatives within one pseudo-class are rotationally equivalent.

Let a permutation $w$ have a distinguished eligible window $I$. Write $w_I$ for its letters in order, $s=n-c$, and $R$ for the number of letters after $I$. By Ma’s definition the collapse parity is the inversion count outside $I$, plus the number of odd values before $I$ and even values after it. Modulo two, this is the inversion count outside $I$ plus the sum of the outside values plus $R$. The outside-value sum equals $\binom{s+1}{2}$ plus the number of inside–outside pairs for which the inside value is smaller. Modulo two this extra count is the number of cross inversions: for an outside letter before $I$ its contribution is exactly the inversion count with $I$, and for one after $I$ the two counts are complementary among the even number $c$ of inside letters. Thus the collapse parity is $$\operatorname{inv}(w)+\operatorname{inv}(w_I)+\binom{s+1}{2}+R \pmod 2.
 \tag{1}$$

Consider two distinct eligible windows whose starts are $d$ positions apart. Suppose they contain the rotations of $m$ starting at cyclic indices $j_1,j_2$, respectively. Each one-position rotation changes inversion parity when $c$ is even. From (1) the two collapse parities differ by $j_1+j_2+d$ modulo two. If $d<c$, the overlap traces cyclic factors of length $\ell=c-d$ starting at $j_1+d$ and $j_2$. They must agree in relative order, and their starts have opposite parity exactly when the two collapses differ in parity.

Conversely, given two matching factors of length $\ell$ with opposite start parities, prescribe two windows at distance $d=c-\ell$ whose common positions are these two factors. Their prescribed orders agree on the overlap. The orders can be amalgamated: list the shared positions in increasing value order, and in each gap interleave the two exclusive lists in their respective prescribed orders. Assign the resulting distinct ranks to the $c+d$ positions. This creates a permutation with both eligible windows and opposite collapse parities.

If some permutation has windows of both parities, it connects both pseudo-class images. If no permutation has both, each nontrivial permutation has a well-defined occurrence parity, invariant under every move: collapsing the window used for the move gives exactly the same outside state on both sides. Both parity classes then stay distinct. For $c<n<2c$, all pairs of windows overlap, so the earliest mixed-parity permutation occurs at $n=2c-L(m)$ by the previous two paragraphs. Appending fixed larger letters gives a witness at every larger size: (1) changes both collapse parities by the same amount. This proves the exact threshold.

Finally, two cyclic factors of length two have the same type exactly when their signs (ascent or descent) agree. The absence of matching signs at opposite starts means that the signs on one start parity are all ascents and those on the other are all descents, or vice versa. This is cyclic alternation and is equivalent to $L(m)=1$. ◻



#### Alternation convention.

Ma normalizes the template to start at $1$ in §3.2. For even length, ordinary alternation in that normalization is the same as cyclic alternation, since the wrap into the minimum is a descent. If instead linear alternation at an arbitrary cut were intended, it would not be invariant under rotation: $3412$ is linearly alternating but is a rotation of $1234$, for which the length-three factors $123$ and $234$ give $t=5$, not $7$. In contrast $1324$ is cyclically alternating and has $t=7$, the example already in Ma.

#### AI Usage.

OpenAI Dot found the collapse parity identity, the overlap criterion, and the exact merger formula, and drafted the note. Exact component enumeration on small sizes was used as a diagnostic, not a proof input.

#### AI Reviewers.

A separate OpenAI Dot audit checked Ma’s original conventions and cited pseudo-class theorem, the ambient-rank parity identity, the overlap amalgamation, and necessity and sufficiency of the mixed-parity witness.





Kuszmaul, William, and Ziling Zhou. 2013. “Equivalence Classes in $S_n$ for Three Families of Pattern-Replacement Relations.” <https://arxiv.org/abs/1304.5669>.





Ma, Michael. 2018. “New Results on Pattern-Replacement Equivalences: Generalizing a Classical Theorem and Revising a Recent Conjecture.” MIT PRIMES final manuscript. <https://math.mit.edu/research/highschool/primes/materials/2017/Ma.pdf>.





———. 2020. “New Results on Pattern-Replacement Equivalences: Generalizing a Classical Theorem and Revising a Recent Conjecture.” <https://arxiv.org/abs/2009.04546>.




