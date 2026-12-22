A Dumont permutation of the first kind has length $2n$; every even entry is followed by a smaller entry, and every odd entry either ends the word or is followed by a larger entry. Write $a_{n,k}$ for the number of these permutations avoiding $2143$ and with $k$ occurrences of $2\text{-}31$, and $b_{n,k}$ for the analogous count avoiding $3421$ and counting $13\text{-}2$. The adjacent entries of each vincular pattern are precisely those not separated by a dash.



**Theorem 1**. *For every $n\ge0$, both distributions have maximum $\binom n2$, with exactly one permutation at that value. Moreover, $$\sum_{k\le m}a_{n,k}\ \ge\ \sum_{k\le m}b_{n,k}$$ for every integer $m$, with equality for $m\ge\binom n2$.*



This is Conjecture 5.3 of Burstein and Jones (Burstein and Jones 2021). Its exact statement appeared in the February 2020 preprint; the paper attributes it to their 2016 talk. This theorem concerns the numbered conjecture, not the subsequent unnumbered speculation about unimodality or coefficient sign changes. Plain Wilf equivalence, their Conjecture 5.1, was already proved independently by Dong–Liu–Zhao and by Zhang–Zhao (Dong, Liu, and Zhao 2026; Zhang and Zhao 2026).

#### Pointwise comparison.

Write $S(w)=(13\text{-}2)(w)$. Reversal converts $2\text{-}31$ to $13\text{-}2$. The bijection of Zhang and Zhao from $2143$-avoiders to $3421$-avoiders first reverses and then applies their maps $T_i=S_iE_i$ in decreasing order of $i$. It preserves descent tops and hence restricts to Dumont permutations. We prove that $S$ does not decrease in any step.

Their block decomposition at $i$ is $P A_0 B_0 A_1 B_1\cdots A_k B_k$, with $A_0=L i R$ the maximal block of letters at most $i$ containing $i$, $P$ the preceding prefix, and successive $B_j$, $A_j$ the high and low blocks to its right. The $A_j$ for $j\ge1$ are decreasing and pairwise separated by value by (Zhang and Zhao 2026, Lemma 2.4). Only a final high block may be absent. The map $E_i$ exchanges $U i$ and $i U$ when exactly one of $L,R$ is nonempty and leaves the other cases unchanged. If $c$ is the first letter of $B_0$ and $u$ the last letter of $U$, the ascent $u\to c$ in $iUc$ is replaced by the two ascents $u\to i\to c$ in $Uic$. Their contributions are identical, since the later values in $(u,c)$ partition into those in $(u,i)$ and $(i,c)$. There is no ascent from the preceding prefix into $A_0$, and $i$ is too high to witness any internal ascent of $U$. All earlier ascents see the same suffix set. If $c$ is absent, any extra terminal ascent contributes zero. Thus $E_i$ preserves $S$.

The map $S_i$ sorts $A_1,\ldots,A_k$ by increasing value, retaining $P A_0$ and the high blocks. Ascents inside high blocks cannot count moved low letters, low blocks have no internal ascents, and high-to-low boundaries descend. At an ascent from $A_j$ to $B_j$, the later high witnesses do not depend on the assigned low block. For $j<\ell$, the low block $A_\ell$ contributes its whole length if greater than $A_j$ and zero otherwise. Increasing order maximizes each unordered pair’s contribution: its value becomes the length of the larger block rather than zero. This also covers a missing $B_k$, because the last low block never precedes another low block. Thus $S_i$ does not decrease $S$. The claimed distributional inequality follows from the pointwise comparison on the bijection.

#### Extrema and avoidance.

Add sentinels $+\infty$ at both ends of a Dumont word ($n\ge1$). Delete letters in increasing order and let $h_t$ count the maximal runs of undeleted entries in their original positions after deleting $t$, including the sentinel runs. An odd letter has a surviving immediate right neighbor, so deletion either splits a run or takes its left edge. An even letter does not, so deletion either removes a whole run or takes its right edge. Consequently $h_0=1,\ h_{2n}=2$ and $$h_t\le H_t:=\min\{1+\lceil t/2\rceil,\ 2+n-\lfloor t/2\rfloor\}.$$ The number of $13\text{-}2$ occurrences whose middle value is $t$ equals the number of runs strictly left of $t$ after deleting it, excluding the left sentinel run: each starts immediately after a smaller letter. For $2\text{-}31$, use instead the right runs except the right sentinel run, with a descending boundary. Both counts are at most $h_t-2$. For $t=2j-1,2j$ the bounds $H_t-2$ are $\min(j-1,n-j+1)$ and $\min(j-1,n-j)$, respectively. Summing the two tents gives $\lfloor n^2/4\rfloor+\lfloor(n-1)^2/4\rfloor=\binom n2$.

Equality forces $h_t=H_t$ at every time and exactly one run on the opposite side of $t$ from the runs being counted. Here are the forced and feasible placements, interpreting undeleted runs as open slots when placing letters in increasing order. For $n\ge2$, letter 1 splits the sole slot and 2 takes the right edge of the leftmost slot. The last even letter closes the sole interior slot. At all intermediate times $3\le t\le2n-1$ the target $H_t\ge3$, and the change in $H_t$ fixes whether the placement splits, closes or leaves the slot count unchanged. For $13\text{-}2$, every odd letter uses the rightmost slot, and every even letter the penultimate slot. For $2\text{-}31$, an odd split or even right-edge placement uses the leftmost slot; an odd left-edge placement or even closure uses the second slot. These are exactly the choices that leave just the required single slot on the opposite side. They keep both sentinels and the allowed immediate-neighbor status; every created interior slot is eventually filled because only the two boundary slots remain at the end. Hence they specify unique maximizers even among all Dumont permutations. The cases $n=0,1$ are immediate.

For the $2\text{-}31$ maximizer all letters at most $n$ go into the leftmost slot leaving a left fragment, so they form a decreasing subword. Letter $n+1$ is the last operation in the leftmost slot (odd split for $n$ even, even right edge for $n$ odd); subsequent letters enter the second slot, staying in place or advancing right, so the letters above $n$ form an increasing subword. Every descent bottom is low, so the bottoms of successively placed descending pairs decrease. This excludes $2143$.

For the $13\text{-}2$ maximizer let $m=\lfloor n/2\rfloor$, $M=\lceil n/2\rceil$, $L_j=(2j,2j-1)$ and $U_j=2(n+1-j)$. Its word is $$L_1U_1\,L_2U_2\cdots L_mU_m$$ followed by $L_{m+1}$ if $n$ is odd, and then the odd letters $2M+1,2M+3,\ldots,2n-1$ in increasing order. Indeed the first $M$ odd placements split the rightmost slot and the early even right-edge placements make the low pairs. The remaining even letters successively close the penultimate slot from right to left, and the remaining odds accumulate at the rightmost slot. For any descending pair, the earlier entries above its top form a decreasing subword: a descent starting low must end in the same low pair, a descent starting high can only be preceded above its top by earlier high letters, and no descent starts in the final ascending tail. This excludes $3421$. Both unique maxima therefore occur within the claimed avoidance classes.

# Related Work

The 2026 proofs of Conjecture 5.1 establish equinumerosity; the pointwise statistic comparison and the unique extremizers above resolve the stronger numbered Conjecture 5.3.

# AI Usage

OpenAI models identified monotonicity of the Zhang–Zhao block transformations for the relevant vincular statistic and developed the live-run argument and extremizer analysis. Exact small-order enumeration was used as a check, not as a proof input.

# AI Reviewers

Two independent OpenAI reviewers checked the source scope, map monotonicity, equality case and avoidance of both extremizers.





Burstein, Alexander, and Opel Jones. 2021. “Enumeration of Dumont Permutations Avoiding Certain Four-Letter Patterns.” *Discrete Mathematics and Theoretical Computer Science* 22 (2): 7. <https://doi.org/10.46298/dmtcs.6174>.





Dong, Y., L. L. Liu, and T. Zhao. 2026. “Descent Tops and Pinnacles on 2143- and 3421-Avoiding Permutations.” <https://arxiv.org/abs/2610.01077>.





Zhang, Zuo-Ru, and Hongkuan Zhao. 2026. “Two Refined Wilf-Equivalences for Patterns of Length 4 and a Conjecture on Dumont Permutations of the First Kind.” <https://arxiv.org/abs/2610.30975>.




