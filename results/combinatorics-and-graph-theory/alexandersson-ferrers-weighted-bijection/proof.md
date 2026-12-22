# A weighted block bijection for Alexandersson's staircase permutations (2018)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

## Original question

Let $D$ be a Ferrers diagram in the staircase $(n-1,\ldots,1)$. Label the diagonal vertices by a permutation $\sigma$, and split them into the blocks of labels $1,\ldots,a$ and $a+1,\ldots,a+b$, where $a+b=n$. In each block the smallest label must be lowest; a rise from a label to the next label in the same block is allowed only at a white cell (a staircase cell outside $D$). Write $\operatorname{Good}(D,a,b)$ for these labelings. The statistic $\operatorname{asc}_D$ counts white cells for which the label of the row vertex is less than the label of the column vertex. Alexandersson asks (Alexandersson 2018):

> Show (bijectively) that for every diagram $D$ and choice of $a+b=n$, $$\sum_{\sigma\in\operatorname{Good}(D,a,b)}q^{\operatorname{asc}_D(\sigma)}
>  =
>  \sum_{\sigma\in\operatorname{Good}(D,b,a)}q^{\operatorname{asc}_D(\sigma)}.$$ *[Alexandersson, MathOverflow (2018)](https://mathoverflow.net/questions/293383/mysterious-symmetry-in-search-for-a-bijection).*

## Related Work

The equality follows from the power-sum formulas of Shareshian–Wachs and Athanasiadis (Shareshian and Wachs 2016, Proposition 7.8)(Athanasiadis 2015). The answer by Zach H and Pechenik on the question thread gives a weight-*reversing* exchange in its stated range. The construction below preserves the weight itself.



**Theorem 1**. *There is an explicit reversible map $\operatorname{Good}(D,a,b)\to\operatorname{Good}(D,b,a)$ preserving $\operatorname{asc}_D$ for every $D$ and every split.*



## Words and orientations

Number the vertices from top to bottom and replace $\sigma$ by the word $w=\sigma^{-1}$. White cells give an edge set $E$: for $i<j$, join $i,j$ if the cell with row vertex $i$ and column vertex $j$ is white. This is the incomparability graph of the natural unit interval order $P$ with $i<_P j$ when $i<j$ and $\{i,j\}\notin E$. In fact, if $i<j<k$ and $ik\in E$, both $ij$ and $jk$ are edges, by Ferrers closure of the gray cells. The resulting right-neighbor endpoints form the usual nondecreasing threshold sequence. In each block $w$ starts at its largest vertex and has no adjacent descent in $P$. The number of white-edge inversions in $w$ is $|E|-\operatorname{asc}_D(\sigma)$.

For an induced vertex set $S$, orient every edge from its earlier endpoint to its later endpoint in a word. A word with no $P$-descents is precisely the lexicographically least topological word of its orientation. Indeed, greedy choice of the smallest available vertex cannot take a larger vertex immediately before a smaller nonneighbor. Conversely, if an available vertex $x$ is skipped for a larger one, the intervening letters before $x$ are all nonneighbors of $x$. Either the predecessor of $x$ gives a $P$-descent, or there is a consecutive descending pair crossing $x$ among those letters. The white-edge closure property then makes that pair a $P$-descent. A source in the canonical word was available from the start, so all preceding letters are naturally smaller and $P$-below it. Conversely, such a left-to-right $P$-maximum is a source.

Write $N(S)$ for canonical words of orientations with a unique source and $G(S)$ for those with unique source at the largest vertex. These $G(S)$ are precisely the individual blocks required in $\operatorname{Good}$. Both sets are empty for disconnected $S$.

## Removing the prescribed-source constraint

Suppose $S=\{s_1<\cdots<s_k\}$ is connected. Let $b_i$ and $d_i$ count left and right neighbors of $s_i$. The neighbors of an endpoint form a clique, ordered by the orientation. To insert a new endpoint as a nonsource, place it after $r\ge1$ among its clique neighbors. This cannot create a directed cycle: any forbidden return path between two clique neighbors would already contradict their oriented edge. Deleting a nonsource endpoint creates no sources, since its first clique neighbor precedes it and precedes all its outgoing neighbors. Thus $G(S)$ is encoded by deleting the least vertex repeatedly, recording the white-edge ascent digits $d_i-r\in[0,d_i-1]$ for $i<k$. The code is invertible by clique insertion.

For $N(S)$, first code inversions, following the insertion argument of (Shareshian and Wachs 2016, Lemma 7.5). If the source is least, set $j=0$ and delete the largest vertices, obtaining digits $b_i-r\in[0,b_i-1]$. Otherwise delete the least vertex. Its reinsertion gap $r\in[1,d_1]$ contributes $r$ inversions; recursively code the remaining word, setting $j=j'+1$ from its integer $j'$. The first $d_1$ tail vertices form a clique. The tail digits of ranges $1,\ldots,d_1-1$ on that clique are reindexed to slots $2,\ldots,d_1$ of $S$; put $r-1$ at slot $d_1+1$ of range $d_1$. All other left degrees stay unchanged. These rules and the base $k=1$ give the reversible code $$j\in[0,k-1],\qquad z_i\in[0,b_i-1]\quad(i>1),\qquad
 \operatorname{inv}_E(w)=j+\sum_{i>1}z_i.$$ Complement $j$ and each digit within its range to encode white-edge ascents, since $\sum b_i=(k-1)+\sum_{i>1}(b_i-1)$. The positive left and right degree multisets coincide: degrees at least $r$ on either side count the same edges of distance $r$ in the order on $S$. Match equal ranges in order. This gives $$N(S)\ \longleftrightarrow\ G(S)\times[0,k-1]$$ with additive ascent weight and the same underlying set $S$.

## Exchanging the unrestricted blocks

For a block of length $k$, use a signed list of nonempty descending $P$-chains. Mark an ordinal $j$ in the first chain of length $i$. With $h$ remaining chains the sign is $(-1)^{i-1+k-i-h}$. The weight is the white-edge statistic of the concatenation. Cancel these objects in three steps:

1.  In the suffix after the first chain toggle the first optional cut, at a $P$-descent. A non-descent requires a cut. All survivors have singleton suffix chains with no suffix $P$-descents.

2.  A surviving word with descent set $\{1,\ldots,r-1\}$ can have first-chain length $r$ or $r-1$ (omit zero). Pair equal ordinals $j\le r-1$; the sole survivor has $i=j=r$.

3.  Use Hwang’s involution on these prefix-descent words (Hwang 2022, Theorem 4.10). It preserves white-edge inversions and fixes precisely the positive words in $N(S)$.

These cancellations preserve weight, and each pairs objects of opposite signs. Apply the first applicable step, and for two blocks apply the first block with a nontrivial step.

Exchange the two lists of chains by adjacent transpositions between chains from different lists. For each transposition use Hwang’s actual two-chain switch (Hwang 2022, Theorem 4.2): switch the two memberships in every imbalanced alternating component and leave balanced components alone. It reversibly swaps the chain lengths, preserves their joint letters and preserves the white-edge inversion count. External edges contribute the same number because each external vertex precedes both chains or follows both. Carry each marked ordinal with its first chain. The resulting exchange of signed lists preserves sign and weight.

The involution principle now gives the exchange on the $N$-blocks. Namely, identify the two signed sets by the signed exchange and follow the alternating path of the two opposite-sign matchings, starting at an unmatched positive object of the first matching. Finiteness and endpoint degree one prevent cycles in this path. Its other endpoint is unmatched in the second matching: an endpoint of the first type would have negative sign, but unmatched objects are positive. Reversing paths inverts the construction.

## Removing the extra digits

The support-preserving one-block codes turn the last exchange into a weight-preserving bijection $X\times C\to Y\times C$, where $X=\operatorname{Good}(D,a,b)$, $Y=\operatorname{Good}(D,b,a)$ and $C=[0,a-1]\times[0,b-1]$ with the weight given by the digit sum. Use the same order of the two digit ranges on both sides. Cross-block edge weights are unchanged in each application of the one-block code because its vertex sets are unchanged.

Add to each object a list $L$ of nonzero elements of $C$, of sign $(-1)^{|L|}$, and keep only total weights at most $|E|$. The signed sets are finite: each list element contributes positive weight. Extend the exchange by leaving $L$ fixed. Pair a nonzero decoration $c$ with the zero decoration and $c$ prepended to $L$, and reverse this operation by popping the first element. The only unmatched objects are $(x,0,\varnothing)$ and $(y,0,\varnothing)$ on their respective sides. The same alternating-path procedure yields the asserted weight-preserving bijection $X\to Y$. If an empty block is allowed, move the empty separator instead.

## AI Usage

An OpenAI research agent combined the published chain involutions with the endpoint digit codes and explicit signed cancellations. A separate exact program checked the resulting bijection and its inverse on all staircase shapes and positive splits through size six; the proof does not depend on these checks.

## AI Reviewers

A separate OpenAI research agent independently checked the mathematical argument.

## References




Alexandersson, Per. 2018. “Mysterious Symmetry — in Search for a Bijection.” MathOverflow question 293383. <https://mathoverflow.net/questions/293383/mysterious-symmetry-in-search-for-a-bijection>.





Athanasiadis, Christos A. 2015. “Power Sum Expansion of Chromatic Quasisymmetric Functions.” *Electronic Journal of Combinatorics* 22 (2): P2.7. <https://doi.org/10.37236/4761>.





Hwang, Byung-Hak. 2022. “Chromatic Quasisymmetric Functions and Noncommutative P-Symmetric Functions.” arXiv:2208.09857. <https://arxiv.org/abs/2208.09857>.





Shareshian, John, and Michelle L. Wachs. 2016. “Chromatic Quasisymmetric Functions.” *Advances in Mathematics* 295: 497–551. <https://doi.org/10.1016/j.aim.2015.12.018>.
