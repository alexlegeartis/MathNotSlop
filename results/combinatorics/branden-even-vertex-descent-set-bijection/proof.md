# A Nonrecursive Bijection for Even-Vertex and Descent Sets (2006)

## Question and theorem

For a permutation $\eta$, the parent of a letter is the first smaller letter to its right, or a special root of height zero when no such letter exists. Let $\operatorname{EV}(\eta)$ be the set of positions of the nonroot vertices at even height. Brändén proved $\operatorname{EV}(\Theta(\pi))=\operatorname{Des}(\pi)$ by a recursive construction and asked for a nonrecursive bijection immediately after Theorem 8.1 in §8 of his [2006 preprint](https://ar5iv.labs.arxiv.org/html/math/0610185v1#S8.p5.1), repeated on p. 528 of the [2008 journal paper](https://doi.org/10.1016/j.ejc.2006.12.010).

**Theorem.** For every $n\ge1$, there is an explicit nonrecursive bijection $\Phi:S_n\to S_n$ satisfying $\operatorname{Des}(\Phi(\eta))=\operatorname{EV}(\eta)$.

## The map

For a word $a$ of $m>0$ distinct letters, standardize its letters. Let $b_1>b_2>\cdots>b_k=1$ be its successive left-to-right record minima and set $b_0=m+1$. Define
$$E(a)=\sum_{1\le j\le k,\ k-j\text{ even}}(b_{j-1}-b_j),\qquad E(\varnothing)=0.$$
For $\eta=\eta_1\cdots\eta_n$ set $e_i=E(\eta_i\cdots\eta_n)$ and $r_i=n-i+2-e_i$. These ranks will satisfy $1\le r_i\le n-i+1$. Let $c_{i,r}=(i,i+1,\ldots,i+r-1)$, with a length-one cycle the identity, and ordinary function composition $(fg)(x)=f(g(x))$. Define
$$\Phi(\eta)=c_{1,r_1}^{-1}c_{2,r_2}^{-1}\cdots c_{n,r_n}^{-1}.$$
Equivalently, $r_i$ is the rank of the $i$th letter of the image within its suffix: right composition by $c_{i,r_i}^{-1}$ moves the $r_i$th remaining letter to position $i$ while preserving the relative increasing order of the remaining letters, starting with the identity. These are the standard one-based Lehmer ranks.

## Proof

For a standardized word $a$ of length $m$, let $a_s$ be obtained by prepending a letter of rank $s\in[m+1]$, increasing old ranks at least $s$ by one. Let $\chi_a(s)$ indicate whether the new letter is at even height. For $s=1$ it is a root child. For $b_j<s\le b_{j-1}$ its parent is exactly the $j$th record minimum. The chain of parents of that record minimum passes through the subsequent minima and then the root, so its height is $k-j+1$. Consequently $\chi_a(s)=1$ exactly when $k-j$ is even, giving
$$E(a)=\sum_{s=1}^{m+1}\chi_a(s).$$
For the empty word this remains valid since the sole new letter is a root child.

Old letters' heights are unchanged by prepending, since their parents are determined entirely by letters to their right. Prepend a second letter of rank $t$ to $a_s$. If $t\le s$, the first letter of $a_s$ is skipped and the test for the parent in the original suffix is exactly that of $\chi_a(t)$. If $t>s$, the new parent is the first letter of $a_s$, so the new height is even just when $\chi_a(s)=0$. Hence
$$E(a_s)=\sum_{t=1}^s\chi_a(t)+(m+2-s)(1-\chi_a(s)).$$
Among $s$ with $\chi_a(s)=1$, in increasing order these values are $1,\ldots,E(a)$, because the right hand side counts even-height choices up to $s$. Among the other $s$, the right hand side equals $m+2$ minus the number of odd-height choices up to $s$. These values are $m+1,m,\ldots,E(a)+1$. Therefore $s\mapsto E(a_s)$ is a bijection of $[m+1]$ and
$$\chi_a(s)=1 \iff E(a_s)\le E(a).$$
In particular all nonempty suffixes have $1\le E\le$ their length.

Thus $r_i$ are admissible suffix ranks. Conversely any admissible tuple specifies the suffix values $e_i=n-i+2-r_i$. Given a standardized suffix, the rank bijection determines the unique preceding rank having the specified next gap value. By induction from the empty suffix every tuple has a unique preimage $\eta$. This is a proof of bijectivity, not a recursive definition of the map; the definition is the direct gap-sum formula and finite cycle product. Lehmer rank decoding is bijective, so $\Phi$ is bijective.

The height of $\eta_i$ depends only on its suffix. For $i<n$, the insertion identity gives
$$i\in\operatorname{EV}(\eta)\iff e_i\le e_{i+1}\iff r_i>r_{i+1}.$$
Suffix ranks of any permutation compare strictly in this direction just when the corresponding adjacent pair is a descent: a larger preceding letter has at least one additional smaller letter in its suffix, and a smaller preceding letter cannot have more. Neither statistic contains the final position, since the final letter of $\eta$ is a root child. Thus $\operatorname{EV}(\eta)=\operatorname{Des}(\Phi(\eta))$.

The map differs from the original inverse. For $\eta=213$, the suffix gap values $(1,2,1)$ give ranks $(3,1,1)$ and $\Phi(213)=312$. Brändén's minimum-split construction $\Theta$ fixes $312$ because both side words have length one. Hence $\Theta\circ\Phi\ne\mathrm{id}$.

## Related Work and Scope

Brändén already proved the equidistribution and supplied a recursive bijection. We give the requested nonrecursive formula in the equivalent reverse direction; the inverse proves the direction of the displayed theorem. We make no new claim about the other tree statistic of §7 or the conjectures §10.

OpenAI Dot developed the proof and source study. A separate OpenAI Dot researcher independently reviewed mathematics, exact source and related literature. No formal verification is claimed.
