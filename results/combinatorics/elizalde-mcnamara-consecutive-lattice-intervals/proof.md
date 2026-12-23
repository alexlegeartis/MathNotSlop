# Original question

A permutation $\sigma$ occurs consecutively in $\tau$ if a contiguous window of $\tau$ has the same relative order as $\sigma$. Write $\sigma\le\tau$ for this containment relation. Elizalde and McNamara ask:

> Characterize those intervals $[\sigma,\tau]$ in $\mathcal P$ that are lattices. *Problem 5.8, p. 20, 2015 preprint (Elizalde and McNamara 2015).*

They ask for simple conditions on $\sigma$ and $\tau$. The question also appears as Problem 5.6 in their 2016 conference paper (Elizalde and McNamara 2016); see the journal article (Elizalde and McNamara 2018). It concerns consecutive containment, not the classical order on arbitrary subsequences.



**Theorem 1**. *Let $m=|\sigma|$ and $n=|\tau|$. The interval $[\sigma,\tau]$ is a lattice if and only if for every length-$(m+1)$ permutation $\gamma$ containing $\sigma$ consecutively, the set of starts of $\gamma$-windows in $\tau$ is an interval of integers or is empty. This can be checked in $O(nm)$ operations.*



# Localizing a missing meet

In a finite poset with a bottom and a top, it is enough to check meets of distinct lower covers of each element. To see this, induct over principal ideals. For $a,b<x$ choose lower covers $u,v$ of $x$ with $a\le u$, $b\le v$. If $u=v$, apply induction there. Otherwise put $w=u\wedge v$, apply induction to form $d=a\wedge w$ in the $u$-ideal, and then $d\wedge b$ in the $v$-ideal. This is the desired meet because every common lower bound lies below $w$. Pairs including $x$ are immediate. All meets and a top also give joins by taking the meet of the nonempty set of common upper bounds.

For a pattern $\beta$ the two candidate lower covers come from deleting the first or the last letter and standardizing. If both remain in $[\sigma,\tau]$ and are distinct, let $I$ be the interior obtained by deleting both ends, and $X$ the longest proper border (a common standardized prefix and suffix). Every common lower bound of the truncations either occurs in $I$ or is a border: if not interior, its occurrence in the left truncation must start at the first position and its occurrence in the right truncation must end at the last. All borders are contained in the longest one $X$. Conversely, all subpatterns of $I$ and $X$ are common lower bounds before imposing $\sigma$. Since the truncations differ, $|X|\le |I|$. Hence the two lower covers have no meet in $[\sigma,\tau]$ exactly when $$\sigma\le I,\qquad \sigma\le X,\qquad X\not\le I.$$ If one of $I,X$ is unavailable above $\sigma$, the other is available because $\sigma$ is a common lower bound, and supplies the meet. If both are available, lack of comparability gives the two distinct maximal common lower bounds.

# Gaps and the first rank

In the obstruction above, $X$ strictly contains $\sigma$ and its two end occurrences in $\beta$ are successive with a start gap at least two; any intermediate occurrence would be in $I$. This also gives successive occurrences in the corresponding window of $\tau$. Conversely, suppose a strictly higher pattern $A>\sigma$ has successive occurrences in $\tau$ with start gap at least two. Let $\beta$ span these occurrences. The border $A$ does not occur in $I$. But $\sigma$ does: for a chosen occurrence in $A$, use the first copy of $A$ if the chosen occurrence does not start at its first position; otherwise use the second copy of $A$, where $|\sigma|<|A|$ leaves a letter to its right. Since $X$ contains $A$, $X$ does not occur in $I$ either. The two truncations of $\beta$ are distinct: equal standardized one-letter shifts force a monotone permutation, where any two copies of $A$ would have copies at all intervening starts. This proves that the lattice condition is exactly gaplessness for all strictly higher patterns.

We now reduce the test to length $m+1$. Two adjacent equal standardized windows force their union to be monotone, by comparing successive adjacent comparison signs. Thus under the stated test a nonmonotone extension of length $m+1$ occurs at most once. For $m\ge2$, any nonmonotone $A>\sigma$ contains such an extension. When $\sigma$ is nonmonotone, extend an occurrence by a letter inside $A$. When $\sigma$ is monotone, take its maximal same-direction run inside $A$; it has a neighboring comparison of opposite sign at some end because $A$ is not monotone. The $m$ letters of the run next to that end and the neighboring letter give the extension. A repeated $A$ would therefore repeat a nonmonotone extension, which is impossible. For monotone $A$ of length $\ell>m\ge2$, let $[u,v]$ be the starts of its same-direction length-$(m+1)$ extension. They determine a single monotone run on positions $u,\ldots,v+m$, and the starts of $A$ are exactly $[u,v+m-\ell+1]$ if nonempty. For $m=1$ the test says plus and minus comparison signs each form a single block, so $\tau$ turns at most once. The position of that turn within any nonmonotone pattern fixes its start; monotone patterns have all their starts in the corresponding single run. Thus every strictly higher pattern has gapless starts in all cases.

# Recognition and the principal intervals

Compute the ranks in the first length-$(m+1)$ window by comparisons. At a shift, removing the outgoing rank and inserting the incoming rank takes $O(m)$ operations. Each deletion test that asks whether a window contains $\sigma$ takes $O(m)$ rank corrections and comparisons. Stable radix sorting the retained windows by their $m+1$ ranks, using digits in $1,\ldots,m+1$, groups identical patterns in $O(nm)$ operations and preserves starting order within each group. Check the gaps between consecutive starts.

For $[1,\tau]$, the theorem says exactly that $\tau$ has at most one turn. If the left and right runs have $a,b$ letters including the turning point, associate $(i,j)\in[a]\times[b]$ to the window of $i$ letters from the left run and $j$ from the right, both including the turn. All monotone patterns occur on the axes, and each nonmonotone pattern has its unique such window. Containment is coordinatewise, including for the monotone patterns whose lengths are bounded by the appropriate run length. Thus the lattice is a product of two chains, with a chain itself for monotone $\tau$. For $n\ge2$ there are $2^{n-1}$ peaks and $2^{n-1}$ valleys, choosing the subset before the maximum or minimum. Exactly the two monotone permutations are in both families. The count is $2^n-2$, and equals one for $n=1$.

# Related Work

Bernini–Ferrari–Steingrímsson (Bernini, Ferrari, and Steingrı́msson 2011) and Sagan–Willenbring (Sagan and Willenbring 2012) use interior and border data for the Möbius function. Elizalde and McNamara already give a product of chains when the bottom occurs just once, and demonstrate the criterion for $[1,\tau]$ in size four. Here the local meet obstruction is converted to an occurrence-gap test and then compressed to the first rank above the bottom. No claim concerns classical containment or the separate shellability question.

# AI Usage

OpenAI Dot derived the local meet obstruction, converted it into a one-rank occurrence test, and checked a small exhaustive sample as a sanity check. The proof does not depend on that computation.

# AI Reviewers

An independent OpenAI review checked the exact primary statement, the meet lemma and border obstruction, both cases in the one-rank reduction, and the rank-sorting bound.





Bernini, Antonio, Luca Ferrari, and Einar Steingrı́msson. 2011. “The Möbius Function of the Consecutive Pattern Poset.” *Electronic Journal of Combinatorics* 18 (1): P146.





Elizalde, Sergi, and Peter R. W. McNamara. 2015. “The Structure of the Consecutive Pattern Poset.” <https://arxiv.org/abs/1508.05963>.





———. 2016. “On Intervals of the Consecutive Pattern Poset.” In *FPSAC 2016, DMTCS Proceedings*, 431–42. <https://doi.org/10.46298/dmtcs.6380>.





———. 2018. “The Structure of the Consecutive Pattern Poset.” *International Mathematics Research Notices*, no. 7: 2099–2134. <https://doi.org/10.1093/imrn/rnw293>.





Sagan, Bruce E., and Robert Willenbring. 2012. “Discrete Morse Theory and the Consecutive Pattern Poset.” *Journal of Algebraic Combinatorics* 36: 501–14.




