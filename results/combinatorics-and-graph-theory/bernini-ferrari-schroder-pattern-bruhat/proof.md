# Abstract
Two questions of Bernini and Ferrari concern realizations of Schröder paths by pattern-avoiding permutations. For their prescribed uncolored bijection, no fixed set of classical or unanchored vincular patterns suffices: the good permutation $124356$ contains the forbidden consecutive restriction $1324$, with both lengths even. Their proposed signed Bruhat-order adjustment is also impossible: the identity obstruction rules out any common alphabet order, and a three-element chain rules out even a fixed-positive-window interpretation. A modified representation, obtained by inflating each signed entry into an adjacent pair, realizes the Schröder lattice as an induced subposet of ordinary strong Bruhat order.

# The original questions
Bernini's December 2006 thesis and the subsequent article of Bernini and Ferrari ask two distinct questions after transferring their path lattices to permutations ([Bernini (2006)](https://jl.baril.u-bourgogne.fr/Bernini.pdf), pp. 107–108, 113) ([Bernini–Ferrari (2007)](https://ajc.maths.uq.edu.au/pdf/39/ajc_v39_p259.pdf), pp. 266, 270).

**Open Problem 3.** “Find a set of patterns $T$ such that $S_n(T)$ corresponds to the set of Schröder paths of length $n$” via a suitable restriction of the authors' recalled Dyck-path to $312$-avoider bijection.
> Source: [Bernini thesis, 2006, p. 108](https://jl.baril.u-bourgogne.fr/Bernini.pdf#page=108); [Bernini–Ferrari article, 2007, p. 266](https://ajc.maths.uq.edu.au/pdf/39/ajc_v39_p259.pdf#page=8).

The paragraph preceding the question specifies the uncolored restriction: read a Schröder path as a Motzkin path whose maximal horizontal runs have even length, use the inverse of the Motzkin–Dyck correspondence of their Proposition 3.1, and remove the bars of the associated noncrossing partition. The question is about this prescribed encoding, not an arbitrary size shift or a different bijection.

Their second approach uses colored Dyck paths. The original source asks whether one can reorder the signed alphabet so that the resulting Bruhat order agrees with the path order:

**Open Problem 4.** “Is it possible to find a suitable linear order on $\{1,\ldots,n,\bar1,\ldots,\bar n\}$ such that the resulting Bruhat order on $\overline S_n$ coincides with our partial order?”
> Source: [Bernini thesis, 2006, p. 113](https://jl.baril.u-bourgogne.fr/Bernini.pdf#page=113); [Bernini–Ferrari article, 2007, p. 270](https://ajc.maths.uq.edu.au/pdf/39/ajc_v39_p259.pdf#page=12).

This means restricting the resulting order to the colored family just constructed. The signed question also appears as Open Problem 3 in their June 2006 conference abstract ([Bernini–Ferrari (2006)](https://flore.unifi.it/handle/2158/260280)), while the numbered questions above follow the December thesis and the received October 2006 journal article.

# The uncolored obstruction
Write $U=(1,1)$, $D=(1,-1)$, $H=(1,0)$, and regard one Schröder horizontal step as $HH$. A Motzkin path is a nonnegative path from the origin to the horizontal axis using $U,D,H$. In the prescribed class every maximal $H$-run has even length. Length $n$ here means the horizontal length, which for a Schröder path is even.

The Elizalde–Mansour correspondence recalled in ([Bernini–Ferrari (2007)](https://ajc.maths.uq.edu.au/pdf/39/ajc_v39_p259.pdf), p. 263, Proposition 3.1) and ([Elizalde–Mansour (2005)](https://doi.org/10.1016/j.disc.2005.10.010)) expands Motzkin steps $U,H,D$ into Dyck factors $U,UD,UDD$, respectively. A Dyck path uses just $U,D$. Number its up-steps $1,2,\ldots$ from left to right, match each down-step to the latest unmatched up-step, and read the matched labels of the down-steps. This is the authors' bar-removing permutation: the labels of each maximal $D$-run form a block of the noncrossing partition in its standard notation.

**Theorem (Open Problem 3).**
The family obtained from this prescribed Schröder restriction is not a pattern-avoidance family for any fixed set of classical patterns, or even unanchored generalized (vincular) patterns. The conclusion persists if only the even lengths are considered.

*Proof.*
Consider the following two paths and their images:
$$
\begin{array}{c|c|c}
\text{Motzkin path}&\text{Dyck expansion}&\text{permutation}\\ \hline
HUDH&UDUUDDUD&1324\\
HHUDHH&UDUDUUDDUDUD&124356.
\end{array}
$$
The first path has two odd horizontal runs and is not a Schröder path. Since the correspondences are bijections, its permutation $1324$ is excluded from the prescribed restriction. The second path has two even horizontal runs, so $124356$ belongs. Its consecutive subword $2,4,3,5$, at positions $2,3,4,5$, standardizes to $1324$.

The avoidance family defined by any fixed set of unanchored vincular patterns is closed under standardizing consecutive subwords. Indeed, an occurrence of any forbidden pattern in the standardized subword gives an occurrence in the original word, since relative order and every specified adjacency of positions are preserved. This holds even for an infinite forbidden set. The same argument applies to classical patterns, which impose no adjacency conditions. In our witness the retained values also form a consecutive interval, so adjacency of values is preserved if unanchored bivincular patterns are allowed.

Both lengths $4$ and $6$ are even, giving the required contradiction within the allowed lengths.
∎

In Bernini's definition ([Bernini (2006)](https://jl.baril.u-bourgogne.fr/Bernini.pdf), p. 12), unspecified exterior dashes do not impose boundary anchoring, so this is precisely the relevant generalized-pattern convention. We do not exclude arbitrary modern mesh or boundary-anchored formalisms, or other encodings of Schröder paths.

# The signed-order obstruction
Here $n$ denotes the semilength of the original Schröder path, so the path has horizontal length $2n$. Replace each pair $HH$ by a black peak $UD$, leaving all original nonhorizontal steps unchanged; ordinary peaks are white. Apply the same down-label correspondence, barring the labels of black peaks. The resulting class $\mathcal A_n$ is the family of colored $312$-avoiding permutations in which only left-to-right maxima may be barred ([Bernini–Ferrari (2007)](https://ajc.maths.uq.edu.au/pdf/39/ajc_v39_p259.pdf), Theorem 4.2, pp. 268–269). The Schröder paths are compared by their pointwise heights; write $\le_S$ for the corresponding order on $\mathcal A_n$.

A signed permutation $w$ is the usual bijection on $\{\pm1,\ldots,\pm n\}$, satisfying $w(-i)=-w(i)$; its positive window lists $w(1),\ldots,w(n)$. Bars denote negative signs. For any total order on that ground set, one can use the order for *both* domain and range to identify these maps with elements of $S_{2n}$, obtaining their induced ordinary strong Bruhat order. This includes the relevant standard compatible signed-alphabet convention: Björner and Brenti ([Björner–Brenti (2005)](https://doi.org/10.1007/3-540-27596-7), Theorem 8.1.8 and Corollary 8.1.9, pp. 251–252) use the numerical order $-n<\cdots<-1<1<\cdots<n$ for the usual intrinsic type-$B$ realization, rather than the positives-first order printed in the original question.

**Theorem (Open Problem 4).**
No common linear order on the signed ground set induces the order $\le_S$ on the original colored permutations. For $n\ge2$, nor can one achieve coincidence by fixing the positive domain positions first, in their natural order, and varying just the ordered output alphabet.

*Proof.*
The unbarred identity $12\cdots n$ belongs to $\mathcal A_n$. It is the identity map on the signed ground set, so remains the identity of $S_{2n}$ under every common ordering of domain and range. The identity is the least element of strong Bruhat order, and also of intrinsic type-$B$ Coxeter Bruhat order. But in $\le_S$ the all-barred identity represents the completely horizontal path, strictly below the unbarred identity, which represents $UDUD\cdots UD$. This contradicts coincidence for every $n\ge1$.

If the positive positions are fixed first and only the output alphabet is varied, the identity argument alone need not apply. In this interpretation, however, the three words
$$
 1\bar 2 \ <_S\ 12 \ <_S\ \bar 2 1
$$
already give a contradiction. Their paths are $UDHH,\ UDUD,\ UHHD$, respectively. Ordinary strong Bruhat order obeys the sorted-prefix criterion: for every prefix length, the increasingly sorted entries of the smaller permutation are componentwise at most those of the larger one ([Björner–Brenti (2005)](https://doi.org/10.1007/3-540-27596-7), Theorem 2.1.5). The first comparison of prefixes of length two would require the sorted set $\{1,\bar2\}$ to be at most $\{1,2\}$; the second would require the reverse. Canceling the common entry $1$, these entail both $\bar2<2$ and $2<\bar2$. Equivalently, compare counts of entries in each upper interval of the ordered alphabet. For $n>2$, append unbarred $3,\ldots,n$ to each word, corresponding to appending white peaks to the paths; the same contradiction occurs at prefix length $n$.
∎

Thus the failure is not specific to the usual signed order cited by the authors. A representation changing the elements or using two different orders for domain and range is a different question; it admits the following answer.

# A corrected Bruhat realization
Define $I:\mathcal A_n\to S_{2n}$ by replacing a positive letter $a$ by $(2a,2a-1)$ and a barred letter $\bar a$ by $(2a-1,2a)$, preserving the order of the $n$ original letters. All value pairs are disjoint, so this is an injection.

**Theorem.**
For every $v,w\in\mathcal A_n$,
$$
 v\le_S w \quad\Longleftrightarrow\quad I(v)\le_{\rm Bruhat} I(w).
$$
Here the order on the right is ordinary strong Bruhat on $S_{2n}$.

*Proof.*
For a Schröder path $P$ of horizontal length $2n$, form a Dyck path $L(P)$ of length $4n$ by replacing $U$ with $UU$, $D$ with $DD$, and each $HH$ with $UDUD$. Write $h_P(k)$ for its original height at integer abscissa $k$. Then
$$
 h_{L(P)}(2k)=2h_P(k),\qquad
 h_{L(P)}(2k+1)=
 \begin{cases}
 h_P(k)+h_P(k+1),&\text{step $U$ or $D$},\\
 2h_P(k)+1,&\text{step $H$} .
 \end{cases}
$$
If $P$ is below $Q$, the even abscissae preserve this order. At an odd abscissa, the two nonhorizontal cases compare by their endpoint sums and the two horizontal cases by their common endpoint heights. If $P$ takes a horizontal step at height $a$ and $Q$ a nonhorizontal step, both endpoints of $Q$ are at least $a$ and differ by one, so their sum is at least $2a+1$. Conversely, if $Q$ takes a horizontal step at height $b$ and $P$ a nonhorizontal one, the corresponding endpoint sum is at most $2b-1$. These exhaust the cases. The reverse implication follows immediately at even abscissae. Hence $P\le Q$ if and only if $L(P)\le L(Q)$.

Now label the up-steps of $L(P)$ in traversal order and read the matched down-labels. An original unbarred matched arc with label $a$ is doubled into two nested arcs, whose labels are $2a-1,2a$; their two down-steps read $2a,2a-1$ by the stack order. A black peak, corresponding to $HH$, is replaced by $UDUD$ with labels read $2a-1,2a$. Thus the ordinary down-label permutation of $L(P)$ is precisely $I(w)$ for the original colored word $w$.

The usual down-label correspondence identifies pointwise Dyck height order with the order induced by strong Bruhat on $312$-avoiders, as proved by Barcucci, Bernini, Ferrari and Poneti ([Barcucci et al. (2005)](https://flore.unifi.it/handle/2158/250458)) and recalled in ([Bernini–Ferrari (2007)](https://ajc.maths.uq.edu.au/pdf/39/ajc_v39_p259.pdf), Theorem 1.1). For completeness, here is the needed order argument.

The time of the $k$-th down-step is $k$ plus the largest of the first $k$ down-labels. Indeed the latest up-step already seen has either been matched among those down-steps or is matched by the $k$-th one, by the stack rule. Thus the sorted-prefix criterion for Bruhat implies the down-step time inequalities and hence the height inequalities. Conversely, if one Dyck path is below another, one can raise it to the upper path by valley-to-peak changes $DU\to UD$, without passing above it. At the first divergent step the lower path goes down and the upper path up. Choose the first subsequent up-step of the lower path, which exists because both paths have the same final height. Immediately before it the height gap is at least two: the lower path has taken only down-steps since the divergence. Raising the valley there by two is allowed. Repeating decreases the finite sum of height discrepancies until the paths agree. Each valley change exchanges the label $a$ originally read at that down-step with the next up-label $b>a$, read later at its matching step, and leaves the other matches unchanged. This exchanges the smaller earlier entry with the larger later one, increasing all the affected sorted prefixes. Hence every such raising increases Bruhat order. Applied to $L(P),L(Q)$, this proves the claimed equivalence.
∎

The map has two equivalent signed-alphabet descriptions. Reverse every sign in $w$, and represent the resulting signed map $-w$ in the common interleaved order
$$
 1<\bar1<2<\bar2<\cdots<n<\bar n.
$$
Reading its ordinary permutation of the $2n$ ordered letters gives $I(w)$. Alternatively leave $w$ unchanged, take this interleaved order for the domain, and use $\bar1<1<\bar2<2<\cdots<\bar n<n$ for the range. Sign reversal changes the elements, and the latter description uses two distinct orders. Neither is the unchanged intrinsic type-$B$ Bruhat order or the single-order adjustment asked for in Open Problem 4.

**Theorem.**
The image of $I$ consists exactly of $312$-avoiding permutations of $[2n]$ whose adjacent position pairs $(2i-1,2i)$ each contain one complete value pair $\{2a-1,2a\}$.

*Proof.*
Every image of $I$ has the complete pair property, and avoids $312$ by the down-label Dyck construction. Conversely, in a $312$-avoiding permutation with the complete pair property, contract each position pair to its value-pair index. The resulting permutation must avoid $312$, since an occurrence in three blocks would lift. An ascending pair must have its absolute block label at a left-to-right maximum: a preceding larger block would, with this ascending pair, form a $312$-pattern. Conversely, suppose the contracted permutation avoids $312$ and every ascending pair is at a left-to-right maximum. An occurrence using three separate pairs would contradict contracted avoidance. If its last two entries formed one position pair, this would be an ascending pair preceded by a larger block. If its first two entries formed one descending pair, its third entry would need a value strictly between two consecutive integers. The first and third entries cannot share an adjacent position pair. Thus no $312$-pattern can occur. The contraction with bars at the ascending pairs is exactly $\mathcal A_n$, proving the description.
∎

# Related Work
The Motzkin–Dyck correspondence and the ordinary Dyck–Bruhat order correspondence are prior ([Elizalde–Mansour (2005)](https://doi.org/10.1016/j.disc.2005.10.010); [Barcucci et al. (2005)](https://flore.unifi.it/handle/2158/250458)). Bernini and Ferrari ([Bernini–Ferrari (2007)](https://ajc.maths.uq.edu.au/pdf/39/ajc_v39_p259.pdf)) already identify the colored avoidance class and its path order; their subsequent paper ([Ferrari (2010)](https://doi.org/10.1007/s00373-010-0895-z)) develops a different signed-permutation realization of the Grand-Dyck lattice. Other representations of Schröder paths exist, including Adenbaum's $132$-avoiding alternating-sign-matrix corner-sum order ([Adenbaum (2025)](https://sites.cs.st-andrews.ac.uk/pp25/program/booklet-pp25.pdf#page=21)). These do not assert the prescribed uncolored pattern-avoidance restriction or the unchanged single-order signed Bruhat realization considered here. The corrected ordinary-permutation embedding above is a companion to the second answer, not an additional historical question.

# AI Usage
OpenAI Dot developed both explicit obstructions and the corrected order embedding, checked the original definitions and statements, and drafted the mathematical argument.

# AI Reviewers
A separate OpenAI researcher independently checked the original thesis and journal pages, the generalized-pattern closure, the signed-order conventions, the full embedding proof and scoped priority search. No formal proof-assistant verification is claimed.

# References

Antonio Bernini (2006), *Some Properties of Pattern Avoiding Permutations*, PhD thesis, University of Florence. [Primary thesis](https://jl.baril.u-bourgogne.fr/Bernini.pdf).

Antonio Bernini and Luca Ferrari (2007), “Order properties of the Motzkin and Schröder families,” *Australasian Journal of Combinatorics* 39, 259–272. [Primary paper](https://ajc.maths.uq.edu.au/pdf/39/ajc_v39_p259.pdf).

Antonio Bernini and Luca Ferrari (2006), “Some order-theoretic properties of the Motzkin and Schröder families,” *Permutation Patterns 2006, Extended Abstracts*, Reykjavik, 1–6. [Conference record](https://flore.unifi.it/handle/2158/260280).

Sergi Elizalde and Toufik Mansour (2005), “Restricted Motzkin permutations, Motzkin paths, continued fractions, and Chebyshev polynomials,” *Discrete Mathematics* 305, 170–189. https://doi.org/10.1016/j.disc.2005.10.010.

Elena Barcucci, Antonio Bernini, Luca Ferrari and Maddalena Poneti (2005), “A distributive lattice structure connecting Dyck paths, noncrossing partitions and 312-avoiding permutations,” *Order* 22, 311–328. [Article record](https://flore.unifi.it/handle/2158/250458).

Anders Björner and Francesco Brenti (2005), *Combinatorics of Coxeter Groups*, GTM 231, Springer. https://doi.org/10.1007/3-540-27596-7.

Luca Ferrari (2010), “Some combinatorics related to central binomial coefficients: Grand-Dyck paths, coloured noncrossing partitions and signed pattern avoiding permutations,” *Graphs and Combinatorics*. https://doi.org/10.1007/s00373-010-0895-z.

Ben Adenbaum (2025), “Avoiding a single pattern in the Bruhat order,” *Permutation Patterns 2025, Conference Booklet*, 20–21. [Abstract](https://sites.cs.st-andrews.ac.uk/pp25/program/booklet-pp25.pdf#page=21).

