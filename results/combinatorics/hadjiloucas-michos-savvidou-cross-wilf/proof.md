# Original question

For a permutation $p$ of $[n]$, its cross data for label $i$ are the multiset of distances $\lvert p^{-1}(i)-p^{-1}(j)\rvert$ for $j>i$. Two permutations are cross-equivalent if all their cross data agree. In the generalized factor order, a positive-integer word $w$ contains $p$ if some consecutive block of $w$ is at least $p$ coordinatewise. Two patterns are Wilf equivalent if the number of such hosts is the same at each length and sum of letters.

Hadjiloucas, Michos and Savvidou (Hadjiloucas, Michos, and Savvidou 2018, Problem 29, p. 24; Problem 2 in arXiv v1) ask whether

> there exist words $v\in[u]_+$ such that $v\not\sim u$?

Here $[u]_+$ denotes the cross-equivalence class and $\sim$ denotes ordinary Wilf equivalence. We answer this existential clause. The separately stated inclusion $[u]\subseteq[u]_+$ is not its negation and is not addressed here.

# A smallest pair

For $u=215364$ and $v=214536$ the cross data, in order of labels $1,\ldots,5$, are respectively $$(1,1,2,3,4),\quad (2,3,4,5),\quad (1,1,2),\quad (1,3),\quad (2)$$ for both words. To see the separation, take hosts of length nine and number possible copy starts by shifts $0,1,2,3$. For nonempty $S\subseteq\{0,1,2,3\}$, let $d_p(S)$ be the sum of the coordinatewise minima in a host required to contain copies at all starts in $S$. Each coordinate is the largest letter prescribed by the marked copies there, or $1$ if uncovered. The generating function by sum of host letters for all these hosts is $z^{d_p(S)}/(1-z)^9$. Direct coordinatewise maxima give $$\begin{array}{c|cc}
S&d_u(S)&d_v(S)\\\hline
\text{singletons}&24&24\\
01,02,12,13,23&32&32\\
03&35&35\\
012,123&37&37\\
013&40&39\\
023&38&39\\
0123&42&42
\end{array}$$ where the digits in each row list marked shifts. Inclusion–exclusion over the marked starts leaves only the two unequal rows, both with positive sign. Thus the difference of the containing-host series at length nine is $$\frac{z^{40}+z^{38}-2z^{39}}{(1-z)^9}=\frac{z^{38}}{(1-z)^7}.$$ In particular the counts differ by one at sum $38$. The source already verifies agreement between cross and ordinary Wilf classes through length five, so six is the first possible pattern length.

# Persistence at all larger lengths

Replace each $p$ by $1(p+1)$, where $p+1$ increments all of its letters. This preserves equality of cross data: old distances are unchanged and distances from the new $1$ form $\{1,\ldots,n\}$. Increase the host length by one, so that there are still four starts. If $b=\max S-\min S$, the covered old interval has length $n+b$, since the marked copies overlap. Shift the old interval one position right and raise each of its bounds by $1$. The newly covered position at its front has bound $1$, and the other inserted $1$s are within the increased interval. The number of uncovered positions is unchanged. Therefore $d_p(S)$ increases by $n+b+1$, independently of $p$. The two unequal rows above have the same span $b=3$. Their common exponent shift cannot cancel the difference. Iterating gives the claimed family.

# Related work and scope

Fidler, Glasscock, Miceli, Pantone and Xu (Fidler et al. 2018) proved that shift equivalence implies strong Wilf equivalence and exhibited further strong equivalences at length six. Their examples concern different relations. The example in the conclusion of (Hadjiloucas, Michos, and Savvidou 2018) likewise concerns the reverse of a word and super-strong equivalence; it is not a pair of cross-equivalent but Wilf-inequivalent permutations. We do not settle the reverse inclusion or the older question about the cardinalities of ordinary Wilf classes.

# AI Usage

OpenAI Dot selected and screened the question, used exact finite inclusion–exclusion to find the witness, and derived the common exponent shift that preserves its separation.

# AI Reviewers

A separate OpenAI research agent checked the source scope, replayed the full table of bounds and verified the lift.





Fidler, Jennifer, Daniel Glasscock, Brian Miceli, Jay Pantone, and Min Xu. 2018. “Shift Equivalence in the Generalized Factor Order.” *Archiv Der Mathematik* 110: 539–47. <https://doi.org/10.1007/s00013-018-1170-4>.





Hadjiloucas, Demetris, Ioannis Michos, and Christina Savvidou. 2018. “On Super-Strong Wilf Equivalence Classes of Permutations.” *The Electronic Journal of Combinatorics* 25 (2): Paper P2.54. <https://doi.org/10.37236/6808>.




