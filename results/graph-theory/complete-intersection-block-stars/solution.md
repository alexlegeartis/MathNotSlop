## Abstract

The classical complete intersection theorem identifies a list of canonical competitors to a star in the uniform intersection problem. We show that, at the same sharp threshold, none of these competitors can beat the average star centered inside its defining block in an arbitrary hereditary family. The proof compares each block-trace level with its counterpart in a full simplex. A pointwise version also gives the Hilton–Milner-type comparison and together with exact projected certificates covers every intersecting trace pattern on at most six vertices. The unrestricted hereditary conjecture remains open.

## Result and status

For a finite hereditary family $\mathcal H$, let $\mu$ be the minimum size of a maximal member, and write $\mathcal H^{(r)}$ for its $r$-element members. For $1\le t\le r$, $0\le i\le r-t$, and a fixed set $U$ of size $t+2i$, put
$$
\mathcal A_i(U)=\{F\in\mathcal H^{(r)}:|F\cap U|\ge t+i\},
\qquad
\mathcal H^{(r)}(T)=\{F\in\mathcal H^{(r)}:T\subset F\}.
$$
The family $\mathcal A_i(U)$ is $t$-intersecting. If $\mu\ge (t+1)(r-t+1)$, then
$$
|\mathcal A_i(U)|\le
\frac{1}{\binom{t+2i}{t}}
\sum_{T\in\binom Ut}|\mathcal H^{(r)}(T)|.
\tag{1}
$$
If $i>0$, $\mathcal A_i(U)\ne\varnothing$, and $\mu>(t+1)(r-t+1)$, the inequality is strict. The threshold is sharp already for $i=1$ in a simplex. For $t=1$ and $\mathcal H$ the independent sets of a graph, this is the sharp bound for any intersecting family that requires a strict majority of a fixed odd block. The full Holroyd–Talbot and Borg conjectures remain open.

For a union of ranks, the same conclusion holds with the threshold computed at its largest rank, by summing (1) over the ranks. The comparison still averages stars over the same block.

## Proof

Write $m=|U|$, $k=t+i$, and $A_s=|\{F\in\mathcal H^{(r)}:|F\cap U|=s\}|$. Let $B_s=\binom ms\binom{\mu-m}{r-s}$ be the corresponding count in a $\mu$-element simplex, with out-of-range binomial coefficients zero. The threshold ensures $\mu\ge m$ and $B_k>0$.

**Trace comparison.** For $0\le l<s\le \min(m,r)$ with $B_l>0$, we have
$$
\frac{A_l}{B_l}\ge \frac{A_s}{B_s}.
\tag{2}
$$
Indeed, for each $F$ at level $s$, freeze a maximal member $M(F)$ containing it. Delete $s-l$ elements of $F\cap U$ and add $s-l$ elements of $M(F)\setminus(F\cup U)$. There are at least $\mu-r-m+s$ available outside elements. Thus there are at least $\binom sl\binom{\mu-r-m+s}{s-l}$ distinct outputs at level $l$. A fixed output has at most $\binom{m-l}{s-l}\binom{r-l}{s-l}$ inputs: restore the deleted block elements and remove the added outside ones. Double-counting and simplifying the binomial ratios gives (2).

**Comparison with the simplex.** Set
$$
g(s)=\frac{\binom{s}{t}}{\binom{m}{t}}-\mathbf1_{s\ge k},\qquad \beta=A_k/B_k.
$$
The difference between the right and left sides of (1) is $\sum_s g(s)A_s$. Below $k$ the sign of $g$ is nonnegative, so (2) gives $g(s)A_s\ge \beta g(s)B_s$; if $B_s=0$ there this holds without (2). At and above $k$ the sign is nonpositive and (2) gives the same comparison in the other direction for the counts. Every feasible level above $k$ has $B_s>0$. Hence
$$
\sum_s g(s)A_s\ge\beta\sum_s g(s)B_s\ge0.
$$
The last step is the uniform $t$-intersection theorem at the star threshold [1]: $\sum g(s)B_s$ compares a star with the complete-intersection competitor in a simplex of size $\mu$. If the block family is nonempty, (2) gives $\beta>0$. Above the threshold every maximum uniform $t$-intersecting family is a $t$-star [1]. For $i>0$ the simplex block family has empty total intersection, so $\sum g(s)B_s>0$.

For sharpness with $r>t$ and $i=1$, a simplex on $n=(t+1)(r-t+1)-1$ points has block-minus-star difference
$$
t\binom{n-t-2}{r-t-1}-\binom{n-t-2}{r-t}>0.
$$
The ratio of the second binomial to the first (without $t$) is $(n-r-1)/(r-t)<t$.

## Hilton–Milner-type families

The same method also covers a family that is not determined by trace size. Let $x\notin V$, with $2\le k=|V|\le r$, and consider
$$
\mathcal M(x,V)=\{F\in\mathcal H^{(r)}:x\in F,\ F\cap V\ne\varnothing\}
\;\cup\;\{F\in\mathcal H^{(r)}:V\subseteq F\}.
$$
At $\mu\ge2r$, a fixed convex combination of the star at $x$ and the average star over $V$ dominates $\mathcal M(x,V)$. The coefficients depend only on $\mu,r,k$. In particular this covers **every intersecting family generated on at most four vertices**, as well as the usual Hilton–Milner pattern on $r+1$ vertices. Above $\mu=2r$ the domination is strict when some member contains $V$ without $x$.

To see this, put $U=V\cup\{x\}$ and $C_j=\binom{\mu-|U|}{r-j}$. For an exact trace $S\subseteq U$, let $w(S)$ count its occurrences. If $T\subseteq S$ and $C_{|T|}>0$, the same replace-with-outside argument gives
$$
\frac{w(T)}{C_{|T|}}\ge\frac{w(S)}{C_{|S|}}.
$$
Indeed, because the core deletion is fixed, only the two outside binomial factors remain in the double count. Write $a_j$ for the average $w(S)$ over $j$-subsets of $V$, and $b_j$ for the average $w(S\cup\{x\})$ over the same subsets. Then $a_j\ge a_k C_j/C_k$ for $1\le j<k$, and $b_j\le b_0 C_{j+1}/C_1$.

The star at $x$ minus $|\mathcal M(x,V)|$ is $b_0-a_k$. The average $V$-star minus the same size is
$$
\sum_{j=1}^{k-1}\binom{k-1}{j-1}a_j-\sum_{j=1}^{k-1}\binom{k-1}{j}b_j.
$$
Set $K=\sum_{j=1}^{k-1}\binom{k-1}{j}C_{j+1}/C_1$. For $1\le j\le k$, the ratio $C_j/C_{k+1-j}$ is nonincreasing in $j$: its successive quotient is
$$
\frac{(r-j)(r-k+j)}{(r-j+\mu-2r)(r-k+j+\mu-2r)}.
$$
Thus $C_j/C_k\ge C_{k+1-j}/C_1$, strictly for $j<k$ when $\mu>2r$. Reindexing the first sum shows the average $V$-star has excess at least $K(a_k-b_0)$. Weighting the star at $x$ by $K/(K+1)$ and the average $V$-star by $1/(K+1)$ proves the result, including strictness.

For the four-vertex conclusion extend any intersecting trace pattern to a maximal upward-closed intersecting pattern on four vertices. Such a pattern contains exactly one of every pair of complementary traces. A singleton forces a star. With no singleton, the two-element traces select one edge from each of the three complementary pairs. Those three edges form either a triangle or a star, since they are pairwise intersecting. The triangle gives the three-vertex majority pattern, and the star generates precisely $\mathcal M(x,V)$ with $|V|=3$ once the remaining complementary decisions are included. For $r<|V|$, the exceptional trace has no occurrences, so the central star already suffices.

## All intersecting patterns on five vertices

Suppose \(\mu\ge 2r\), and the intersection of every pair of members of a family in \(\mathcal H^{(r)}\) contains an element of the same fixed core \(U\), \(|U|\le 5\). Then the family is no larger than a largest star of \(\mathcal H^{(r)}\). This is a restriction on where the intersection occurs, not a claim about all intersecting families.

For the new case label the five core vertices \(1,\dots,5\). Extend the trace rule to a maximal intersecting up-set. It chooses exactly one of each complementary pair: if a nonempty \(S\) cannot be added, some chosen set is disjoint from \(S\), so the up-set contains \(U\setminus S\). If a singleton is chosen, this is a star. Otherwise the two-element traces form a pairwise-intersecting edge set. They form a triangle or a star with at most four edges. The edge set determines the rule since every triple is complementary to an edge. The triangle, the three- and four-edge stars, and the case of no edges are the earlier majority or Hilton–Milner patterns. The only two cases to check have one and two edges.

**One edge, \(12\).** The rule comprises all sets containing \(12\), plus those meeting \(12\) in exactly one element and containing at least two of \(3,4,5\). The average of stars 1 and 2 already counts the first part with weight one. On a slice with one of 1 and 2 present and the other absent, remove the included vertex. This is a hereditary family with minimum facet size at least \(\mu-2\): extend a chosen member (with the included vertex restored), then delete the two fixed vertices. Put \(r'=r-1\), \(\mu'=\mu-2\). Pair ranks \(j\ge2\) and \(3-j\). Their binomial reference counts are equal at \(\mu'=2r'\), and their ratio in favour of the smaller rank increases with \(\mu'\). By (2), the normalized count is nonincreasing in rank, so each lower rank contains at least as many sets as the paired higher rank. Thus at most half the members of either slice meet the requirement. For \(r'\le 1\) the requirement is impossible, and for \(r'=2\) only the comparison between ranks 1 and 2 is needed. The average of stars 1 and 2 suffices.

**Two edges, \(12,13\).** The minimal traces are \(12,13,234,235,145\). For \(r\le2\) the rule is contained in star 1. For \(r\ge3\) let \(w_K(S)\) be the exact trace count on subcore \(K\subseteq U\). If \(S\) is extended by one element to \(T\), and both levels exist at \(\mu=2r\), put

$$
L_{K,S,T}=(r-|K|+|S|+1)w_K(T)-(r-|S|)w_K(S).
$$

This is nonpositive by pointwise trace comparison: the true ratio at \(\mu\ge2r\) can only decrease from its value at \(2r\). The following certificate equals three times the rule's size minus the sum of stars 1, 2 and 3:

$$
\begin{aligned}
 &\frac{r-3}{2(r-1)(2r-3)}(L_{123,1,12}+L_{124,2,24})\\
 &+\frac3{2(2r-3)}(L_{123,2,12}+L_{1235,1,15})
   +\frac1{r-1}L_{123,3,13}\\
 &+\frac{r}{2(r-2)(2r-3)}L_{1234,23,234}
   +\frac{r-3}{(r-2)(2r-3)}L_{1234,24,234}\\
 &+\frac3{2(r-2)}(L_{12345,23,235}+L_{12345,15,145}).
\end{aligned}
$$

To check the identity, replace \(w_K(S)\) by \(\sum_{V\subseteq U:V\cap K=S}w_U(V)\). The coefficient of \(w_U(V)\) is \(3\) times the indicator that \(V\) contains one of the five minimal traces, minus \(|V\cap\{1,2,3\}|\). All multipliers are nonnegative for \(r\ge3\). Thus the average of these three stars dominates the rule. This completes the five-vertex case.

## Six core vertices at the same threshold

The conclusion extends to a fixed core of at most six vertices at \(\mu\ge2r\).
The extension is computer-assisted, using exact certificates uniform in the rank,
not a test of finitely many ranks.

Label a six-vertex core by \(U=\{1,\ldots,6\}\). For every subcore \(K\)
and \(S\subset T\subseteq K\) with \(|T|=|S|+1\), write \(w_K(S)\) for
the number of sets with exact trace \(S\) on \(K\). When both levels have
positive simplex reference counts at \(\mu=2r\), the same replacement
double count as in the five-core proof gives

$$
  (r-|K|+|S|+1)w_K(T)-(r-|S|)w_K(S)\le0 .
\tag{3}
$$

For \(\mu\) larger, the available number of replacements only increases.
The inequality holds even if some exact counts are zero.

A maximal intersecting up-set \(\mathcal A\) contains exactly one set from
each complementary pair. One way to enumerate it is to branch on an
undecided pair, force the up-closure of the chosen set in, and force all
sets disjoint from it out. Reject branches where these requirements clash.
This gives 2,646 patterns and 30 orbits under the permutation group on \(U\).
A second enumeration gives the same orbits by choosing the pairwise-intersecting
set of two-element traces and then choosing the complementary triples that
those edges do not force.

For each orbit, the [certificate file](certificates-six-core.json) expresses
the indicator of \(\mathcal A\) as a convex combination of the six star
indicators, plus nonnegative multiples of (3) and minus nonnegative exact
trace weights. To check the identity, expand all projected counts via
\(w_K(S)=\sum_{V\cap K=S}w_U(V)\), and compare all feasible coefficients:
one column per \(V\subseteq U\) with \(|V|\le r\). For \(r=3,4,5\) the
coefficients are nonnegative rational numbers. For \(r\ge6\) they are
rational functions: the replay certifies denominator positivity and
numerator nonnegativity on the entire real interval \([6,\infty)\), by
nonnegative shifted coefficients or exact Sturm root counts. The same
certificates therefore work for every integer \(r\ge6\).
The weighted-star comparison follows by (3). For \(r\le2\), a nontrivial
intersecting family is either contained in a star or is the three-edge
triangle, which was covered by the earlier three-core argument.

The [replay](verify-six-core.py) uses no floating-point optimization.
It independently enumerates the orbits and checks the coefficient identities
and signs for three fixed ranks and the whole remaining rank range.
The two-point-cover theorem and hereditary triple result in Peng and Wu [4]
relate to some of these cases; neither is an input to the certificates.
The unrestricted conjecture is not proved.

## AI Usage

OpenAI Dot developed the trace comparison and the heredity transfer and checked the finite examples as part of OpenSmallProblems.

## References

1. R. Ahlswede and L. H. Khachatrian, *The complete intersection theorem for systems of finite sets*, European Journal of Combinatorics **18** (1997), 125–136. [DOI](https://doi.org/10.1006/eujc.1995.0109).
2. P. Borg, *Extremal t-intersecting sub-families of hereditary families*, Journal of the London Mathematical Society **79** (2009), 167–185. [DOI](https://doi.org/10.1112/jlms/jdn062).
3. F. Holroyd and J. Talbot, *Graphs with the Erdős–Ko–Rado property*, Discrete Mathematics **293** (2005), 165–176. [arXiv](https://arxiv.org/abs/math/0307073).
4. Q. Peng and P. Wu, *Exterior-rank sampling, cross-intersecting hereditary families, and the Holroyd–Talbot conjecture*, 2026 preprint. [Author manuscript and abstract](https://aixiv.online/abs/2612.03338).
