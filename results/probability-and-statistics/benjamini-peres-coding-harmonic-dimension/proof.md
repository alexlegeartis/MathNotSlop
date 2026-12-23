# Original question

For a compact $K\subset[0,1]$ and an integer $B>1$, the coding tree retains the $B$-adic intervals whose interiors meet $K$, with unit edges from children to parents. The measure $\mu_{K,B}$ is the pushforward to $K$ of the root simple-random-walk harmonic measure on its boundary. We use the dimension of a measure in the original full-measure sense: the infimum of $\dim_{\mathrm H}F$ over Borel $F$ of measure one (Benjamini and Peres 1992, 563).

> “If $\Lambda\subset[0,1]$ is compact, and $\mathrm{H\text{-}dim}(\mu_{\Lambda,b})>0$, does it follow that $\mathrm{H\text{-}dim}(\mu_{\Lambda,b'})>0$ for all $b'>1$?” *Benjamini and Peres, Question 2, [p. 591](https://www.numdam.org/article/AIHPB_1992__28_4_557_0.pdf#page=36) (Benjamini and Peres 1992)*

# Counterexample



**Theorem 1**. *There is a compact $K\subset[0,1]$, with transient coding trees in bases $3$ and $9$, such that $$\dim_{\mathrm H}(\mu_{K,3})=0,\qquad
 \dim_{\mathrm H}(\mu_{K,9})=\frac12.$$*



#### The compact set.

Use the base-$9$ skeleton $S$ of points with digits in $A=\{0,1,3\}$. For a nonempty finite word $w$ on $A$, mark its cell when the fraction of digits in $\{0,1\}$ is less than $\theta=19/30$. In the reserved base-$9$ child $7$ of each marked cell put the same scaled copy of a compact set $D$. In base $9$, the first $100$ digits of $D$ are $4$; among the remaining digits, positions numbered by squares may be $4$ or $5$, and all other digits are $4$. Denote the inserted copies by $D_w$, and put $K=S\cup\bigcup_wD_w$. A sequence in copies of unbounded depth has distance to $S$ tending to zero. This and compactness of the individual pieces give compactness.

The set $D$ has dimension zero: after $j$ digits its cover requires at most $2^{\sqrt j}$ cells of length $9^{-j}$. Its fair splitting law on the square positions nevertheless gives a finite-energy unit flow, since the maximum level mass after $j$ suffix digits is $2^{-\lfloor\sqrt j\rfloor}$, summable in $j$. The same holds in base $3$ by using two triadic levels per base-$9$ level. In either coding the side-copy branch at a marked skeleton vertex therefore has a positive conductance $g_B\le1/100$, fixed for all marked vertices in that base: there are at least $100$ series edges before any split.

The bare skeleton already makes both trees transient, as its equal three-way unit flow has summable squared currents at block levels and the intermediate triadic levels. We use the usual electrical representation of harmonic measure by the minimum-energy unit flow. In particular it has no atoms: a positive atom would force a positive current along an entire infinite ray. Passing from interior cells to closed cells would add only zero-current rays over grid endpoints. This does not change any measure used here.

#### The local probabilities.

A block is one base-$9$ step or two base-$3$ steps. Write $C_B(w)$ for the descendant conductance at the skeleton vertex of the word $w$, excluding its incoming edge, and put $f(x)=x/(1+x)$ for a unit edge followed by continuation conductance $x$. The group $\{0,1\}$ uses ternary pairs $00,01$, while $3$ uses $10$. The reserved digit $7$ uses $21$, so its branch is separate already at the first triadic step.

In base $3$, if all three block continuations have conductance $x$, the combined skeleton conductance is $$F(x)=\frac{2x}{1+3x}+\frac{x}{1+2x}.$$ Indeed the first group shares an edge before splitting into two; the other group uses two edges in series. The bare skeleton has positive conductance $c=(1+\sqrt{13})/6>3/4$, the positive solution of $F(c)=c$. Thus $C_3(w)\ge c$ after adding any side copies. There are at most three initial edges at a block vertex, hence $C_3(w)\le3$. A uniform bound $x$ on the continuations gives $C_3(w)\le F(x)+1/100$ by monotonicity. Applying it with $x=3$ and then $x=2$ gives $C_3(w)<1$. Consequently the branch conductance of the first group is at most $2f(1)/(1+2f(1))=1/2$, and that of the other is at least $c/(1+2c)>3/10$. After normalizing only over the skeleton continuations, the first group’s probability is at most $5/8$.

In base $9$, the regular bare skeleton has conductance $2$; thus $C_9(w)\ge2$. The number-of-branches bound $C_9(w)\le4$ then gives $C_9(w)\le3f(4)+1/100<3$. Each of the three skeleton branches has conductance between $2/3$ and $3/4$. The first group’s normalized probability is at least $16/25$, and each individual digit’s normalized probability is at most $9/25$.

#### The harmonic measure on the skeleton.

Let $P_B$ be the probability on skeleton words that uses these normalized skeleton transition probabilities at each block. This normalization is local, not conditioning on never leaving the skeleton. Denote the actual harmonic probability of taking the side branch at $w$, given the prefix $w$, by $k_B(w)$. It is zero at unmarked words, less than one everywhere, and at least $g_B/B>0$ at marked words, because the total outgoing descendant conductance is at most $B$. For $W_j$ the prefix of length $j$, the restriction of harmonic measure to $S$ is $$\label{survival}
 \mu_{K,B}\big|_S
   = \left[\prod_{j\ge0}(1-k_B(W_j))\right]P_B .$$ For finite survival this follows by multiplying the harmonic splits over the matching blocks: the probability of a specified skeleton transition is its $P_B$-probability times $1-k_B(w)$. For a fixed cylinder, sum over its depth-$n$ refinements and let $n\to\infty$ using dominated convergence. This gives <a href="#survival" data-reference-type="eqref" data-reference="survival">[survival]</a> on cylinders, hence on Borel sets.

For the indicator of a digit in $\{0,1\}$, its conditional mean is at most $5/8$ under $P_3$ and at least $16/25$ under $P_9$. The empirical mean differs from the average of its conditional means by $o(1)$ almost surely, by the bounded martingale-difference strong law. Since $5/8<\theta<16/25$, every sufficiently long $P_3$-prefix is marked almost surely and only finitely many $P_9$-prefixes are. The survival product therefore vanishes under $P_3$ and is strictly positive under $P_9$. The base-$3$ measure is carried by the countable union of the dimension-zero sets $D_w$. In base $9$, the restriction to $S$ is equivalent to $P_9$, which assigns to each level-$n$ cell mass at most $(9/25)^n$. An interval of length at most $9^{-n}$ meets at most two such cells apart from endpoints. Already this gives a positive Frostman exponent and refutes the proposed invariance.

#### Exact dimension in base $9$.

The upper bound $1/2$ holds because $S$ has $3^n$ cells of length $9^{-n}$, and the side sets form a countable union of zero-dimensional sets. Along a $P_9$-typical ray, the digit frequency is eventually at least $\theta+\delta$, where $\delta=(16/25-\theta)/2>0$. At a prefix of length $n$, even with no further digits of the first group, every descendant within $L_n=\lfloor\delta n/2\rfloor$ blocks is then unmarked. On those vertices the recursion is $C_9(w)=\sum_{i\in A}f(C_9(wi))$. Since $f'(x)\le1/9$ for $x\ge2$, the maximum deviation from the bare value $2$ contracts by at least a factor $1/3$ per step toward the root. The continuations at this prefix differ from the bare value by at most $3^{-(L_n-1)}$ once $L_n\ge1$. Thus the next-digit probabilities differ from $1/3$ by $O(3^{-L_n})$. These errors are summable along the ray, so its prefix masses are at most $C(X)3^{-n}$ for a finite constant $C(X)$ depending on the ray.

Restrict $P_9$ to a set of positive mass with $C(X)\le M<\infty$. Distinct level-$n$ skeleton pieces are separated by at least $(5/8)9^{-n}$, since the suffix digits span only $3/8$ of the width after the first differing digit. An interval of length $9^{-n}$ can meet only boundedly many pieces, and any piece meeting this restriction has mass at most $M3^{-n}$. This gives a Frostman bound of exponent $1/2$. Every $\mu_{K,9}$-full set has full $P_9$-mass on $S$, so its dimension is at least $1/2$.

# Related Work

Benjamini and Peres (Benjamini and Peres 1992) establish base invariance of transience. Example 4 has dimension zero in every base; Example 6 gives singular positive-dimensional laws. Our frequency-dependent side branches destroy positive-dimensional mass in only one base. Arcozzi (Arcozzi 2026, sec. 3.3.1) concerns a different singularity problem and Question 1.

# AI Usage

OpenAI Dot developed the grouped-digit skeleton, frequency rule and conductance, survival, and dimension proofs; it checked source scope and drafted the note.

# AI Reviewers

An independent OpenAI reviewer checked the original dimension convention and all construction, conductance, survival, and dimension steps.





Arcozzi, Nicola. 2026. “Dyadic Potential Theory and de Rham Functions.” <https://arxiv.org/html/2607.07344v2>.





Benjamini, Itai, and Yuval Peres. 1992. “Random Walks on a Tree and Capacity in the Interval.” *Annales de l’Institut Henri Poincaré, Probabilités Et Statistiques* 28 (4): 557–92. <https://www.numdam.org/article/AIHPB_1992__28_4_557_0.pdf#page=36>.




