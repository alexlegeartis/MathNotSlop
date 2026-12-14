## Abstract

The classical complete intersection theorem identifies a list of canonical competitors to a star in the uniform intersection problem. We show that, at the same sharp threshold, none of these competitors can beat the average star centered inside its defining block in an arbitrary hereditary family. The proof compares each block-trace level with its counterpart in a full simplex. This rules out these competitors as counterexamples to the hereditary intersection conjecture; it does not show that all extremal families have this form.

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

## AI Usage

OpenAI Dot developed the trace comparison and the heredity transfer and checked the finite examples as part of OpenSmallProblems.

## References

1. R. Ahlswede and L. H. Khachatrian, *The complete intersection theorem for systems of finite sets*, European Journal of Combinatorics **18** (1997), 125–136. [DOI](https://doi.org/10.1006/eujc.1995.0109).
2. P. Borg, *Extremal t-intersecting sub-families of hereditary families*, Journal of the London Mathematical Society **79** (2009), 167–185. [DOI](https://doi.org/10.1112/jlms/jdn062).
3. F. Holroyd and J. Talbot, *Graphs with the Erdős–Ko–Rado property*, Discrete Mathematics **293** (2005), 165–176. [arXiv](https://arxiv.org/abs/math/0307073).
