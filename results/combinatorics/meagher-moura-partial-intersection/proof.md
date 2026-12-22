Two partitions of $[n]$ are *partially $t$-intersecting* if a block of one meets a block of the other in at least $t$ points. Let $U(c,\ell)$ count the partitions of $[c\ell]$ into $\ell$ blocks of size $c$. The *canonical* family consists of partitions for which some block contains a given $t$-set; its size is $\binom{c\ell-t}{c-t}U(c,\ell-1)$.

> Is the largest partially $t$-intersecting family of uniform partitions always the family of partitions having a block that contains a fixed $t$-set, uniquely up to relabeling? *Meagher and Moura (2005), Conjecture 16, p. 11 (Meagher and Moura 2005). Paraphrased.*



**Theorem 1**. *For every $\ell\ge2$ there is a nonvacuous counterexample to the canonical bound, with $t=\ell+2$ and $c=\ell(t-1)$.*





*Proof.* For any ordinary $t$-intersecting family $\mathcal A$ of $c$-sets, take all uniform partitions having a block in $\mathcal A$. This family is partially $t$-intersecting, and each member has exactly one qualifying block, since $t\ge1$ and the blocks are disjoint. Its size is $|\mathcal A|U(c,\ell-1)$. The ordinary $t$-star gives the canonical partition family.

Instead, fix a $(t+2)$-set $S$ and let $\mathcal A$ consist of the $c$-sets containing at least $t+1$ points of $S$. Any two share at least $t$ such points. Writing $n=c\ell$, the size of $\mathcal A$ minus the size of the $t$-star is $$t\binom{n-t-2}{c-t-1}-\binom{n-t-2}{c-t},$$ by Pascal’s identity. This is positive for the stated parameters because $n<(t+1)(c-t+1)$: the difference of the right-hand side and $n$ is $(\ell+1)(2\ell-3)$. Finally, place $t-1$ distinct points in every cell of an $\ell$-by-$\ell$ array. The row partition and column partition have all cross intersections equal to $t-1$ and thus are not partially $t$-intersecting. ◻





**Theorem 2**. *For balanced bipartitions into two blocks of size $c$, suppose $2\le t\le c$ and $3t>2c$. Put $h=\lfloor(c-t)/2\rfloor$. The unique type of maximum family, up to relabeling, consists of bipartitions having a block with at least $t+h$ points of a fixed $(t+2h)$-set. Its size is $$\sum_{j\ge t+h}\binom{t+2h}{j}\binom{2c-t-2h}{c-j}.$$*





*Proof.* Fix a member $\{A_0,A_0^c\}$. Every member has a unique block $A$ meeting $A_0$ in at least $t$ points: complementing both blocks preserves intersection size on $[2c]$, and $2t>c$. For two chosen blocks $A,B$, we have $x=|A\cap B|\ge2t-c>c-t$. The four block intersections have sizes $x,c-x,c-x,x$, so $x\ge t$. Thus the orientation is an injection into the ordinary $t$-intersecting $c$-set problem on $[2c]$. Conversely an ordinary family folds into bipartitions with its size unchanged, since it cannot contain complementary blocks. For $t=c$ the only optimizers are singletons, as required.

For $2\le t<c$, the complete intersection theorem (Ahlswede and Khachatrian 1997, 126) says all ordinary optimizers are isomorphic to a maximum template $\mathcal A_i=\{A:|A\cap S_i|\ge t+i\}$, with $|S_i|=t+2i$, $0\le i\le d=c-t$. For nested $S_i\subset S_{i+1}$, the gains have exactly $t+i-1$ points in $S_i$ and both new points, and the losses exactly $t+i$ points in $S_i$ and neither new point. The ratio of their counts for $0\le i<d$ is $$\frac{\binom{t+2i}{t+i-1}\binom{2c-t-2i-2}{d-i-1}}
{\binom{t+2i}{t+i}\binom{2c-t-2i-2}{d-i}}
=\frac{(t+i)(d-i)}{(i+1)(c-i-1)}.$$ The numerator minus denominator on the right is $(t-1)(d-1-2i)$. Hence the middle index is optimal, with a tie between the adjacent middle indices when $d$ is odd. Complementing each selected block and replacing $S_i$ by $S_i^c$ maps $\mathcal A_i$ to the complementary-index template $\mathcal A_{d-i}$ and does not change the folded family. This proves uniqueness of its type and the formula. ◻



# Related Work

Conjecture 16 of Meagher and Moura (Meagher and Moura 2005, 11) claims that only canonical families attain the maximum, including the claim that the canonical bound holds. Brunk (Brunk 2009, 24) observed that it fails where partial intersection is automatic; the later discussion acknowledges this issue, and Meagher’s revised slide formulation explicitly imposes $c\le\ell(t-1)$ (Meagher, Shirazi, and Stevens 2023, 2), (Meagher, n.d., slide 15). Theorem 1 satisfies this restriction. They do not contradict Kupavskii’s theorem for fixed $c,t$ and sufficiently large $\ell$ (Kupavskii 2026, Thm. 8).

# AI Usage

OpenAI Dot derived the nonvacuous parameter family, the reduction from balanced bipartitions to ordinary intersecting sets, and the middle-index calculation. The ordinary extremal theorem is due to Ahlswede and Khachatrian.

# AI Reviewers

An independent OpenAI reviewer checked the lift, parameter constraints, orientation, binomial calculation and equality case, verified the primary statements, and identified Meagher’s explicit nonvacuous reformulation.





Ahlswede, Rudolf, and Levon H. Khachatrian. 1997. “The Complete Intersection Theorem for Systems of Finite Sets.” *European Journal of Combinatorics* 18: 125–36. <https://doi.org/10.1006/eujc.1995.0092>.





Brunk, Fiona. 2009. “Intersection Problems in Combinatorics.” PhD thesis, University of St Andrews. <https://hdl.handle.net/10023/765>.





Kupavskii, Andrey. 2026. “Erdős–Ko–Rado Type Results for Partitions via Spread Approximations.” *European Journal of Combinatorics*. <https://doi.org/10.1016/j.ejc.2025.104288>.





Meagher, Karen. n.d. “Intersection Theorems for Uniform Partitions.” <https://uregina.ca/~meagherk/Australia.pdf>.





Meagher, Karen, and Lucia Moura. 2005. “Erdős–Ko–Rado Theorems for Uniform Set-Partition Systems.” *Electronic Journal of Combinatorics* 12: R40. <https://doi.org/10.37236/1937>.





Meagher, Karen, Mahsa Shirazi, and Brett Stevens. 2023. “An Extension of the Erdős–Ko–Rado Theorem to Uniform Set Partitions.” *Ars Mathematica Contemporanea* 23: P4.02. <https://amc-journal.eu/index.php/amc/article/download/2698/1975>.




