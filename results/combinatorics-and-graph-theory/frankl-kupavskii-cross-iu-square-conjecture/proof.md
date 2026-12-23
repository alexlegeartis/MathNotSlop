# The conjecture

Let $t,s\geq1$ and $n\geq t+s$. Two families $\mathcal F,\mathcal G\subseteq2^{[n]}$ are *cross $(t,s)$* when each $F\in\mathcal F$, $G\in\mathcal G$ satisfies $$|F\cap G|\geq t,\qquad |F\cup G|\leq n-s.$$ Write $m(n,t,s)$ for the largest size of $\mathcal F$ when $(\mathcal F,\mathcal F)$ satisfies these inequalities, and $W(n,t,s)$ for the largest product $|\mathcal F||\mathcal G|$ over cross $(t,s)$ pairs. Frankl and Kupavskii (Frankl and Kupavskii 2022, sec. 4, Conjecture 3, Eq. (18)) ask whether $W(n,t,s)\leq m(n,t,s)^2$ for every such triple. The reference is to the January 2022 preprint; we do not assert that this conjecture is retained verbatim in the 2023 journal version (Frankl and Kupavskii 2023).



**Theorem 1**. *Put $d=n-t-s$. If $d=0$, then $m=W=1$. If $d=1$, then $$m=2,\qquad W=\max\{4,t+2,s+2\}.$$ More generally, for each fixed $d$, $$m(n,t,s)=\Theta_d(n^{\lfloor d/2\rfloor}),\qquad
W(n,t,s)=\Theta_d(n^d),$$ uniformly over positive $t,s$ with $n=t+s+d$. Thus $W/m^2=\Theta_d(n)$ for odd $d$ and $\Theta_d(1)$ for even $d$.*



For example, take $(n,t,s)=(6,3,2)$, a four-set $X\subseteq[6]$, $\mathcal G=\{X\}$ and $\mathcal F=\{X\}\cup\binom X3$. Then $|\mathcal F||\mathcal G|=5>4=m^2$. At each fixed odd $d\ge3$, the lower-bound construction below gives counterexamples with both families growing.

# The first two slacks

We may assume the two families are nonempty, so every member has size from $t$ through $t+d$. At $d=0$ an allowed pair consists of two copies of the same $t$-set. At $d=1$ an allowed pair of equal size consists of equal sets, and an allowed pair of different sizes consists of a $t$-set and an immediate superset. Hence a single family has at most two members, attained by a nested pair.

If one cross family is a singleton of size $t$, the other can contain at most that set and all its $s+1$ immediate supersets. If the singleton has size $t+1$, the other can contain at most that set and all its $t+1$ immediate subsets. Both bounds are attained. If each family has at least two members, neither contains two sets of the same size: the opposite family would then have to consist of common immediate supersets or common immediate subsets of those two sets, and there is at most one. Each family thus has a set of each size, and same-size equality forces each to be the very same nested pair. The product is then $4$.

# Fixed slack

Set $a=\lfloor d/2\rfloor$, $b=\lceil d/2\rceil$. Complementing all sets interchanges $t,s$, so for the lower bounds we can assume $t\geq s$. Fix $X\subseteq[n]$ of size $t+d\ge n/2$. Delete at most $a$ points from $X$ for members of the first family, and at most $b$ for members of the second. Across the two families the intersection has size at least $t+d-a-b=t$, and the union lies in $X$ of size $n-s$. Their sizes are $\Theta_d(n^a)$ and $\Theta_d(n^b)$. The first family alone is also $(t,s)$ because $2a\leq d$.

For the upper bounds, the cross conditions imply $|F\mathbin{\triangle}G|\leq d$. We only preserve this weaker condition. For a coordinate $x$, simultaneously in both families replace a set $F$ containing $x$ by $F-\{x\}$ if the latter was absent from its own family; make these decisions from the families before the operation. Each family’s size is unchanged. A cross distance can increase only if one set loses $x$ and the other keeps $x$. In that case the second set could keep $x$ only because its deletion already belonged to its original family, and the new distance equals the old cross distance between that deletion and the first set before its move. Thus all new distances are at most $d$. Repeating whenever a change is possible terminates in two downsets because the total of all member sizes strictly decreases at each nontrivial step.

For any $F,G$ in the resulting cross pair, compare $F$ to $G-F$ in the second downset: this gives $|F\cup G|\leq d$. Let $r,u$ be the maximum ranks of the two downsets. If $r+u\leq d$, counting sets of ranks at most $r$ and $u$ gives a product $O_d(n^d)$. Otherwise choose a fixed $u$-set from the second downset. Every set in the first has at most $d-u$ points outside it, so the first size is $O_d(n^{d-u})$. By symmetry the second size is $O_d(n^{d-r})$. The product is again $O_d(n^d)$.

The same compression on two copies of a single family yields one downset. If its maximum rank $r\leq a$, count directly. If $r>a$, each member has at most $d-r\le a$ points outside a fixed $r$-set in the downset. Either way the size is $O_d(n^a)$. This completes the proof.

# Related work and scope

The earlier Frankl–Tokushige survey (Frankl and Tokushige 2016, sec. 6, Conjecture 6.2) proposes a different cross bound using maxima on separate coordinate blocks, not the square studied here. The separate conjecture for the one-family maximum is not addressed. Ahlswede and Katona (Ahlswede and Katona 1977, Theorem 2.3) give a much broader rearrangement for cross symmetric-difference constraints. No novelty is claimed for passing to such constraints or for coordinate compression. The fixed-slack theorem uses these weaker constraints for the upper orders and constructions satisfying both original constraints for the lower orders. We do not give an exact finite maximum for $d\geq2$.

# AI Usage

OpenAI Dot located the exact 2022 statement, derived the counterexamples, first-slack extremum and fixed-slack bounds, compared the related literature, and prepared the note.

# AI Reviewers

A separate OpenAI Dot review independently checked the primary preprint, first-slack count, coordinate compression and all fixed-slack estimates. No formal proof assistant verification is claimed.





Ahlswede, Rudolf, and Gyula O. H. Katona. 1977. “Contributions to the Geometry of Hamming Spaces.” *Discrete Mathematics* 17 (1): 1–22. <https://doi.org/10.1016/0012-365X(77)90017-6>.





Frankl, Peter, and Andrey Kupavskii. 2022. “Perfect Matchings in down-Sets.” <https://arxiv.org/pdf/2201.03865v1#page=8>.





———. 2023. “Perfect Matchings in down-Sets.” *Discrete Mathematics* 346 (5): 113323. <https://doi.org/10.1016/j.disc.2023.113323>.





Frankl, Peter, and Norihide Tokushige. 2016. “Invitation to Intersection Problems for Finite Sets.” *Journal of Combinatorial Theory, Series A* 144: 157–211. <https://real.mtak.hu/44164/1/jcta50_survey_u.pdf>.




