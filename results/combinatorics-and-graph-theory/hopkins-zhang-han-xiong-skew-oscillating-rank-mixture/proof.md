::: slopquestion
How do polynomial rank-weight averages generalize to skew oscillating tableaux, and can their denominators be unbounded?
:::

# An exact trajectory law

Let $U,D$ be the up/down operators on an $r$-differential poset, with $DU-UD=rI$. For endpoints $\mu,\lambda$ of ranks $k_0,k_1$ set $W_l=\langle\lambda,(U+D)^l\mu\rangle$, $W_j=0$ for $j<0$, and assume $W_l>0$. Choose a uniform endpoint-conditioned length-$l$ walk; denote its rank at time $t$ by $R_t$. The length-zero walk is constant.

For a prescribed chronological sign word, normal ordering its operator product corresponds to partially matching positions, with each pair an earlier $+$ and later $-$. Unmatched plus/minus positions have counts $a,b$, and each matching with $q$ pairs contributes $r^qU^aD^b$. Indeed when a new $D$ is read, the identity $DU^a=U^aD+raU^{a-1}$ either leaves it unmatched or pairs it with any one of the unmatched plus positions. Reading a new $U$ adds one unmatched plus. Induction generates every matching once.

Let $d=k_1-k_0$; then $a+b=l-2q$, $a-b=d$. Summing the classical normal-order coefficients, $$W_l=\sum_q\frac{l!r^q}{2^q q!a!b!}K_{a,b},\qquad
 K_{a,b}=\langle\lambda,U^aD^b\mu\rangle.$$ Only nonnegative integral $a,b$ are included. In Young's lattice $K_{a,b}$ sums products of skew tableau counts over common lower diagrams; the walk enumeration is classical [@stanley; @roby].

The rank trajectory has exactly this mixture law: draw $q$ with probability equal to its summand divided by $W_l$, then choose uniformly the partial matching with $q$ pairs and color the remaining positions into $a$ plus and $b$ minus singles. Orient each pair earlier plus, later minus. Adding the signs to $k_0$ gives the full distribution of the ranks, since the normal-order expansion counts precisely the walks associated with each sign word.

# Mean ranks and the denominator obstruction

At time $t$, let $A_t,B_t$ count plus and minus singles in the first $t$ steps, and $C_t$ count paired positions straddling the cut at $t$. Then $R_t=k_0+A_t-B_t+C_t$. Conditional on $q$, the mean contribution of singles is $td/l$; the mean crossing count for $l\ge2$ is $2qt(l-t)/(l(l-1))$. Mark one pair and remove its two positions: the remaining arbitrary configuration has length $l-2$, same endpoints and one less factor $r$. Thus $\mathbb E q=r\binom l2 W_{l-2}/W_l$. Consequently for every $l\ge1$, $$\mathbb ER_t=\frac{(l-t)k_0+tk_1}{l}+rt(l-t)\frac{W_{l-2}}{W_l},$$ and $$\mathbb E\sum_{t=0}^lR_t=(l+1)\left[\frac{k_0+k_1}{2}
       +\frac{r l(l-1)}6\frac{W_{l-2}}{W_l}\right].$$ The usual empty initial shape formulas follow by inserting the classical walk count.

Take equal endpoints in Young's lattice at the staircase $(b,b-1,\dots,1)$, rank $k=b(b+1)/2$, and $l=2$. There are $b$ removable and $b+1$ addable corners, hence $W_2=2b+1$, $W_0=1$. The mean total rank is $3k+1/(2b+1)$, of reduced denominator $2b+1$. These denominators are unbounded. Even at fixed ranks polynomiality fails: equal endpoints $(3)$ and $(2,1)$ of rank three have different averages, since their length-two return counts are three and five.

# All polynomial rank weights

For a falling factorial $(x)_j=x(x-1)\cdots(x-j+1)$, uniform positions in the conditional mixture give $$\mathbb E[(A_t)_i(B_t)_j(C_t)_h\mid q]
 =\frac{(a)_i(b)_j(q)_h 2^h(t)_{i+j+h}(l-t)_h}{(l)_{i+j+2h}}.$$ If $i+j+2h>l$ interpret the expression as zero. Indeed choose ordered $i,j$ respective singles and $h$ distinct pairs; label their endpoints temporarily. All injections into the $l$ positions are uniform. The selected singles and one endpoint of each pair must occur before the cut and each other endpoint after it. Choosing which endpoint of each pair is before the cut gives $2^h$, and the rest of the numerator counts the allowed injections. The factorial moments of $q$ are $$\mathbb E(q)_s=r^s (l)_{2s}2^{-s}\frac{W_{l-2s}}{W_l}
 \quad (0\le 2s\le l).$$ To see this, mark an ordered list of $s$ distinct pairs, choose their distinct positions (divide by $2^s$), delete them, and sum over all remaining configurations of length $l-2s$, restoring $r^s$.

Given a polynomial $P(x,t)$ of rank degree $d_x$, expand $P(k_0+A-B+C,t)$ in the basis $(A)_i(B)_j(C)_h$ by finite differences. Replace each basis term by its conditional expectation above. Since $a=(l-2q+d)/2$, $b=(l-2q-d)/2$, the resulting polynomial in $q$ has degree at most $d_x$. Expand in its falling factorials and substitute the factorial-moment formula. Sum over $t$ to obtain the exact mean $\mathbb E\sum_tP(R_t,t)$. Thus only $W_l,W_{l-2},\ldots,W_{l-2\min(d_x,\lfloor l/2\rfloor)}$ are needed, without intermediate shape enumeration.

# Related work and scope {#related-work-and-scope .unnumbered}

Stanley's normal-order algebra [@stanley] and Roby's skew enumeration [@roby] are credited; the trajectory mixture and explicit factorial reductions extend the rank averages of Hopkins--Zhang [@hz] and Han--Xiong [@hx]. The same-rank examples explain why their ordinary polynomiality cannot persist unchanged. We do not address separate group action, homomesy or strict-shifted tableau questions.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the rank mixture, factorial identities and exact denominator obstruction; small walks were checked against direct enumeration. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked both original questions, matching enumeration, all factorial identities and the obstruction.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
