# Original questions

Let $Z_1,\ldots,Z_n$ be independent observations with law $\mu$ on $\mathbb R^d$, with the coordinatewise partial order. Let $a_n,b_n,c_n$ be the probabilities of a leader, an anti-leader, and both in the same sample, respectively. A property holds if the corresponding sequence has positive lower limit. Răducan, Rădulescu, Rădulescu and Zbăganu pose the following:

> “If $F$ has both the leader and the anti-leader property is it true or not that $F$ has the extremes property?” They also ask for a criterion for the leader property, and pose two conjectures about product laws: adjoining one independent scalar to a finite block with a greatest point should preserve leadership; two infinite-support independent marginals should not have leadership. *[§§3, 5.1 and 6 of Răducan et al.](https://www.mdpi.com/2227-7390/10/10/1623) (Răducan et al. 2022)*

The second conjecture is true for the intended unbounded discrete marginals, as in their Remark 3. For unrestricted infinite supports the endpoint qualification below is necessary.

# A scale-local criterion

Write $p(z)=\mu\{z\}$, $q_+(z)=1-\mu\{w:w\le z\}$, and $q_-(z)=1-\mu\{w:w\ge z\}$. Define $$M_+(t)=\int_{\{q_+(z)\le t\}}\frac{d\mu(z)}{t+p(z)},
 \qquad t>0 .$$



**Theorem 1**. *The leader property holds if and only if $\liminf_{t\downarrow0}M_+(t)>0$. The analogous $M_-$ characterizes the anti-leader property. For an atomless vector law, $M_+(t)=\mu\{q_+\le t\}/t$.*



Let $U$ be an independent uniform random variable on $[0,1]$ and put $T=q_+(Z)+p(Z)U$. Then $$\label{rank}
 a_n=n\mathbb E(1-T)^{n-1}.$$ Indeed, tag one observation at $z$, and give it weight $1/(1+k)$ when it is a leader with $k$ other copies of $z$. The sum of the weights counts the unique leader value exactly once when it exists. To average over the other observations, write $1/(1+k)=\int_0^1 u^k\,du$ and then change $u$ to $1-u$. Equation <a href="#rank" data-reference-type="eqref" data-reference="rank">[rank]</a> follows, including when $p(z)=0$. For $b_n$, use $S=q_-(Z)+p(Z)U$.

Put $H(t)=\Pr(T\le t)$. For $0<t\le1/2$, take $n=\lceil 1/t\rceil$ in <a href="#rank" data-reference-type="eqref" data-reference="rank">[rank]</a>. Since $(1-t)^{n-1}\ge e^{-2}$ and $a_n\le1$, we have $H(t)\le e^2t$. The bound is automatic for $t>1/2$. Moreover, taking $t=1/n$ shows that a positive lower limit of $H(t)/t$ implies the leader property. Conversely choose $C\ge2$ and $n=\lceil C/t\rceil$. The contribution of $T\le t$ in <a href="#rank" data-reference-type="eqref" data-reference="rank">[rank]</a> is at most $(C+1)H(t)/t$. Using $H(s)\le e^2s$ on the dyadic intervals $2^j t<T\le2^{j+1}t$ bounds the remaining contribution by $$2e^2(C+1)\sum_{j\ge0}2^j \exp\bigl(-(C-1)2^j\bigr),$$ which tends to zero as $C\to\infty$. If $a_n$ stays bounded below, fix $C$ so the displayed error is smaller than half that bound, and let $t\downarrow0$. Thus $H(t)/t$ stays bounded below.

Finally $H(t)\le 2tM_+(t)$ and $H(2t)\ge tM_+(t)$. For the first inequality condition on $Z=z$ and bound the probability by $1_{\{q_+(z)\le t\}}\min(1,t/p(z))$; for the second and $q_+(z)\le t$, use the same minimum as a lower bound. For $p=0$ the minimum is interpreted as $1$. The minimum lies between $t/(t+p)$ and $2t/(t+p)$. This proves Theorem <a href="#crit" data-reference-type="ref" data-reference="crit">1</a>. It is a criterion in terms of the input law, not a finite decision algorithm for arbitrary laws.

# Finding both extremes in one sample



**Theorem 2**. *For each fixed $\mu$ there is a $\delta>0$ such that, for $n\ge2$, $$c_n\ \ge\ a_n b_n - \frac{73}{n}-6e^{-n\delta/2}.$$ In particular, the leader and anti-leader properties imply the extremes property.*



In expressions involving both ranks let $x,y$ be independent $\mu$ samples and let $U,V$ be independent uniform variables, also independent of $x,y$. Set $S=q_-(x)+p(x)U$ and $T=q_+(y)+p(y)V$. Apply the reciprocal multiplicity argument now to two tagged indices, one for each extreme. When their values $x\le y$ are distinct, each remaining point must lie in $[x,y]$. Integrating the joint multinomial generating function in $U,V$ gives the contribution $$\label{pair}
 n(n-1)\mathbb E\left[
 1_{\{x\le y,\ x\ne y\}}
 \bigl(\mu[x,y]-p(x)U-p(y)V\bigr)^{n-2}\right]
 \ \le\ c_n .$$ The integrand is zero off the indicated domain. The two atom cells are disjoint there, and the sum of the weights over all tagged pairs is one when both distinct extreme values exist. The case where all observations are equal contributes only to $c_n$ above.

A point mass is immediate. Otherwise, each nonconstant coordinate $j$ has a separator $w_j$ with positive probability strictly on each side. Choose $\delta\le1/4$ strictly below all these positive probabilities. If $S,T\le\delta$, then $x_j<w_j<y_j$ on the nonconstant coordinates: if $x_j\ge w_j$, its lower failure probability $q_-(x)$ is at least $\Pr(Z_j<w_j)>\delta$, and similarly for $y$. Constant coordinates agree almost surely. Thus this restricted domain has $x\le y,\ x\ne y$. Its integrand base in <a href="#pair" data-reference-type="eqref" data-reference="pair">[pair]</a> is at least $1-S-T$ by the union bound. Since $$1-S-T=(1-S)(1-T)
 \left(1-\frac{ST}{(1-S)(1-T)}\right)$$ and the fraction is at most $2ST$, Bernoulli’s inequality yields $$(1-S-T)^{n-2}\ge
 (1-S)^{n-1}(1-T)^{n-1}(1-2nST).$$ If the last bracket is negative this bound is automatic.

Set $m=\lfloor n/2\rfloor$ and use $a_1=b_1=1$. For either rank $\Xi=S,T$, $m\mathbb E(1-\Xi)^{m-1}\le1$. Since $n/m\le3$ and $\max_{s\in[0,1]}s(1-s)^{n-m}\le2/n$, we get $$n\mathbb E[\Xi(1-\Xi)^{n-1}]\le 6/n,\qquad
 n\mathbb E[(1-\Xi)^{n-1};\ \Xi>\delta]
 \le 3e^{-n\delta/2}.$$ Independence of $S,T$ now factors the main term in <a href="#pair" data-reference-type="eqref" data-reference="pair">[pair]</a>. Restricting both ranks costs at most $6e^{-n\delta/2}$, replacing $n(n-1)$ by $n^2$ costs at most $1/n$, and the $2nST$ term costs at most $2n(6/n)^2=72/n$. This proves the theorem. Combining Theorems <a href="#crit" data-reference-type="ref" data-reference="crit">1</a> and <a href="#joint" data-reference-type="ref" data-reference="joint">2</a> characterizes the extremes property as well.

# Independent coordinates



**Theorem 3**. *For independent coordinates, the law has the leader property if and only if at most one coordinate lacks an atom at its essential upper endpoint. For the anti-leader property, replace upper endpoints by lower endpoints.*



If all but at most one coordinate have such an atom, choose the first index maximizing the exceptional coordinate, or any coordinate if none is exceptional. In the other coordinates, the chance that this index attains all the endpoint values is the product of their positive masses, for every $n$. The same selection proves Conjecture 1: the independent finite block has its greatest value at that selected index with its original positive probability, without independence inside the block.

For necessity take two independent coordinates $X,Y$ with no upper-endpoint atoms. Let $K_n$ count indices attaining the $Y$-maximum. We have $\mathbb E K_n/n=\mathbb E[F_Y(Y)^{n-1}]\to0$ by dominated convergence since $F_Y(Y)<1$ almost surely. Choose thresholds $s_m$ with $u_m=\Pr(X>s_m)>0$ tending to zero. For fixed $C>0$, take $n_m=\lceil C/u_m\rceil$. Except with probability at most $e^{-C}$, some $X$-value exceeds $s_m$. A leader must then be a $Y$-maximizer and an $X$-exceedance, and the expected count of these indices is $u_m\mathbb E K_{n_m}\to0$ by independence and $n_m u_m\le C+1$. As $C$ is arbitrary, this gives zero lower limit. Adding coordinates cannot create a leader when this pair has none. Reflection proves the anti-leader conclusion.

Consequently Conjecture 2 holds for infinite supports in $\mathbb N$. If infinite supports can have finite endpoint atoms, take two independent copies with mass $1/2$ at $1$ and masses $2^{-k-1}$ at $1-1/k$ for $k\ge1$. The point $(1,1)$ then appears with probability tending to one. In contrast, for identical unbounded marginals with masses $p_k$ proportional to $2^{-3^k}$, let $n_k=\lfloor p_k^{-5/2}\rfloor$. With probability tending to one no coordinate exceeds $k$, since the tail above $k$ is $O(p_k^3)$; some vector $(k,k)$ also occurs with probability tending to one. The lower limit is zero but the upper limit is one, making the lower-limit convention essential.

# Related work

The original paper (Răducan et al. 2022) gives exact formulas in the discrete and atomless cases and sufficient criteria in special models. Its follow-up (Răducan and Zbăganu 2022), Theorem 1(iii), proves $c\ge ab$ under hypotheses on a smooth quasi-one-dimensional model. Here the joint bound is for arbitrary fixed vector laws and does not require the separate probabilities to converge. Dombry, Ribatet and Stoev (Dombry, Ribatet, and Stoev 2018) study the corresponding one-sided event as sample concurrence, with limits under max-domain-of-attraction assumptions.

# AI Usage

OpenAI Dot developed the tail criterion by randomizing the within-atom rank, derived the paired reciprocal-multiplicity kernel and its fixed-size comparison, and established the independent-coordinate classification.

# AI Reviewers

An independent OpenAI research agent checked the original questions and follow-up scope, the tie-normalized criterion, the joint probability proof and its error bound, and the endpoint-atom classification.





Dombry, Clément, Mathieu Ribatet, and Stilian Stoev. 2018. “Probabilities of Concurrent Extremes.” *Journal of the American Statistical Association* 113 (524): 1565–82. <https://doi.org/10.1080/01621459.2017.1356318>.





Răducan, Anişoara Maria, Constanţa Zoie Rădulescu, Marius Rădulescu, and Gheorghiţă Zbăganu. 2022. “On the Probability of Finding Extremes in a Random Set.” *Mathematics* 10 (10): 1623. <https://doi.org/10.3390/math10101623>.





Răducan, Anişoara Maria, and Gheorghiţă Zbăganu. 2022. “The Leader Property in Quasi Unidimensional Cases.” *Mathematics* 10 (22): 4199. <https://doi.org/10.3390/math10224199>.




