::: slopquestion
Obtain the limiting distributions and the orders of the mean and variance for the 213 and 312 subword counts.
:::

# Statement and Poisson construction

Write $r e^r=n$, $r>0$. Let $X_n,Y_n$ count the respective consecutive subwords in the flattened uniform partition.

::: theorem
**Theorem 1**. *As $n\to\infty$, $$\mathbb E X_n=r^2/2-r+O(1),\quad
 \operatorname{Var}X_n=r^2/2+O(r),\qquad
 \mathbb E Y_n\sim n/r,\quad \operatorname{Var}Y_n\sim n/r^2.$$ Both standardized counts converge in law to $N(0,1)$.*
:::

Use Stam's urn construction [@stam]: draw $M=m$ with probability $m^n/(eB_n m!)$, then assign $n$ labelled balls independently to $m$ boxes and delete empties. A partition with $k$ blocks has conditional probability $(m)_k/m^n$; summing proves uniformity. Realize labels by the first $n$ arrivals of $m$ independent rate-one Poisson processes. Let $\tau_n$ be that stopping time.

Put $m_0=e^r=n/r$ and $G=\{|M-m_0|\le m_0 n^{-1/4}\}$. The complement has superpolynomially small probability: for $a_m=m^n/m!$, the log ratio $n\log(1+1/m)-\log(m+1)$ decreases in $m$, equals $n/m-\log m+O(r^2/n)$ on $[m_0/2,2m_0]$, and the main term has derivative at most $-r/(4m_0)$. Its sign change is within $O(1)$ of $m_0$; over the outer half of the stated window it has magnitude at least $c r n^{-1/4}$, with sign toward the mode. Summing ratios gives suppression $\exp(-c'\sqrt n)$ at the endpoints, with geometric tails beyond. This proves the claim. In what follows condition on $m\in G$, put $T=n/m,\ \eta=n^{-1/4}$, and work uniformly for $t\in[T-\eta,T+\eta]$. Then $t=r+O(rn^{-1/4})$, $me^{-t}=1+O(rn^{-1/4})$.

# The rare pattern 213

At fixed time $t$, order nonempty boxes by their first arrivals $s_1<\cdots<s_K$. Conditional on all first times (including empties), their remaining independent rate-one processes run until $t$. A descent occurs only at a boundary; a 213 triple has older-box maximum $x$, following minimum $s<x$, and a third point $y>x$. If the following box is not singleton, $y$ is its second point (type A). Otherwise $y$ is the next box's minimum if any (type D).

For consecutive minima $v<s$, the type-A indicator has conditional probability $$p_t(s)=\int_s^t e^{-(t-x)}(e^{-(x-s)}-e^{-(t-s)})\,dx
 =(t-s-1+e^{-(t-s)})e^{-(t-s)}.$$ The integrand uses the older maximum density and independent second-point survival. The indicators depend on neighboring pairs of boxes, so conditional on minima their dependency graph is a path. Write $\Lambda=\sum_{i=2}^K p_t(s_i)$. Before sorting, the first times are independent with density $e^{-s}$ on $[0,t]$ and a remaining atom for empty boxes. Including the first nonempty minimum changes the sum by at most one. Consequently $$\begin{aligned}
 \mathbb E\Lambda&=me^{-t}(t^2/2-t+1-e^{-t})+O(1),\\
 \mathbb E\sum p_t(s_i)^2
 &\le me^{-t}\int_0^t (u-1+e^{-u})^2e^{-u}\,du=O(1),\\
 \operatorname{Var}\Lambda&=O(1).
\end{aligned}$$ For two adjacent indicators with minima $v<s<u$, condition also on the middle box's second and last points $Y,Z$. The joint event requires $s<X<Y\le Z$, $u<Z<W$, with $X$ older maximum and $W$ third-box second point. The outer boxes are independent, with probabilities bounded by $e^{-(t-Y)}$ and $e^{-(Z-u)}$, respectively. Their product is at most $e^{-(t-u)}$. Summing expected joint probabilities over neighbors costs at most $me^{-t}t=O(r)$. The total-variance formula therefore yields $\operatorname{Var} A=r^2/2+O(r)$ and $\mathbb E A=r^2/2-r+O(1)$. Indeed the sum of neighboring products is at most $\sum p_i^2$, and disjoint pairs have zero conditional covariance.

The dependency-graph Poisson bound [@agg] with mean $\Lambda$ is at most a universal constant times $$\min(1,1/\Lambda)(\textstyle\sum_i p_i^2+\sum_i p_i p_{i+1}
                   +\sum_i\mathbb E[I_iI_{i+1}\mid(s_j)]).$$ The bracket has expectation $O(r)$, while $\Lambda=r^2/2-r+O_{L^2}(1)$; on $\Lambda\ge r^2/4$ the bound has expectation $O(1/r)$, and the complement has vanishing probability. Thus the conditional Poisson approximation holds in expected total variation. Its random mean differs from $r^2/2-r$ by $O_{L^2}(1)$; the Poisson CLT and coupling by adding an independent Poisson variable transfer the normal limit to $A$.

For type D at minima $v<s<u$, the probability is $$q=e^{-(t-s)}(e^{-(t-u)}-e^{-(t-s)})\le e^{-2(t-u)}.$$ Again conditional dependence is only between adjacent pairs of box processes. The mean sum is bounded by $Z=\sum_i e^{-2(t-s_i)}$, whose first and second moments are $O(1)$ by independence of labelled first times and $\mathbb EZ\le me^{-t}$. The conditional variance is at most $3\sum q$, bounding neighboring covariance by the smaller marginal. Hence $\mathbb ED^2=O(1)$. The complete count $C(t)=A(t)+D(t)$ inherits the mean, variance and CLT above, by Cauchy--Schwarz and Slutsky; $\mathbb EC(t)^2=O(r^4)$.

# Stopping-time transfer

Poisson Chernoff bounds give $\Pr(\tau_n\notin[T-\eta,T+\eta]\mid m)\le2e^{-c\sqrt n/r^2}$. An arrival to a box already containing two or more points can only destroy an outgoing 213 (the new maximum exceeds all existing points), without affecting its first two points. For a singleton box, it can alter an incoming triple; for an empty box, it appears last and can complete a preceding triple. Thus the absolute change of $C$ anywhere in the bracket is bounded by the number $H$ of arrivals to a box with an outgoing 213, to a singleton, or to an empty box. The predictable rate is at most $C(t-)+S(t-)+E(t-)$, with $S,E$ singleton and empty counts. Their fixed-time second moments are $O(r^2)$, $O(1)$ by binomial counts. The rate therefore has first moment $O(r^2)$ and second moment $O(r^4)$. The compensated counting martingale has second moment equal to the expected integrated rate, giving $$\mathbb EH^2=O(\eta r^2+\eta^2 r^4)=o(1).$$ On bracket failure use $C(\tau_n)\le n$, $C(T)\le N(T)$ with $N(T)\sim\operatorname{Pois}(n)$; Cauchy--Schwarz and its fourth moment make the remaining squared difference $o(1)$. Thus $\|C(\tau_n)-C(T)\|_2=o(1)$ uniformly over $G$. The mean transfers with error $o(1)$, variance with $o(r)$, and the CLT transfers as well. Mixing over $G$ preserves the conclusions because the conditional mean varies by $O(1)$; on $G^c$, the bounded count and superpolynomial tail give negligible moments.

# The common pattern 312

Let $U(t)$ count ascending boundaries. At each following minimum $s$ the conditional probability is $e^{-(t-s)}$, and indicators are independent given minima (only the preceding box's process matters). The conditional mean sum is dominated by $\sum_i e^{-(t-s_i)}$, with mean $O(r)$ and variance $O(r)$; hence $\mathbb EU(t)^2=O(r^2)$. Arrivals to existing boxes can only destroy ascending boundaries; previously empty boxes can create at most one each. On the bracket, $U(\tau_n)\le U(T-\eta)+E(T-\eta)$; the same tail bounds give $\|U(\tau_n)\|_2=O(r)$ unconditionally.

With $K_n$ the number of blocks and $J_n$ the indicator of a terminal descent, the exact identity $$X_n+Y_n=K_n-1-U(\tau_n)-J_n$$ holds: descents are precisely nonascending boundaries and never consecutive; each nonterminal descent begins either pattern. Therefore $\|Y_n-K_n\|_2=O(r^2)$. Harper's theorem [@harper] gives a normal limit for $K_n$, mean asymptotic to $n/r$, variance asymptotic to $n/r^2$. The $L^2$ error is negligible compared with both the mean and standard deviation. This proves the second CLT and both moment asymptotics.

# Related work and scope {#related-work-and-scope .unnumbered}

The earlier paper [@msw] proves normal limits for other patterns and explicitly leaves these two open. The follow-up [@ms2022] treats other flattening statistics and avoidance but not these distributions. The classical urn, block-count and Poisson approximation results are credited. We do not infer relative asymptotics of the zero-count probabilities, which is a separate avoidance question.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the conditional adjacent-minimum analysis, covariance bounds, singleton treatment and squared-error stopping transfer, and drafted the proof. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked the source question, conditional probabilities, moment estimates, stopping transfer and block-count comparison.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
