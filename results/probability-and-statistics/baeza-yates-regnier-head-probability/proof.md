# Sharp large-alphabet asymptotics of random-pattern head probability (1992)

## The historical question

After Theorem 4.4, (Baeza-Yates and Régnier 1992, 27) conjecture

> *"When $c\to\infty$, then $Ph(c)\to 1/c$."*
>
> [Original question, 1992](https://www.mobt3ath.com/uplode/book/book-97076.pdf?ver=accessable#page=9)

The literal vanishing difference follows from their bounds $1/c\le Ph(c)\le2/(c+1)$; the substantive interpretation is $Ph(c)\sim1/c$. They also suggest a central limit theorem. Their Theorem 3.2 identifies the conditional head frequency with the reciprocal of the expected shift for a fixed pattern.

## Exact representation

For iid uniform letters on $c$ symbols, read the infinite pattern prefix backward. Let $D_a\ge1$ be the first position of symbol $a$. For pattern length $M\ge1$, the conditional mean shift and average head frequency are $$U_{c,M}=c^{-1}\sum_a\min(D_a,M),\qquad H_{c,M}=\mathbb E U_{c,M}^{-1}.$$ Since $U_{c,M}\ge1$, dominated convergence gives $Ph(c)=\mathbb E U_c^{-1}$ with $U_c=c^{-1}\sum_a D_a$. After the first symbol, the waiting times for a new symbol while $j$ symbols are unseen are independent $G_j\sim\mathrm{Geom}(j/c)$ on positive integers. Summing discovery times counts each waiting time $j$ times, hence $$U_c=1+\sum_{j=1}^{c-1}Y_j,\qquad Y_j=(j/c)G_j.$$ This recovers the original exact sum, with $\mathbb E U_c=c$, $\mathrm{Var}(U_c)=(c-1)/2$, and $U_c\ge(c+1)/2$ because first positions are distinct.

## Expansion and fluctuations

Let $W=U_c-c$, $p=j/c,\ q=1-p$. The uniform tail $\Pr(p G_j>u)\le e^{1-u}$ implies uniform bounds on each fixed-order moment and cumulant. For $r\ge2$, $$\kappa_r(Y_j)=p^r\sum_{h\ge1}h^{r-1}q^h.$$ Summing the geometric expressions for the second, third, fourth cumulants gives $$\kappa_2(W)=(c-1)/2,\quad
 \kappa_3(W)=5c/6-1+1/(6c),\quad
 \kappa_4(W)=25c/12+O(1).$$ Every higher fixed cumulant is $O(c)$. The centered moment-cumulant identities (only partitions with blocks of size at least two survive) imply $$\begin{aligned}
 \mathbb EW^4&=3c^2/4+7c/12+O(1),\\
 \mathbb EW^5&=25c^2/6+O(c),\\
 \mathbb EW^6&=15c^3/8+O(c^2),\\
 \mathbb EW^7&=O(c^3),\qquad \mathbb EW^8=O(c^4).
 \end{aligned}$$ Use the exact expansion $$\frac1{c+W}=\sum_{j=0}^7\frac{(-1)^j W^j}{c^{j+1}}
             +\frac{W^8}{c^8(c+W)}.$$ The expected remainder is $O(c^{-5})$ since $c+W\ge c/2$. Substitution yields $$\boxed{Ph(c)=c^{-1}+\tfrac12c^{-2}
 -\tfrac7{12}c^{-3}-\tfrac{17}{24}c^{-4}+O(c^{-5}).}$$ The sum of third absolute centered moments of the independent $Y_j$ is $O(c)$, so Berry--Esseen gives normal approximation error $O(c^{-1/2})$ for $W/\sqrt{(c-1)/2}$. Since $c/U_c\to1$ in probability, $c^{3/2}(U_c^{-1}-c^{-1})\Rightarrow N(0,1/2)$.

## Uniform finite-length estimate

Set $V_a=\min(D_a,M)$, $U=U_{c,M}$, $b=\min(M,c)$. By summing tail probabilities, $$\mu=\mathbb E U=c(1-(1-1/c)^M).$$ (This mean shift was already known (Baeza-Yates 1989, Lemma 4.6.3).) For distinct symbols and integers $s,t\ge0$, $$\Pr(D_a>s,D_b>t)=(1-2/c)^{\min(s,t)}
 (1-1/c)^{|s-t|}\le(1-1/c)^{s+t}.$$ Thus the truncated times have pairwise nonpositive covariance and $\mathrm{Var}(U)\le c^{-1}\mathrm{Var}(V_a)\le2b^2/c$. Also $\mu\ge(1-e^{-1})b$. If $M\le c$, distinct first occurrences give $U\ge M-M(M-1)/(2c)\ge M/2$; monotonicity in $M$ gives $U\ge c/2$ for $M\ge c$. The exact identity $$U^{-1}=\mu^{-1}-(U-\mu)\mu^{-2}+(U-\mu)^2/(\mu^2 U)$$ therefore yields $0\le \mu H_{c,M}-1\le4/((1-e^{-1})c)$, uniformly for all lengths. In particular for $M/c\to\lambda>0$, $cH_{c,M}\to(1-e^{-\lambda})^{-1}$; if $M/c\to\infty$ the limit is $1$, and if $M/c\to0$ then $MH_{c,M}\to1$.

## Related work

The head-frequency identity, exact finite sum, and elementary bounds are those of (Baeza-Yates and Régnier 1992). The expected shift alone (Baeza-Yates 1989) is not the average of its reciprocal. The new results are the asymptotic expansion and uniform reciprocal estimate, and the conditional-shift fluctuation law. No empirical runtime or text-comparison claim is made.

## AI Usage {#ai-usage .unnumbered}

An OpenAI Dot research agent developed the mathematical argument and checked the original question and related literature.

## AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot reviewer checked the mathematical proof and its scope, including the coupon-collector decomposition, cumulants, remainder and uniform variance estimate. No human verification or formalization is claimed.

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-by .csl-entry}
Baeza-Yates, Ricardo A. 1989. "[Efficient text searching]{.nocase}." CS-89-17b. University of Waterloo. <https://cs.uwaterloo.ca/research/tr/1989/CS-89-17b.pdf>.
:::

::: {#ref-br .csl-entry}
Baeza-Yates, Ricardo A., and Mireille Régnier. 1992. "[Average running time of the Boyer--Moore--Horspool algorithm]{.nocase}." *Theoretical Computer Science* 92 (1): 19--31. <https://doi.org/10.1016/0304-3975(92)90133-Z>.
:::

::: {#ref-kravatskiy2026slop .csl-entry}
Kravatskiy, Alexey, and Ivan Oseledets. 2026. "SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale." <https://mathnotslop.github.io/overview/>.
:::
:::
