::: slopquestion
Are all mixed totient constants dense in the interval between $3/\pi^2$ and the constant obtained by taking all prime parameters equal to one?
:::

By Eq. (103) in [@ls] the constants have the form $$a_{\mathbf k}=\frac12\prod_p F_p(k_p),\quad
F_p(k)=\prod_{j\ge0}\left[1-\left(\frac{q^k-1}{q^{k+1}-1}\right)^2\right],
\quad q=p^{(k+1)^j},$$ where each parameter can independently be a positive integer or $\infty$, with $F_p(\infty)=1-p^{-2}$. Put $A=\tfrac12\prod_p F_p(1)$.

::: theorem
**Theorem 1**. *Every $a_{\mathbf k}$ lies between $3/\pi^2$ and $A$, but none lie in the nonempty interval $\left(0.9963A,0.9966A\right)$, strictly between these endpoints.*
:::

# Extremal local factors

Let $E,E'$ be independent geometric variables with $\Pr(E=e)=(1-p^{-1})p^{-e}$. Their base-$(k+1)$ digits are independent: the expansion weight is $\prod_j p^{-b^j d_j}$, and the normalizing product $\prod_j(1+q^{-1}+\cdots+q^{-k})=1/(1-p^{-1})$ telescopes. Each digit is positive with probability $(q^k-1)/(q^{k+1}-1)$. Thus $F_p(k)$ is the probability that the digit supports have empty intersection. It includes the event that at least one of $E,E'$ is zero, so $F_p(k)\ge1-p^{-2}$. For $k\ge2$, the first factor bounds the product by $$U_p=1-\left(\frac{p+1}{p^2+p+1}\right)^2,$$ since $(p^k-1)/(p^{k+1}-1)$ increases with $k$; the limit case also obeys the bound. On the other hand $$F_p(1)\ge L_p=\left(1-\frac1{(p+1)^2}\right)\left(1-\frac1{p^4-1}\right),$$ using $\prod(1-x_j)\ge1-\sum x_j$ and summing the geometric majorant $\sum_{j\ge1}p^{-2\cdot2^j}\le1/(p^4-1)$. Multiplying $L_p-U_p$ by its positive denominator $(p+1)^2(p^4-1)(p^2+p+1)^2$ gives, with $t=p-2\ge0$, $$p(44+348t+540t^2+377t^3+138t^4+26t^5+2t^6)>0.$$ Therefore $F_p(\infty)\le F_p(k)\le F_p(1)$, strictly at the upper end for $k>1$. The positive product converges by comparison with $\prod_p(1-p^{-2})=6/\pi^2$.

# A uniform gap

If any of $p=2,3,5,7$ has $k_p>1$, all other ratios to $F_p(1)$ are at most one, while the exceptional ratio is at most $U_p/L_p$. For these four primes the respective bounds are $$\frac{675}{686},\quad\frac{13056}{13351},\quad
\frac{4155840}{4190921},\quad\frac{23296000}{23383053},$$ each less than $9963/10000$ by cross multiplication. Therefore $a_{\mathbf k}/A<9963/10000$. If all four parameters equal one, then $$\frac{a_{\mathbf k}}A\ge\prod_{p>7}\frac{1-p^{-2}}{1-(p+1)^{-2}}=\prod_{p>7}(1-\ell_p),
\qquad \ell_p=\frac{2p+1}{p^3(p+2)}<\frac2{p^3}.$$ For $11\le p\le97$, the integer bounds $\lceil10^6\ell_p\rceil$ sum to $3272$ (in prime order): $$\begin{array}{rrrrrrr}
1330&820&375&271&155&79&65\\
38&29&25&19&14&10&9\\
7&6&6&4&4&3&3
\end{array}$$ For the remaining primes, $\sum_{p\ge101}2/p^3<\int_{100}^\infty 2t^{-3}\,dt=10^{-4}$. Hence the product exceeds $1-3372/10^6>9966/10000$. This gives the claimed gap. Finally $A\ge(3/\pi^2)L_2/(1-1/4)>1.1(3/\pi^2)$, proving that it lies strictly inside the proposed interval.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the digit-support interpretation, uniform local factor bounds and explicit rational gap. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked the source Euler product, independence, local polynomial sign and tail bounds.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
