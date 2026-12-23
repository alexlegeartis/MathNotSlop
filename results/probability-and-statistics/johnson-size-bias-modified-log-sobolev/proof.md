# Question and related work

Let $p_j=P(\{j\})$ and let $\lambda=\sum_{j\ge0}jp_j\in(0,\infty)$. Johnson’s *shifted* size bias $P^*$ has mass $(j+1)p_{j+1}/\lambda$ at $j$, not $jp_j/\lambda$. Stochastic domination $P^*\le_{\mathrm{st}}P$ means that the upper tails of $P^*$ do not exceed those of $P$. In a survey posted in 2015 and published in 2017, Johnson (Johnson 2017, sec. 8, Problem 3, p. 15 of the first preprint) asks

> *whether a version of 5.5 holds under a stochastic ordering assumption $P^*\le_{\mathrm{st}}P$.*

Write $D(b\mid a)=b\log(b/a)-b+a$ for $a,b>0$ and $\operatorname{Ent}_P f=\mathbb E_P[f\log f]-(\mathbb E_P f)\log(\mathbb E_P f)$. Theorem 5.5 of (Johnson 2017) asserts, under a positive discrete curvature bound, $$\label{forward}
 \operatorname{Ent}_P f\le C\sum_{j\ge0}p_jD(f_{j+1}\mid f_j).$$ This strengthens a Poincaré inequality, for which stochastic domination *is* sufficient (Daly and Johnson 2013). Other sufficient conditions for symmetric modified log-Sobolev inequalities on the half-line use tail regularity (Polaczyk 2025, Theorem 2.3). We address the stochastic-order question, not the separate mixed-derivative question on a finite interval.



**Theorem 1**. *There is a full-support $P$ on $\{0,1,\ldots\}$ satisfying $P^*\le_{\mathrm{st}}P$ and having every exponential moment, for which no finite $C$ makes <a href="#forward" data-reference-type="eqref" data-reference="forward">[forward]</a> valid. Indeed, there is no such $C$ even if $D(b\mid a)$ is replaced by $J(a,b)=(b-a)\log(b/a)$ and the tests are restricted to bounded, positive, nondecreasing functions with at most two jumps.*





*Proof.* Set $w_0=w_1=1$. At every $n\ge2$ start with $w_{n-1}/(4n)$, but reduce it further at multiples of three: $$w_n=\frac{w_{n-1}}{4n}
 \begin{cases}
  \exp(-\exp(n^2)),&3\mid n,\\
  1,&3\nmid n.
 \end{cases}
 \qquad p_n=\frac{w_n}{\sum_{j\ge0}w_j}.$$ The factorial envelope gives every exponential moment. Also $\lambda\ge1/2$ because $p_0=p_1$ and the remaining mass is at integers at least two. For $h\ge1$ we have $$P^*([h,\infty))=\lambda^{-1}\sum_{j\ge h}(j+1)p_{j+1}
 \le (4\lambda)^{-1}\sum_{j\ge h}p_j\le P([h,\infty)).$$ At $h=0$ both tails are one.

Fix a large multiple $k$ of three. Write $a=p_{k+2}$, $L=\log(1/a)\ge e^{k^2}$, $A=1/a$ and $B=A/L^2>1$. The two steps following the exceptional drop are ordinary steps, so $$p_{k+1}=4(k+2)a,\qquad p_k=16(k+1)(k+2)a,\qquad
 a\le P([k+2,\infty))\le2a .$$ The tail bound follows by summing a geometric majorant. Take $f=1$ through $k$, $f_{k+1}=B$, and $f=A$ from $k+2$ on. Then $\mathbb E f\le3+4(k+2)/L^2\le4$ and $\mathbb E[f\log f]\ge p_{k+2}A\log A=L$. Hence $\operatorname{Ent}_P f\ge L-4\log4$. Only two edges contribute to the symmetric cost: $$\sum_j p_j J(f_j,f_{j+1})
 \le p_k B\log B+p_{k+1} A\log(A/B)
 \le \frac{16(k+1)(k+2)}{L}+8(k+2)\log L .$$ Since $L\ge e^{k^2}$, the ratio of this cost to $\operatorname{Ent}_P f$ tends to zero. Finally $D(b\mid a)\le J(a,b)$ because $J(a,b)=D(b\mid a)+D(a\mid b)$. This proves both failures. ◻



The tail ordering controls the amount of mass above each level. It does not prevent an exceptionally deep drop followed by two ordinary ratios. These two levels let a test function reach the reciprocal of the rare-event probability without paying an edge cost of the same order as its entropy.

# AI Usage

OpenAI Dot constructed the lacunary probability law, found the two-jump tests, compared the two entropy-production forms, and drafted the proof.

# AI Reviewers

A separate OpenAI Dot reasoning pass checked the exact question, upper-tail domination, boundedness of the tests, normalisation and the entropy-to-energy estimates. No human or proof-assistant verification is asserted.





Daly, Fraser, and Oliver Johnson. 2013. “Bounds on the Poincaré Constant Under Negative Dependence.” *Statistics and Probability Letters* 83: 511–18. <https://www.sciencedirect.com/science/article/pii/S0167715212004087>.





Johnson, Oliver. 2017. “Entropy and Thinning of Discrete Random Variables.” In *Convexity and Concentration*, 161:33–53. The IMA Volumes in Mathematics and Its Applications. Springer. <https://doi.org/10.1007/978-1-4939-7005-6_2>.





Polaczyk, Bartłomiej. 2025. “$P$-Log-Sobolev Inequalities on $\mathbb N$.” *Electronic Journal of Probability* 30. <https://doi.org/10.1214/25-EJP1307>.




