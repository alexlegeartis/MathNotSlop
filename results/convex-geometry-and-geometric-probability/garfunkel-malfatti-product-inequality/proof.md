The Malfatti circles in a nondegenerate triangle $A_1A_2A_3$ are mutually tangent circles, each tangent to the two incident sides at the corresponding vertex. Write $C_i,r_i$ for their centers and radii.

> Paraphrase of Problem 1077: prove $$\prod_{i=1}^{3}|A_i C_i|\geq \frac{(r_1+r_2+r_3)^3-3r_1r_2r_3}{3},$$ and determine when equality holds.
>
> [Primary source](https://cms.math.ca/wp-content/uploads/crux-pdfs/Crux_v11n08_Oct.pdf#page=16) (Garfunkel, 1985, p. 249).

# The inequality and its stability

Put $\alpha_i=\angle A_i/2$, so $\sum_i\alpha_i=\pi/2$. Let $s=\sum_i r_i$, $p=\prod_i r_i$, $q=\prod_i\sin\alpha_i$, and $V=\sum_i(\alpha_i-\pi/6)^2$.

::: theorem
**Theorem 1**. *For every nondegenerate triangle, $$\frac{3p(1+1/q)}{s^3}\geq \exp(5V/36).$$ In particular Garfunkel's inequality holds, with equality if and only if the triangle is equilateral.*
:::

::: proof
*Proof.* The angle-bisector relation gives $|A_iC_i|=r_i/\sin\alpha_i$. The classical quarter-angle formula (Stevanović 2003, Eq. (3)), also stated in (Guo 2023, Lemma 6), is $$t_i=\tan(\alpha_i/2),\qquad r_i=\frac{K}{(1+t_i)^2},$$ where $K>0$ is common to the three circles. The derivative of $g(a)=-2\log(1+\tan(a/2))$ is $-(1+t^2)/(1+t)$ with $t=\tan(a/2)\in(0,1)$, hence $|g'|\leq 1$. Consequently $$|\log r_i-\log r_j|\leq |\alpha_i-\alpha_j|.$$ For $F(a)=-\sum_i\log\sin a_i$ on the positive simplex $\sum_i a_i=\pi/2$, observe $\sum_i\sin^2a_i\leq1$: the identity $\sin^2(x+y)-\sin^2x-\sin^2y=2\sin x\sin y\cos(x+y)$ proves it by two applications. If $\sum_i v_i=0$, weighted Cauchy--Schwarz yields $$v^\top D^2F(a)v=\sum_i\frac{v_i^2}{\sin^2a_i}
 \geq \Big(\sum_i|v_i|\Big)^2\geq 2\sum_i v_i^2.$$ Indeed the sums of positive and negative magnitudes agree, and each sum of squares is at most the square of that common sum. At $a^*=(\pi/6,\pi/6,\pi/6)$ the directional derivative of $F$ along the simplex vanishes. Taylor's integral formula gives $D=-\log(8q)=F(\alpha)-F(a^*)\geq V$.

Set $x_i=\log r_i-\frac13\sum_j\log r_j$ and $\psi(t)=\log(\sum_i e^{t x_i}/3)$. Then $\psi(0)=\psi'(0)=0$ and $\psi''(t)$ is the variance of the three $x_i$ under weights proportional to $e^{tx_i}$. It is at most $\operatorname{range}(x)^2/4$, by evaluating the second moment around the midpoint of the extreme values. Integration, the Lipschitz bound, and $\operatorname{range}(\alpha)^2\leq2V$ give $$\log\frac{s^3}{27p}=3\psi(1)\leq \frac{3}{8}\operatorname{range}(\alpha)^2\leq\frac34 V.$$ Finally weighted arithmetic--geometric mean gives $$\frac{1+1/q}{9}=\frac{1+8e^D}{9}\geq e^{8D/9}\geq e^{8V/9}.$$ Dividing by $s^3/(27p)$ proves the theorem. Since $p/q$ is the product of vertex--center distances, it follows that $$\frac{p}{q}-\frac{s^3-3p}{3}\geq\frac{s^3}{3}(e^{5V/36}-1).$$ For unequal angles the right side is strictly positive; in the equilateral case $r_i=r$, $q=1/8$, and both sides of the original inequality are $8r^3$. ◻
:::

# Related Work

The problem remained listed without a solution in the 1987 reprint and in a 2012 historical compilation ("Problems 1077--1080" 1987; "[Unsolved problems]{.nocase}" 2012). The radius formula is classical, not a result of this note; Stevanović (Stevanović 2003, Eq. (3)) and Guo (Guo 2023, Lemma 6) give it explicitly. Guo studies iteration of the triangle-center construction rather than the distance product. The log-sine convexity and log-sum-exp argument above addresses the exact problem and supplies a stability bound. Targeted searches of the recent literature, Left to Solve and other AI-assisted mathematics catalogues through 27 December 2026 found related Malfatti packing and perimeter questions but no exact prior for Problem 1077. This is not a proof of priority.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the argument and prepared the note. No human peer review or Lean formalization is claimed.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot mathematical and source review checked the exact question, the quarter-angle formula, inequalities, equality and stability, and the checked literature.

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-garfunkel .csl-entry}
Garfunkel, Jack. 1985. “Problem 1077.” *Crux Mathematicorum* 11(8): 249. <https://cms.math.ca/wp-content/uploads/crux-pdfs/Crux_v11n08_Oct.pdf>.
:::

::: {#ref-guo .csl-entry}
Guo, Ren. 2023. "[A Sequence of Malfatti Circles]{.nocase}." *Journal of Geometry and Graphics* 27: 181--85. <https://www.heldermann-verlag.de/jgg/jgg27/j27h2guo0.pdf>.
:::

::: {#ref-crux87 .csl-entry}
"Problems 1077--1080." 1987. *Crux Mathematicorum* 13 (3): 93. <https://cms.math.ca/wp-content/uploads/crux-pdfs/Crux_v13n03_Mar.pdf>.
:::

::: {#ref-stevanovic .csl-entry}
Stevanović, M. R. 2003. "[Triangle centers associated with the Malfatti circles]{.nocase}." *Forum Geometricorum* 3: 83--93.
:::

::: {#ref-crux12 .csl-entry}
"[Unsolved problems]{.nocase}." 2012. *Crux Mathematicorum* 38 (4): 144. <https://cms.math.ca/wp-content/uploads/crux-pdfs/CRUXv38n4.pdf>.
:::
:::
