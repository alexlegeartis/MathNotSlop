# The questions

Let $K\subset\mathbb R^n$ be a convex body with centroid at zero. Its inertia ellipsoid $E_K$ has support function determined by $$h_{E_K}(u)^2=\frac{1}{|K|}\int_K\langle x,u\rangle^2\,dx.$$ In his 1998 doctoral thesis [@fradelizi Part III, p. 54, Remark 3], Fradelizi conjectured $$\frac{K-K}{2}\supseteq \sqrt{3}\,E_K. \tag{1}$$ The symmetric case was known from Milman--Pajor [@milmanpajor]. The same bound with the difference body replaced by the larger centrally symmetric hull $\operatorname{conv}(K,-K)$ is proved in the thesis. We establish (1) without symmetry.

There is a stronger related question posed on MathOverflow on 22 August 2016 [@mo]: is the largest variance of a log-concave probability density on $[0,1]$ attained by the uniform density, with variance $1/12$? The question mentions the affirmative result for concave densities [@hongkim], a narrower class. We answer the log-concave question as well.

# Probability inequality

::: theorem
**Theorem 1**. *Let $f$ be a log-concave probability density supported in a bounded interval $[a,b]$, with $L=b-a>0$. Then $$\operatorname{Var}_f X\le \frac{L^2}{12},$$ with equality if and only if $f=1/L$ almost everywhere on $[a,b]$.*
:::

::: proof
*Proof.* For every $\theta\in\mathbb R$ let $$g_\theta(t)=\frac{e^{\theta t}}{\int_a^b e^{\theta s}\,ds},
 \qquad a\le t\le b.$$ The mean of $g_\theta$ is continuous and strictly increasing in $\theta$ (its derivative is the strictly positive variance), with limits $a,b$. Hence there is a unique tilt matching the mean of $f$.

The following comparison is a classical instance of relative log-concavity and convex order [@whitt]; we give the short proof. Write $g=g_\theta$ for the matched tilt. Unless $f=g$ almost everywhere, $\{t:f(t)>g(t)\}$ is an interval, since $\log(f/g)$ is concave on the support of $f$. Its interior endpoints $c<d$ exist: the equal total masses and means imply negative difference of positive mass on both sides, for otherwise the first moment of the differences around a sign-change point could not vanish. For any convex function $\phi$ on $[a,b]$, subtract its secant line $\ell$ between $c,d$. We have $\phi-\ell\le0$ on $[c,d]$ and $\phi-\ell\ge0$ outside. Consequently $$\int_a^b(f-g)\phi=\int_a^b(f-g)(\phi-\ell)\le0.$$ The comparison is strict for strictly convex $\phi$ unless $f=g$ almost everywhere. In particular the matching tilt maximizes variance at each fixed mean.

For $\theta\ne0$, put $x=|\theta|L/2$. Differentiating the logarithm of the normalizing integral twice gives $$\operatorname{Var}_{g_\theta}X
 =\frac{L^2}{4}\left(\frac1{x^2}-\frac1{\sinh^2 x}\right). \tag{2}$$ This is the familiar variance of the exponential tilt of a bounded interval (also parametrized as the continuous Bernoulli distribution in [@loaiza; @lee]). It remains to show the strict upper bound for $x>0$. For $x\ge\sqrt3$ it follows at once from (2). For $0<x<\sqrt3$, use $$\left(\frac{\sinh x}{x}\right)^2
 =\sum_{m\ge0}\frac{2^{2m+1}}{(2m+2)!}x^{2m}
 <\sum_{m\ge0}\left(\frac{x^2}{3}\right)^m
 =\frac{1}{1-x^2/3}.$$ The first two coefficients coincide, and successive coefficient ratios in the first series are $4/((2m+4)(2m+3))\le1/3$, with strict inequality after the first. Inverting gives $$\frac1{x^2}-\frac1{\sinh^2x}<\frac13.$$ Thus only $\theta=0$ attains the value $L^2/12$, and the strict convex-order comparison yields the asserted unique uniform extremizer. ◻
:::

# Geometric consequence and equality

::: theorem
**Theorem 2**. *For every convex body $K$ with centroid zero, (1) holds with the sharp constant $\sqrt3$. For a unit direction $u$ equality of the two support functions holds precisely when $K=B+[0,v]$, up to translation, where $B$ is an $(n-1)$-dimensional convex body in $u^\perp$ and $\langle v,u\rangle\ne0$.*
:::

::: proof
*Proof.* Let $X$ be uniform on $K$, and set $T=\langle X,u\rangle$. Its density is proportional to the $(n-1)$-dimensional volume of the corresponding parallel section. By Brunn--Minkowski the $(n-1)$-st root of this density is concave on its interval of support, so the density is log-concave. For $n=1$ the marginal is directly uniform. The interval length is $$w=h_K(u)+h_K(-u),$$ and its variance is $h_{E_K}(u)^2$ by centering. Hence $$h_{(K-K)/2}(u)=\frac w2\ge \sqrt3\,h_{E_K}(u).$$ This proves (1).

For $n\ge2$, equality in direction $u$ occurs if and only if every interior parallel section has the same volume: the probability equality case gives this almost everywhere, and section volume is continuous at interior levels by Brunn--Minkowski concavity. Translate each section into $u^\perp$. Any two section bodies of the same positive volume have a Minkowski interpolation contained in the intervening section of that volume. Equality in Brunn--Minkowski therefore makes them translates, and containment with equal volume forces the intervening section to be exactly their affine Minkowski interpolation. Relative to a reference section, the translation vector is consequently affine in the section level (for example, take the sectional centroid). Compactness and closure of the interior slices give the two endpoint sections as limits too. This is precisely the stated oblique cylinder; conversely its section volumes are constant. The case $n=1$ is an interval. Such bodies attain $\sqrt3$ and establish sharpness. ◻
:::

#### Scope and prior work.

We use a classical convex-order implication and a known exponential-family variance formula, rather than claiming either as a new general probability theorem. The elementary strict scalar estimate and its geometric application give the stated complete answers.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the exponential-tilt comparison, sharp variance inequality, geometric equality argument, and literature review.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent OpenAI reviewer verified the proof and the MathOverflow question.
