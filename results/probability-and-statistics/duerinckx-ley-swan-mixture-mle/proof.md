## Question

Duerinckx, Ley and Swan (Duerinckx, Ley, and Swan 2014) ask in Section 8 of their 2012 manuscript (p. 27 of version 2):

> Do characterization results survive mixtures of distributions?

Their examples include Student and logistic densities as Gaussian scale mixtures. We use global likelihood maximization, as in their definition, rather than score-root selection. Our all-sample-size result removes invertibility of the score and applies to arbitrary regular mixtures in the precise class below.

## Location families

Let $f,g$ denote strictly positive continuous probability densities on $\mathbb R$. For observations $x_1,\dots,x_n$ write $L_f(t)=\sum_i\log f(x_i-t)$.

::: theorem
**Theorem 1**. *Suppose $f\in C_0(\mathbb R)$ and, for every finite sample of every size, $L_f,L_g$ share a global maximizer. Then $g=Cf^c$ for constants $C,c>0$. Conversely, every integrable positive power has exactly the same maximizer sets. The conclusion remains true when the hypothesis holds for almost every sample in each size.*
:::

No tail condition on $g$ other than integrability is needed. Write $\ell=\log f$ and $U_f(b,t)=\int\ell(x-t)\,db(x)$ for a compactly supported probability distribution $b$.

::: lemma
**Lemma 1**. *There exists a smooth compactly supported probability density $a$ for which $U_f(a,\cdot)$ has a unique global maximum at zero with strictly negative second derivative.*
:::

::: proof
*Proof.* Start with any smooth compactly supported density $a_0$. The function $u(t)=U_f(a_0,t)$ is smooth by changing variables in the integral and tends to $-\infty$ at both ends uniformly over its data support. Pick $z$ with $u'(z)\ne0$ and $R$ so that $u(t)<u(0)-2$ for $|t|\ge R$. By compactness choose finitely many shifts $s_i$ for which, at every $t\in[-R-1,R+1]$, some $u'(t+s_i)\ne0$. For coefficients $\lambda_i$ in a sufficiently small positive box, all maxima of $$u_\lambda(t)=u(t)+\sum_i\lambda_i u(t+s_i)$$ lie in $(-R,R)$: the translated functions have a common finite upper bound, so their possible gain relative to $t=0$ is less than one. The map $(\lambda,t)\mapsto u_\lambda'(t)$ is a submersion on the box times $(-R-1,R+1)$. Projection of its zero manifold onto the coefficient box is critical exactly at zeros with $u_\lambda''(t)=0$. Sard's theorem supplies a coefficient vector for which all critical points in $[-R,R]$ are nondegenerate, hence finite.

If the resulting function has several global maxima $r_j$, choose finitely many translates of $u$ which separate every pair: otherwise $u$ would be periodic. A positive linear combination $v$ of these translates has distinct values at the $r_j$, by avoiding finitely many coefficient hyperplanes. For small $\epsilon>0$, all maxima of $u_\lambda+\epsilon v$ lie in small neighborhoods of the $r_j$ (use the strict gap outside them and the common upper bound). Each neighborhood has one local maximum by strict concavity and the implicit function theorem. The corresponding maximal values differ to first order by $\epsilon v(r_j)$. Thus one is strictly greatest. A positive combination of translated $u$ is a population likelihood for a smooth compactly supported density after normalization. Translating the observations places its unique maximizer at zero. ◻
:::

For any compactly supported probability $b$ with a unique population $f$-maximizer $t_0$, the population $g$-likelihood is maximized at $t_0$. To see this, approximate $b$ weakly by equal-weight empirical measures on one fixed compact set. Under the almost-everywhere hypothesis, perturb the samples slightly into the full-measure set. On compact parameter sets the log-likelihood averages converge uniformly, by uniform continuity on a product of compact sets. All empirical $f$-maximizers stay in a fixed compact interval because $\ell$ tends to $-\infty$ uniformly for bounded data. The common maximizers therefore converge to $t_0$. Comparing their empirical $g$-likelihood to that at any fixed $t$ and taking limits proves the assertion.

For a smooth compactly supported probability density $b$, put $$\Lambda_f(b)=\int\ell(x)b'(x)\,dx,
\qquad
\Lambda_g(b)=\int\log g(x)b'(x)\,dx.$$ These are the derivatives of the population likelihoods at zero. If $\Lambda_f(b)=0$, the density proportional to $Ma+b$ has unique $f$-maximum zero for $M$ large: near zero the strictly negative curvature of the anchor dominates, and outside a small neighborhood its strictly positive uniform gap dominates the bounded possible gain of $U_f(b,t)$. The preceding transfer argument gives $M\Lambda_g(a)+\Lambda_g(b)=0$. The anchor alone gives $\Lambda_g(a)=0$, so $\Lambda_g(b)=0$ whenever $\Lambda_f(b)=0$.

Translated smooth densities furnish both positive and negative values of $\Lambda_f$ (because the smooth proper likelihood has derivatives of both signs). Mix any test density with one of opposite sign using real convex weights to make $\Lambda_f=0$. The corresponding identity for $\Lambda_g$ forces a common ratio $\Lambda_g=c\Lambda_f$ on all test densities, including those with $\Lambda_f=0$. By normalization and differences of nonnegative smooth tests the identity extends to every compactly supported smooth function. Therefore the distributional derivative of $\log g-c\log f$ vanishes. Continuity implies $g=C f^c$. Integrability and $f\to0$ exclude $c\le0$. This proves the theorem.

In particular, translating a positive $C_0$ density by an arbitrary probability law preserves positive continuity and vanishing tails, by boundedness and dominated convergence. The same applies to a finite mixture, or an arbitrary mixture of positive $C_0$ densities with integrable supremum envelope. Location-scale mixtures with base $f_0\in C_0$, positive, and $\mathbb E[1/\sigma]<\infty$ are covered.

## Scale families

Use the source convention $f_\theta(x)=\theta f(\theta x)$, $\theta>0$. On each sign $s$ in the support put $h_s(z)=e^z f(se^z)$ and $k_s(z)=e^z g(se^z)$. Then, for nonzero data, $$\log f_\theta(x)=\log h_s(\log|x|-t)-\log|x|,
\qquad t=-\log\theta.$$ Assume each $h_s$ is positive continuous and in $C_0(\mathbb R)$, and each $k_s$ positive continuous on the same sign support.

::: theorem
**Theorem 2**. *Common global scale MLEs for every finite nonzero sample imply $$g(x)=C_{\operatorname{sgn} x}|x|^{c-1} f(x)^c\quad(x\ne0),$$ with one exponent $c>0$ and positive sign-dependent constants. Conversely, this relation whenever integrable preserves all scale maximizers.*
:::

Indeed apply the location proof to labeled log data: construct the anchor on one sign, and allow tests on either sign. The compactness transfer remains valid because there are finitely many labels. Balance against both signs of the anchor's derivative gives the same slope $c$ on each label, with independent additive constants in the logarithms. This yields the formula. Integrability excludes nonpositive $c$. Scale mixtures of any regular base preserve the hypotheses because on each sign their log-density is a convolution with the law of the log scale. Zero observations are not required; they may prevent existence of a scale maximizer.

## Gaussian scale mixtures

Let $V>0$ have any probability law and $$f(x)=\mathbb E[(2\pi V)^{-1/2}e^{-x^2/(2V)}].$$ Away from zero this density is positive, finite and locally continuous by the uniform bound on $v^{-1/2}e^{-\delta^2/(2v)}$ for $|x|\ge\delta$. If $\mathbb E V^{-1/2}<\infty$, dominated convergence gives positive continuity at zero and vanishing tails, so the location theorem applies. In contrast, the sign log-density is always a convolution of the bounded continuous $C_0$ log-Gaussian density with the distribution of $\tfrac12\log V$. Thus the scale theorem applies for every mixing law, without moment assumptions.

If $\mathbb E V^{-1/2}=\infty$, the canonical extended density is infinite at zero and finite elsewhere. For every finite nonempty sample the extended location likelihood attains its maximum precisely at the observed values. Such densities are not identifiable within this extended class even up to powers. For example, take $V$ with density $v^{-3/4}/4$ on $(0,1)$, giving $f_1$ with Gaussian upper tail, and $f_2=(f_1+f_{\mathrm{Cauchy}})/2$ with polynomial lower tail. Both are infinite at zero, and no positive power relates them. At least one is outside the power class of any given singular mixture. This is a sharp dichotomy for the canonical density convention; changing its value at a null singleton may change pointwise MLEs. The singular examples do not meet the finite regular likelihood assumptions.

## Five observations suffice for Student location

::: theorem
**Theorem 3**. *For every Student density with known degrees of freedom, a positive $C^1$ competitor sharing a global location MLE on every sample of size five is a normalized positive power of that density.*
:::

Rescale by the square root of the degrees of freedom. Up to an additive constant and positive factor the target log-density is $\ell(x)=-\log(1+x^2)$. Let three residuals $x_i$ satisfy $\sum_i x_i/(1+x_i^2)=0$ and pad them with two zeros. We first prove that zero is the unique target MLE on this padded sample.

For $|t|\le2$, $\ell''(x)\le1/4$. Balance of the triple gives an upper bound $3t^2/8$ on its log-likelihood increase; the two zeros contribute $-2\log(1+t^2)\le-(\log 5)t^2/2$. The total is strictly negative for nonzero $t$. For $t\ge2$ write $$R(x)=\frac{1+x^2}{1+(x-t)^2}.$$ Direct expansion gives $R(x)\le t^2+2$, and $R(x)\le1$ when $x\le0$. Moreover, $R(x)>1+t^2$ requires $t<x<t+2/t$. At most two triple entries are positive. If at most one is positive, the product is at most $t^2+2<(1+t^2)^2$. If two are positive and neither is in that band, their ratios are at most $1+t^2$, while the negative entry gives a ratio below one. Otherwise one positive $x$ lies between $t$ and $3t/2$, so $2x/(1+x^2)\ge16/(15t)$. Balance forces the magnitude $z$ of the negative entry below $2t$. The maximum of $(1+z^2)/(1+(z+t)^2)$ over $[0,2t]$ occurs at an endpoint (differentiate), hence is below $1/2$. The product divided by $(1+t^2)^2$ is less than $(6/5)^2/2<1$. Reflection handles $t\le-2$. This proves the claimed uniqueness.

The all-zero sample forces the competitor score at zero to vanish. Every padded balanced triple now forces the sum of its competitor scores to be zero. Write $s(x)=2x/(1+x^2)$. A balanced pair and a zero show the competitor score is odd and constant on fibers of $s$. On the range $[-1,1]$ the score is a continuous function $H(s)$, using the inverse branch $[-1,1]$ of $s$. Balanced triples yield $H(a+b)=H(a)+H(b)$ whenever all arguments are in $[-1,1]$. Continuity gives $H(a)=ca$. Integration and integrability prove the theorem. We do not assert minimality of five.

## Related work and limitations

The original paper (Duerinckx, Ley, and Swan 2014) uses score equations and invertibility in several characterization theorems, and explicitly leaves the Student location case unresolved by its method. The population anchor and balance argument instead identify global MLE classes without differentiability; they use classical Sard and implicit-function theorems, not a new score-equation principle. The mixture conditions above concern location or scale separately, not arbitrary multivariate parameter groups. We do not claim a universal fixed sample size, a classification of arbitrary discontinuous density versions, or an answer to the source's separate minimum-sample-size question.

## AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the compact population anchor, global-maximizer transfer and balance argument, the scale-mixture classification, and the padded Student proof. The original manuscript versions and related literature were checked; no exhaustive priority or proof-assistant claim is made.

## AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot reviewer independently checked the anchor, empirical transfer, functional identification, sign-specific scale result, singular examples and the five-observation Student argument.

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-dls .csl-entry}
Duerinckx, Mitia, Christophe Ley, and Yvik Swan. 2014. "Maximum Likelihood Characterization of Distributions." *Bernoulli* 20 (2): 775--802. <https://doi.org/10.3150/13-BEJ506>.
:::

::: {#ref-kravatskiy2026slop .csl-entry}
Kravatskiy, Alexey, and Ivan Oseledets. 2026. "SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale." <https://mathnotslop.github.io/overview/>.
:::
:::
