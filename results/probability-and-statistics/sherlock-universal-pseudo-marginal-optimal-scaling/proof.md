# A Universal Optimal-Scaling Bound for Pseudo-Marginal Metropolis (2014)

Alexey Kravatskiy

Research led by OpenAI Dot.

## Abstract

For the limiting expected squared jumping distance of an independent pseudo-marginal random-walk Metropolis algorithm, every maximizing scale is strictly below $2\sqrt2$, for any position-independent log-noise law giving an unbiased likelihood estimate. This proves Sherlock's 2014 conjecture without assuming a density or log-concavity. An exponential tilt and a positive Fourier representation show that the efficiency divided by $\ell^2e^{-\ell^2/8}$ strictly decreases. Together with the known noise-free lower scale, this yields a sharp worst-case efficiency ratio of approximately $94.84\%$ within the resulting interval of scales.

## Original question and setting

In a pseudo-marginal random-walk Metropolis algorithm, a target density $\pi(x)$ is evaluated through an unbiased positive estimator $\pi(x)e^{W^*}$. Let $G$ be the distribution of its real-valued logarithmic noise $W^*$, independent of the proposed state. Normalize $\int e^wG(dw)=1$, which is without loss of generality when the original normalizing constant is finite and strictly positive. At stationarity the current log-noise $W$ has law $G_1(dw)=e^wG(dw)$, and a fresh proposal noise $W^*\sim G$ is independent of $W$. Put $B=W^*-W$.

Under the high-dimensional target and Gaussian proposal assumptions of [Sherlock, Thiéry, Roberts and Rosenthal](https://doi.org/10.1214/14-AOS1278), the limiting expected squared jumping distance, up to a constant independent of the scale, has the form


$$
J_G(\ell)=2\ell^2\mathbb E\Phi(B/\ell-\ell/2),
 \qquad \ell>0,
$$


where $\Phi$ is the standard normal distribution function. Here $G$ is fixed while $\ell$ is varied. This is the function studied by Chris Sherlock in 2014 ($\ell$ is the normalized proposal scale and its optimum is denoted by $\hat\ell$). Sherlock proved $\hat\ell\leq 2\sqrt2$ for log-concave proposal log-noise densities, and asked whether the bound continues to hold without that hypothesis. At the end of Section 3, following examples of two-point noise distributions, the original question reads:

> “we conjecture that $\hat\ell\leq 2\sqrt2$ whatever distribution of $W$.”

Chris Sherlock, [arXiv:1408.4344v1, p. 8, Section 3 (2014)](https://arxiv.org/pdf/1408.4344v1#page=8), also in [v3, p. 9](https://arxiv.org/pdf/1408.4344v3#page=9); [DOI 10.1007/s11009-015-9471-6](https://doi.org/10.1007/s11009-015-9471-6).

The theorem retains the independence and limiting-model assumptions but places no shape or density condition on $G$. It does not assert an optimal scale for arbitrary finite-dimensional chains, correlated proposals, state-dependent noise, effective sample size, or scale-dependent computational cost.

## Main result

Let $G$ be *any* probability measure on $\mathbb R$ satisfying $\int e^wG(dw)=1$; no density, log-concavity or other moment assumption is imposed. Define $W,W^*, B$ and $J_G$ as above. Write


$$
R(\ell)=\ell^2 e^{-\ell^2/8},
 \qquad J_\infty(\ell)=2\ell^2\Phi(-\ell/2),
$$


and let $a$ be the unique maximizer of $J_\infty$, about 2.3812. Set $b_0=2\sqrt2$.

**Theorem.** $J_G$ has at least one global maximum on $(0,\infty)$, and every maximizer belongs to $[a,b_0)$. In particular Sherlock’s universal upper-bound conjecture holds, strictly for each fixed law. The supremum over all such laws of the possible maximizing scale is $b_0$, already approached by the Gaussian-noise family studied by Sherlock–Thiéry–Roberts–Rosenthal (2013/15). More precisely, for $0<s<t$,


$$
\frac{R(s)}{R(t)} <\frac{J_G(s)}{J_G(t)}
 \leq\frac{J_\infty(s)}{J_\infty(t)}.
\tag{A}
$$


The right inequality is the pointwise lower-scaling derivative principle of the original Lemma 1, applied to measures; equality for the noise-free law. The left inequality is the new bound. Both endpoint envelopes are sharp as an infimum/supremum over $G$ at each pair of scales. Thus the original interval efficiency comparison has the stronger exact distribution-free form


$$
\inf_{\substack{G:\int e^wG(dw)=1\\ s,t\in[a,b_0]}}
 \frac{J_G(s)}{J_G(t)}
 =\min\left\{\frac{R(a)}{R(b_0)},
             \frac{J_\infty(b_0)}{J_\infty(a)}\right\}.
\tag{B}
$$


The exact constant in (B) is approximately 0.94838. No uniqueness of a maximizing scale for every $G$ is asserted.

## Proof

### Exponential half-tilt and a positive Fourier representation

Define the finite nonzero positive measure


$$
\eta(dw)=e^{w/2}G(dw),
 \qquad \widehat\eta(\xi)=\int e^{i\xi w}\eta(dw).
$$


Its mass lies in $(0,1]$ by Cauchy–Schwarz. If $\widetilde\eta(A)=\eta(-A)$ denotes reflection, the independence of the two log-noises gives an identity of finite measures (where $\mathcal L$ denotes distribution and $*$ denotes convolution):


$$
e^{b/2}\mathcal L(B)(db)=\eta*\widetilde\eta(db)=:H(db).
\tag{1}
$$


Indeed, for a bounded nonnegative test function $f$, the left side integral equals


$$
\iint f(w^*-w)e^{(w+w^*)/2}G(dw)G(dw^*).
$$


In particular $H$ is symmetric. This is the measure form of the source’s Eq.(4) in v1 and Eq.(10) in v3, which already display the symmetric tilted density when one exists. Its additional Fourier property here is $\widehat H(\xi)=|\widehat\eta(\xi)|^2$.

Let $V_\ell\sim N(-\ell^2/2,\ell^2)$ be independent of $B$. Completing the square in its Gaussian density shows


$$
e^{v/2}\mathcal L(V_\ell)(dv)=e^{-\ell^2/8}\gamma_\ell(dv),
 \qquad \gamma_\ell=N(0,\ell^2).
\tag{2}
$$


For $\ell>0$, conditioning on $B=b$ gives


$$
\mathbb E[\min(1,e^{V_\ell+b})]
 =\Phi(b/\ell-\ell/2)+e^b\Phi(-b/\ell-\ell/2).
$$


As $H$ is symmetric, (1) gives $e^b\mathcal L(B)(db)=\mathcal L(-B)(db)$; integrating the two terms in this equation shows that they have the same expectation. Therefore the exact source function satisfies


$$
J_G(\ell)=\ell^2\mathbb E[\min(1,e^{V_\ell+B})].
\tag{3}
$$


Using $\min(1,e^z)=e^{z/2}e^{-|z|/2}$, substitute (1) and (2) in (3):


$$
\frac{J_G(\ell)}{R(\ell)}
 = \int\!\!\int e^{-|v+b|/2}\gamma_\ell(dv)H(db).
\tag{4}
$$


The elementary Fourier transform with convention $\widehat f(\xi)=\int e^{i\xi x}f(x)\,dx$ gives


$$
\widehat{(e^{-|\cdot|/2})}(\xi)=\frac{1}{\xi^2+1/4};
$$


this is computed from the geometric exponential integral on each half-line. Both integrable function and transform meet Fourier inversion hypotheses. Inserting the Fourier inversion formula in (4), Fubini is justified by $\int(\xi^2+1/4)^{-1}d\xi=2\pi$ and the finite masses of $H,\gamma_\ell$. The characteristic function of $\gamma_\ell$ is $e^{-\ell^2\xi^2/2}$. Consequently


$$
\boxed{
 J_G(\ell)=\frac{\ell^2e^{-\ell^2/8}}{2\pi}
 \int_{\mathbb R}\frac{|\widehat\eta(\xi)|^2
               e^{-\ell^2\xi^2/2}}{\xi^2+1/4}\,d\xi.
 }\tag{5}
$$


No moment of $W^*$ or $W$ has been used. In particular, atoms and singular probability measures cause no difficulty.

The integral factor $I_G(\ell)=J_G(\ell)/R(\ell)$ is positive and strictly decreasing on $[0,\infty)$. Indeed, $\widehat\eta$ is continuous and has $\widehat\eta(0)>0$; away from 0 in a sufficiently short interval the integrand is strictly positive and the Gaussian factor strictly decreases with $\ell$. For any positive compact interval of $\ell$'s, its derivative is obtained by dominated convergence (bounded $\widehat\eta$ and Gaussian decay), and is strictly negative. Explicitly


$$
I_G'(\ell)=-\frac{\ell}{2\pi}
 \int_{\mathbb R}\frac{\xi^2|\widehat\eta(\xi)|^2
               e^{-\ell^2\xi^2/2}}{\xi^2+1/4}\,d\xi<0
 \quad(\ell>0).
$$


Since $R(\ell)$ increases up to $b_0=\sqrt8$ and strictly decreases after it, $J_G$ strictly decreases for $\ell\ge b_0$, and $J_G'(b_0)<0$. Thus no maximizer is at or above $b_0$. Moreover $0<I_G(\ell)\le\eta(\mathbb R)^2\le1$, so $J_G(\ell)\to0$ at both endpoints $0,\infty$; continuity and positivity prove existence. The strict lower ratio in (A) follows immediately.

### The prior lower scaling principle in the same measure formulation

This paragraph also proves (A)'s right bound without assuming a density, while crediting the original Lemma 1(1), v1 p.5 (also v3 p.7). Let $\varphi=\Phi'$ and define


$$
S(x,\ell)=e^{-x/2}\Phi(x/\ell-\ell/2)+
           e^{x/2}\Phi(-x/\ell-\ell/2).
$$


This is even in $x$. The symmetry in (1), or (3) and exponential tilting, gives $J_G(\ell)=\ell^2\int S(x,\ell)H(dx)$. Differentiation for fixed $x$ yields


$$
\partial_\ell S(x,\ell)=
 -\varphi(\ell/2)e^{-x^2/(2\ell^2)}.
$$


To see this, both Gaussian densities after the two respective prefactors coincide with $\varphi(\ell/2)e^{-x^2/(2\ell^2)}$; the terms $\pm x/\ell^2$ in the two derivatives cancel. Since $S(x,\ell)\to 0$ for each fixed $x$ as $\ell\to\infty$, integration gives


$$
S(x,\ell)=\int_\ell^\infty \varphi(u/2)e^{-x^2/(2u^2)}\,du.
\tag{6}
$$


The ratio $S(x,\ell)/S(0,\ell)$ is the $\varphi(u/2)$-weighted mean of the nondecreasing function $u\mapsto e^{-x^2/(2u^2)}$ over $u\in[\ell,\infty)$; it is therefore nondecreasing in $\ell$. For $x\ne0$ it is strictly increasing. For $x=0$ the ratio is one, so equality in the lower comparison holds at that boundary. Integrating the ratio against the positive finite measure $H$ shows $J_G(\ell)/J_\infty(\ell)$ is nondecreasing, since $S(0,\ell)=2\Phi(-\ell/2)$. This proves the right inequality of (A), even for singular $G$. For $\ell<a$, $J_\infty$ is strictly increasing and $J_G/J_\infty$ positive nondecreasing; thus $J_G$ strictly increases there. The unique maximizer $a$ of $J_\infty$ is as in the source Eq.(7)–(8) of v1; uniqueness also follows from strict log-concavity of its Gaussian tail factor and strict concavity of $\log(\ell^2)$. The source Thm.1 in the noise-free/log-concave case already establishes $a\le b_0$. Our strict upper bound applied to the noise-free law gives $a<b_0$.

### Sharpness and efficiency envelopes

With $G=\delta_0$ there is no log-noise and the right equality of (A) holds. For $\sigma>0$, let $G_\sigma=N(-\sigma^2/2,\sigma^2)$. Its half-tilted finite measure is $\eta_\sigma=e^{-\sigma^2/8}N(0,\sigma^2)$, so (5) gives


$$
I_{G_\sigma}(\ell)=\frac{e^{-\sigma^2/4}}{2\pi}
 \int_{\mathbb R}\frac{e^{-(\sigma^2+\ell^2/2)\xi^2}}{\xi^2+1/4}\,d\xi.
$$


On substituting $u=\sigma\xi$,


$$
2\pi\sigma e^{\sigma^2/4}I_{G_\sigma}(\ell)
 =\int_{\mathbb R}\frac{e^{-(1+\ell^2/(2\sigma^2))u^2}}{u^2/\sigma^2+1/4}\,du
 \longrightarrow 4\sqrt\pi .
$$


The integrands are bounded by $4e^{-u^2}$, and convergence is uniform for $\ell$ in any compact interval: pointwise uniform over the interval follows from the bounded exponent coefficient, and dominated convergence applied to the supremum of the absolute differences gives the asserted uniform integral convergence. Thus for any fixed $s,t>0$,


$$
\lim_{\sigma\to\infty}J_{G_\sigma}(s)/J_{G_\sigma}(t)=R(s)/R(t).
$$


This gives sharpness of the entire ratio envelope. The maximizing scales tend to $b_0$, because all are in the common compact interval $[a,b_0]$ and the suitably rescaled functions converge uniformly there to a positive constant times $R$, whose unique maximum is at $b_0$. This Gaussian limit itself is prior, by Sherlock–Thiéry–Roberts–Rosenthal (2013/15), published p. 251, Corollary 1 and Eq. (3.3); the new result is the bound for all laws and the exact envelope.

Finally $R$ increases on $[a,b_0]$ while $J_\infty$ decreases there. If $s<t$ in this interval, (A) gives $J_G(s)/J_G(t)>R(a)/R(b_0)$. If $s>t$, invert (A) for the ordered pair $t<s$ to get $J_G(s)/J_G(t)\ge J_\infty(b_0)/J_\infty(a)$. Equality of the infimum in (B) follows by choosing $s=a,t=b_0$ and letting $\sigma\to\infty$ for the first envelope, and by choosing $s=b_0,t=a,G=\delta_0$ for the second. The pairwise envelope is stronger than the original 70% comparison and applies also when a multiplicative fixed-noise cost parameter is present, because the cost cancels from each within-law ratio. This does not optimize the noise budget itself.

## Related Work

The starting efficiency formula and the acceptance expectation are due to Sherlock, Thiéry, Roberts and Rosenthal ([2013/15](https://doi.org/10.1214/14-AOS1278)), in particular the published paper, pp. 258–259, Sections 5.2–5.3. That paper also establishes acceptance monotonicity and the sharp upper endpoint for Gaussian log-noise (p. 251, Corollary 1 and Eq. (3.3)). The Gaussian approach to the endpoint and its Mills-ratio asymptotic are therefore prior. The classical noise-free optimum is due to Roberts, Gelman and Gilks ([1997](https://doi.org/10.1214/aoap/1034625254)).

[Sherlock's 2014 preprint](https://arxiv.org/pdf/1408.4344v1#page=4) already identifies the symmetric exponentially tilted distribution of $B$ as an autocorrelation (v1 Eq. (4), v3 Eq. (10)). Lemma 1 gives the heat-type equation for the symmetric efficiency kernel and the lower-scaling derivative principle, and Theorem 1(2) uses log-concavity to establish the required sign. The new step here is to use the nonnegative Fourier transform of this autocorrelation together with the elementary transform of $e^{-|x|/2}$. This yields the sign without log-concavity, including for atomic and singular noise laws. Neither the earlier representation nor the lower-scaling principle is claimed as new.

Later research studies complementary regimes. The 2021 work of Schmon, Deligiannidis, Doucet and Pitt ([2021](https://doi.org/10.1093/biomet/asaa044), Theorem 1 in Section 3 and the optimization in Section 4) takes a large-sample limit at fixed parameter dimension with Gaussian limiting log-noise. Sherlock, Thiéry and Golightly ([2021](https://doi.org/10.1214/21-AOS2068)) study delayed acceptance, with two acceptance stages and an associated cost model. [Sherlock's 2024 preprint](https://arxiv.org/pdf/2411.10785v1#page=2), pp. 2–3, derives bounds for the asymptotic variance of ergodic averages and particle-budget advice, rather than the limiting expected squared jumping distance at fixed noise law. Abaoubida, Bédard and Maire ([2025](https://arxiv.org/abs/2509.24820v1), [revised 2026](https://arxiv.org/abs/2509.24820v2), Sections 2–3) adapt the particle number in a related large-sample Gaussian framework. Fearnhead and Sherlock ([2025 preprint](https://arxiv.org/pdf/2510.04932v1#page=29), p. 29) discuss particle-number tuning in their handbook chapter. Recent work on particle-filter proposals and selective inference, by Procope-Mamert et al. ([2026](https://arxiv.org/pdf/2601.16089v1#page=19), p. 19) and He and Liu ([2026](https://arxiv.org/pdf/2611.13492v1#page=13), p. 13), cites the earlier efficiency theory in related but distinct settings. These do not supply the unrestricted fixed-noise bound proved here.

The original v1 and v3 primary PDFs were verified. The accepted manuscript also repeats the question on PDF p. 11 in the indexed text, although the direct file was unavailable during the independent review. The scoped comparison of the closely related literature and current research registries found no earlier proof of the unrestricted bound; some registry queries and the complete citation inventory were unavailable. This is not a claim of absolute priority.

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared this note.

## AI Reviewers

A separate OpenAI Dot researcher independently reviewed the mathematical proof, the exact original question and the related literature. The review confirmed the proof within its stated scope and identified the earlier acceptance and Gaussian sharpness results credited above. It does not establish absolute priority.
