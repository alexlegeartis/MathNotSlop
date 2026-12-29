# Posterior order reversal for two-sided unbounded priors and noise (2011–2019)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

A full-support prior cannot exhibit a reversed first-order stochastic ordering of its posteriors under independent additive symmetric unimodal noise. This gives a negative answer to the universal unbounded-prior extension proposed by Chambers and Healy in 2011. If unimodality of the noise is dropped, such a reversal is possible with both the prior and the noise unbounded in both directions. An explicit construction with smooth, everywhere positive symmetric densities and finite exponential moments gives strict reversal at every finite threshold for two fixed signals, resolving the existence question posed by Heinsalu in 2019.

## Original questions

[Chambers and Healy (2011), p. 179/PDF 2](https://healy.econ.ohio-state.edu/papers/Chambers_Healy-FOSDRobustness.pdf#page=2) prove that for any bounded interval one can choose an independent additive symmetric unimodal noise density and two signals such that the lower signal yields a strictly stochastically larger posterior than the higher signal for every nondegenerate prior supported in the interval. They ask whether their result holds for integrable unbounded priors. The same question appears in the authors' [working-paper version, p. 3](https://healy.econ.ohio-state.edu/papers/Chambers_Healy-FOSDRobustness_WP.pdf#page=3).

[Heinsalu (2019), arXiv:1910.03117v2, p. 4](https://arxiv.org/pdf/1910.03117v2#page=4) asks whether reversed first-order stochastic dominance is possible for some signals when both the variable of interest and the noise are unbounded above and below. This question appears in the second version dated 10 October 2019 and is repeated in the [sixth version, p. 5](https://arxiv.org/pdf/1910.03117v6#page=5) and the [published article](https://doi.org/10.1016/j.jet.2020.105073), author's final manuscript Appendix PDF p. 13. It does not require the noise to be unimodal. Thus the questions differ in both quantifiers and admissible noise.

## Definitions

Let $X$ have a prior law $\Pi$ on $\mathbb R$, and let $\varepsilon$ be independent with density $g$ and mean zero. Let $Z=X+\varepsilon$. For any real $z$ with $0<M(z):=\int g(z-x)\,\Pi(dx)<\infty$, use the posterior distribution given signal $z$, with distribution function


$$
F_z(w)=\frac{\int_{(-\infty,w]}g(z-x)\,\Pi(dx)}{M(z)}.
$$


A strict reversal means that for some $z_1<z_2$, $F_{z_1}(w)\le F_{z_2}(w)$ at all real thresholds $w$, with strict inequality somewhere. Thus the lower signal yields a stochastically larger posterior. We distinguish this from a mere decrease of the posterior mean or failure of monotonicity at one threshold. For the construction below, the inequality is strict at every finite $w$. A symmetric unimodal density here means $g(u)=g(-u)$ and $g$ nonincreasing on $[0,\infty)$, as in the original quasiconcavity assumption.

## Theorem 1 (no extension under the original unimodal noise restriction)

If $\Pi$ has support equal to $\mathbb R$, no independent additive symmetric unimodal noise density (in particular any such integrable mean-zero density) and pair of signals with positive finite normalizing constants can give a strict reversal. In particular a standard normal prior gives a negative answer to the universal extension asked in 2011. The conclusion does not assert that every pair of posteriors must be stochastically ordered in the usual direction.

**Proof.** Write $g_i(x)=g(z_i-x)$, $M_i=M(z_i)$, and let $c=(z_1+z_2)/2$. The Euclidean distance comparison and symmetry/unimodality give


$$
g_1(x)\ge g_2(x)\quad(x\le c),\qquad
g_1(x)\le g_2(x)\quad(x\ge c).
$$


Since $g$ is a nonzero unimodal density, it is strictly positive in a nonempty interval about zero (up to choice of the canonical symmetric monotone representative). Because $\Pi$ has full support, the integrals of $g_1$ over $x<c$ and $g_2$ over $x>c$ are strictly positive: take small intervals around $z_1<c$ and $z_2>c$, respectively. If the prior is normal, the posterior normalization is finite for every $z$ because the normal density is bounded and $\int g=1$.

If $M_2>M_1$, then


$$
F_{z_2}(c)\le (M_1/M_2) F_{z_1}(c)<F_{z_1}(c).
$$


This violates the claimed reversal. If $M_2<M_1$, the analogous integral over $x>c$ gives


$$
1-F_{z_1}(c)\le (M_2/M_1)(1-F_{z_2}(c))<1-F_{z_2}(c).
$$


Again $F_{z_1}(c)>F_{z_2}(c)$, contradicting reversal. Finally, if the normalizers agree, then the displayed pointwise comparisons imply $F_{z_1}(w)\ge F_{z_2}(w)$ for $w\le c$, and the reverse comparison of upper-tail integrals gives the same CDF inequality for $w\ge c$. Therefore a strict ordering in the opposite direction is impossible; equality of both CDFs is the only possible weak reversal in this case. This proves the theorem.

The argument applies without integrability of $\Pi$ when the conditional laws are defined, and it allows bounded as well as unbounded noise support. For unbounded in both directions but non-full prior support, if the symmetric unimodal noise also has unbounded support then its density is positive on the whole real line, and the same proof applies since there is prior mass on both sides of c.

## Theorem 2 (positive two-sided unrestricted reversal)

There exist independent $X,\varepsilon$, each with an even, everywhere strictly positive $C^\infty$ density on $\mathbb R$, with finite $\mathbb E e^{d |X|}$ and $\mathbb E e^{d|\varepsilon|}$ for every $0<d<1$, such that for $Z=X+\varepsilon$,


$$
F_{-1/4}(w)<F_{1/4}(w)\qquad\text{for every } w\in\mathbb R.
$$


Both laws are unbounded above and below, the noise has mean zero and the signal is an unbiased independent additive signal. Thus this resolves Heinsalu's explicit later existence question. The noise is not unimodal, which by Theorem 1 is necessary in this symmetric full-support setting.

**Construction and proof.** Write $a=1/4$, $H(u)=\sqrt{1+u^2}$, and use the even unnormalized noise density


$$
g_0(u)=e^{-H(u)}\bigl(2+\cos(2\pi u)\bigr).
$$


It is smooth, positive, integrable, and satisfies $g_0(u)\le3e^{-|u|}$. Its normalization gives a mean-zero density $g$. Set $D(y)=g_0(y+a)-g_0(y-a)$ for $y\ge0$. There are intervals on which the density grows sufficiently from the lower argument to the higher one. Specifically, take $\eta=1/24$, $y_n=n+3/4$ for integers $n\ge0$, and $I_n=[y_n-\eta,y_n+\eta]$. For $y\in I_n$,


$$
\cos(2\pi(y+a))\ge c_*=\cos(\pi/12)>9/10,\qquad
\cos(2\pi(y-a))\le -c_*.
$$


Since $H$ is 1-Lipschitz, $H(y+a)-H(y-a)\le2a=1/2$. Consequently


$$
D(y)\ge e^{-H(y-a)}\left(e^{-1/2}(2+c_*)-(2-c_*)\right)
\ge c_0 e^{-y},\qquad c_0=\tfrac7{20} e^{-5/4}>0.
\tag{1}
$$


Indeed $e^{-1/2}>1/2$, $c_*>9/10$, and $H(y-a)\le1+y+a$. The strict elementary cosine bound follows, for example, from $\cos u\ge1-u^2/2$ and $\pi/12<1/3$. On the entire half-line, regardless of sign,


$$
|D(y)|\le 6e^a e^{-y},\qquad y\ge0,
\tag{2}
$$


because $|y\pm a|\ge y-a$.

Let $\psi$ be a nonnegative even smooth probability density supported inside $(-\eta,\eta)$. Such a function is obtained by normalizing the usual smooth bump $e^{-1/(\eta^2-u^2)}$ on that interval, extended by zero. Define


$$
p_0(x)=b e^{-2H(x)}+
\sum_{n\ge0}e^{-n}\bigl(\psi(x-y_n)+\psi(x+y_n)\bigr),
\qquad b=\frac{c_0 e^{-3}}{4e^a}.
\tag{3}
$$


The summands are locally finite with disjoint supports. Hence $p_0$ is smooth, strictly positive by the first term, symmetric and integrable. The mass of all bump terms is a finite geometric sum. Since each positive-side bump lies in $[n,n+1]$ and its negative counterpart in $[-n-1,-n]$, integrating $\exp(d|x|)$ against $p_0$ is finite for $d<1$. On normalizing, obtain the prior density p. Choose $X,\varepsilon$ independently with these densities.

We prove the strict positive tail identity


$$
\int_r^\infty p_0(y)D(y)\,dy>0,\qquad r\ge0.
\tag{4}
$$


All the bump contributions on $y\ge0$ are nonnegative by (1). For fixed r put $n=\lceil r\rceil$; the whole interval $I_n\subset[r,\infty)$, with $y\le n+1$ there. Its bump alone contributes at least


$$
e^{-n}\int_{I_n}\psi(y-y_n) c_0e^{-y}\,dy
\ge c_0 e^{-2n-1}\ge c_0e^{-3}e^{-2r}.
$$


The possible negative contribution of the background term of (3) is bounded in absolute value, by (2), by


$$
b\,6e^a\int_r^\infty e^{-2y}e^{-y}\,dy
=2be^a e^{-3r}=\tfrac12 c_0 e^{-3}e^{-3r}.
$$


Thus the full integral is at least $\tfrac12 c_0e^{-3}e^{-2r}>0$, proving (4) simultaneously for every r.

For the signals $-a,+a$, symmetry of p and g makes the two marginal normalizing constants identical. With unnormalized densities set


$$
M=\int_{\mathbb R}p_0(x)g_0(a-x)\,dx
=\int_{\mathbb R}p_0(x)g_0(-a-x)\,dx>0.
$$


This is finite since $g_0$ is bounded and $p_0$ integrable. The difference of posterior CDFs satisfies


$$
M\{F_a(w)-F_{-a}(w)\}=\int_{-\infty}^w p_0(x)
\{g_0(a-x)-g_0(-a-x)\}\,dx.
$$


The integrand is odd in x by evenness of both densities. At $w=-r\le0$, substitution $y=-x$ gives exactly the tail integral (4). At $w=r\ge0$, oddness and its zero total integral give the same tail integral (4). Therefore the difference is positive for every finite w. This proves Theorem 2, using continuous full-support priors, continuous full-support signals, and strict FOSD rather than just a comparison of means. The likelihood ratio need not be monotone pointwise, and the construction does not rely on arbitrary choices of versions of conditional probabilities.

## Relation to previous work

The closer-state likelihood comparison is already part of the argument of Chambers and Healy ([2011, p. 180](https://doi.org/10.1016/j.mathsocsci.2011.02.003)); their positive theorem uses bounded support. The distinction here is the incompatibility of posterior normalizations and opposite half-line likelihood comparisons with a strict reversal for a full-support fixed prior. Heinsalu's Lemma 4 and Corollary 5 ([arXiv:1910.03117v6, pp. 4–5](https://arxiv.org/pdf/1910.03117v6#page=4)) give support obstructions for bounded noise, while his Theorem 6 and Corollary 8 (pp. 5–6) establish positive reversal when the prior is bounded on one side, with suitable thicker-tailed noise. The present construction allows both laws to have full two-sided support and yields a strict stochastic order at every finite threshold.

Milgrom ([1981](https://doi.org/10.2307/3003562)) concerns ordinary stochastic ordering and the monotone likelihood ratio property. Chambers and Healy's [Updating toward the signal (2012)](https://doi.org/10.1007/s00199-010-0588-0) concerns posterior means. De Silva, Larsen-Hallock, Rej and Thesmar ([2025, NBER Working Paper 33808](https://doi.org/10.3386/w33808), [author version p. 21, Corollary 1 and note 7](https://www.timdesilva.me/files/papers/fat_tails.pdf#page=21)) cite the bounded-prior theorem for mean reversion and tail expectations, not full posterior stochastic dominance. Lagziel and Lehrer's [Dynamics of Multi-Stage Screening (2025)](https://doi.org/10.1016/j.econmod.2025.107204) studies multi-stage cutoffs and threshold selection. These related settings are distinct. We make no claim of absolute priority.

## AI Usage

OpenAI Dot identified the source questions, derived the midpoint obstruction, constructed the two-sided example and prepared this note.

## AI Reviewers

A separate OpenAI Dot mathematical research agent independently checked both original questions, the proof of the obstruction and the construction including the uniform tail estimates, and the scoped priority evidence.
