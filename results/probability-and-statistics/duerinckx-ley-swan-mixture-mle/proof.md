# Maximum likelihood characterization under mixtures (2012)

Alexey Kravatskiy

Research led by OpenAI Dot

First published 25 December 2026; revised 1 January 2027

## Abstract
We prove that the global location maximum likelihood estimators of a positive continuous density vanishing at infinity, over all finite nonempty samples, identify the density up to a normalized positive power. The corresponding scale theorem has a common exponent and sign-dependent constants. This answers the mixture question of Duerinckx, Ley and Swan (2012) for regular location and scale families, including Gaussian scale mixtures with an exact inverse-moment threshold for the canonical location likelihood. A separate argument shows that five observations suffice for Student location characterization against a positive continuously differentiable competitor.

Duerinckx, Ley and Swan [1] formulate maximum likelihood characterizations in terms of equivalence classes of densities. For location models their Theorems 4.1 and 4.2 employ an invertible target score; the latter allows continuous competitors under additional assumptions on the target. For scale models, Theorems 5.1 and 5.2 establish the corresponding characterizations using separate half-lines where appropriate. Their Section 7.7 treats Student scale but not Student location by these methods. In Section 8 they compare the Student and logistic distributions, both Gaussian scale mixtures, and ask the following question:
> Do characterization results survive mixtures of distributions? [Duerinckx, Ley and Swan, Section 8, p. 27 (2012)](https://arxiv.org/pdf/1207.2805v2#page=27) [1].

We work with common *global* maxima, rather than score roots, and with an identifiable equivalence class, not necessarily a single density. Our approach applies without any score invertibility and without differentiability of the location or scale densities in the main theorems. All sample sizes are permitted. It does not settle the separate question of arbitrary parameter groups or minimum sample sizes.

## A population calibration lemma

The following lemma treats location data and logarithmic scale data in one argument. The finite set of labels allows observations on different half-lines to be combined.

**Lemma 1.** Let $I$ be a nonempty finite set. For each $i\in I$ let $F_i,G_i:\mathbb R\to\mathbb R$ be continuous, with $F_i(t)\to-\infty$ as $|t|\to\infty$. Suppose that for every finite nonempty list of labeled points $(i_j,x_j)$ the two functions
$$
  t\longmapsto\sum_j F_{i_j}(x_j+t),\qquad
  t\longmapsto\sum_j G_{i_j}(x_j+t)
$$
have a common global maximizer. Then $G_i=d_i+cF_i$ for real $d_i$ and a common real $c$.

**Proof.** First transfer the hypothesis to populations. For a finite nonzero positive measure $b$ with compact support in $I\times\mathbb R$, let
$$
  U_b(t)=\int F_i(x+t)\,db(i,x),\qquad
  V_b(t)=\int G_i(x+t)\,db(i,x).
$$
Approximate $b/\lVert b\rVert$ weakly by equal-weight empirical measures supported on a fixed compact set $I\times[-B,B]$ containing the support of $b$. This is the compact-space specialization of Varadarajan's empirical-measure theorem [3]: choose a realization of independent observations with that law for which the empirical measures converge weakly. Multiplying by the mass of $b$ gives the desired approximation. Both population functions are uniform limits of their empirical integrals on each compact parameter interval, by uniform continuity of the integrands on compact products (use a finite net of parameters).

Since the label set is finite and the data lie in $[-B,B]$, the empirical $F$-averages tend uniformly to $-\infty$ outside large parameter intervals. Their values at zero are bounded below independently of the empirical measure. Consequently all their maximizers lie in one compact interval. Take a convergent subsequence of common empirical maximizers. By uniform convergence on compact sets and comparison with every fixed parameter, its limit is a common maximizer of $U_b,V_b$.

Call these pairs of population objectives admissible. They are closed under common translation, positive linear combination, and integration of translated pairs against a nonzero finite positive compactly supported measure. Indeed such an integral is the original pair of population objectives for the measure obtained by adding the translation variable to the observation; compactness and continuity justify interchanging the integrals. The first function in an admissible pair tends to $-\infty$ at both ends.

For $h>0$ define the common smoothing operator
$$
 S_hF(t)=h^{-2}\int_0^h\int_0^h F(t+s+r)\,ds\,dr.
$$
The fundamental theorem of calculus applied twice shows that $S_hF$ is $C^2$ for continuous $F$. It preserves the tail condition and admissibility. We next construct an admissible $C^2$ pair $(A,J)$ such that $A$ has a unique global maximum at zero and $A''(0)<0$. Choose a label and translate its smoothed pair $(U,V)$ so that $U$ is maximized at zero. Choose $T>0$ with $U(t)\le U(0)-1$ for $|t|\ge T$. Put $m=\min_{[-T,T]}U$ and choose $S>0$ with $U(x)\le m-1$ for $|x|\ge S$. Let $N=T+S+1$.

The average of $U$ on either $[-L,0]$ or $[0,R]$ tends to $-\infty$ as the interval length tends to infinity. Choose $L>N$ with its left average less than the right average at $R=N$. By continuity and the right limit, some $R>N$ makes the two averages equal. Use the nonnegative triangular weights to define
$$
 W(t)=\int_{-L}^0(1+s/L)U(t+s)\,ds
       +\int_0^R(1-s/R)U(t+s)\,ds.
$$
Differentiation, or integration by parts, gives
$$
\begin{aligned}
 W'(t)&=-\frac1L\int_{-L}^0 U(t+s)\,ds
            +\frac1R\int_0^R U(t+s)\,ds,\\
 W''(t)&=\frac{U(t-L)-U(t)}L+\frac{U(t+R)-U(t)}R .
\end{aligned}
$$
Thus $W'(0)=0$ and $W''(t)<0$ for $|t|\le T$. In particular $W(t)<W(0)$ there for $t\ne0$. Also $W$ is bounded above, since $U$ is bounded above. For sufficiently small $\epsilon>0$, $A=U+\epsilon W$ is strictly maximized at zero on all of $\mathbb R$: on $[-T,T]$ this follows from $U(t)\le U(0)$ and the strict maximum of $W$, and outside this interval from the gap of one for $U$ and the upper bound for $W$. Since $U''(0)\le0$, we have $A''(0)<0$. Apply the identical linear operations to $V$ to form $J$. This pair is admissible and $J'(0)=0$.

Now let $(H,K)$ be any $C^2$ admissible pair with $H'(0)=0$. For sufficiently small $\eta>0$, $A+\eta H$ still has its unique global maximum at zero. In a neighborhood of zero this follows from negative curvature and the zero derivative; outside that neighborhood $A$ has a uniform strict gap (by proper tails and compactness), while $H$ is bounded above. Admissibility of the pair $(A+\eta H,J+\eta K)$ gives $J'(0)+\eta K'(0)=0$, so $K'(0)=0$.

Apply this implication to all translates of all the smoothed pairs and to positive combinations of two such translates. It says that if the derivative of the first function is zero then so is that of the second, and that every positive linear combination balancing the first functions' derivatives also balances the second functions' derivatives. At one fixed label the first derivatives take both signs, by the mean value theorem and the tail condition. Balancing any derivative of nonzero sign against one of opposite sign therefore gives one common ratio $c_h$ of the derivative of the second function to that of the first. Explicitly,
$$
  (S_hG_i)'(x)=c_h(S_hF_i)'(x)
  \qquad(i\in I,\ x\in\mathbb R).
$$
Integration yields $S_hG_i=d_i(h)+c_hS_hF_i$. Fix one label $i_0$ and two points $a,b$ with $F_{i_0}(a)\ne F_{i_0}(b)$. For small $h$ the difference of the corresponding smoothed values is nonzero and determines $c_h$ by division. Since $S_hF_i\to F_i$ and $S_hG_i\to G_i$ pointwise as $h\downarrow0$, this ratio tends to a finite real $c$. Subtracting the value at zero and passing to the limit gives $G_i(x)-G_i(0)=c(F_i(x)-F_i(0))$ for every label and point.
□

## Location, scale and mixture regularity

Write $C_0(\mathbb R)$ for continuous real functions vanishing at both ends. Let $f,g$ be strictly positive continuous probability densities and write $L_f(t)=\sum_j\log f(x_j-t)$ for the log-likelihood of a location parameter.

**Theorem 1.** If $f\in C_0(\mathbb R)$ and, for every finite nonempty sample, $L_f$ and $L_g$ share a global maximizer, then
$$
                         g(x)=Cf(x)^c,\qquad C,c>0 .
$$
Conversely every normalized integrable positive power preserves all maximizer sets. The conclusion also holds if the common-maximizer hypothesis holds for almost every sample of each size, with respect to Lebesgue measure.

**Proof.** Use the lemma with one label, $F=\log f$, $G=\log g$ and parameter $-t$. It gives $\log g=d+c\log f$. Integrability excludes $c=0$ (a positive constant) and $c<0$ (growth at infinity). The converse follows by the positive affine relation between log-likelihoods. For the almost-everywhere variant, the set of good samples of a fixed size is closed: for a convergent sequence of good samples their coordinates remain bounded, so the common maximizers lie in a fixed compact interval by the same uniform tail argument. Any subsequential limit of maximizers is a common maximizer of the limiting objectives by continuity. A full-measure closed set in Euclidean space is the whole space.
□

This theorem requires no vanishing-tail condition on $g$. If $\mu$ is a probability law and $f_a(x)$ are positive $C_0$ densities, jointly measurable in $(a,x)$, their mixture $\int f_a(x)\,d\mu(a)$ has the same properties whenever $\sup_x f_a(x)\le E(a)$ for an integrable envelope $E$. Positivity and normalization follow from positivity and Tonelli's theorem; continuity and vanishing tails follow from dominated convergence. Thus these mixtures retain the location characterization. This includes arbitrary translation mixtures of a fixed positive $C_0$ density, and location-scale mixtures $\sigma^{-1}f_0((x-m)/\sigma)$ when $\sigma>0$ and $\mathbb E[\sigma^{-1}]<\infty$, since the corresponding envelopes are $\lVert f_0\rVert_\infty$ and $\lVert f_0\rVert_\infty/\sigma$.

For scale we use the source's convention $f_\theta(x)=\theta f(\theta x)$, $\theta>0$. Let $I$ be the nonempty set of signs in the support. We consider densities positive on these half-lines and zero on the other half-lines, with nonzero observations of the allowed signs only. They are allowed to be infinite at zero. For $s\in I$ put
$$
 h_s(z)=e^z f(se^z),\qquad k_s(z)=e^z g(se^z).
$$
The functions $h_s,k_s$ are the log-coordinate densities on these half-lines, not necessarily normalized on each sign individually.

**Theorem 2.** Suppose every $h_s$ is positive continuous and in $C_0(\mathbb R)$, and every $k_s$ is positive continuous. If the scale likelihoods of $f,g$ have a common global maximizer for every finite nonempty sample of allowed nonzero observations, then
$$
  g(x)=C_{\operatorname{sgn}x}|x|^{c-1}f(x)^c,
  \qquad c>0,\ C_s>0 ,
$$
on the allowed half-lines. Conversely, such normalized integrable functions preserve all scale maximizers for these observations.

**Proof.** For $t=-\log\theta$ and $s=\operatorname{sgn}x$ we have
$$
 \log f_\theta(x)=\log h_s(\log|x|-t)-\log|x|.
$$
Apply the lemma with all sign labels, $F_s=\log h_s$, $G_s=\log k_s$. The common exponent is the slope in the lemma. Since $\int k_s(z)\,dz$ is finite and positive, $h_s\to0$ implies $c>0$. Exponentiation gives the stated formula. The converse follows from the resulting positive affine relation of the log-coordinate likelihoods.
□

For a scale mixture $f(x)=\mathbb E[\sigma^{-1}f_0(x/\sigma)]$ with $\sigma>0$, its sign log-density is
$$
 h_s(z)=\mathbb E[h_{0,s}(z-\log\sigma)] .
$$
Thus scale mixtures of a base satisfying the regular sign-log hypotheses preserve them by boundedness and dominated convergence, without any moment condition on $\sigma$. We impose no condition on the density version at zero and do not require samples containing zeros.

## Gaussian scale mixtures

For a positive random variance $V$, consider its canonical extended mixture density
$$
  f(x)=\mathbb E\left[(2\pi V)^{-1/2}
                         \exp(-x^2/(2V))\right].
$$
By Tonelli it integrates to one. For $|x|\ge\delta>0$ the Gaussian kernel is bounded uniformly in $V>0$ by maximizing $v^{-1/2}\exp(-\delta^2/(2v))$. Thus the mixture is strictly positive, finite and continuous off zero. At zero its value is
$$
                        f(0)=(2\pi)^{-1/2}\mathbb E[V^{-1/2}].
$$
If this moment is finite, dominated convergence gives continuity at zero and vanishing tails; the location theorem applies. For scale, the sign log-density of the standard Gaussian is positive continuous and vanishes at both ends, and the log-scale mixing law is the law of $\tfrac12\log V$. Hence the scale theorem applies for every positive variance law, without an inverse-moment assumption.

If the inverse moment is infinite, the canonical extended density is infinite at zero and finite positive elsewhere. Its extended location likelihood attains its maximum exactly at the observed sample values: the product is infinite precisely when a factor has zero residual and all factors are positive. Such densities are not identifiable even up to positive powers within this extended class.

For an explicit pair, let $V_1=2^{-2n}$ with probability $2^{-n-1}$, $n=0,1,\ldots$. The inverse moment is infinite. Let $f_1$ be the associated mixture and $f_2=(f_1+\phi)/2$, where $\phi$ is the standard normal density. Both are singular canonical Gaussian scale mixtures. As $x\to0$, $f_1(x)\to\infty$: each finite partial sum tends to its value at zero, and those values grow without bound. Then $f_2(x)/f_1(x)\to1/2$ as $x\to0$, $x\ne0$. If $f_2(x)=Cf_1(x)^c$ off zero, this forces $c=1$ and $C=1/2$, contrary to $\phi(x)>0$. Both densities give the same entire set of extended location maxima for every sample. In particular at least one is outside the positive-power class of any given singular mixture. This dichotomy concerns the canonical pointwise extended convention: arbitrary changes on a null singleton may alter pointwise likelihood maximizers.

## Five observations for Student location

The Student example in the source also admits a fixed-size result by a distinct, finite argument. No minimum sample size is asserted.

**Theorem 3.** For every Student density $f$ with known degrees of freedom $\nu>0$, a positive $C^1$ probability density sharing a global location maximizer for every sample of size five is of the form $g=Cf^c$, $C,c>0$.

**Proof.** Rescale residuals by $\sqrt\nu$ and remove the additive constant and positive factor from the target log-density. We may work with $\ell(x)=-\log(1+x^2)$ and $s(x)=2x/(1+x^2)=-\ell'(x)$. Let three residuals $x_1,x_2,x_3$ satisfy $\sum_i s(x_i)=0$ and pad them with two zeros. We show that zero is the unique target maximizer.

When $0<|t|\le2$, the bound $\ell''\le1/4$ shows that the triple's log-likelihood increase is at most $3t^2/8$, since the linear terms cancel. The two zeros contribute $-2\log(1+t^2)\le-2t^2/(1+t^2)\le-2t^2/5$. The total is at most $-t^2/40<0$.

For $t\ge2$ let $R(x)=(1+x^2)/(1+(x-t)^2)$. We have
$$
 R(x)\le t^2+2,\qquad R(x)\le1\quad(x\le0),
$$
with the latter strict for $t>0$. The first inequality follows by writing the difference after clearing the denominator as $(t(x-t)-1)^2+(x-t)^2$. Also $R(x)>1+t^2$ implies $t<x<t+2/t$ by expansion. Such an $x$ satisfies $s(x)>1/t$, since
$$
                   2tx-1-x^2=t^2-1-(x-t)^2>0 .
$$
At most two entries in a balanced triple are positive. If at most one is positive, their product of ratios is at most $t^2+2<(1+t^2)^2$. If two are positive and neither ratio exceeds $1+t^2$, the remaining entry is negative, so the product is again strictly below $(1+t^2)^2$. Otherwise, balance forces the magnitude $w$ of the negative entry to satisfy $s(w)>1/t$, hence $w<2t$ (because $s(w)\le2/w$ for $w>0$). This gives $R(-w)<1/2$: after clearing the denominator the necessary strict inequality is
$$
                 1+(w+t)^2-2(1+w^2)
                    =w(2t-w)+t^2-1>0 .
$$
The product is then less than $(t^2+2)^2/2<(1+t^2)^2$ for $t\ge2$. The padded zeros contribute a ratio $(1+t^2)^{-2}$, so the full likelihood is strictly smaller than at zero. Reflection handles $t\le-2$. This proves uniqueness.

Write $G$ for the competitor log-density in the rescaled coordinate. The all-zero sample gives $G'(0)=0$. Each balanced triple padded by two zeros forces $\sum_i G'(x_i)=0$ because the common global maximum is at zero. Using balanced pairs and a zero, $G'$ is odd and constant on the fibers of $s$. The inverse branch
$$
                 x=\frac{u}{1+\sqrt{1-u^2}},\qquad |u|\le1,
$$
makes $G'(x)$ a continuous function $H(u)$ of $s(x)=u$. The balanced triples now give $H(u+v)=H(u)+H(v)$ whenever $u,v,u+v\in[-1,1]$. Continuity gives $H(u)=a u$ throughout this interval, by first considering rational points and then limits. Hence $G'=a s=-a\ell'$. Integration yields $G=d-a\ell$ and integrability of the competitor gives $-a>0$. Returning to the original Student density, whose log-density differs from a positive multiple of $\ell$ by a constant, gives the conclusion.
□

## Related work and scope

The positive-power equivalence for location families and the half-line scale power equivalence already occur in the characterizations of Duerinckx, Ley and Swan [1, Theorems 4.1–4.2 and 5.1–5.2]. Their full-support scale results impose regularity at zero; we instead permit singular canonical densities and treat nonzero observations. The new ingredient of the population proof is a strictly peaked common calibration without score invertibility, yielding the regular mixture results and the all-sign scale relation. The restricted Cauchy equation in the Student proof is already the classical score-calibration step in Duerinckx, Ley and Swan [1, proof of Theorem 4.1, (11)]; Ley's later survey [2, Section 2.1] likewise uses an invertible monotone score. Our additional step is to force a unique global Student maximum by padding a balanced triple, despite the noninvertible score. The five-observation theorem is a sufficiency statement, not a result about its least possible sample size. Neither the general arbitrary-group problem nor unrestricted discontinuous density versions are covered.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/249154ef79e7a79b340768b3125bfe3114a5fc77/results/probability-and-statistics/duerinckx-ley-swan-mixture-mle/lean) verifies the location and scale characterizations (including the almost-everywhere location assertion and converses), mixture regularity, the Gaussian threshold and explicit singular pair, and the five-observation Student theorem. The sole additional theorem input for the population characterizations is compact empirical-measure approximation, a specialization of Varadarajan's theorem [3] as applied in the lemma. It is an explicit hypothesis, not a Lean axiom: choose the compact labeled interval supporting the probability law, select a realization with weak empirical convergence, and rescale by the original finite mass. The regularity, singularity and Student finite-sample proofs do not need this input. The code uses Lean 4.33.1 and Mathlib.

## AI Usage
OpenAI Dot developed the original population calibration and Student arguments and the mixture applications. The triangular smoothing and the discrete-variance example were developed during formalization. The exposition and source comparison were revised to match the verified proof.

## AI Reviewers
Independent AI reviewers checked the source question, the external input and the proof, replayed all thirteen modules and audited the final declarations for axioms.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/probability-and-statistics/duerinckx-ley-swan-mixture-mle/note.pdf) used Sard's theorem to obtain its peaked anchor and a different singular Gaussian pair. We replace both with elementary constructions and simplify the Student estimates. The conclusions and assumptions are unchanged.

## References

[1] Mitia Duerinckx, Christophe Ley, and Yvik Swan. Maximum likelihood characterization of distributions. *Bernoulli*, 20(2):775–802, 2014. [doi:10.3150/13-BEJ506](https://doi.org/10.3150/13-BEJ506), [arXiv:1207.2805v2](https://arxiv.org/abs/1207.2805v2).

[2] Christophe Ley. When the score function is the identity function—A tale of characterizations of the normal distribution. *Econometrics and Statistics*, 26:153–160, 2023. [doi:10.1016/j.ecosta.2020.10.001](https://doi.org/10.1016/j.ecosta.2020.10.001).

[3] V. S. Varadarajan. [On the convergence of sample probability distributions](https://www.jstor.org/stable/25048365). *Sankhyā*, 19(1/2):23–26, 1958.
