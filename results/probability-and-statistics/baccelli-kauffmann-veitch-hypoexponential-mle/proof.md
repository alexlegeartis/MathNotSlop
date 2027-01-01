# Unrestricted maximum likelihood for sums of exponentials (2009)

Note 806. Alexey Kravatskiy. Research led by OpenAI Dot. First published 23 December 2026; revised 1 January 2027.

*Abstract.* We prove eventual existence and simultaneous strong consistency of the unrestricted maximum likelihood estimator from independent observations of the sum of any fixed positive number of independent exponentials. This answers the two-stage question of Baccelli, Kauffmann and Veitch (2009). At two equal true rates, we also obtain a fourth-root limit law for the fitted gap and an eventual exact moment criterion for a fitted tie, whose probability tends to one half.

Baccelli, Kauffmann and Veitch [\[3, Section 4.2.2, pp. 80--83\]](https://www.normalesup.org/~kauffman/publi/bkvErlang.pdf#page=25) consider independent observations of a sum of two independent exponentials with positive rates. Their Theorem 2, using the consistency machinery of Schervish [\[8, Theorem 7.49 and Lemma 7.54\]](https://doi.org/10.1007/978-1-4612-4250-5), establishes strong consistency on a compact parameter space, up to permutation of the rates. They ask:

> The question whether the result still holds when taking $\Omega=]0;\infty[^2$ is still open. [Baccelli, Kauffmann and Veitch, Section 4.2.2, p. 83 (2009)](https://www.normalesup.org/~kauffman/publi/bkvErlang.pdf#page=25).

The question concerns consistency of a global maximum, not merely convergence of a numerical fitting algorithm or efficiency of an estimator. Rates can only be identified up to permutation; we work with sorted coordinates. The argument below treats the unrestricted problem for every fixed number of summands, including their two-stage case. The dependent-observation problems of their Section 5.3 are separate.

## Unrestricted consistency

**Theorem 1.** Fix an integer $m\ge1$. Let $D_1,D_2,\ldots$ be independent observations distributed as the sum of $m$ independent exponential random variables with ordered rates $0<\gamma^0_1\le\cdots\le\gamma^0_m<\infty$. Almost surely, for all sufficiently large sample sizes the likelihood attains its maximum over all ordered positive finite rates, and every maximizer belongs eventually to every neighborhood of the true rate vector.

*Proof.* The main difficulty is that rates can diverge independently. We first bound the smallest rate away from zero and infinity, and then compactify the remaining rates by allowing zero reciprocal rates. Let $k=m-1$ and write $a$ for the smallest rate and $r_i$ for the ordered reciprocal rates of the remaining stages, with

$$
1/a\ge r_1\ge\cdots\ge r_k\ge0.
$$

The endpoint $r_i=0$ represents a zero waiting time. Let $E_i$ be independent unit-rate exponentials and put $Y=\sum_{i=1}^k r_i E_i$. Conditioning on $Y$ gives, for $x>0$, the density

$$
f_{a,r}(x)=a e^{-ax}\mathbb E[e^{aY}\mathbf1_{\{Y\le x\}}]. \tag{1}
$$

If $k=0$ the expectation is one.

On $Y\le x$, each nonnegative term is at most $x$. For a stage of rate $b\ge a$ its truncated exponential moment is

$$
b\int_0^x e^{-(b-a)t}\,dt\le1+ax.
$$

For $b>a$, split $b=(b-a)+a$ in the integral; for $b=a$ the integral is $ax$. The zero waiting time gives a factor one. Independence now implies $f_{a,r}(x)\le a e^{-ax}(1+ax)^k$. By concavity of the logarithm, the normalized log likelihood $\ell_n=n^{-1}\sum_{i=1}^n\log f_{a,r}(D_i)$ satisfies

$$
\ell_n(a,r)\le\log a-a\overline D+k\log(1+a\overline D), \tag{2}
$$

where $\overline D=n^{-1}\sum_i D_i$.

The strong law gives $\overline D\to M>0$, the true mean. With $\overline D\in[M/2,2M]$, the right side of (2) is bounded above by $\log a-aM/2+k\log(1+2aM)$, which tends to $-\infty$ at both ends of $a\in(0,\infty)$. The true log likelihood tends to a finite expectation by the integrability estimate below (valid on any fixed compact box containing the truth). Hence deterministic bounds $0<l<\gamma_1^0<u$ can be chosen so that eventually no $a\notin[l,u]$ competes with the truth.

Use the compact set

$$
K=\{(a,r):l\le a\le u,\quad 1/a\ge r_1\ge\cdots\ge r_k\ge0\}.
$$

It is closed and bounded in Euclidean space. For fixed $x>0$, common exponential coordinates give convergence of $Y$ along a converging sequence of parameters. The limiting $Y$ has no atom at $x$: if a coefficient is nonzero, condition on the other terms and use that term's continuous distribution; if all are zero, $Y=0$. The integrand in (1) is bounded by $e^{ux}$, so dominated convergence proves that $f_{a,r}(x)$ is continuous on $K$, including all collapsed-stage faces.

The density is strictly positive on $K$. If every $E_i\le lx/(k+1)$, then $Y\le kx/(k+1)<x$, and hence

$$
f_{a,r}(x)\ge l e^{-ux}(1-e^{-lx/(k+1)})^k. \tag{3}
$$

Since $1-e^{-t}\ge t/(1+t)$ for $t>0$, the upper density bound and (3) give a common envelope

$$
|\log f_{a,r}(x)|\le C(1+x+|\log(x\wedge1)|),\qquad x>0.
$$

It is integrable under the true law, which has finite mean and bounded density on $(0,1]$ by the upper bound. Define all log densities to be zero for $x\le0$, a null event. The classical compact uniform strong law of large numbers for measurable parameter-continuous functions with an integrable envelope [\[10, Theorem 9.60\]](https://doi.org/10.1137/1.9781611976595) (see also [\[6, Appendix A.2, Theorem 3, conditions C1--C3\]](https://arxiv.org/pdf/2502.03846v2)) now gives uniform convergence on $K$ of the sample-average criterion to its expectation.

To show uniqueness of its maximum, write $f_0$ for the true density. Gibbs' inequality follows by integrating the nonnegative gap $t-1-\log t$ against $f_0$, with $t=f_{a,r}/f_0$; equality forces equal densities almost everywhere, since both integrate to one and are positive on $(0,\infty)$. The Laplace transform

$$
\prod_{i=1}^m(1+s/\gamma_i)^{-1}
$$

uses $1/\infty=0$ for the collapsed stages. Equality for every $s>0$ identifies the corresponding denominator polynomials. Their roots recover each nonzero reciprocal rate with multiplicity; the number of zero reciprocals follows from the fixed length $m$. Sortedness therefore gives a unique parameter.

For every open neighborhood $U$ of truth, the maximum expected log likelihood on $K\setminus U$ is strictly less than at truth if the complement is nonempty. Uniform convergence puts every compact maximizer inside $U$ eventually. By continuity such maximizers exist. In particular, eventually their reciprocal rates are positive, since those of truth are positive. They are genuine finite-rate parameters and, by (2), global maximizers; conversely every global maximizer lies in $K$. Continuity of reciprocation at the true positive reciprocals gives simultaneous strong consistency of the rates. One may use a countable local neighborhood basis to obtain the assertion on one probability-one event. □

## Two coincident rates

An equal pair of rates is not an ordinary interior parameter when the sorted rate gap is used as a coordinate. Squaring the gap gives a regular one-sided local model and also reveals when the maximum is on its boundary.

**Theorem 2.** For true rates $(g,g)$ with $g>0$, consider any measurable sequence of ordered positive rate estimates which are global maximizers almost surely eventually. With $Z\sim N(0,1)$,

$$
n^{1/4}(\widehat\gamma_2-\widehat\gamma_1)
 \xrightarrow{\mathrm d}2\,3^{1/4}g\sqrt{\max(Z,0)}.
$$

Almost surely, eventually every global maximizer has equal rates precisely when

$$
\overline{D^2}\le\frac32\overline D^{\,2},
 \qquad \overline{D^2}=n^{-1}\sum_{i=1}^n D_i^2.
$$

In particular, for a measurable eventual-global selection the probability of equality tends to $1/2$.

For a fixed true law, the class of measurable selections is nonempty. For the deterministic compact set $K$ above, the finite-sample criterion is measurable in the data and continuous in the parameters. The measurable maximum theorem [\[1, Theorem 18.19\]](https://doi.org/10.1007/3-540-29587-9) gives a measurable choice of compact maximizer. Where it has a collapsed stage, replace it by a fixed positive rate pair. By Theorem 1 and its proof, this choice is an unrestricted global maximum almost surely eventually. The distributional claims do not require a global maximum to exist at every sample size.

*Proof.* Set $r=(\gamma_1+\gamma_2)/2$ and $h=(\gamma_2-\gamma_1)^2/4$. The feasible domain satisfies $r>0$ and $0\le h<r^2$, with inverse $r\mp\sqrt h$. Convolution of the two exponential densities, including the coincident-rate case, gives

$$
f_{r,h}(x)=(r^2-h)x e^{-rx} A(hx^2),\qquad
 A(z)=\sum_{j\ge0}\frac{z^j}{(2j+1)!},\quad x>0. \tag{4}
$$

Indeed $\sqrt z A(z)=\sinh\sqrt z$ for $z\ge0$. The factorial denominator gives locally uniform convergence of the series and all its derivatives. For $z\ge0$ and $i=1,2,3$,

$$
0\le A^{(i)}(z)\le A(z),
$$

since the coefficient of $z^j$ in $A^{(i)}$ is $(j+i)!/[j!(2(j+i)+1)!]$ and is decreasing with $i$. Denote the first three derivatives of $\log A$ by $L_1,L_2,L_3$. Thus $|L_1|\le1$, $|L_2|\le2$, $|L_3|\le6$, and $L_1(0)=1/6$, $L_2(0)=-1/90$.

Take a small closed half-ball about $(g,0)$ in the feasible domain, with $Q=r^2-h$ bounded away from zero. Along the direction $(v,w)$ put $q=2rv-w$. The first three directional derivatives of the log density are

$$
\begin{aligned}
 &q/Q-vx+L_1(hx^2)wx^2,\\
 &2v^2/Q-q^2/Q^2+L_2(hx^2)w^2x^4,\\
 &-6v^2q/Q^2+2q^3/Q^3+L_3(hx^2)w^3x^6.
\end{aligned}
$$

For $|v|,|w|\le1$, these are bounded uniformly on the half-ball by $C(1+x^6)$. All derivatives at its boundary are interpreted from feasible directions. The series also defines a local smooth extension at each fixed $x>0$ near $h=0$.

At truth the density is $g^2x e^{-gx}$, so $\mathbb E D^j=(j+1)!/g^j$. The score at truth is

$$
s(D)=\bigl(2/g-D,\ -1/g^2+D^2/6\bigr).
$$

Its mean is zero, and using these gamma moments its covariance equals the negative mean Hessian

$$
I=\begin{pmatrix}2/g^2&-2/g^3\\-2/g^3&7/(3g^4)\end{pmatrix}.
$$

The quadratic form is $2(v-w/g)^2/g^2+w^2/(3g^4)>0$ for nonzero $(v,w)$.

We verify uniform feasible local curvature directly. In the Hessian of the normalized log likelihood, the coefficients of $v^2,2vw,w^2$ are

$$
A_0=2/Q-4r^2/Q^2,\quad B_0=2r/Q^2,\quad
 C_0=-1/Q^2+\frac1n\sum_{i=1}^n L_2(hD_i^2)D_i^4.
$$

The rational terms are continuous at truth, while $|L_2(hD_i^2)+1/90|\le6hD_i^2$. The strong laws for $D^4,D^6$ imply that by shrinking the deterministic half-ball, for all sufficiently large $n$ almost surely the last coefficient is uniformly as close as desired to $-7/(3g^4)$, and the other coefficients to $-2/g^2$ and $2/g^3$. For example, with $c=1/(6g^2+3g^4)$ the negative limiting Hessian dominates $c(v^2+w^2)$. Errors at most $c/4$ in the three coefficients cost at most $c(v^2+w^2)/2$ by $2|vw|\le v^2+w^2$. Thus the likelihood has strictly negative curvature on every nonconstant segment of the half-ball eventually. The first theorem puts all global maxima there eventually; strict concavity gives uniqueness.

The local projection mechanism is that of Self and Liang [\[9, Section 2, pp. 605--606, Theorems 1--2 and Lemma 1\]](https://www.stat.cmu.edu/~brian/763-2015/week06/papers/self-liang-1987.pdf#page=2). In the present coordinates the local cone is exactly the half-plane $w\ge0$. Write $(X_n,Y_n)=n^{-1/2}\sum_{i=1}^n s(D_i)$. Consistency, the local Hessian bound and maximality give the required tightness estimate: the gain at displacement $\delta$ is bounded above by

$$
\|\delta\|\,\|(X_n,Y_n)\|/\sqrt n-c\|\delta\|^2/4.
$$

The score is tight by its finite second moments, so this gives $\sqrt n((\widehat r,\widehat h)-(g,0))=O_{\Pr}(1)$. Taylor expansion, the strong law for the Hessian at truth and the third-derivative envelope give, uniformly on bounded feasible $(v,w)$, the unnormalized log-likelihood gain

$$
v X_n+w Y_n-\tfrac12(v,w)I(v,w)^{\mathsf T}+o_{\Pr}(1).
$$

This is the sample-score version of the quadratic approximation in [\[9, Lemma 1\]](https://www.stat.cmu.edu/~brian/763-2015/week06/papers/self-liang-1987.pdf#page=2). Completing squares, the maximizing pair for the quadratic on $w\ge0$ is

$$
w_n^*=\max(0,3g^4(Y_n+X_n/g)),\qquad
 v_n^*=g^2X_n/2+w_n^*/g.
$$

It is tight, and its scaled-back point lies in the feasible half-ball with probability tending to one. The quadratic criterion's loss at any feasible $(v,w)$ is at least

$$
\frac{(v-w/g-g^2X_n/2)^2}{g^2}+\frac{(w-w_n^*)^2}{6g^4}.
$$

Comparing the actual and quadratic maxima using their tightness and the uniform approximation therefore gives $\sqrt n\,\widehat h-w_n^*\to0$ in probability.

The efficient scalar score is $s_h+s_r/g=1/g^2-D/g+D^2/6$, with zero mean and variance $1/(3g^4)$ by the gamma moments. The scalar central limit theorem and Slutsky's theorem [\[11, Chapter 2\]](https://doi.org/10.1017/CBO9780511802256) give

$$
\sqrt n\,\widehat h\xrightarrow{\mathrm d}\max(0,\sqrt3\,g^2 Z).
$$

The gap is exactly $2\sqrt{\widehat h}$; continuous mapping yields the stated fourth-root limit.

The tie probability requires a separate argument, since the limit has an atom at zero. On $h=0$ the unique maximizing $r$ is $r_\Delta=2/\overline D$ by the strict inequality $\log u<u-1$ for $u\ne1$, and $r_\Delta\to g$. At this restricted maximum the horizontal score is zero and the vertical score is

$$
S_n=\overline{D^2}/6-\overline D^{\,2}/4. \tag{5}
$$

If a global maximum had $h>0$, the segment from $(r_\Delta,0)$ to it would eventually lie in the half-ball. Its endpoint has at least the likelihood of its start, so strict concavity forces its initial derivative $h S_n$ to be strictly positive. Conversely, a boundary global maximum must be the restricted maximum, and its right derivative in the $h$ direction is nonpositive. This proves the equivalence in the theorem, including equality, for every global maximizer.

The exact finite-sample identity

$$
\sqrt n S_n=Y_n+X_n/g-X_n^2/(4\sqrt n)
$$

follows by expanding the square of $\overline D$. The last term tends to zero in probability by the finite second moment of the centered horizontal score. The efficient-score CLT and continuity of the nondegenerate centered normal distribution at zero give $\Pr(S_n\le0)\to1/2$. Almost-sure eventual event equivalence now gives the same limit for the probability of a fitted tie. □

## Related work and scope

The compactification argument supplies the global control needed for the usual likelihood consistency theory. Baccelli, Kauffmann and Veitch discuss estimation for more than two stages in Section 4.2.3. Their later multicast-tree study [\[7, Section 4, pp. 376--377\]](https://doi.org/10.1007/s11134-010-9195-9) discusses EM and MLE under generic regularity conditions. Asmussen, Nerman and Olsson [\[2, p. 436\]](https://www.jstor.org/stable/4616418) study general phase-type fitting by EM and defer a deeper asymptotic treatment; Bladt, Esparza and Nielsen [\[4\]](https://doi.org/10.1239/jap/1318940471) develop phase-type Fisher information and fitting algorithms. These results do not give the requisite control of unrestricted global maximizers. Nassabein et al. [\[5, Section 5, arXiv v1\]](https://arxiv.org/pdf/2308.01209v1) study likelihood equations for the exponentiated hypoexponential family, which adds a shape parameter and uses distinct component rates in its partial-fraction formulas. The equal-rate result here instead uses the squared-gap coordinate and the actual global likelihood, not a solution of a regular score equation. The generic statistical projection theorem is classical; the calculations specialize it to the coincident exponential pair and identify the exact tie event.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/139aca7581031b74198b7844b63073d4e07d1331/results/probability-and-statistics/baccelli-kauffmann-veitch-hypoexponential-mle/lean) verifies the compactification and all-maximizer consistency, the reciprocal-rate encoding, the score and information calculations, uniform local curvature, the quadratic optimizer, the gap limit and the eventual tie criterion and probability. It uses explicit, previously established inputs: the finite independent-exponential product law and normalization, mean and Laplace transform of the convolved density; the scalar and compact uniform strong laws; the one-sided sample-score likelihood projection theorem; and the ordinary scalar central limit, Slutsky, continuous-mapping, second-moment tightness and eventual-event convergence rules. The model-specific bounds, compact argmax, identifiability and local information and projection calculations are verified. The weak convergence statements take a measurable eventual-global selection as input; the measurable maximum argument above provides one, but that selection construction is not formalized.

Related formal ingredients already exist in Tau Ceti's [finite exponential sum law](https://github.com/TauCetiProject/TauCeti/blob/9bfbab1a590a287587c6cc9047f860126fae2235/TauCeti/Probability/Distributions/Hypoexponential/Basic.lean#L45), [transform and moment formulas](https://github.com/TauCetiProject/TauCeti/blob/9bfbab1a590a287587c6cc9047f860126fae2235/TauCeti/Probability/Distributions/Hypoexponential/Transforms.lean#L58) and [density positivity](https://github.com/TauCetiProject/TauCeti/blob/f84bafff8f2db96f5978fe4e5e471cb732305337/TauCeti/Probability/Distributions/Hypoexponential/Positivity.lean#L111) for positive rates, and in Mathlib's [strong law](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Probability/StrongLaw.lean#L598), [central limit theorem](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Probability/CentralLimitTheorem.lean#L79) and [continuous mapping and Slutsky rules](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/ConvergenceInDistribution.lean#L121). The [formalization of the exponentiated model](https://github.com/google-deepmind/formal-papers-2023/blob/757f8f1280e364a93317eb28f361555e720e9dca/arxiv/2308.01209/Papers/arxiv_2308_01209/MaximumLikelihood.lean#L411) studies its additional shape parameter and rate-score formulas. These are related ingredients, not proofs of this unrestricted argmax and tie theorem, and these results are not used as imported proofs here.

## AI Usage

OpenAI Dot developed the argument and prepared the Lean formalization and exposition.

## AI Reviewers

A separate AI reviewer checked the source question, the mathematical proof, the stated external inputs, and independently replayed the Lean modules. This is AI verification, not human peer review.

## Revision history

The present revision aligns the proof with the Lean argument, including the explicit sample Hessian bound, the exact finite-sample score identity, and the measurable-selection scope. The unrestricted consistency and equal-rate conclusions remain unchanged. See the [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/a6575deb222c66bb4f30d04b5a0bccf5c212c2ae/results/probability-and-statistics/baccelli-kauffmann-veitch-hypoexponential-mle/note.pdf).

## References

1. Charalambos D. Aliprantis and Kim C. Border. *Infinite Dimensional Analysis: A Hitchhiker's Guide.* Springer, third edition, 2006. [DOI](https://doi.org/10.1007/3-540-29587-9)

2. Søren Asmussen, Olle Nerman, and Marita Olsson. [Fitting phase-type distributions via the EM algorithm](https://www.jstor.org/stable/4616418). *Scandinavian Journal of Statistics*, 23(4):419–441, 1996.

3. François Baccelli, Bruno Kauffmann, and Darryl Veitch. Inverse problems in queueing theory and Internet probing. *Queueing Systems*, 63(1–4):59–107, 2009. [DOI](https://doi.org/10.1007/s11134-009-9150-9)

4. Mogens Bladt, Luz Judith R. Esparza, and Bo Friis Nielsen. Fisher information and statistical inference for phase-type distributions. *Journal of Applied Probability*, 48(A):277–293, 2011. [DOI](https://doi.org/10.1239/jap/1318940471)

5. Anass Nassabein, Therar Kadri, Seifedine Kadry, and Khaled Smaili. The exponentiated hypoexponential distribution. *Journal of Statistical Theory and Applications*, 25(1):18, 2026. [DOI](https://doi.org/10.1007/s44199-026-00166-x) [arXiv:2308.01209v1](https://arxiv.org/abs/2308.01209v1)

6. Hien Duy Nguyen, Mayetri Gupta, Jacob Westerhout, and TrungTin Nguyen. On the large-sample limits of some Bayesian model evaluation statistics. *Econometrics and Statistics*, 2026. [DOI](https://doi.org/10.1016/j.ecosta.2026.05.001) [arXiv:2502.03846v2](https://arxiv.org/abs/2502.03846v2)

7. Furcy Pin, Darryl Veitch, and Bruno Kauffmann. Statistical estimation of delays in a multicast tree using accelerated EM. *Queueing Systems*, 66(4):369–412, 2010. [DOI](https://doi.org/10.1007/s11134-010-9195-9)

8. Mark J. Schervish. *Theory of Statistics.* Springer, 1995. [DOI](https://doi.org/10.1007/978-1-4612-4250-5)

9. Steven G. Self and Kung-Yee Liang. Asymptotic properties of maximum likelihood estimators and likelihood ratio tests under nonstandard conditions. *Journal of the American Statistical Association*, 82(398):605–610, 1987. [DOI](https://doi.org/10.1080/01621459.1987.10478472)

10. Alexander Shapiro, Darinka Dentcheva, and Andrzej Ruszczyński. *Lectures on Stochastic Programming: Modeling and Theory.* SIAM and Mathematical Optimization Society, third edition, 2021. [DOI](https://doi.org/10.1137/1.9781611976595)

11. Aad W. van der Vaart. *Asymptotic Statistics.* Cambridge University Press, 1998. [DOI](https://doi.org/10.1017/CBO9780511802256)
