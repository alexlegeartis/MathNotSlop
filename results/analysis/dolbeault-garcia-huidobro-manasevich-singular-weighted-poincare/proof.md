# A weighted Poincaré inequality in the singular range (2019)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## Abstract

A weighted Poincaré estimate for the periodic $p$-Laplacian holds throughout the singular range $1<p<2$, with the explicit coefficient $1/\pi^2$. The sharp replacement coefficient is strictly smaller than both spectral constants appearing in Dolbeault, García-Huidobro and Manásevich's earlier work.

## Original question

Jean Dolbeault, Marta García-Huidobro and Raúl Manásevich, *Interpolation inequalities in $W^{1,p}(\mathbb S^1)$ and carré du champ methods*, [arXiv:1902.01063v1, p. 15](https://arxiv.org/pdf/1902.01063v1#page=15), Discrete and Continuous Dynamical Systems 40(1) (2020), 375–394, [DOI](https://doi.org/10.3934/dcds.2020014), p. 389, ask whether there is an analogue of their weighted Poincaré estimate in the singular range $1<p<2$. Their [2023 revised author copy, p. 15](https://www.ceremade.dauphine.fr/~dolbeaul/Preprints/Fichiers/DoGHMa-2019-2023-r.pdf#page=15) repeats the question. Their Lemma 2.1 (published Lemma 1) and equation (5) establish, for $p>2$,

$$
\int_{\mathbb S^1}u^{2-p}(\mathcal L_pu)^2\,d\sigma
\ge \lambda_1(p)\frac{\|u'\|_p^{2(p-1)}}{\|u\|_p^{p-2}},
$$

on the nonnegative nonzero $W^{2,p}$ class, where $\mathcal L_pu=(|u'|^{p-2}u')'$, $d\sigma=dx/(2\pi)$ and norms are taken in this probability measure. The original question requests the existence of an analogous estimate, not the numerical determination of the sharp constant.

## Theorem and proof

For every $1<p<2$ and every nonnegative, nonzero periodic $u\in W^{2,p}(\mathbb S^1)$ in the natural domain where the left-hand side is defined, the following analogue holds:
$
\tag{1}
 B(u):=\int_{\mathbb S^1} u^{2-p}|\mathcal L_pu|^2\,d\sigma
 \ \ge\ \frac1{\pi^2}\,\|u'\|_p^{2(p-1)}\|u\|_p^{2-p}.
$
In fact the estimate holds in the larger nonnegative $W^{1,p}$ weighted-energy class: on the open set $U=\{u>0\}$, require the flux $w=|u'|^{p-2}u'$ to have a local weak derivative, and interpret $B=\int_U u^{2-p}|w'|^2\,d\sigma$, with $B=+\infty$ if the local derivative is not in $L^2_{\mathrm{loc}}(U)$. This is a natural extended-valued definition; whenever the usual weak $p$-Laplacian square integral exists, these agree. The proof treats zero sets directly and therefore does not require strict positivity. In particular it applies to all positive smooth functions for which the left side is finite, and to the source's $W^{2,p}$ class under the standard weak-derivative interpretation. Because $p<2$, a smooth $u$ can have a singular flux at a critical point; a finite left side is not presumed for every smooth $u$.

Let $C_p$ be the supremum of all constants valid in (1) with $1/\pi^2$ replaced by $C_p$, either on this natural class or on the source's nonnegative $W^{2,p}$ class. In both conventions,
$
\tag{2}
 0<\pi^{-2}\le C_p<\lambda_1^\star(p)<\lambda_1(p).
$
In particular the literal coefficient $\lambda_1(p)$ of Eq. (5) cannot be carried over, nor can one simply replace it by the near-constant linearized coefficient $\lambda_1^\star(p)$. This strict obstruction is proved for strictly positive $C^2$ functions with continuous weak $p$-Laplacian.

### Coercivity by the minimum of $u$

Suppose $B<\infty$ and $u$ is nonconstant; constant $u$ is immediate. Let
$
 m=\min_{\mathbb S^1}u,\qquad M=\max_{\mathbb S^1}u,\qquad
 R=M-m>0,\qquad A=\int|u'|^p\,d\sigma.
$
These extrema are defined by the continuous Sobolev representative, and $M>0$. For $s>m$, the function
$
 H(s)=s^{p-2}(s-m)^2
$
is nondecreasing, since
$
 H'(s)=s^{p-3}(s-m)\,[p s+(2-p)m]\ge0.
$
If $m=0$, extend $H$ continuously at zero by $H(0)=0$. Thus
$
 \int u^{p-2}(u-m)^2\,d\sigma\le R^2 M^{p-2}
 \le R^2\|u\|_p^{p-2},
$
where the last inequality uses $M\ge\|u\|_p$ and the negative exponent $p-2$. At zeros the integrand is interpreted continuously as zero.

The two arcs of the circle connecting a minimum point with a maximum point each have total variation at least $R$. As $d\sigma$ is normalized,
$
 2R\le\int_0^{2\pi}|u'|\,dx
 =2\pi\|u'\|_{1}\le2\pi\|u'\|_p.
$

If $u>0$ everywhere, periodic integration by parts and weighted Cauchy–Schwarz give
$
 A=-\int (u-m)w'\,d\sigma,\qquad
 A^2\le B\int u^{p-2}(u-m)^2\,d\sigma.
$
This also has a rigorous cutoff proof even when $m=0$: for $m<\delta<M$, $v_\delta=(u-\delta)_+$ is a $W^{1,p}$ test function with support compactly contained in $U$. The support assertion follows from continuity and $\delta>0$. Since $w\in L^{p'}$ and $w'\in L^2_{\rm loc}(U)$ for $B<\infty$, compactly supported smooth approximations to $v_\delta$ in $W^{1,p}$ and in the uniform norm justify
$
 \int_{\{u>\delta\}}|u'|^p\,d\sigma
 =-\int_U (u-\delta)_+ w'\,d\sigma.
$
We may apply weighted Cauchy–Schwarz on $U$. Pointwise $(u-\delta)_+\le u-m$, and therefore
$
 \left(\int_{\{u>\delta\}}|u'|^p\,d\sigma\right)^2
 \le B R^2\|u\|_p^{p-2}.
$
As $\delta\downarrow m$, the left side increases to $A^2$, because the weak derivative of a one-dimensional absolutely continuous function vanishes almost everywhere on each level set, including $\{u=m\}$. The compact-support argument also covers $m>0$ if desired. The last equality and estimate do not assume that the flux has a global square-integrable derivative across zeros.

Combining the estimates,
$
 A^2\le B\pi^2\|u'\|_p^2\|u\|_p^{p-2}.
$
Since $u$ is nonconstant, $\|u'\|_p>0$. As $A=\|u'\|_p^p$, division proves (1).

### Both natural spectral constants are too large

As the source defines them, put
$
 \lambda_1=\inf_{\int v=0,\,v\not\equiv0}
 \frac{\|v'\|_p^2}{\|v\|_p^2},\qquad
 \lambda_1^\star=\inf_{\int v=0,\,v\not\equiv0}
 \frac{\|v'\|_p^2}{\|v\|_2^2}.
$
Both infima are positive and are attained by nonzero mean-zero $W^{1,p}$ functions. For example, any continuous mean-zero nonconstant $v$ has a zero and hence $\|v\|_\infty\le 2\pi\|v'\|_p$, giving positivity. For each normalized minimizing sequence ($\|v\|_p=1$ or $\|v\|_2=1$), bounded $\|v'\|_p$ and the zero-mean condition yield a uniformly bounded, equicontinuous family by the one-dimensional Hölder estimate $|v(x)-v(y)|\le \|v'\|_{L^p(dx)}|x-y|^{1-1/p}$. Weak compactness of the derivative in $L^p$, uniform convergence on a subsequence, and weak lower semicontinuity give a minimizer with the same norm and mean constraint. For a minimizer of $\lambda_1$, $\|v\|_p<\|v\|_2$ strictly, since $1<p<2$, $d\sigma$ is a probability measure, and $|v|$ cannot be constant almost everywhere for a continuous nonzero mean-zero function. Inserting that minimizer into the $\lambda_1^\star$ quotient gives $\lambda_1^\star<\lambda_1$, as already observed in substance in the source Appendix A.

Now choose a minimizer $v$ for $\lambda_1^\star$ with $\|v\|_2=1$, $\int v\,d\sigma=0$. Let $D=\|v'\|_p$, so $D^2=\lambda_1^\star$. For real periodic test functions $h$ of mean zero, differentiating the quotient (equivalently minimizing $\int |v'|^p$ under fixed $L^2$ norm) yields
$
 \int |v'|^{p-2}v'h'\,d\sigma=D^p\int v h\,d\sigma.
$
Subtracting the mean of an arbitrary test function gives the same identity without a mean restriction, because the left side is unchanged and $\int v=0$. Hence $\mathcal L_pv=-D^p v$ weakly on the circle. This also gives a regular representative: its flux $|v'|^{p-2}v'$ is continuously differentiable, with derivative $-D^p v$, since $v$ is continuous. The inverse flux map $z\mapsto\operatorname{sgn}(z)|z|^{1/(p-1)}$ is $C^1$ on all of $\mathbb R$ for $1<p<2$. Consequently $v\in C^2$ and its weak $p$-Laplacian is continuous, even at critical points.

Choose a real, nonzero $\varepsilon$ with $|\varepsilon|\|v\|_\infty<1$ and $\varepsilon\int v^3\,d\sigma\le0$ (choose either sign if the integral is zero), and put $u_\varepsilon=1+\varepsilon v>0$. Then $\mathcal L_pu_\varepsilon=-|\varepsilon|^{p-2}\varepsilon D^p v$, and the weighted quotient is exactly
$
 \frac{B(u_\varepsilon)}
 {\|u_\varepsilon'\|_p^{2(p-1)}\|u_\varepsilon\|_p^{2-p}}
 = D^2\,\frac{\int(1+\varepsilon v)^{2-p}v^2\,d\sigma}
 {\|1+\varepsilon v\|_p^{2-p}}.
$
Under the probability measure $v^2\,d\sigma$, the function $s\mapsto s^{2-p}$ is concave for $s>0$ and
$
 \int (1+\varepsilon v)^{2-p} v^2\,d\sigma
 \le \left(1+\varepsilon\int v^3\,d\sigma\right)^{2-p}\le1.
$
The probability measure $d\sigma$ and strictly convex $s\mapsto s^p$ give $\|1+\varepsilon v\|_p>1$, because its positive input is nonconstant with mean one. Thus the quotient is strictly below $D^2=\lambda_1^\star$. This proves the strict upper bound of (2) for a test function in the original $W^{2,p}$ class, as claimed.

No exact value of $C_p$ asserted. The positive constant in (1) answers the existence question in the original wording. The strict counterexample interprets the possible alternative reading that the old coefficient itself might survive. These are linked aspects of the one question, not separate counts. Results use the normalized measure consistently. 

## Related work

The original Appendices A–B already compare the spectral constants $\lambda_1$ and $\lambda_1^\star$ and characterize the associated extremizers via periodic equations; the original Section 4 also discusses near-constant perturbations. These antecedents are credited. The later Dolbeault–García-Huidobro–Manásevich paper [arXiv:2301.01992v5](https://arxiv.org/abs/2301.01992v5), [DOI](https://doi.org/10.1112/blms.70315) (2026), concerns oscillator periods and positive periodic solutions. García-Huidobro, Manásevich and Novoa [arXiv:2612.02103v1](https://arxiv.org/abs/2612.02103v1) (Dec. 2026) address a distinct singular-range period-function question. No claim is made here about those problems or sharp interpolation thresholds.

## AI Usage

OpenAI Dot developed the minimum-subtraction argument, zero-set treatment and strict spectral-coefficient obstruction, and prepared the exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original source, the mathematical proof and relevant prior work.
