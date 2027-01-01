# Two conjectures on the digamma and polygamma functions (2009)

Note 1161. Alexey Kravatskiy. Research led by OpenAI Dot.

First published 24 December 2026; revised 1 January 2027.

**Abstract.** We prove the two conjectures of Qi and Guo (2009 preprint, 2010 journal) on the curvature of a digamma combination and the monotonicity of square-root polygamma combinations. The digamma combination has strictly negative second derivative on $(-1,1)$ and strictly positive second derivative on $(1,\infty)$, with zero at one. The square-root combinations have the proposed strict parity-dependent monotonicity and all the stated endpoint limits. We use the original square-root reduction together with the classical power-scaled polygamma monotonicity, and derive the curvature signs by polynomial and convex-secant comparisons.

Write $\psi=\Gamma'/\Gamma$ for the digamma function, $\psi^{(i)}$ for its $i$-th derivative, and $\gamma$ for the Euler–Mascheroni constant. In Guo and Qi [3, p. 222, journal Remarks 1.9 and 1.11], the authors ask about the curvature of
$$
 h(x)=
 \begin{cases}
 (x^2-1)\psi'(x)-\psi(x^2),&x\ne0,\\
 1+\gamma-\pi^2/6,&x=0,
 \end{cases}
 \qquad x>-1,
$$
and the monotonicity and limits of
$$
 g_i(x)=\psi^{(i)}(x+1)-x\psi^{(i+1)}(\sqrt{x+1}),
 \qquad x>-1,\quad i\ge1.
$$
The 5 March 2009 preprint by Qi and Guo uses the reversed author order and numbers these Remarks 3 and 4 (p. 3).

> Is $h$ strictly concave on $(-1,1)$ and strictly convex on $(1,\infty)$? Does $g_i$ have the stated parity-dependent monotonicity and endpoint limits?
>
> Qi and Guo, [Remark 3 and Remark 4, p. 3](https://arxiv.org/pdf/0903.1003v1#page=3) (2009 preprint); [journal p. 222](https://dergipark.org.tr/tr/download/article-file/86737#page=4) [3] (2010), paraphrased.

Theorem 1.8 of the journal already proves strict increase of $h$, and Theorem 1.10 treats a polygamma combination with a linear shift instead of the square root. We prove the two remaining assertions above, not the broader six-parameter question in journal Remark 1.12.

For integers $p\ge2$, let
$$
 S_p(t)=\sum_{n\ge0}(n+t)^{-p}\quad(t>0),\qquad R_p(x)=S_p(x+1)\quad(x>-1).
$$
Write $D(x)=\sum_{n\ge1}[(n+x)^{-1}-n^{-1}]$ for $x>-1$. The classical digamma and polygamma series [4, Eqs. [5.7.6](https://dlmf.nist.gov/5.7.E6), [5.15.1](https://dlmf.nist.gov/5.15.E1)] give
$$
\begin{aligned}
 \psi(x)&=-\gamma-1/x-D(x), && x>-1,\ x\ne0,\\
 \psi^{(i)}(t)&=(-1)^{i+1}i!\,S_{i+1}(t), && t>0,\ i\ge1.
\end{aligned}
$$
On compact subintervals of $t>0$, the derivative summands for $S_p$ are dominated by the summable sequence $p(n+a)^{-p-1}$, where $a>0$ is a lower bound for $t$. Hence $S_p'=-pS_{p+1}$ and $R_p'=-pR_{p+1}$. The series for $D$ converges at zero, and its derivative is locally dominated by the same kind of summable bound (since $n+x>0$ for $n\ge1$). Thus $D'=-R_2$. These identities also derive the polygamma series by successive differentiation on the positive half-line. We have $R_2(0)=\pi^2/6$ by [4, Eqs. [5.15.1](https://dlmf.nist.gov/5.15.E1), [5.4.12](https://dlmf.nist.gov/5.4.E12)].

## Square-root combinations

**Theorem 1.** For every integer $i\ge1$, $g_i$ is strictly decreasing on $(-1,\infty)$ for odd $i$, and strictly increasing there for even $i$. Moreover,
$$
 \lim_{x\downarrow-1}g_i(x)=(-1)^{i+1}\infty,\qquad
 \lim_{x\to\infty}g_i(x)=
 \begin{cases}1,&i=1,\\0,&i>1.\end{cases}
$$

**Proof.** Guo and Qi [3, p. 222, Eq. (1.24)] already substitute $u=\sqrt{x+1}>0$, differentiate and reduce the problem to monotonicity in $u$. We follow their reduction and normalize by the signed factorial. With $j=i+1\ge2$, dividing $g_i(u^2-1)$ by $(-1)^{i+1}i!$ gives
$$
 G_j(u)=S_j(u^2)+j(u^2-1)S_{j+1}(u).
$$
Differentiating yields
$$
 G_j'(u)=j\bigl[2u\bigl(S_{j+1}(u)-S_{j+1}(u^2)\bigr)
             -(j+1)(u^2-1)S_{j+2}(u)\bigr].
\tag{1}
$$

The scale $t^{p-1}S_p(t)$ is strictly decreasing in $t>0$. This auxiliary fact was known: Cao, Niu and Qi [2, Lemma 2, p. 54] give strict increase of $t\psi^{(n+1)}(t)/\psi^{(n)}(t)$ to $-n$, crediting Alzer [1] for the monotonicity. Hence the logarithmic derivative of $t^n|\psi^{(n)}(t)|$, multiplied by $t$, is strictly negative. Qi, Senlin Guo and Bai-Ni Guo [5, Theorem 1(1), p. 2 of arXiv v1] state the power-scaled monotonicity directly and also attribute it to Alzer's Lemma 1 in their §1.3. Neither statement settles the composite square-root question. We include the short integral argument, since the same representation will be useful below.

The Hurwitz integral [4, Eqs. [25.11.1](https://dlmf.nist.gov/25.11.E1), [25.11.25](https://dlmf.nist.gov/25.11.E25)] at $p>1,\ t>0$, using $z=tw$, gives
$$
 t^{p-1}S_p(t)=\frac{1}{(p-1)!}
  \int_0^\infty\frac{z^{p-1}e^{-z}}{t(1-e^{-z/t})}\,dz.
$$
For $z>0$ the denominator has positive derivative $1-(1+z/t)e^{-z/t}>0$. The positive integrand therefore decreases strictly with $t$, proving the scaling fact.

Fix $u\ne1$. Put $C=(j+1)u^{j+1}S_{j+2}(u)/j$ and define $F(t)=S_{j+1}(t)-Ct^{-j}$. Then
$$
 F'(t)=\frac{j+1}{t^{j+1}}
       \bigl[u^{j+1}S_{j+2}(u)-t^{j+1}S_{j+2}(t)\bigr].
$$
The scaling fact makes $F'$ positive for $t>u$, negative for $t<u$. Hence $F(u^2)>F(u)$, whether $u$ is below or above one. Rearrangement gives
$$
 S_{j+1}(u)-S_{j+1}(u^2)
  <\frac{j+1}{j}S_{j+2}(u)u(1-u^{-j}).
$$
Bernoulli's inequality with exponent $j/2\ge1$ and base $u^{-2}>0$ gives $2(1-u^{-j})\le j(1-u^{-2})$. Substituting these inequalities in (1) gives $G_j'(u)<0$. At $u=1$ the derivative in (1) vanishes. The mean-value theorem on the two subintervals, and continuity at one, prove strict decrease throughout $(0,\infty)$. Since $u$ increases strictly in $x$, restoration of the signed factorial gives the two parity conclusions.

The series splits as $S_p(t)=t^{-p}+R_p(t)$, so $t^pS_p(t)\to1$ as $t\downarrow0$ by continuity of $R_p$ at zero. In $u^{2j}G_j(u)$ the first term tends to 1, while the second tends to zero because
$$
 u^{2j}(u^2-1)S_{j+1}(u)
   =(u^2-1)u^{j-1}\bigl[u^{j+1}S_{j+1}(u)\bigr].
$$
Thus $G_j(u)\to+\infty$ as $u\downarrow0$. The leading Hurwitz-zeta asymptotic [4, Eq. [25.11.43](https://dlmf.nist.gov/25.11.E43)] (also [3, Lemma 2.3, Eq. (2.5), p. 223]) gives
$$
 \lim_{t\to\infty}t^{p-1}S_p(t)=\frac{1}{p-1}.
$$
It implies $S_j(u^2)\to0$ and $S_{j+1}(u)\to0$, while $u^2S_{j+1}(u)$ tends to $1/j$ if $j=2$, and to zero if $j>2$. Hence $G_2\to1$ and $G_j\to0$ for $j>2$. Restoring the sign and factor proves every stated limit.

$\square$

## The inflection of the digamma combination
**Theorem 2.** The function $h$ is twice differentiable on $(-1,\infty)$, satisfies $h''(0)=-6\zeta(4)$, $h''(1)=0$, and has $h''(x)<0$ for $-1<x<1$, $h''(x)>0$ for $x>1$. In particular it is strictly concave on $(-1,1)$ and strictly convex on $(1,\infty)$.

**Proof.** Cancelling the pole gives the expression valid also at zero,
$$
 h(x)=1+\gamma+(x^2-1)R_2(x)+D(x^2).
$$
The locally dominated derivative series above justify differentiating twice, including at the removable point $0$. We obtain
$$
\begin{aligned}
 h'(x)&=2x[R_2(x)-R_2(x^2)]-2(x^2-1)R_3(x),\\
 \frac{h''(x)}{2}&=\sum_{n\ge1}
    \left[\frac{n^2-2nx-3}{(n+x)^4}+\frac{3x^2-n}{(n+x^2)^3}\right].
\end{aligned}\tag{2}
$$
Denote the summand in (2) by $T_n(x)$.

For $0\le x<1$, put its fractions over the common positive denominator $(n+x)^4(n+x^2)^3$. Their numerator equals $(x-1)n$ times
$$
\begin{aligned}
 &6xn^3+(3x^3+9x^2+3x+3)n^2\\
 &\quad +x^3[(x-5/2)^2+27/4]n+9x^2n+2x^4(5-x-x^2).
\end{aligned}
$$
This last factor is strictly positive for $n\ge1$, since $x\in[0,1)$ and the coefficient of $n^2$ is at least 3. Thus every summand is negative, and so is $h''$. At $x=0$ equation (2) gives $h''(0)=-6R_4(0)=-6\zeta(4)$; at $x=1$ each summand is zero.

For $-1<x<0$, write $s=-x\in(0,1)$. The first summand has $(1-s)^3T_1(-s)\le-7/4$: its first fraction is $-2/(1-s)^3$ and the second is at most $1/4$, using
$$
 (1+s^2)^3-4(3s^2-1)=(1-s^2)^2(5+s^2)\ge0.
$$
For $n\ge2$ we use the comparisons
$$
\begin{aligned}
 \frac{n^2+2ns-3}{(n-s)^4}&\le \frac{1}{n^2}+\frac{6ns}{(n-s)^4},\\
 \frac{3s^2-n}{(n+s^2)^3}&\le \frac{6s^2}{n^3}-\frac{1}{n^2}.
\end{aligned}
$$
Indeed, multiplying the first difference (right side minus left) by $n^2(n-s)^4$, and the second by $n^3(n+s^2)^3$, gives respectively
$$
 3n^2+s^2(s-2n)^2+2s^2n^2\ge0,\qquad
 15n^2s^4+17ns^6+6s^8\ge0.
$$
The terms $1/n^2$ cancel. Since $(n-s)^2\ge(1-s)n^2$, multiplying the first remaining term by $(1-s)^3$ bounds it by $6s(1-s)/n^3$. The second has the same upper bound because $(1-s)^3s^2\le s(1-s)$. Their sum is at most $3/n^3$, as $s(1-s)\le1/4$. Finally,
$$
 \frac1{n^3}\le\frac14\left(\frac1{n-1}-\frac1n\right)
 \quad(n\ge2)
$$
by $(n-2)^2\ge0$, so telescoping gives $\sum_{n\ge2}n^{-3}\le1/4$. Hence $(1-s)^3 h''(-s)/2\le-7/4+3/4=-1<0$. This proves strict negativity on all of $(-1,1)$.

For $x>1$, set $H(t)=2t^3R_3(t)=t^3|\psi''(t+1)|$. Its strict increase already follows from [5, Theorem 1(2)] with $(i,\alpha,\beta)=(2,3,1)$. The Hurwitz integral at parameter $t+1$ also yields convexity:
$$
 H(t)=\int_0^\infty\frac{z^2e^{-z}}{e^{z/t}-1}\,dz.
$$
For each $z>0$, $t\mapsto(e^{z/t}-1)^{-1}$ is strictly increasing and strictly convex: the sign of its second derivative is that of $(w-2)e^w+w+2$, where $w=z/t>0$. This expression starts at zero and has derivative $(w-1)e^w+1>0$, since $e^{-w}>1-w$. Integrating the pointwise inequalities gives $H$ strictly increasing and convex on $(0,\infty)$.

Define $J(x,v)=[H(xv)-H(x)]/(xv^3)$ for $x,v>0$. Direct integration in $v$, with primitive $-xR_2(xv)+x^2R_3(x)/v^2$, yields for $x>1$
$$
 h'(x)=2\int_1^x J(x,v)\,dv.
\tag{3}
$$
For fixed $v\ge1$, the function $J(x,v)$ is nondecreasing in $x$. When $v>1$, it equals $(v-1)/v^3$ times the secant slope of convex $H$ on $[x,xv]$; both endpoints increase with $x$, so the secant-slope inequalities give the claim, even when the intervals overlap. At $v=1$ it is identically zero. For $v>1$ the secant is positive by strict increase of $H$.

Fix $x>1$ and let $x<y\le x+1$. In (3), extending the integration from $[1,x]$ to $[1,y]$ yields an increment. On the old interval the integrand does not decrease. On the added interval $[x,y]$,
$$
 J(y,v)\ge J(x,v)\ge \frac{H(x^2)-H(x)}{x(x+1)^3}>0.
$$
It follows that
$$
 h'(y)-h'(x)\ge 2(y-x)\frac{H(x^2)-H(x)}{x(x+1)^3}.
$$
Divide by $y-x$ and let $y\downarrow x$; twice differentiability from (2) gives $h''(x)>0$. The second derivative signs now give the required strict concavity and convexity.

$\square$

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/224ca4871f8d832a705245e785a75a815c923725/results/analysis/guo-qi-digamma-polygamma-conjectures/lean) verifies both conjectures for the real Gamma logarithmic derivative and its actual iterated derivatives, including all curvature signs and limits. It uses five explicit established inputs: the digamma series off zero on $(-1,\infty)$, the Basel value, two positive Hurwitz integral rescalings from [4, Eq. 25.11.25], and the leading single-series asymptotic. The composite comparisons and limits are checked. All 13 modules were independently replayed; the 12 reported axiom checks are standard-only, with the five formula hypotheses explicit.

The [Mathlib Basel sum](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/ZetaValues.lean#L452) gives the special value after reindexing. Earlier [LiDigamma](https://researchai.dev/lean/LiDigamma/) and [ATLAS](https://github.com/Deicyde/atlas-lean/blob/1e3f5c13cb034cbe231d3de576b3d03bf773d9d4/MathlibExt/Analysis/SpecialFunctions/Gamma/Digamma.lean#L398) formalize the digamma series for $t>0$ and $t>1$, respectively; [Anthropic's Zeta23](https://github.com/anthropics/zeta-23-lean/blob/cac1c55684ee31ed76a4c0573e974c01794851c5/Zeta23/GammaFacts/Series.lean#L492) formalizes it off the complex integers. These proofs concern classical ingredients and are not imported here. No firstness is claimed.

## AI Usage
OpenAI Dot developed the argument, formalized it and checked the sources. Alexey Kravatskiy directed and curated the work.

## AI Reviewers
Independent AI reviewers checked the sources, proof and formal correspondence and replayed Lean. This is AI verification, not human peer review.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/1765a58115b6647c3dbfca22f0c1840995a2ffd1/results/analysis/guo-qi-digamma-polygamma-conjectures/note.pdf) used the same scale and digamma integral. We replace nested integral differentiation by scalar, polynomial and secant comparisons, simplify the negative-axis bound, and add exact credits and formal verification. The results are unchanged.

## References

[1] H. Alzer. Mean-value inequalities for the polygamma functions. *Aequationes Mathematicae* 61(1–2):151–161, 2001. [DOI](https://doi.org/10.1007/s000100050167)

[2] Jian Cao, Da-Wei Niu, and Feng Qi. [Convexities of some functions involving the polygamma functions](https://www.math.nthu.edu.tw/~amen/2008/070104-4.pdf). *Applied Mathematics E-Notes* 8:53–57, 2008.

[3] Bai-Ni Guo and Feng Qi. [Some properties of the psi and polygamma functions](https://dergipark.org.tr/tr/download/article-file/86737). *Hacettepe Journal of Mathematics and Statistics* 39(2):219–231, 2010. [arXiv:0903.1003v1](https://arxiv.org/abs/0903.1003v1)

[4] National Institute of Standards and Technology. [NIST Digital Library of Mathematical Functions](https://dlmf.nist.gov/), release 1.2.9, 2026.

[5] Feng Qi, Senlin Guo, and Bai-Ni Guo. Complete monotonicity of some functions involving polygamma functions. *Journal of Computational and Applied Mathematics* 233(9):2149–2160, 2010. [DOI](https://doi.org/10.1016/j.cam.2009.09.044) · [arXiv:0905.2732v1](https://arxiv.org/abs/0905.2732v1)
