# Monotone recursive Hermite–Hadamard bounds (2017)

Note 2066. First published 27 December 2026; revised 1 January 2027. Alexey Kravatskiy. Research led by OpenAI Dot.

## Abstract

We prove sufficient derivative conditions for both recursive Hermite–Hadamard bounds in Steven G. From's 2017 question to be nested at every depth. For positive mixtures of exponentials with arbitrary quadratic additions, we also determine a sharp common support cutoff on the nonnegative exponents. The first upper comparison determines the cutoff. Every larger single exponential violates that comparison, so absolute monotonicity alone does not ensure nesting.

From [1, Lemma 2.8, pp. 7–8 and Theorem 2.9, p. 9] gives bounds for the integral of a smooth real function on $[0,1]$ under nonnegative odd derivatives of order at least three. In Remark 2.2 (p. 12) he asks for sufficient conditions guaranteeing that both bounds improve with increasing depth. We study weak nesting of these bounds, not their already established validity or strict improvement.

For $k\ge1$, write

$$
 a_k=\frac{\binom{2k}{k}}{4^k},\quad b_k=1-a_k,\quad
 q_k=\frac{2k+1}{2k+2},\quad \beta_k=1-q_k=\frac1{2k+2},\quad \mu_k=\frac1{2k},
$$

$$
 c_m=\frac{2m-3}{4(m-1)^2(2m-1)},\quad D_k=2^{-k}\prod_{m=2}^{k+1}c_m,\qquad
 r_k=\frac{D_{k+1}}{D_k}=\frac{2k+1}{8(k+1)^2(2k+3)}.
$$

Here $c_m$ is used for $m\ge2$, and $a_{k+1}=q_k a_k$. From uses the product $d_k=\prod_{m=2}^{k+1}c_m$; our $D_k=2^{-k}d_k$ includes his factor $2^{-k}$. By the fundamental theorem of calculus the source's endpoint formulas can equivalently be written

$$
\begin{aligned}
 U_k&=f(1/2)+\sum_{j=1}^{k-1}D_j f^{(2j)}(b_{j+1})
       +\frac{D_k}{a_k}\int_{b_k}^1 f^{(2k)}(t)\,dt,\\
 L_k&=f(1/2)+\sum_{j=1}^{k-1}D_j f^{(2j)}(\mu_{j+1})+D_kf^{(2k)}(0).
\end{aligned}
$$

In From's formula the last term of $U_k$ is $D_k[f^{(2k-1)}(1)-f^{(2k-1)}(b_k)]/a_k$, exactly the integral term above by the fundamental theorem of calculus. The sum is empty at $k=1$. The recurrence for $a_k$ is Lemma 2.8(d) and the binomial formula follows by induction from the factorial expression. Theorem 2.9 of From gives $L_k\le\int_0^1f\le U_k$ when the odd derivatives of orders $3,5,\ldots,2k+1$ are nonnegative and the last is continuous. For smooth functions on the closed interval, the derivatives here are within-interval derivatives; a smooth extension is not required.

## Sufficient derivative conditions

**Theorem 1.** Let $f\in C^\infty[0,1]$ satisfy $f^{(j)}\ge0$ on $[0,1]$ for every $j\ge3$. Both bounds are nested, $L_{k+1}\ge L_k$ and $U_{k+1}\le U_k$ for every $k\ge1$, if either

$$
 f^{(j+1)}\le2 f^{(j)}\quad\text{on }[0,1]\quad(j\ge3),
$$

or the endpoint conditions

$$
 f^{(2k+2)}(1)\le\frac{m_k-b_{k+1}}{r_k} f^{(2k+1)}(b_{k+1})\quad(k\ge1),
 \qquad m_k=b_k+a_k/2,
$$

hold. No sign requirement on $f,f',f''$ is needed.

**Proof.** 
The lower difference is

$$
 L_{k+1}-L_k=D_k[f^{(2k)}(\mu_{k+1})-f^{(2k)}(0)]+D_{k+1}f^{(2k+2)}(0),
$$

nonnegative under nonnegative derivatives from order 3. For the upper difference put $g=f^{(2k)}$, $c=b_{k+1}$, and $m=b_k+a_k/2$. Cancellation gives

$$
\frac{U_k-U_{k+1}}{D_k}=\frac1{a_k}\int_{b_k}^1 g(t)\,dt-g(c)-\frac{r_k}{a_{k+1}}\int_c^1 g''(t)\,dt. \tag{1}
$$

The tangent inequality $g(t)\ge g(c)+(t-c)g'(c)$ follows from monotonicity of $g'$, by integrating the derivative on the interval between $c$ and $t$. Its integral over $[b_k,1]$ shows that the first two terms of (1) are at least $(m-c)g'(c)$. The last term is bounded above by $r_k C$ whenever $g''\le C$ on $[c,1]$. Since $g'''\ge0$, this proves the endpoint test

$$
 f^{(2k+2)}(1)\le \frac{m_k-b_{k+1}}{r_k} f^{(2k+1)}(b_{k+1}),\qquad m_k=b_k+a_k/2,
$$

for every $k\ge1$.

The uniform growth hypothesis implies this test with room to spare. Since $q_k\le1$, we have $1-c=a_{k+1}\le a_2=3/8$. For $c\le t\le1$, put $h=(c+t)/2$. Because $g'$ is nondecreasing and $g''\le2g'$, the fundamental theorem of calculus yields

$$
\begin{aligned}
 g'(h)-g'(c)&\le2(h-c)g'(h)\le\tfrac38g'(h),\\
 g'(t)-g'(h)&\le2(t-h)g'(t)\le\tfrac38g'(t).
\end{aligned}
$$

Hence $g'(t)\le(8/5)^2g'(c)\le3g'(c)$, and $g''(t)\le6g'(c)$. This argument also covers $g'(c)=0$. Inductively $a_k\ge1/(k+1)$, with equality at $k=1$ and using $q_k/(k+1)\ge1/(k+2)$. Consequently

$$
 \frac{m-c}{r_k}=\frac{4a_k k(k+1)(2k+3)}{2k+1}
 \ge\frac{4k(2k+3)}{2k+1}\ge\frac{20}{3}>6.
$$

Taking $C=6g'(c)$ in (1) proves the upper comparison. Together with the lower comparison, this proves the theorem. $\square$

## Sharp common exponent threshold

For $x>0$ and $0<\beta\le1/4$, put

$$
 T(x,\beta)=1-\frac{x-(1-e^{-\beta x})}{e^{(1-\beta)x}-1}.
$$

**Theorem 2.** There is a unique $\Lambda_*\in(0,\sqrt{40})$ satisfying

$$
 \frac{\Lambda_*^2}{40}=T(\Lambda_*/2,1/4).
$$

For every finite positive Borel measure $\nu$ supported on $[0,\Lambda_*]$ (that is, the complement has zero measure) and any real polynomial $p$ of degree at most two, the function

$$
 f(t)=p(t)+\int_{[0,\Lambda_*]}e^{\lambda t}\,d\nu(\lambda)
$$

has both bound sequences nested. A single exponential with $\lambda\ge0$ has nested bounds precisely when $\lambda\le\Lambda_*$. Every exponential with $\lambda>\Lambda_*$ violates $U_2\le U_1$. Thus the common support cutoff is sharp.

**Proof.** 
First take $f(t)=e^{\lambda t}$. For a nonnegative exponent the lower comparisons hold by the lower-difference formula. The zero exponent is constant. For $\lambda>0$, set $x=\lambda a_k$, $\beta=\beta_k$, $q=q_k$. The difference $U_k-U_{k+1}$ in (1) is equal to $D_k\lambda^{2k-1}e^{\lambda b_k}/a_k$ times

$$
 e^x-1-xe^{\beta x}-\frac{r_k\lambda^2}{q}(e^x-e^{\beta x}).
$$

Since $r_k/q=1/[4(k+1)(2k+3)]$, dividing by $e^x-e^{\beta x}>0$ gives precisely

$$
\frac{\lambda^2}{4(k+1)(2k+3)}\le T(\lambda a_k,\beta_k),\qquad
 T(x,\beta)=\frac{e^x-1-xe^{\beta x}}{e^x-e^{\beta x}}. \tag{2}
$$

We show that the first comparison has exactly one positive crossing and all later comparisons hold even for exponents up to $\sqrt{40}$.

For $k\ge2$, use the elementary inequalities $e^{-z}\le1-z+z^2/2$ and $e^z\ge1+z+z^2/2$ for $z\ge0$. The first follows by differentiating $1-z+z^2/2-e^{-z}$, whose derivative is nonnegative by $e^{-z}\ge1-z$; the second follows from the positive exponential series. In the definition of $T$, the numerator of the subtracted fraction is at most $qx+\beta^2x^2/2$. It is nonnegative by $e^{-\beta x}\ge1-\beta x$. The denominator is at least $qx+q^2x^2/2>0$. Algebra now gives

$$
 T(x,\beta)\ge\frac{(1-2\beta)x}{2q+q^2x}.
$$

Using this lower bound in (2) and cancelling $\lambda>0$, it suffices to show

$$
 \lambda(2q_k+q_k^2\lambda a_k)\le4k(2k+3)a_k.
$$

The left side increases for $\lambda\ge0$, so it suffices to check this at $\sqrt{40}$, in the equivalent form

$$
 2q_k\sqrt{40}\le4[k(2k+3)-10q_k^2]a_k.
$$

When $k=2$, the right side is $127/12$ and the left is $(5/3)\sqrt{40}$; the inequality follows from $\sqrt{40}<127/20$. When $k\ge3$, use $q_k\le1$, $k(2k+3)-10q_k^2\ge4(k+1)$ and $a_k\ge1/(k+1)$. The right side is at least 16 and the left is less than 14. This proves all later steps on the larger interval.

For $k=1$, put $x=\lambda/2$. Then (2) is equivalent to $F(x)\ge0$, where

$$
 F(x)=e^x(1-x^2/10)+e^{x/4}(x^2/10-x)-1.
$$

We prove uniqueness of the crossing directly, rather than studying a quotient of two infinite series. Differentiating four times gives

$$
 F^{(4)}(x)=-e^x\left(\frac{x^2}{10}+\frac{4x}{5}+\frac15\right)
 +e^{x/4}\left(\frac{x^2}{2560}+\frac{11x}{1280}+\frac1{80}\right)<0\quad(x\ge0).
$$

The inequality is immediate from the coefficientwise strict comparison and $e^{x/4}\le e^x$. Let $H=xF'-3F$. Then $H'=xF''-2F'$, $H''=xF'''-F''$, and $H'''=xF^{(4)}$. Since $H(0)=H'(0)=0$ and $H''(0)=-1/2$, we obtain $H''<0$, $H'<0$ and $H<0$ for $x>0$. Thus $(F/x^3)'=H/x^4<0$ on $(0,\infty)$. The lower bound for $T$ above gives $T(1,1/4)>1/10$, so $F(1)>0$. At $x=\sqrt{10}$, the first term vanishes and $F(\sqrt{10})=e^{\sqrt{10}/4}(1-\sqrt{10})-1<0$. Continuity and strict decrease of $F/x^3$ give a unique root $t_*\in(1,\sqrt{10})$; for $x>0$, $F(x)\ge0$ is equivalent to $x\le t_*$. Taking $\Lambda_*=2t_*$ establishes the asserted cutoff equation. All later comparisons hold over this entire interval by the preceding estimate.

Finally, for $p(t)=A+Bt+Ct^2$, both source bounds at depth one equal $p(1/2)+2CD_1=A+B/2+C/3$, because $D_1=1/24$. The displayed difference formulas show that every subsequent comparison is equality for this polynomial: its second derivative is constant and derivatives of order at least three vanish. The quadratic therefore contributes its exact integral at every depth.

For a finite positive measure $\nu$ supported on $[0,\Lambda_*]$, differentiating under the integral gives

$$
 \frac{d^j}{dt^j}\int e^{\lambda t}\,d\nu(\lambda)=\int\lambda^j e^{\lambda t}\,d\nu(\lambda).
$$

On each bounded parameter interval, every derivative integrand and its next derivative are uniformly bounded in $\lambda\in[0,\Lambda_*]$ by finite constants. Dominated differentiation thus applies at every order. The original endpoint formulas for $U_k,L_k$ are finite linear combinations of derivative values; each mixture comparison is consequently the integral of the corresponding nonnegative exponential comparison over $\nu$. Positivity and the quadratic calculation preserve the nesting. For every $\lambda>\Lambda_*$, the strict first-step reversal follows from the strict decrease of $F/x^3$. Such an exponential is absolutely monotone, so absolute monotonicity alone is insufficient for nesting, even though it implies validity under the prior Theorem 2.9. This completes the proof. $\square$

## Scope and related work

Remark 2.1 of From [1] observes that absolute monotonicity gives validity of the bounds. Theorem 2 gives absolutely monotone functions for which nesting fails. The sufficient conditions in Theorem 1 answer Remark 2.2; the cutoff is sharp for a common support restriction on positive exponential mixtures. We do not assert necessity of that restriction for an individual mixture, a characterization for all smooth functions, convergence of the bounds to the integral, or the separate reflected comparison of Remark 2.3.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/77b360335536b689c561827b7a8dd2222c931f95/results/analysis/from-monotone-hermite-hadamard-bounds/lean) verifies nesting of the exact source endpoint formulas under both sufficient criteria for actual smooth functions on the closed unit interval, the unique cutoff and its sharpness for single exponentials, and the actual finite positive mixture with arbitrary quadratic addition. It uses no additional theorem premises. All eleven modules were independently replayed and the twenty-one Main axiom reports contain only standard Lean axioms. The prior validity theorem of From is used as context and is not reproved in this formalization.

## AI Usage

OpenAI Dot developed the derivative comparison and sharp-cutoff arguments, revised the proof and prepared the Lean formalization.

## AI Reviewers

Independent AI review covered the primary-source question, the matched proof and the exact Lean replay. No human peer review is claimed.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis/from-monotone-hermite-hadamard-bounds/note.pdf) used a Grönwall estimate and a general power-series quotient comparison. We instead split the interval into halves, prove uniqueness by a fourth-derivative comparison for the first step, and treat later steps directly. The mathematical conclusions are unchanged.

The [earlier Markdown proof](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis/from-monotone-hermite-hadamard-bounds/proof.md) also noted a reflection consequence for decreasing-exponential mixtures using From’s reflected procedure. This companion assertion is not separately stated in the current paper or verified in Lean; the general comparison in Remark 2.3 remains outside our scope.

## References

[1] Steven G. From. [Some New Inequalities of Hermite-Hadamard and Fejér Type for Certain Functions with Higher Convexity](https://ajmaa.org/searchroot/files/pdf/v14n1/v14i1p10.pdf#page=12). *The Australian Journal of Mathematical Analysis and Applications*, 14(1):1–17, Article 10, 2017.
