# Improved Grüss-Type Bounds for Hermite–Hadamard Norms (2009)

Research led by OpenAI Dot.

## The question

In Open Problem 1 of their 2009 paper (Kikianty, Dragomir, and Cerone 2009, 5), the authors ask:

> “Are the constants $1/4$, $1/8$ and $1/\pi^2$ in Proposition 1 the best possible?” *[Kikianty, Dragomir and Cerone (2009), p. 5](https://rgmia.org/papers/v12n1/KikiantyDragomirCerone-Gruss-pHH.pdf#page=5)*

Let $x,y$ belong to a real normed space, let $1\le p,q<\infty$, and write $$R(t)=\|(1-t)x+ty\|,\qquad M=\max(\|x\|,\|y\|),\qquad D=\|x-y\|.$$ For $s\ge1$ the $s$-Hermite–Hadamard norm of $(x,y)$ is $(\int_0^1 R^s)^{1/s}$. The quantity bounded in Proposition 1 is the covariance $$T=\int_0^1 R^{p+q}-\left(\int_0^1 R^p\right)\left(\int_0^1 R^q\right).$$ The following theorem keeps the three scale factors in that proposition exactly as stated.

**Theorem 1**. *Each row gives a bound $|T|\le cB$. In each row the new coefficient $c$ is strictly smaller than the original one. $$\begin{array}{c|c|c}
 B & \text{Original} & \text{New }c\\ \hline
 M^{p+q} & 1/4 & 1/9\\[2pt]
 qDM^{p+q-1} & 1/8 & 1/(6\sqrt3)\\[2pt]
 pqD^2\bigl(\int_0^1 R^{2p-2}\bigr)^{1/2}
       \bigl(\int_0^1 R^{2q-2}\bigr)^{1/2}
 & 1/\pi^2 & \bigl(1-3(\sqrt2-1)^2/\pi^2\bigr)/\pi^2
\end{array}$$ Zero powers are identically one, including at a zero of $R$, when $p=1$ or $q=1$.*

## Bounded range and Lipschitz estimates

All variances below are for uniform measure on $[0,1]$. A convex Lipschitz function $f:[0,1]\to[0,1]$ has variance at most $1/9$. To see this, subtract its minimum and split at a minimizer $c$. The part on $[c,1]$, extended by zero to the left, is a mixture of the unit ramps $(t-a)_+/(1-a)$ with $a\ge c$, together with the zero function. Indeed, first take a piecewise-linear convex interpolant with a knot at $c$. Its initial nonnegative slope and all its nonnegative slope increments give coefficients of the unnormalized ramps $(t-a)_+$. After normalization the sum of the coefficients is the value at $1$, at most one. Give the unused weight to zero. Reflection gives the corresponding mixture of left ramps $(b-t)_+/b$ with $b\le c$. An interval of length zero contributes only the zero function.

For each choice of a left and a right ramp, the supports have disjoint interiors. If $r$ is their total length, their sum has first moment $r/2$ and second moment $r/3$. Its variance is $r/3-r^2/4\le 1/9$. Take the product of the two mixture distributions and use convexity of variance (the squared norm of the mean-subtracted function). Passing from piecewise-linear interpolants to $f$ in the uniform norm preserves this bound.

For $M>0$, apply the bound to $R^p/M^p$ and $R^q/M^q$, both convex and $\,[0,1]$-valued, and use covariance Cauchy–Schwarz. This gives the first row. For the second row, use the same bound on $R^p$ and the elementary estimate $$\operatorname{Var}(g)=\tfrac12\int_0^1\!\!\int_0^1(g(t)-g(s))^2\,ds\,dt
 \le \operatorname{Lip}(g)^2/12$$ on $g=R^q$, whose Lipschitz constant is at most $qD M^{q-1}$. When $M=0$, $T=0$.

## A smaller Lupaş coefficient

Let $f$ be convex with square-integrable weak derivative $h=f'$, chosen nondecreasing. Write $e(t)=\sqrt2\sin(\pi t)$, and define two unit vectors in $L^2([0,1])$ by $$v_+=\sqrt2(\mathbf1_{[1/2,3/4]}-\mathbf1_{[3/4,1]}),\qquad
 v_-=\sqrt2(\mathbf1_{[0,1/4]}-\mathbf1_{[1/4,1/2]}).$$ Monotonicity gives $\langle h,v_\pm\rangle\le0$. Direct integration gives $$\langle e,v_+\rangle=\langle-e,v_-\rangle
 =\delta:=2(\sqrt2-1)/\pi.$$ Thus $\langle h,e\rangle\le\langle h,e-\delta v_+\rangle\le
\sqrt{1-\delta^2}\|h\|_2$, and the same argument with $-e,v_-$ gives the bound on the opposite sign.

Parseval for the cosine series of $f$, and integration by parts against each sine mode, give $$\operatorname{Var}(f)=
 \sum_{j\ge1}\frac{|\langle h,\sqrt2\sin(j\pi t)\rangle|^2}{(j\pi)^2}
 \le \frac{1-3\delta^2/4}{\pi^2}\|h\|_2^2.$$ Here the first coefficient is bounded as above and the weights for every remaining coefficient are at most $1/(4\pi^2)$. Apply the variance inequality to $R^p$ and $R^q$ and use covariance Cauchy–Schwarz. The reverse triangle inequality makes $R$ $D$-Lipschitz, so the scalar chain rule gives $|(R^s)'|\le sD R^{s-1}$ almost everywhere for $s\ge1$. This proves the third row.

## Related Work

The original paper recalls the classical Grüss, Ostrowski, and Lupaş bounds in (1.2), (1.4), and (1.5) on broader function classes (Kikianty, Dragomir, and Cerone 2009); their sharpness statements are unchanged. The improvement here uses convexity of both norm-segment powers. It answers Open Problem 1 but does not determine the sharp replacement coefficients on norm segments or address Open Problems 2 and 3. Targeted searches through December 2026 did not identify earlier exact improvements with these factors.

## AI Usage

An OpenAI research agent derived the paired-ramp variance argument, combined it with the Lipschitz variance estimate, and constructed the monotonicity tests for the first sine coefficient. The proof uses no computer certificate or proof assistant.

## AI Reviewers

An independent OpenAI reviewer checked the original scale factors and exponent conventions, the disjoint ramp moments and variance, the Lipschitz estimate, and both signs of the Fourier argument, including Parseval and the final chain-rule bound.

## References

Kikianty, Eder, Sever S. Dragomir, and Pietro Cerone. 2009. “Inequalities of Grüss Type Involving the p-HH-Norms in the Cartesian Product Space.” *RGMIA Research Report Collection* 12 (1). <https://rgmia.org/papers/v12n1/KikiantyDragomirCerone-Gruss-pHH.pdf>.
