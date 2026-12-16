# A radial lower bound for open sphere inspection (1992)

Alexey Kravatskiy · 16 December 2026  
Part of [SLOP](https://mathnotslop.github.io/): Solving Small and Large Open Problems  
Posted by Alexey Kravatskiy · Assisted by OpenAI Dot

**Theorem.** The minimum length \(L_{\min}\) of an exterior open inspection curve for the unit sphere satisfies \(9.46<L_{\min}<9.57635\).

The upper bound is the [companion construction](note.pdf). For the lower bound we refine the open-curve adaptation of the Ghomi–Wenk horizon argument in [the companion lower-bound note](lower.pdf). The new estimate accounts for the efficiency lost while the curve changes radius.

## 1. Angular and radial speed

Take an arclength-parametrized minimizer \(\gamma\), put \(r(t)=|\gamma(t)|\), and set \(x(t)=\sqrt{r(t)^2-1}\). The tangent line avoids the open ball almost everywhere, so \(|r'|\le x/r\) and \(x\) is 1-Lipschitz. The latter follows at \(x=0\) by first using \(\sqrt{r^2-1+\varepsilon^2}\). Set \(v=|x'|=\sin\phi\), \(0\le\phi\le\pi/2\), and \(g(x)=4x/(1+x^2)\). The instantaneous horizon efficiency from [Ghomi–Wenk, Proposition 3.1](https://ghomi.math.gatech.edu/Papers/sphere.pdf) is
\[
 e(x,\sin\phi)=g(x)\left(\cos\phi+
                       \frac{\sin\phi}{r}\arctan\frac{\tan\phi}{r}\right).
\]
Indeed their absolute-value integral has coefficients \(a=x\sqrt{1-(xv/r)^2}\) and \(b=xv/r\), with \(\sqrt{a^2-b^2}=x\cos\phi\). The formula extends continuously to the endpoints. Differentiation gives
\[
 \frac{d}{d\phi}\frac{2-e(x,\sin\phi)}{\sin\phi}
 =-\frac{2\cos\phi}{\sin^2\phi}
   \frac{(x\cos\phi-1)^2}{1+x^2\cos^2\phi}\le0.
 \tag{1}
\]
In particular, writing \(e_1(x)=2\pi x/(1+x^2)^{3/2}\), we have \(2-e(x,v)\ge v(2-e_1(x))\). More generally for \(0<v\le V\le1\), the deficit is at least \(v(2-e(x,V))/V\).

We also need \(e(x,v)\le g(x)\) for \(r\ge\pi/2\). With \(z=b/a\), the ratio \(e/g\) is
\[
 \frac{\sqrt{1-z^2}+z\arcsin z}{\sqrt{1+x^2z^2}}.
\]
The derivative has the sign of \(\arcsin z-x^2z\sqrt{1-z^2}\). Since \(\arcsin z/(z\sqrt{1-z^2})\) is increasing, the maximum occurs at an endpoint, giving \(e\le\max(g,e_1)\), which is \(g\) in the specified range.

Put \(r_c=31/20\) and \(x_c=\sqrt{r_c^2-1}\). The verifier checks \(e_1(x_c)<2\); \(e_1\) is decreasing thereafter. The free-endpoint signs and cone unfolding in the companion note give a spiral decomposition. The initial portion of any spiral up to \(r_c\) is a spiral and has efficiency at most two by [Ghomi–Wenk, Proposition 7.5](https://ghomi.math.gatech.edu/Papers/sphere.pdf). We can therefore subtract the deficits on the portions above \(r_c\) from \(2L\); the parts outside the strict spirals have almost everywhere \(v=0\) and \(e=g\le2\). If \(m=\min_t x(t)\), their Lemma 7.1 bounds the distance of the tangent of each spiral from the origin below by its initial radius. Thus \(y=\sqrt{x^2-m^2}\) is 1-Lipschitz and \(v\le y/x\) almost everywhere, with the same regularization at zero.

If \(R_-,R_+\) are the endpoint radii, the horizon \(H\) satisfies
\[
 H\ge4\pi+2\pi(1/R_-+1/R_+).
 \tag{2}
\]
For rigor one can apply the horizon formula and the crossing count to \((1+\eta)\gamma\) and take \(\eta\downarrow0\), as in the companion note. The dilated spiral pieces retain their defining conditions. The bound \(R_\pm<43/5\) is uniform for small dilations, since each endpoint must be at distance at least \(R_\pm+1\) from a point witnessing the opposite support direction, and \(L_{\min}<9.57635\).

## 2. Minimum radius at most \(r_c\)

On either side of a point attaining \(m\le x_c\), integrate the deficit in (1) as \(x\) travels from \(x_c\) to its endpoint value \(X=\sqrt{R^2-1}\), if \(X\ge x_c\). This costs at least \(2(X-x_c)+2\pi(1/R-1/r_c)\). Together with (2) it gives
\[
 L\ge2\pi+F(R_-)+F(R_+),\qquad
 F(R)=
 \begin{cases}
 \pi/R,&R\le r_c,\\
 \sqrt{R^2-1}-x_c+2\pi/R-\pi/r_c,&R\ge r_c .
 \end{cases}
\]
On \(R\ge r_c\) the derivative has the sign of \(R^3/\sqrt{R^2-1}-2\pi\), an increasing function in this range. The verifier isolates its zero in \([2.3887,2.3888]\) and bounds each term there below. The low-radius branch cannot lower the result. The certified lower bound exceeds \(9.46012\).

## 3. Intermediate minimum

Suppose \(x_c\le m\le31/20\). Put \(r^2=1+m^2+y^2\). In (1), substituting \(V=y/x\) gives \(2-e\ge |y'|\omega(m,y)\), where
\[
 \omega(m,y)=2-\frac{4}{r^2}\left(m+\frac{y}{r}\arctan\frac{y}{mr}\right)\ge0.
\]
The sign follows from the comparison with \(v=1\) when \(x\ge x_c\). Integrate separately from a minimum to either end. For \(Y_\pm=\sqrt{R_\pm^2-1-m^2}\), inequality (2) yields
\[
 L\ge2\pi+\sum_{\pm}\left(
 \frac{\pi}{\sqrt{1+m^2+Y_\pm^2}}
     +\frac12\int_0^{Y_\pm}\omega(m,y)\,dy\right).
\]
The verifier uses 96 intervals for \(m\) and 2048 panels for \(0\le y\le4\). It bounds \(\omega\) from below on each panel using the endpoint bounds on numerator and denominator and the alternating upper polynomial for the arctangent through degree nine; it checks that its argument is less than one. Integrals up to the last completed panel and the reciprocal-radius bound at the upper endpoint handle any stopping position. Beyond \(y=4\) the missing integral is nonnegative and \(R<43/5\). This certifies a lower bound exceeding \(9.48949\).

## 4. Large minimum

If \(m\ge31/20\), then \(e\le g(x)\le g(m)\). Integrating the deficit \(g(m)-g(x)\) from a minimum to each endpoint gives, by (2),
\[
 L\ge\sum_{\pm}(X_\pm-m)+Q(m)/g(m),\qquad
 Q(m)=4\pi+2\pi\sum_{\pm}R_\pm^{-1}
      -4\sum_{\pm}\log\frac{R_\pm}{\sqrt{1+m^2}} .
\]
For fixed endpoints the derivative of the right-hand side is \(-Q(m)g'(m)/g(m)^2\). It is nonnegative: \(Q'=2g\), \(g'<0\), and \(Q(31/20)>0\) uniformly for \(R_\pm<43/5\), as checked by the verifier. We can thus set \(m=31/20\). Each endpoint is now minimized separately for \(X\ge m\); the expression to minimize before division by \(g(m)\) is
\[
 \frac{2\pi}{\sqrt{1+X^2}}+g(m)(X-m)
       -4\log\frac{\sqrt{1+X^2}}{\sqrt{1+m^2}}.
\]
Its derivative is \(g(m)-4X/(1+X^2)-2\pi X/(1+X^2)^{3/2}\), increasing for \(X\ge m>1\). The verifier brackets its minimum in \([2.960,2.962]\), giving \(L>9.60599\). All three cases therefore give the claimed strict \(9.46\) lower bound.

## Verification and sources

Run \(\texttt{node verify-radial.js}\) in the note directory. The certificates use outward integer intervals, including the logarithm series with a bounded tail. The planar unfolding, spiral efficiency and angular speed identities are from M. Ghomi and J. Wenk, [*Shortest closed curve to inspect a sphere*](https://ghomi.math.gatech.edu/Papers/sphere.pdf), J. Reine Angew. Math. **781** (2021), 57–84. The changes needed for open curves are set out in the [companion note](lower.pdf). The exact open minimum remains unknown.
