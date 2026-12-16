# A sharper lower bound and a clearance condition for open sphere inspection (1992)

Alexey Kravatskiy · 16 December 2026  
Part of [SLOP](https://mathnotslop.github.io/): Solving Small and Large Open Problems  
Posted by Alexey Kravatskiy · Assisted by OpenAI Dot

**Theorem.** In Zalgaller's exterior open sphere-inspection problem the minimum length \(L_{\min}\) satisfies
\[
 9.508<L_{\min}<9.57635.
\]
Every minimizer stays strictly outside the sphere of radius \(\sqrt{17}/4\).

The upper bound is the [explicit construction](note.pdf). We strengthen the [earlier radial argument](radial.pdf) using a monotone envelope of the horizon loss. The envelope allows losses of either sign at individual radii. The exact optimum is not determined.

## 1. Radial loss on a spiral

Let \(\gamma\) be an arclength-parametrized minimizer. Write \(r=|\gamma|\), \(x=\sqrt{r^2-1}\), \(m=\min x\), and \(y=\sqrt{x^2-m^2}\). We use the [open-spiral decomposition](lower.pdf). Ghomi–Wenk's [Lemma 7.1](https://ghomi.math.gatech.edu/Papers/sphere.pdf) gives \(|r'|\le y/r\) on each spiral, because its initial radius is at least \(\sqrt{1+m^2}\). On the remaining part the radial derivative is zero almost everywhere. Thus \(y\) is 1-Lipschitz, by differentiating \(\sqrt{x^2-m^2+\varepsilon^2}\) before passing to the limit, and \(v=|x'|\le y/x\) where \(x>0\).

For \(v=\sin\phi\), let \(e(x,v)\) be the horizon efficiency of Section 1 of the radial note. There we showed that \((2-e(x,\sin\phi))/\sin\phi\) is decreasing in \(\phi\). Substituting the upper speed \(y/x\), and using \(|y'|=vx/y\) where \(y>0\), gives
\[
 2-e(x,v)\ge |y'|\left(2-e(x,y/x)\right).
 \tag{1}
\]
This remains valid if the last factor is negative. At \(y=0\) the derivative vanishes almost everywhere on the zero set and \(e\le2\). With \(r=\sqrt{1+m^2+y^2}\), define
\[
 D_m(y)=2y-4\arctan(y/m)+\frac4r\arctan\!\left(\frac{y}{mr}\right).
\]
For \(m=0\) use the continuous limit, and \(D_m(0)=0\). Direct differentiation gives
\[
 D_m'(y)=2-\frac4{r^2}\left(m+\frac{y}{r}\arctan\!\left(\frac{y}{mr}\right)\right)
        =2-e(x,y/x).
\]
This is the horizon deficit of a straight spiral tangent to the circle of radius \(\sqrt{1+m^2}\), so \(D_m(y)\ge0\) by [Ghomi–Wenk, Proposition 7.5](https://ghomi.math.gatech.edu/Papers/sphere.pdf). The function is Lipschitz and tends to infinity. As in the earlier note, one can evaluate horizons after a small dilation of \(\gamma\) and pass to the limit; the decomposition and these radial inequalities are valid on the dilated arc.

## 2. A monotone envelope

Put \(P_m(a)=\min_{z\ge a}D_m(z)\). It is nondecreasing and Lipschitz: if a minimizer on \([a,\infty)\) remains admissible on \([b,\infty)\), the values agree; otherwise the Lipschitz bound for \(D_m\) between that minimizer and \(b\) applies. Also \(P_m(0)=0\).

Consider a spiral oriented from its lower endpoint \(y=a\) to its upper endpoint \(y=b\). Choose a minimizer \(z\) on \([a,\infty)\). If \(z>b\), the difference \(P_m(b)-P_m(a)\) is zero and the spiral has nonnegative total deficit. Otherwise split the spiral at \(y=z\). The prefix has nonnegative deficit, and (1) bounds the deficit of the suffix below by \(D_m(b)-D_m(z)\ge P_m(b)-P_m(a)\). Summing over the spirals gives
\[
 2L-H\ \ge\ \operatorname{Var}(P_m\circ y)\ \ge\ P_m(Y_-)+P_m(Y_+),
\]
where \(Y_\pm\) are the endpoint values of \(y\) and \(H\) is the total horizon. The contribution to variation on the complement of the spirals is zero because \(y'=0\) almost everywhere there.

The free-endpoint count gives \(H\ge 4\pi+2\pi(1/R_-+1/R_+)\), with \(R_\pm\) the endpoint radii. Since \(a\mapsto\pi/\sqrt{1+m^2+a^2}\) is decreasing, its sum with \(P_m(a)/2\) has the same infimum as its sum with \(D_m(a)/2\): for every \(z\ge a\) replace the first term at \(a\) by its value at \(z\), and for the reverse inequality take \(z=a\). Hence
\[
 L\ge 2\pi+\inf_{y\ge0}\left(\frac{2\pi}{\sqrt{1+m^2+y^2}}+D_m(y)\right).
 \tag{2}
\]

## 3. Small and large minimum radius

At fixed endpoint radius \(r\), put \(y=\sqrt{r^2-1-m^2}\). The two arctangent derivatives in \(m\) are \(-1/y\) and \(-r/[y(1+m^2)]\). Consequently
\[
 \frac{\partial}{\partial m}D_m\!\left(\sqrt{r^2-1-m^2}\right)
 =-\frac{2m(m-1)^2}{y(1+m^2)}\le0.
\]
The infimum in (2) is nonincreasing in \(m\). Radii lost when the domain shrinks cannot lower the infimum: because \(D_m\ge0\), they give at least the new value at \(y=0\). For \(y\ge5\) the full expression \(2\pi+2\pi/r+D_m(y)\) exceeds 10. The exact verifier excludes all of \([0,5]\) below \(9.508\) at \(m=299/200\), covering every smaller \(m\). At \(m=1/4\), the same interval calculation gives a bound above \(9.57635\). This proves the asserted strict clearance.

For \(m\ge299/200\), we use the pointwise bound \(e(x,v)\le g(x)=4x/(1+x^2)\), valid here since \(r>\pi/2\). Put \(B=g(m)\), \(X_\pm=\sqrt{R_\pm^2-1}\), and
\[
 Q(m)=4\pi+2\pi\sum_\pm \frac1{R_\pm}
             -4\sum_\pm\log\frac{R_\pm}{\sqrt{1+m^2}}.
\]
On either side of a minimum, integrate the nonnegative deficit \(B-g(x)\) with \(|x'|\le1\). This gives \(L\ge Q(m)/B+\sum_\pm(X_\pm-m)\). For fixed endpoint radii, its derivative in \(m\) is \(-Q(m)g'(m)/g(m)^2\), which is positive since \(g'<0\), \(Q'=2g\), and \(Q(299/200)>0\). The last assertion is checked for all admissible endpoints using \(R_\pm<8.6\), a consequence of the upper bound and the opposite support direction.

It remains to minimize at \(m=299/200\). For each endpoint the scalar function to minimize before division by \(B\) is
\[
 \frac{2\pi}{\sqrt{1+X^2}}+B(X-m)
       -4\log\frac{\sqrt{1+X^2}}{\sqrt{1+m^2}}.
\]
Its derivative is increasing for \(X\ge m\); its zero is bracketed in \([2.9220,2.9225]\). The verifier then gives \(L>9.51253\) in this remaining case. This completes the proof.

## Verification

Run \(\texttt{node verify-potential.js}\). It uses outward BigInt intervals; the main scalar check and the clearance check exhaust respectively 1165 and 395 boxes, by bisection. No condition of endpoint symmetry is used. The cone and spiral input is from M. Ghomi and J. Wenk, [*Shortest closed curve to inspect a sphere*](https://ghomi.math.gatech.edu/Papers/sphere.pdf), J. Reine Angew. Math. **781** (2021), 57–84; the open-curve arguments are linked above.
