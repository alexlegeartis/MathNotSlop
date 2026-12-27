# A Counterexample to the Rectangular Table Conjecture (1991)

Fenn's theorem guarantees that a prescribed square table can be placed horizontally on any nonnegative continuous hill with compact convex support, keeping its center over the hill. [Klee and Wagon (1991), Problem 11.7, pp. 141–142](https://djvu.online/file/oV2vSMK3bRPf8), explicitly ask whether this holds for rectangular tables. [Yang (2026), Conjecture 5.2](https://arxiv.org/pdf/2606.23089#page=6) and [Sadr (2026), Conjecture 2](https://arxiv.org/pdf/2610.41010#page=6) repose the fixed-size question, the latter with broader sign allowance.

**Theorem.** There is a globally smooth nonnegative function \(f:\mathbb R^2\to\mathbb R\), supported on the closed disk \(K=\{x:|x|\le3\}\) and positive throughout its interior, for which a prescribed rectangle of side lengths \(2/\sqrt5\) and \(4/\sqrt5\) admits no congruent placement with center in \(K\) and equal heights at its four vertices.

## The opposite-pair equations

Choose \(\alpha\in(0,\pi/2)\) with \(c=\cos\alpha=3/5\) and \(s=\sin\alpha=4/5\). Write \(u_\theta=(\cos\theta,\sin\theta)\), \(v_\theta=u_{\theta+\alpha}\), and \(w_\theta=u_{\theta+\pi/2}\). The rectangle has vertices \(\{\pm u_\theta,\pm v_\theta\}\), and all congruent placements are covered by rotating and translating it (reflections add none, because the rectangle has reflection symmetry).

Take a smooth radial cutoff \(\rho\) supported in \((1/2,3/2)\), equal to one near \(r=1\). In polar coordinates set
\[
 P_\tau(r,\theta)=\rho(r)\bigl(\cos3\theta+\tau(r-1)^2\sin3\theta\bigr).
\]
Let \(E_j(r,\theta)=\rho(r)e_j(\theta)\) for \(j=2,4\), where \(e_2,e_4\) are real \(\pi\)-periodic trigonometric polynomials to be determined. Consider
\[
 g_\varepsilon(x)=9-|x|^2+\varepsilon P_\tau(x)+\varepsilon^2E_2(x)+\varepsilon^4E_4(x).
\]
The term \(P_\tau\) is odd, and \(E_2,E_4\) even.

The two opposite-corner equalities at center \(z\) are
\[
 g_\varepsilon(z+u_\theta)-g_\varepsilon(z-u_\theta)=
 g_\varepsilon(z+v_\theta)-g_\varepsilon(z-v_\theta)=0 .
\]
Their unperturbed terms are \(-4z\cdot u_\theta\) and \(-4z\cdot v_\theta\), an invertible linear system uniformly in \(\theta\) since \(s>0\). The other terms as functions of \(z\) have global bounds and Lipschitz constants \(O(|\varepsilon|)\). Applying the inverse linear matrix gives a contraction on all of \(\mathbb R^2\) for small \(|\varepsilon|\). Thus there is exactly one center \(z_\varepsilon(\theta)\), with \(z_\varepsilon=O(|\varepsilon|)\) uniformly. The implicit function theorem gives smooth dependence and uniform Taylor remainders on the compact angular parameter space. As \(g_{-\varepsilon}(-x)=g_\varepsilon(x)\), uniqueness implies \(z_{-\varepsilon}=-z_\varepsilon\), so
\[
 z_\varepsilon=\varepsilon Z+\varepsilon^3W+O(\varepsilon^5).
\]

The remaining height difference is the difference of the two opposite-pair averages:
\[
 H_\varepsilon(\theta)=\tfrac12\bigl[g_\varepsilon(z_\varepsilon+u_\theta)+g_\varepsilon(z_\varepsilon-u_\theta)
 -g_\varepsilon(z_\varepsilon+v_\theta)-g_\varepsilon(z_\varepsilon-v_\theta)\bigr].
\]
It is even in \(\varepsilon\); four equal heights require \(H_\varepsilon=0\).

## Angular corrections

Denote by \(D_X^jP\) the \(j\)-th directional derivative with fixed vector \(X\). Expanding the opposite equations for \(a=u_\theta,v_\theta\) gives
\[
 Z\cdot a=P_\tau(a)/2,\qquad W\cdot a=\tfrac14D_Z^2P_\tau(a)+\tfrac12D_ZE_2(a).
\]
The pair average at \(a\) is
\[
\begin{aligned}
 8-|z_\varepsilon|^2
 &+\varepsilon^2(D_ZP_\tau(a)+E_2(a))\\
 &+\varepsilon^4(D_WP_\tau(a)+\tfrac16D_Z^3P_\tau(a)+\tfrac12D_Z^2E_2(a)+E_4(a))+O(\varepsilon^6).
\end{aligned}
\]
Parity and Taylor expansion give these coefficients, and the smooth implicit branch ensures uniform errors. The common first term cancels in \(H_\varepsilon\).

All angular coefficient functions are trigonometric polynomials: expressing \(Z,W\) in the moving frame \((u_\theta,w_\theta)\) requires only linear combinations with constants \(c,s\), and derivatives at \(r=1\) of the stated functions in polar coordinates are finite trigonometric polynomials. The coefficients of \(H_\varepsilon\) are \(\pi\)-periodic by reversing both opposite pairs.

For each nonzero integer \(k\), \(e^{ik\alpha}\ne1\). Indeed \(e^{i\alpha}=(3+4i)/5\) is not an algebraic integer, having rational trace \(6/5\), and therefore is not a root of unity. Thus every real mean-zero trigonometric polynomial \(p\) has a unique mean-zero solution \(e\) of \(e(\theta)-e(\theta+\alpha)=p(\theta)\) in trigonometric polynomials, by dividing each nonzero Fourier coefficient by \(1-e^{ik\alpha}\). Realness and \(\pi\)-periodicity are preserved.

Because the values and gradients of \(P_\tau\) on the unit circle are independent of \(\tau\), the second-order coefficient \(h_2\) without \(E_2\) is also independent of \(\tau\). At \(\tau=0\), reflection in the horizontal axis swaps \(u,v\) upon changing \(\theta\) to \(-\theta-\alpha\), and reflects the unique center. Thus \(h_2(-\theta-\alpha)=-h_2(\theta)\), giving zero mean. Choose \(e_2(\theta)-e_2(\theta+\alpha)=-h_2(\theta)\), with mean zero. This removes the quadratic coefficient. By uniqueness, \(e_2(-\theta)=e_2(\theta)\), since reflection solves the same equation. Hence at \(\tau=0\) the corrected raw hill without \(E_4\) still has reflection symmetry.

Let \(h_{4,\tau}\) be the fourth-order coefficient with this \(E_2\) and without \(E_4\). Its mean for \(\tau=0\) is zero by reflection.

## Calculation of a nonzero fourth-order mean

Use \(\langle p\rangle=(2\pi)^{-1}\int_0^{2\pi}p(\theta)d\theta\), angular derivatives denoted by primes, and \(A_\pm=A(\theta\pm\alpha)\). Set
\[
 A=\cos(3\theta)/2,\qquad q=\sin(3\theta),\qquad
 B=(A_+-cA)/s,\quad B_v=(c A_+-A)/s.
\]
The components of \(Z\) on the two moving frames are \((A,B)\) and \((A_+,B_v)\), independent of \(\tau\).

Denote by \(\delta\) the difference between the \(\tau=1\) and \(\tau=0\) calculations. Near the circle \(Q=P_1-P_0=(r-1)^2 q(\theta)\); its value and gradient vanish there. Along \(u_\theta+hZ\),
\[
 r-1=hA+h^2B^2/2+O(h^3),\quad \arg=\theta+hB+O(h^2),
\]
and therefore
\[
 Q(u_\theta+hZ)=h^2 qA^2+h^3(qAB^2+q'A^2B)+O(h^4).
\]
The same formulas apply at \(v_\theta\) with \(A_+,B_v,q_+,q_+'\). The opposite equations imply \(\delta W\cdot u_\theta=qA^2/2,\ \delta W\cdot v_\theta=q_+A_+^2/2\), so
\[
 \delta W\cdot w_\theta=(q_+A_+^2-cqA^2)/(2s),\quad
 \delta W\cdot w_{\theta+\alpha}=(cq_+A_+^2-qA^2)/(2s).
\]
Put \(S=A_++A_--2cA,\ D=A_+-A_-\). Since \(\nabla P_0(u_\theta)=2A'w_\theta\) and \(\nabla Q=0\) there, the change in the mean difference of \(D_WP_\tau\) is
\[
 s^{-1}\langle A'(q_+A_+^2-cqA^2)-A_+'(cq_+A_+^2-qA^2)\rangle
 =s^{-1}\langle qA^2S'\rangle ,
\]
using periodic shifts. The change in the cubic directional derivative term is the coefficient \(qAB^2+q'A^2B\) of \(h^3\). On shifting the corresponding \(v\)-integral by \(-\alpha\), \(B_v\) becomes \((cA-A_-)/s\). The mean change in the cubic difference is thus
\[
 \left\langle \frac{qASD}{s^2}+\frac{q'A^2S}{s}\right\rangle
\]
because the difference of the corresponding tangential components is \(S/s\) and their sum \(D/s\). The \(E_2\) term is unchanged. Integration by parts gives
\[
 \langle h_{4,1}-h_{4,0}\rangle
 =\left\langle \frac{qAS(D-2sA')}{s^2}\right\rangle.
\]
Now \(S=2(\cos3\alpha-c)A\), \(D-2sA'=(3s-\sin3\alpha)\sin3\theta\), and \(\langle A^2\sin^2 3\theta\rangle=1/32\). Thus
\[
 \langle h_{4,1}\rangle
 =\frac{(\cos3\alpha-c)(3s-\sin3\alpha)}{16s^2}
 =-\frac{192}{625}
\]
using \(\cos3\alpha=-117/125,\ \sin3\alpha=44/125\), and the zero mean at \(\tau=0\).

Fix \(\tau=1\). Choose \(e_4(\theta)-e_4(\theta+\alpha)=-h_{4,1}(\theta)-192/625\), the unique mean-zero polynomial since the right side has zero mean. This correction enters the fourth-order coefficient only by its difference at \(u_\theta,v_\theta\), leaving \(Z,W\) unchanged. Then
\[
 H_\varepsilon(\theta)=-\frac{192}{625}\varepsilon^4+O(\varepsilon^6)
\]
uniformly in \(\theta\), strictly negative for sufficiently small nonzero \(\varepsilon\).

## A globally smooth nonnegative hill

For such a fixed \(\varepsilon\), define \(f=\chi(g_\varepsilon)\), where \(\chi(a)=\exp(-1/a)\) for \(a>0\) and \(0\) otherwise. This function is smooth and strictly increasing on positive arguments. All perturbations vanish outside \(1/2<|x|<3/2\); on this annulus \(g_\varepsilon>0\) for small \(\varepsilon\). Thus \(f\) is smooth globally and positive exactly on the open disk of radius 3.

For every center \(z\in K\) at least one of the proposed table vertices lies strictly inside \(K\). Indeed, using the orthogonal angular bisectors of \(u_\theta,v_\theta\), the mean squared projection of any unit vector onto these two unit vectors is at least \(\sin^2(\alpha/2)\). Hence \(\max(|z\cdot u_\theta|,|z\cdot v_\theta|)\ge |z|\sin(\alpha/2)\). Choosing the opposite sign makes the corresponding vertex squared norm at most
\[
 r^2+1-2r/\sqrt5,\qquad 0\le r=|z|\le3.
\]
Here \(\sin(\alpha/2)=1/\sqrt5\), and the maximum of this convex quadratic occurs at an endpoint, with both endpoint values \(1,\,10-6/\sqrt5<9\). At least one corner is thus positive.

If all four \(f\)-values were equal, they would all be positive, and strict monotonicity of \(\chi\) forces equal raw \(g_\varepsilon\)-values. The opposite equations force the unique center previously studied, and equality of the pair averages would imply \(H_\varepsilon=0\), a contradiction. This proves the theorem.

## Related work

[Fenn (1970)](https://doi.org/10.1112/blms/2.1.73) proves the square theorem. [Meyerson (1981), pp. 59–64](http://topology.nipissingu.ca/tp/reprints/v06/tp06107.pdf) discusses the broader cyclic-quadrilateral question; Klee and Wagon already explain why that broader question is false and separately ask the rectangular question. [Baritompa–Löwen–Polster–Ross (2005), §4](https://arxiv.org/abs/math/0511490) distinguish horizontal placement from nonwobbling placement and record the nonsquare horizontal question as unresolved. Yang and Sadr reposed the same fixed-size question in 2026. Targeted searches and direct problem-archive checks did not locate an earlier exact rectangular counterexample. Our construction answers the historical question once, not separately for each reposing. We do not claim a result on nonwobbling or tilted tables, prescribed-shape rectangles on individual Jordan curves, or all nonsquare aspect ratios.

**AI Usage.** OpenAI Dot developed the argument and prepared the exposition.

**AI Reviewers.** An independent OpenAI Dot mathematical reviewer checked the original question, the opposite-pair equations, the fourth-order coefficient, the finite angular corrections, and the smooth nonnegative hill construction, and identified Sadr's later reposing. No human peer review or Lean formalization is claimed.
