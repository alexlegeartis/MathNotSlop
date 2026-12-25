# Weighted harmonic conjugates under a one-sided distortion condition (2003/2008)

Alexey Kravatskiy. Part of [SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale](https://mathnotslop.github.io/overview/). 25 December 2026.

## Original questions

[Stević, Weighted integrals and conjugate functions in the unit disk, Acta Sci. Math. 69 (2003), 109–119, Open Question 2, p. 118](https://acta.hu/download.phtml?id=2709#page=10) asks whether Corollary 1, the harmonic conjugate mixed-norm implication for admissible weights, extends to inner or outer exponent below one.

[Pavlović and Peláez, An equivalence for weighted integrals of an analytic function and its derivative, Math. Nachr. 281 (2008), 1612–1623, Section 5, p. 1619](https://doi.org/10.1002/mana.200510701) asks whether the broader one-sided distortion Condition L yields harmonic conjugacy when the inner exponent is below one. Their Theorem 1.3 covers inner exponent at least one; Theorem 5.1 covers all exponents under a stronger two-sided bound. Their analytic derivative theorem and Corollary 1.2 already solve Stević's distinct Open Question 1.

> Does Corollary 1 hold when $0<p<1$ or $0<q<1$?
>
> [Stević (2003), p. 118](https://acta.hu/download.phtml?id=2709#page=10)

> It is natural to think of whether an extension for $0<q<1$ is possible.
>
> [Pavlović and Peláez (2008), p. 1619](https://doi.org/10.1002/mana.200510701)

The exact 2003 admissibility conditions are given in source Definition 1: ω positive differentiable and integrable, W(r)=∫_r¹ω(s)ds, ψ(r)=W(r)/ω(r), (I1) ω≥AW/(1−r), (I2) ω'≤Bω/(1−r), and a uniform bound ω(r)/ω(r+δψ(r)) for every sufficiently small δ>0. I1+I2 imply Condition L, with L=B/A. Both 2003 and 2008 questions are answered by the same proof below.

## Main theorem, all simultaneous exponents

Let ω:(0,1)→(0,∞) be differentiable and integrable, satisfying the one-sided Condition L:
\[
 \omega'(r)W(r)\le L\omega(r)^2,\quad W(r)=\int_r^1\omega(s)\,ds,
 \quad \psi(r)=W(r)/\omega(r).
\]
We may take L≥0. For every 0<p≤∞, 0<q<∞, and analytic f=u+iv on the unit disk, with u,v real and v(0)=0,
\[
 \int_0^1 M_p(f,r)^q\omega(r)\,dr
 \le C_{p,q,\omega}\int_0^1 M_p(u,r)^q\omega(r)\,dr .
\]
In particular the harmonic conjugate v belongs to the same mixed norm space, with bound by u. The reverse comparison of u−u(0) with v follows by applying the theorem to −if+i u(0); equivalence of u and v themselves requires normalization of both constants. This includes all Stević admissible weights and all Pavlović–Peláez Condition-L weights with no lower bound on \(\omega'W/\omega²\). No monotonicity of \(M_p(u,r)\) for p<1 is asserted or used.

In fact the derivative estimate valid in this proof for every integer N≥1 is
\[
 |u(0)|^q+\int_0^1 \psi(r)^{Nq}M_p(f^{(N)},r)^q\omega(r)\,dr
 \le C_{N,p,q,\omega}\int_0^1 M_p(u,r)^q\omega(r)\,dr.
\]
Only N=1 is required for the questions. This higher-order estimate is a companion, not a separate historical question.

### 1. Weight geometry, one-sided only
The derivative of \(\omega W^L\) is \(W^{L-1}(\omega' W-L\omega^2)\le0\), hence that function is nonincreasing by the mean value theorem. Thus for r≤s≤t,
\[
 \omega(s)\le \omega(r)\left(\frac{W(r)}{W(s)}\right)^L,
 \qquad
 \omega(s)\ge \omega(t)\left(\frac{W(t)}{W(s)}\right)^L. \tag{A}
\]
Also \(h=W^{L+1}\) is convex because \(h'=-(L+1)\omega W^L\) is nondecreasing. Its tangent inequality and h(1)=0 give
\[
  W(r)^{L+1}\le(L+1)(1-r)\omega(r)W(r)^L,
 \qquad \psi(r)\le(L+1)(1-r). \tag{B}
\]
This is the original Proposition 6.1 implication L⇒I1. No continuity of ω' is needed.

For fixed r with 0<r<1, put
\[
 \mathcal T_r=\{t>r: W(r)/4\le W(t)\le W(r)/2\},\qquad T(r)=W^{-1}(W(r)/4).
\]
Because ω positive continuous on interior, W strictly decreases continuously to zero, so these inverse levels are unique and the interval has ω-weighted measure exactly W(r)/4. For t∈\(\mathcal T_r\), let d=t−r. By (A), for all s∈[r,t],
\[
 4^{-L}\omega(t)\le\omega(s)\le4^{L}\omega(r).
\]
Since \(W(r)-W(t)\ge W(r)/2\) and equals \(\int_r^t\omega\), it follows that
\[
 d\ge \psi(r)/(2\cdot4^L). \tag{C}
\]
No comparison of ψ at adjacent radial scales and no lower derivative bound is used.

### 2. Local harmonic mixed-norm derivative estimate

For any positive exponent e, the Hardy–Littlewood interior estimate for real harmonic u (the usual local L^e growth bound, also Stević 2003 Lemma 1) and the harmonic derivative interior estimate give
\[
 |f^{(N)}(z)|^e \le C_{e,N}a^{-Ne-2}\int_{B(z,a)} |u(\zeta)|^e\,dA(\zeta),
 \quad B(z,a)\subset\mathbb D. \tag{D}
\]
For clarity, the derivative estimate follows by harmonic Poisson expansion on radius a/2, \( |f^{(N)}(z)|\le C_N a^{-N}\sup_{|\zeta-z|\le a/2}|u(\zeta)|\); apply Hardy–Littlewood to each such point with disk radius a/2. This bound holds even if e<1; it is not the false subharmonicity of |u|^e. This local estimate also yields the precise mixed-norm form in Pavlović–Peláez 2008 Lemma 5.3. We provide details that handle both exponents simultaneously.

Suppose 1/2≤r<t<1, d=t−r, ρ=(r+t)/2. Center (D) at \(z=\rho e^{i\theta}\), choose a=d/4, and take \(e=\min(p,q,1)>0\) (for p=∞ use e=min(q,1)). The disk lies in the annulus \(r<|\zeta|<t\). If \(\zeta=s e^{i\alpha}\) lies there, \(|e^{i\alpha}-e^{i\theta}|\le 2|\zeta-z|/s\le d\), since s≥1/2; changing the harmless absolute constant gives angular separation modulo 2π at most \(C_0d\). In polar coordinates \(s\,ds\,d\alpha\le ds\,d\alpha\). For the nonnegative circular kernel \(K_d(\beta)=d^{-1}\mathbf1_{\{|\beta|_{\mathbb T}\le C_0d\}}\) of uniformly bounded L¹ norm, the estimate becomes
\[
 |f^{(N)}(\rho e^{i\theta})|^e\le
 C d^{-Ne-1}\int_r^t (K_d*|u(s e^{i\,\cdot})|^e)(\theta)\,ds .
\]
All constants absorb normalization of dA and circular convolution. Take the \(L^{p/e}\) norm (≥1, or infinity) in θ, apply ordinary Minkowski to the radial integral and Young to the angular convolution, and obtain
\[
 M_p(f^{(N)},\rho)^e \le C d^{-Ne-1}\int_r^t M_p(u,s)^e\,ds .
\]
Analytic |f^{(N)}|^p is subharmonic for p>0, so its radial means increase; the p=∞ version is the maximum principle. Hence we can replace ρ by r on the left. Raise to q/e and use Hölder since q/e≥1:
\[
 \boxed{M_p(f^{(N)},r)^q\le C d^{-Nq-1}\int_r^t M_p(u,s)^q\,ds.} \tag{E}
\]
There is no use of monotone harmonic means. This is the essential local estimate, also available via 2008 Lemma 5.3 but independently proved here.

### 3. Tail-ratio averaging

Write U(s)=M_p(u,s)^q. Take t∈\(\mathcal T_r\) and apply (E) with the lower bound on ω(s) from (A):
\[
 M_p(f^{(N)},r)^q\le
 C (t-r)^{-Nq-1}\omega(t)^{-1}\int_r^t U(s)\omega(s)\,ds.
\]
Multiply by ω(t) and integrate in t over \(\mathcal T_r\). Its exact mass W(r)/4 and (C) imply
\[
 \begin{aligned}
 \frac{W(r)}4 M_p(f^{(N)},r)^q
 &\le C\int_{\mathcal T_r}(t-r)^{-Nq-1}\,dt
           \int_r^{T(r)}U(s)\omega(s)\,ds\\
 &\le C\psi(r)^{-Nq}\int_r^{T(r)}U(s)\omega(s)\,ds .
 \end{aligned}
\]
The last step is the elementary integral \(\int_{c\psi(r)}^\infty x^{-Nq-1}dx=(c\psi(r))^{-Nq}/(Nq)\). This cancels any large growth of ψ across the tail ratio interval, and is why a two-sided derivative assumption is unnecessary.

After rearranging, multiply by ω(r)/W(r) and integrate r∈[1/2,1). Tonelli applies to nonnegative functions. For fixed s the set of possible r has r≤s≤T(r), i.e. \(W(s)\le W(r)\le4W(s)\). Thus its \(\omega(r)dr/W(r)\)-measure is at most \(\log4\), by substitution W'(r)=−ω(r). We obtain
\[
 \int_{1/2}^1 \psi(r)^{Nq} M_p(f^{(N)},r)^q\omega(r)\,dr
 \le C\int_{1/2}^1 U(s)\omega(s)\,ds .
\]

### 4. Compact radii and reduction to known analytic equivalence

Use (E) at r=1/2,t=3/4 to bound \(M_p(f^{(N)},1/2)^q\) by a constant times \(\int_{1/2}^{3/4}U(s)\omega(s)ds\), because the positive continuous ω has a positive minimum on that compact interval. The analytic radial mean monotonicity and (B), plus ∫ω finite, then yield the same norm estimate on [0,1/2].

To control the constant, apply the Hardy–Littlewood local estimate to |u|^e on disks of radius 1/16 centered at \((5/8)e^{i\theta}\). These disks lie in the same compact annulus \(1/2<|z|<3/4\). The area integral over the full annulus is bounded by \(C\int_{1/2}^{3/4}M_p(u,s)^e ds\), using e≤p; Hölder with e≤q and positive minimum of ω gives the desired \(\sup_\theta|u((5/8)e^{i\theta})|^q\le C \int_{1/2}^{3/4} Uω\). Mean value or maximum principle yields \(|u(0)|^q\le C\int Uω\). This handles potential uncontrolled behavior of ω near zero. No integrability of unsigned |u|^e outside the finite annulus is assumed.

Now set N=1. The already established Pavlović–Peláez (2008) Theorem 1.1, with their inner/outer letters exchanged, gives
\[
 \int_0^1 M_p(f,r)^q\omega(r)dr \asymp
 |f(0)|^q+\int_0^1 M_p(f',r)^q\psi(r)^q\omega(r)dr .
\]
This is exactly their Condition L (one-sided), all inner \(0<p\le\infty\) and outer \(0<q<\infty\). Since v(0)=0, \(|f(0)|=|u(0)|\). Applying our derivative estimate proves the main theorem; \(|v|\le|f|\) then gives the original harmonic conjugate norm implication. For unnormalized v, the bound includes its arbitrary constant as usual. This is a proof via the established analytic derivative equivalence, not a claim that the latter is new. If either initial integral is infinite the upper inequality is trivial; otherwise all Tonelli estimates apply without unproved finiteness of derivatives.

## Separate elementary companion: strict difference between I1+I2 and L

Pavlović–Peláez §6 printed p1621 ask whether I1+I2 and L are equivalent; Proposition 6.1 proves L⇒I1 and L⇒I2 if ω is increasing. For the general class the answer is no.

Let \(x=(1-r)^{-1}\) and \(\omega(r)=\exp[-x+2\sin x]\), \(0\le r<1\). This is smooth positive integrable, indeed comparable to \(e^{-x}\). Substitution y=(1-s)^{-1} gives
\[
 W(r)=\int_x^\infty e^{-y+2\sin y}y^{-2}\,dy\asymp e^{-x}x^{-2},
\]
where the upper bound follows from y≥x, and the lower from restricting to [x,x+1], since x≥1. Therefore \(\psi(r)\asymp x^{-2}\). On the other hand
\[
 \omega'(r)/\omega(r)=x^2(-1+2\cos x).
\]
It follows that \(|\omega'|W/\omega^2\) is bounded, so L holds even with absolute value, and I1 follows either directly from ψ≤C(1-r) or from Proposition 6.1. But \((1-r)\omega'/\omega=x(-1+2\cos x)\) takes value x along \(x=2\pi n\to\infty\); I2 fails. This answers that separate qualitative question; it is independent of the conjugate-norm estimate. Exact later searches returned only the original author text.



## Related Work

[Pavlović–Peláez 2008](https://doi.org/10.1002/mana.200510701), Lemma 5.3, supplies related local harmonic mean estimates and their Theorem 1.1 supplies the analytic derivative equivalence used here. The first edition [Pavlović 2013, Section 3.6.2](https://doi.org/10.1515/9783110281903) retains the two-sided condition in this range; the full relevant chapter of the 2019 revised edition was unavailable. [Peláez–Rättyä 2019/2020](https://doi.org/10.1007/s13324-020-00362-7) studies related doubling-weight classes. [Pavlović–Peláez 2006](https://acta.hu/download.phtml?id=2878) treats higher derivatives with analytic norms. The companion estimate here uses the harmonic real part instead.

The uniform analytic derivative equivalence, inner exponent at least one, and established two-sided condition are credited to prior work. There is no separate novelty claim for the higher-order companion.

## AI Usage
OpenAI Dot developed the tail-ratio averaging proof, checked the exact historical statements and earlier partial results, and drafted the note and explicit weight example.

## AI Reviewers
A separate OpenAI Dot review independently checked the original 2003 and 2008 questions, the harmonic local estimate for simultaneous subunit exponents, the weight-tail and Tonelli argument, the compact-radii reduction, and the explicit counterexample. This is not a Lean formalization.
