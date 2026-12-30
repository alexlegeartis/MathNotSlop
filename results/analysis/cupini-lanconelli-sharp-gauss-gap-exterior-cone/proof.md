# Sharp stability rates for the Gauss gap with an exterior cone (2020)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## Abstract

For the $p$-Gauss gap of a finite-measure open set with an exterior cone at a nearest boundary point, we obtain the sharp order in the ball gap $b$ as $b\to0$, with fixed positive normalized cone height and nonzero cone parameter. Above the critical exponent $p_*=n/(n-1)$ the optimal power is $b^{n-n/p}$, improving the powers in Cupini–Lanconelli's stability estimate. At $p=p_*$ their logarithmic loss is necessary: the sharp order is $b(\log(1/b))^{-(n-1)/n}$. A one-sided estimate of the Kuran integral removes the power loss in the lower bound. Localized and logarithmic perturbations of the ball give matching upper bounds by means of a compactly supported potential.

## Original question and result

Cupini and Lanconelli [1], in their paper first published on 2 September 2020, study the deviation between the value of a harmonic function at a point and its average on an open set. After Theorem 4.3 (accepted manuscript, p. 10, PDF p. 12) they state:
> the sharpness of our estimates (4.4) and (4.5) is still an open problem.

For $n\ge2$, let $D\subset\mathbb R^n$ be open with finite positive measure and $x_0\in D$. Write $r_0=\operatorname{dist}(x_0,\partial D)$ and define the ball gap and $p$-Gauss gap by

$$
 b=\frac{|D\setminus B(x_0,r_0)|}{|D|},\qquad
 G_p=\sup_{\substack{0\ne u\in\mathcal H(D)\cap L^p(D)}}
 \frac{\left|u(x_0)-|D|^{-1}\int_Du\right|}
 {\left(|D|^{-1}\int_D|u|^p\right)^{1/p}},
$$

with the essential supremum in the denominator when $p=\infty$. Here $\mathcal H(D)$ denotes the real harmonic functions on $D$.

Suppose that, for some $\bar x\in\partial D\cap\partial B(x_0,r_0)$, there is an exterior cone of height $R>0$ and parameter $0\le\theta<\pi/2$: a rotation and translation to $\bar x$ of the closed sector

$$
 \left\{y=(y',y_n): |y|\le R,\ \tan\theta\,|y'|\le y_n\right\}
$$

meets $\overline D$ only at $\bar x$. Put $p_*=n/(n-1)$ and $\mathcal R=R|D|^{-1/n}$. Writing $a=n-1-n/p$, the estimates (4.4) and (4.5) of [1] are

$$
 \begin{aligned}
 G_p&\ge c b\min\{\mathcal R^\gamma,b\}^{a/\gamma},
 &&p>p_*,\\
 G_{p_*}&\ge c b\left(\log\frac{\kappa}{\min\{\mathcal R^\gamma,b\}}\right)^{-1/p_*},
 &&0<\gamma<1 ,
 \end{aligned}
$$

with constants depending on the parameters as in that theorem. The low-$p$ estimate $G_p\gtrsim b$ for $1\le p<p_*$ was already shown sharp there (Proposition 4.2) using the $p=1$ result of [3]. We use the same sense of sharpness: a family with $b\to0$ for fixed nondegenerate cone parameters such that the upper and lower bounds have the same order.

**Theorem.**
Under the exterior-cone hypothesis, let $m=\min\{\mathcal R,b\}$. There exist positive constants $c,K$, with $K>1$, independent of $D$ and $R$, such that
$$
G_p\ge c b m^{n-1-n/p},\qquad p_*<p\le\infty, \tag{A}
$$

$$
G_{p_*}\ge c b\bigl(\log(K/m)\bigr)^{-1/p_*}. \tag{B}
$$
The constants may depend on $n,p,\theta$ (and $K$ can be taken fixed). Interpret the right sides as zero for $b=0$.

For each fixed $0<\theta<\pi/2$ and $R>0$, there exist families of smooth bounded open sets, with this cone parameter and height at a nearest boundary point, for which $b\to0$ and respectively

$$
 G_p\asymp b^{n-n/p}\quad(p>p_*),\qquad
 G_{p_*}\asymp b(\log(1/b))^{-1/p_*}.
$$

The critical example also works for $\theta=0$.

Thus, at fixed positive normalized cone height, (4.4) is not optimal for any fixed $\gamma<1$, whereas the logarithmic order in (4.5) is sharp. We do not optimize the simultaneous dependence on a vanishing cone height, or the supercritical rate in the stronger halfspace subclass $\theta=0$.

## The lower bounds

Both gaps are unchanged by translation and common scaling of $D,x_0$. Normalize $x_0=0$ and $|D|=1$, and write $\omega_n=|B(0,1)|$. Assume $b>0$. For $0<t\le\min(R/2,1/2)$ place $\alpha$ on the cone axis a distance $t$ from $\bar x$. The ball $B(\alpha,t\cos\theta)$ lies in the cone, and consequently $\operatorname{dist}(\alpha,D)\ge t\cos\theta$. Moreover

$$
 r_0\le|\alpha|\le r_0+t,\qquad r_0\le\omega_n^{-1/n}.
$$

As in Kuran [2] and [1], use the harmonic test function

$$
 h_\alpha(x)=1+|\alpha|^{n-2}
       \frac{|x|^2-|\alpha|^2}{|x-\alpha|^n}.
$$

It is harmonic off $\alpha$ and $h_\alpha(0)=0$: writing the numerator as $|x-\alpha|^2+2\alpha\cdot(x-\alpha)$ expresses the nonconstant part by the fundamental solution of the Laplacian and its derivatives (in dimension two, by a constant and derivatives of the logarithm). The integral over $B(0,r_0)$ is zero by the mean-value property and passage to the limit from smaller balls.

On $E=D\setminus B(0,r_0)$, only the strip $r_0\le|x|<|\alpha|$ can give a negative contribution to $h_\alpha-1$. There

$$
 0\le|\alpha|^{n-2}(|\alpha|^2-|x|^2)\le C_nt.
$$

We claim that, with $d=t\cos\theta$,
$$
\int_{\{r_0\le|x|\le|\alpha|,\ |x-\alpha|\ge d\}}
                  |x-\alpha|^{-n}\,dx\le C_{n,\theta}. \tag{C}
$$
For any sphere $S(0,r)$, its surface measure inside a ball of radius $s$ is at most $C_ns^{n-1}$, uniformly in the centers and radii. Indeed, for $s\ge r$ this follows from the area of the whole sphere; otherwise, the intersection lies in a chordal cap of radius $2s$ about a point of the intersection, and the polar-angle area formula gives the same estimate, using the whole sphere if $2s\ge r$. On a fixed sphere, partition the distances to $\alpha$ into dyadic ranges $[2^jd,2^{j+1}d)$, $j\ge0$. The integral of $|x-\alpha|^{-n}$ on the portion of the sphere in each range is at most $C_n/(2^jd)$. Summing gives $C_n/d$. Integrating in the radial variable across a strip of length at most $t$ proves (C).

It follows that
$$
\int_D h_\alpha=\int_E h_\alpha\ge b-C_{n,\theta}t. \tag{D}
$$
The one-sided estimate (D) suffices; no two-sided Lipschitz bound on the Kuran integral is needed. By the estimates in [1], Eqs. (4.18)–(4.19), or directly using

$$
 |h_\alpha(x)|\le 1+C_n\bigl(|x-\alpha|^{2-n}+|x-\alpha|^{1-n}\bigr),
$$

we have

$$
 \|h_\alpha\|_{L^p(D)}\le
 \begin{cases}
 C_{n,p,\theta}t^{-(n-1-n/p)},&p>p_*,\\
 C_{n,\theta}(\log(2/t))^{1/p_*},&p=p_*.
 \end{cases}
$$

In fact the integrand is uniformly bounded for $|x-\alpha|\ge1$, and the singular term inside that radius is bounded by $C_n|x-\alpha|^{1-n}$; integrate in polar coordinates from $t\cos\theta$ to $1$, or use the pointwise bound for $p=\infty$.

Take $t=c_0\min(R,b)$ with $c_0\le1/2$ sufficiently small depending only on $n,\theta$, so that (D) is at least $b/2$. The defining supremum for $G_p$ applied to $h_\alpha$ proves (A) and (B). Undoing the normalization replaces $R$ by $\mathcal R$.

## A potential estimate for the upper bounds

Let $e=e_1$ and fix $0<R_0<1/8$. Let $h\ge0$ be smooth, supported in $B(e,R_0)$, with $\sup h\le\delta<1/4$. Put

$$
 d(x)=|x|^2+h(x),\qquad D=\{x:d(x)<1\},\qquad r=|x-e|.
$$

We have $B(0,\sqrt{1-\delta})\subset D\subset B(0,1)$. For conjugate exponents $1/p+1/q=1$, including the endpoints, we prove
$$
G_p(D,0)\le C_n\|h+|\nabla h|+|\nabla h|^2+r|D^2h|\|_{L^q(B(0,1))}
                + C_n|B(0,1)\setminus D|. \tag{E}
$$

For $3/4<A<1$ define $F_A$ on $(0,A]$ by

$$
 F_A(A)=0,\qquad F_A'(s)=\frac{s^{-n/2}-A^{-n/2}}{2n\omega_n},
$$

and extend by zero for $s\ge A$. The radial potential $F_A(|x|^2)$ is locally integrable, is zero outside the ball of radius $\sqrt A$, and has distributional Laplacian

$$
 \delta_0-\frac{1}{\omega_n A^{n/2}}1_{B(0,\sqrt A)}.
$$

Indeed its radial derivative at radius $s>0$ within the ball is $(1-s^nA^{-n/2})/(n\omega_n s^{n-1})$. The flux tends to one at the origin, the Laplacian away from zero inside the ball is the stated constant, and there is no boundary distribution because both the potential and its first derivative vanish on the outer sphere.

Apply this construction to $\Psi_A(x)=F_A(d(x))$, supported compactly in $D$. It equals the radial potential near the origin. Off the origin, the zero extension of $F_A$ is locally $C^{1,1}$, since $F'_A(A)=0$, so the weak second derivatives have no surface terms. On $D_A=\{d<A\}$ the ordinary chain rule applies, while the derivatives vanish almost everywhere outside $D_A$ (also on the level set). Thus

$$
 \Delta\Psi_A=\delta_0-(\omega_n A^{n/2})^{-1}1_{D_A}+E_A1_{D_A},
$$

where $E_A$ vanishes outside the support of $h$ and on its intersection with $D_A$ is

$$
 \begin{aligned}
 E_A={}&F_A''(d)|\nabla d|^2+F_A'(d)\Delta d\\
       &-4|x|^2F_A''(|x|^2)-2nF_A'(|x|^2).
 \end{aligned}
$$

Here both $d$ and $|x|^2$ lie in a fixed compact subinterval of $(0,1]$; the derivatives through order three of $F_A$ on the interior branch are uniformly bounded there. In addition

$$
 |F_A'(d)|\le C(A-d)\le C(1-|x|^2)\le C|x-e|.
$$

Expanding $\nabla d=2x+\nabla h$ and $\Delta d=2n+\Delta h$ therefore gives

$$
 |E_A|\le C_n(h+|\nabla h|+|\nabla h|^2+r|D^2h|).
$$

For harmonic $u\in L^p(D)$, pair $\Delta\Psi_A$ with $u$ multiplied by a smooth cutoff equal to one on a neighborhood of the compact support of $\Psi_A$. The pairing is zero because $\Delta u=0$ there. By Hölder's inequality,

$$
 \left|u(0)-\frac1{\omega_n A^{n/2}}\int_{D_A}u\right|
 \le C_n\|u\|_{L^p(D)}
       \|h+|\nabla h|+|\nabla h|^2+r|D^2h|\|_{L^q(B(0,1))}.
$$

Since $D_A\uparrow D$ as $A\uparrow1$ and $u\in L^1(D)$, the left side converges to the corresponding expression with $D$ and normalizer $\omega_n$. Replacing $\omega_n$ by $|D|$ costs at most $C_n|B(0,1)\setminus D|\|u\|_{L^p(D)}$, using the uniform lower and upper bounds on $|D|$. Dividing by the normalized $L^p$ norm and taking the supremum proves (E).

## Sharpness above the critical exponent

Fix $0<\theta<\pi/2$. Choose $C_0>4/\sin\theta$ sufficiently large and a smooth cutoff $\eta:[0,\infty)\to[0,1]$, equal to one on $[0,C_0]$ and zero on $[2C_0,\infty)$, with $|\eta'|\le 2/C_0$. For small $\delta>0$ set

$$
 h_\delta(x)=\delta\eta(|x-e|/\delta),\qquad
 D_\delta=\{x:|x|^2+h_\delta(x)<1\}.
$$

The support lies in $B(e,R_0)$. Take $C_0$ large enough that $2/C_0<1$; then $\nabla(|x|^2+h_\delta)$ is nonzero on its level set of value one. Hence the sets have smooth boundary.

All points of norm below $r_0=\sqrt{1-\delta}$ lie in $D_\delta$, and $x_\delta=r_0e$ is a boundary point since $|x_\delta-e|<\delta$ lies in the plateau. Thus $r_0=\operatorname{dist}(0,\partial D_\delta)$. The excluded volume is $O(\delta^n)$, since it is contained in $B(e,2C_0\delta)$, and

$$
 |D_\delta|-\omega_n r_0^n
 =\omega_n(1-(1-\delta)^{n/2})-O(\delta^n)\asymp\delta .
$$

In particular $b\asymp\delta$.

To check the exterior cone, take $v\ne0$ with $v_1\ge |v|\sin\theta$. If $|v|\le(C_0-1)\delta$, then $h_\delta(x_\delta+v)=\delta$ and $|x_\delta+v|^2>r_0^2$, so $d(x_\delta+v)>1$. If $|v|>(C_0-1)\delta$, its first coordinate after translation exceeds $r_0+(C_0-1)\delta\sin\theta>1$, also giving $d>1$. The entire infinite cone is therefore exterior to $\overline{D_\delta}$ except at its vertex, allowing any fixed height $R$.

The estimates $h_\delta\le\delta$, $|\nabla h_\delta|\le C_\theta$, and $|D^2h_\delta|\le C_\theta/\delta$ show that the expression inside the norm of (E) is uniformly bounded and supported in volume $O(\delta^n)$. Consequently, for $p>p_*$ and $q=p/(p-1)$ (with $q=1$ when $p=\infty$),

$$
 G_p(D_\delta,0)\le C_{n,p,\theta}\delta^{n/q}
                       \asymp b^{n-n/p}.
$$

Together with (A), this proves the claimed optimal order.

## Sharpness at the critical exponent

For small $\delta>0$ set $\rho=\delta^{1/4}<R_0/4$ and choose a smooth function $\eta_0:[0,\infty)\to[0,1]$ equal to zero on $[0,1]$ and one on $[2,\infty)$. Define

$$
 a_\delta(s)=\eta_0(s/\rho)\eta_0(R_0/s),\qquad
 L_\delta=\int_0^\infty a_\delta(s)\frac{ds}{s},\qquad
 f_\delta(r)=L_\delta^{-1}\int_r^\infty a_\delta(s)\frac{ds}{s}.
$$

The function $f_\delta$ is smooth, nonincreasing, one for $r\le\rho$ and zero for $r\ge R_0$. Since $a_\delta=1$ on $[2\rho,R_0/2]$, $L_\delta\asymp\log(1/\delta)$. Set $h_\delta(x)=\delta f_\delta(|x-e|)$ and use the same definition of $D_\delta$. Again $r_0=\sqrt{1-\delta}$ is the inner radius and $x_\delta=r_0e$ is a nearest boundary point.

For $v\ne0$ with $v_1\ge |v|\sin\theta$, if $|v|\le\rho-\delta$ the point $x_\delta+v$ is on the plateau and $d(x_\delta+v)>1$. Otherwise $|x_\delta+v|^2\ge r_0^2+(\rho-\delta)^2>1$ for small $\delta$. This uses only $v_1\ge0$, so the infinite cone is exterior even for $\theta=0$.

We estimate the volume loss. If $x=t\omega$ in the unit ball is excluded from $D_\delta$, then $r_0\le t\le1$, and

$$
 1-t^2\le\delta f_\delta(|t\omega-e|),\qquad |\omega|=1.
$$

Writing $s=|\omega-e|$, we have $|t\omega-e|\ge s/2$ for $s\ge2\delta$, because $1-t<\delta$. Hence the radial thickness of the excluded set is at most $C\delta f_\delta(s/2)$ on such rays. For $s<2\delta$, the thickness is at most $\delta$ and the area of the spherical cap is $O(\delta^{n-1})$. Since

$$
 f_\delta(s/2)\le L_\delta^{-1}\bigl(\log(2R_0/s)\bigr)_+
$$

and the logarithm is integrable on the sphere for $n\ge2$, it follows that
$$
|B(0,1)\setminus D_\delta|
 \le C_n\delta/L_\delta+C_n\delta^n=o(\delta). \tag{F}
$$
Thus $b\asymp\delta$ as before.

At the critical exponent the conjugate exponent is $q=n$. On $r\le\rho$ we have $h_\delta=\delta$, and on $\rho\le r\le R_0$,

$$
 |h_\delta|\le\frac{\delta}{L_\delta}\log(R_0/r),\quad
 |\nabla h_\delta|\le\frac{C\delta}{L_\delta r},\quad
 |D^2h_\delta|\le\frac{C\delta}{L_\delta r^2}.
$$

The last estimate follows from $|a_\delta'(r)|\le C/r$ and differentiation of the radial profile. Derivatives vanish outside the transition annulus. In particular $\|\nabla h_\delta\|_\infty=o(1)$, which ensures a smooth boundary as above. The $L^n$ norm of $h_\delta$ is $O(\delta/L_\delta)$, using $\rho L_\delta\to0$ for the plateau and integrability of $(\log(R_0/r))^n r^{n-1}$ for the annulus. Moreover,

$$
 \int|\nabla h_\delta|^n+\int(r|D^2h_\delta|)^n
 \le C\frac{\delta^n}{L_\delta^n}\int_\rho^{R_0}\frac{dr}{r}
 \le C\delta^n L_\delta^{-(n-1)} .
$$

The norm of $|\nabla h_\delta|^2$ is no larger in order, since it is at most $\|\nabla h_\delta\|_\infty\|\nabla h_\delta\|_{L^n}$. Combining these estimates with (E) and (F) yields

$$
 G_{p_*}(D_\delta,0)\le C_n\delta L_\delta^{-(n-1)/n}
        \asymp b(\log(1/b))^{-(n-1)/n}.
$$

The lower bound (B) proves sharpness.

## Relation to previous work

The Kuran test function is classical [2]; the sharp $L^1$ estimate and its ellipsoid sharpness family are due to [3]. The original paper [1] already treats the subcritical range and derives the Kuran norm estimates used above. Its Step II of the proof of Theorem 4.3 uses a two-sided displacement estimate for every exponent $\gamma<1$. The one-sided strip estimate avoids this loss. The potential construction is related to the mean-value density argument in its Proposition 5.2, but the explicit estimate (E) retains the small volume loss instead of a uniform-norm defect. This is important for the critical example and avoids requiring a uniformly bounded $C^{1,\alpha}$ norm of the local supercritical perturbations. The later results of Cupini and Lanconelli [4], [5] treat surface averages, not the volume gaps considered here. The present result determines the sharp stability order in the ball gap for the two regimes of Theorem 4.3, at fixed nondegenerate cone geometry.

## References

1. G. Cupini and E. Lanconelli, *Stability of the mean value formula for harmonic functions in Lebesgue spaces*, Annali di Matematica Pura ed Applicata 200 (2021), 1149–1174; first published 2 September 2020. [DOI](https://doi.org/10.1007/s10231-020-01030-0) · [accepted manuscript, p. 10](https://cris.unibo.it/bitstream/11585/820037/2/cupini_lanconelli_v19.pdf#page=12).
2. Ü. Kuran, *On the mean-value property of harmonic functions*, Bulletin of the London Mathematical Society 4 (1972), 311–312. [DOI](https://doi.org/10.1112/blms/4.3.311).
3. G. Cupini, E. Lanconelli, N. Fusco and X. Zhong, *A sharp stability result for the Gauss mean value formula*, Journal d’Analyse Mathématique 142 (2020), 587–603. [DOI](https://doi.org/10.1007/s11854-020-0144-1) · [accepted manuscript](https://cris.unibo.it/bitstream/11585/796780/7/CupFusLanZho_v8.pdf).
4. G. Cupini and E. Lanconelli, *On the surface average for harmonic functions: a stability inequality*, Bruno Pini Mathematical Analysis Seminar 14(2) (2023), 129–138. [DOI](https://doi.org/10.6092/issn.2240-2829/18860).
5. G. Cupini and E. Lanconelli, *On the harmonic characterization of the spheres: a sharp stability inequality*, Potential Analysis 63 (2025), 1181–1207. [DOI](https://doi.org/10.1007/s11118-025-10200-9) · [arXiv:2309.11846v1](https://arxiv.org/abs/2309.11846v1).

## AI Usage

OpenAI Dot developed the one-sided shell estimate, the potential upper bound, and the sharpness constructions, and prepared the exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original formulation, the lower and upper estimates, both sharpness families, and relevant prior work.
