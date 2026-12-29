# Complete monotonicity of Robin box eigenvalues and failure on general domains (2017)

Alexey Kravatskiy

Research led by OpenAI Dot.

## Original questions

Keady and Wiwatanapataphee ask:

> Is the inverse of $\phi_2$ completely monotone? Is the inverse of $\phi_1$ completely monotone (and, perhaps even Stieltjes)? *Keady and Wiwatanapataphee, Question 1, p. 3 ([Keady and Wiwatanapataphee 2017](https://arxiv.org/pdf/1705.09147v1#page=3)).*

Here $\phi_1(u)=\arctan(1/u)/u$ and $\phi_2(u)=\phi_1(\sqrt u)$. Thus their inverses are respectively $\mu$ and $\mu^2$. The inverse $\phi_2^{-1}$ is also explicitly asked about in [Keady–Khajohnsaksumeth–Wiwatanapataphee (2018)](https://doi.org/10.1080/25742558.2018.1477543). Let $\lambda_1(t\Omega;\beta)$ denote the first eigenvalue of the Laplacian with boundary condition $u+\beta\partial_nu=0$ on $t\Omega$, with $\beta>0$ fixed. The authors' general setting includes bounded simply connected domains with piecewise smooth boundary. Since the dilation property holds for the Dirichlet problem, they ask:

> It is an open question as to whether this is true when $\beta>0$, even for $\Omega_1$ a rectangle.
>
> *Keady and Wiwatanapataphee, Section 6, p. 925, [2018 article](https://files.ele-math.com/articles/mia-21-62.pdf#page=15); see also [2017 preprint, Section 13.1](https://arxiv.org/pdf/1705.09147v1#page=52).*

Strict complete monotonicity means $(-1)^k f^{(k)}(w)>0$ for every $w>0$ and integer $k\ge0$.

# A positive Laplace density

Let $a=\pi/2$, $F(z)=z\tan z$, $m(z)=\cot z$. For each $w>0$, there is a unique $x_w\in(0,a)$ with $F(x_w)=w$, as the real function increases from zero to infinity. On positive arguments $\phi_1(m(x))=F(x)$, so $\mu(w)=m(x_w)$. We show that the negative derivative has a strictly positive Laplace density.

Work on the positively oriented rectangle $[0,a]\times[-R,R]$ in the complex $z$-plane with the integrand $m(z)F'(z)/(F(z)-w)^2$. The apparent boundary singularities at $z=0,a$ are removable: at $0$, $m(z)=1/z+O(z)$ and $F'(z)=2z+O(z^3)$; at $a$, $m(z)=O(z-a)$, $F'(z)=O((z-a)^{-2})$, and $(F(z)-w)^{-2}=O((z-a)^2)$. One may equivalently indent both by semicircles of radius $\varepsilon$, whose integrals vanish. For $z=x+iy$ with $0<x<a$, $$\operatorname{Im}F(z)=\frac{x\sinh(2y)+y\sin(2x)}{\cos(2x)+\cosh(2y)}$$ has the sign of $y$ when $y\ne0$, so the only pole inside is $z=x_w$. Its residue is $\mu'(w)$, by using the local coordinate $F(z)$ (its derivative is strictly positive at $x_w$). The top and bottom integrals vanish as $R\to\infty$, because $F(z)=\pm iz+O(R e^{-2R})$, $F'$ and $m$ stay bounded there and $|F-w|\gg R$ uniformly on $0\le\operatorname{Re}z\le a$.

On the upper left side $z=iy$, $F(z)=-r$, where $r=y\tanh y$ increases bijectively from $0$ to $\infty$, and $m(z)=-i\coth y$. Traversal of the upper left side is downward, and the lower side is conjugate with opposite orientation. Dividing their combined contribution by $2\pi i$ therefore gives $$-\frac1\pi\int_0^\infty \frac{\coth y(r)}{(w+r)^2}\,dr .$$ At $r\downarrow0$, $\coth y(r)=O(r^{-1/2})$; at infinity it is bounded.

On the upper right side $z=a+iy$, $F(z)=-y\coth y+i a\coth y$, $m(z)=-i\tanh y$; the side is traversed upward. Integrating $m\,dF/(F-w)^2$ by parts gives $\int dm/(F-w)$, since $m/(F-w)\to0$ at both endpoints: at $0$, $m=O(y)$, $F=O(y^{-1})$ with modulus comparable to $y^{-1}$, and at infinity $F\sim-y+ia$. Now $dm=-i\operatorname{sech}^2 y\,dy$. The lower side is conjugate with opposite orientation, so the combined right contribution divided by $2\pi i$ is $$\frac1\pi\operatorname{Re}\int_0^\infty \frac{\operatorname{sech}^2 y}{w+y\coth y-i a\coth y}\,dy .$$ Together the two vertical contributions equal $\mu'(w)$.

Insert $1/(w+r)^2=\int_0^\infty t e^{-t(w+r)}dt$ on the left and the ordinary Laplace identity $1/u=\int_0^\infty e^{-ut}dt$ for the right complex denominator (its real part is at least $w+1$). The left interchange is Tonelli and finite by the displayed endpoint estimates. The right interchange is absolute by $\int_0^\infty\operatorname{sech}^2 y\,dy=1$ and $\operatorname{Re}u\ge w+1$. This yields $$-\mu'(w)=\int_0^\infty e^{-wt}D(t)\,dt.$$ $$\begin{aligned}
 D(t)&=\frac{t}{\pi}\int_0^\infty e^{-tr}\coth y(r)\,dr
 \\ &\quad-\frac1\pi\int_0^\infty \operatorname{sech}^2 y\,e^{-ty\coth y}\cos(at\coth y)\,dy.\end{aligned}$$ The first integral term is at least $1/\pi$, since $\coth y(r)\ge1$. The second has absolute value at most $e^{-t}/\pi$, since $y\coth y\ge1$. Thus $D(t)\ge(1-e^{-t})/\pi>0$ for every $t>0$. At every $w>0$, finiteness of the transform at $w/2$ allows multiplication by each $t^k$ under $e^{-wt}$, giving every strict alternating derivative of $-\mu'$, and hence of $\mu$ from first order onwards. Also $\mu(w)\to0$ as $w\to\infty$; integration with Tonelli gives $\mu(w)=\int_0^\infty e^{-wt}D(t)/t\,dt$ if desired. No boundary inversion or unexplained branch outside this strip is used.

# The Stieltjes question

The identity $(w+1)\mu=a+\mu-\arctan\mu$ follows from the definition, with $a=\pi/2$. Since $\mu\le a/w$ and $0<\mu-\arctan\mu=O(\mu^3)$, it gives $$\mu(w)=\frac a{w+1}+O(w^{-4})
   =\frac a w-\frac a{w^2}+\frac a{w^3}+O(w^{-4}),
  \qquad \mu(w)>\frac a{w+1}.$$ Suppose $\mu(w)=\int_{[0,\infty)}(w+r)^{-1}\,d\nu(r)$ with $\nu$ positive; the constant term of any Stieltjes representation must vanish since $\mu(\infty)=0$, and any $1/w$ term is included as mass at zero. Monotone convergence in $w\mu(w)$ gives $\int d\nu=a$. In $w^2(a/w-\mu(w))$ it gives $\int r\,d\nu=a$, since the integrand is $wr/(w+r)$. In $w^3(\mu(w)-a/w+a/w^2)$ it gives $\int r^2\,d\nu=a$, using the integrand $wr^2/(w+r)$. Hence $\int(r-1)^2\,d\nu=0$, forcing $\mu(w)=a/(w+1)$, a contradiction. This concerns the inverse $\mu$, not the already understood Stieltjes properties of the direct functions.

# Robin dilation on boxes

The inverse $\mu^2$ of $\phi_2$ is strictly completely monotone by Leibniz’s rule. For $\Omega=\prod_{j=1}^N(-a_j,a_j)$ and the article’s convention $u+\beta\partial_nu=0$ with fixed $\beta>0$, the lowest interval mode on $(-ta_j,ta_j)$ has frequency $v_j$ determined by $v_j\tan(ta_jv_j)=1/\beta$ with $0<ta_jv_j<\pi/2$. Thus $\beta v_j=\mu(ta_j/\beta)$, and separation of variables gives $$\lambda_1(t\Omega;\beta)=\beta^{-2}\sum_{j=1}^N\mu(ta_j/\beta)^2
 \qquad(t>0).$$ Positive rescaling of the argument and finite sums preserve strict complete monotonicity. This proves the positive box part of the dilation question.


# Failure of convexity on a simply connected polygon
The positive conclusion for boxes does not extend to all the domains considered in the source. We construct a bounded simply connected orthogonal polygon $\Omega$, with rational vertices, for which $t\mapsto\lambda_1(t\Omega;\beta)$ is not convex for any fixed $\beta>0$. Throughout this section, write $\Lambda(D;\eta)$ for the first eigenvalue on a bounded Lipschitz domain $D$ with boundary condition $\partial_n u+\eta u=0$, where $\eta>0$. Its variational characterization is

$$
 \Lambda(D;\eta)=\inf_{0\ne u\in H^1(D)}
 \frac{\displaystyle\int_D|\nabla u|^2+
       \eta\int_{\partial D}|u|^2\,dS}
      {\displaystyle\int_D|u|^2}.
 \tag{1}
$$

We first set $\eta=1$. The construction has two steps: a strict downward jump in the derivative of the smaller of two rectangular eigenvalues, and a thin connecting corridor which preserves the resulting strict convexity violation.

## Two rectangular eigenvalue branches
For a rectangle $R$ with side lengths $\ell_1,\ell_2>0$, put $f_R(t)=\Lambda(tR;1)$. By separation of variables,

$$
 f_R(t)=k_1(t)^2+k_2(t)^2,\qquad
 k_j(t)\tan(t\ell_j k_j(t)/2)=1,
 \quad 0<t\ell_j k_j(t)/2<\pi/2.
$$

The tangent-root formulas already appear in the work of Keady and Wiwatanapataphee [Keady and Wiwatanapataphee (2016)](https://arxiv.org/abs/1604.03394v2) (Section 3.4). The roots are unique and smooth; implicit differentiation gives $k'_j(t)<0$ because both partial derivatives of $k\tan(t\ell_j k/2)$ with respect to $t,k$ are positive. On writing $x=t\ell_j k_j(t)/2$, the equation is $x\tan x=t\ell_j/2$. The limits $x\to0$ as $t\downarrow0$ and $x\to\pi/2$ as $t\to\infty$ give

$$
 \begin{aligned}
 \lim_{t\downarrow0}t f_R(t)&=2(\ell_1^{-1}+\ell_2^{-1}),\\
 \lim_{t\to\infty}t^2 f_R(t)&=\pi^2(\ell_1^{-2}+\ell_2^{-2}).
 \end{aligned}
 \tag{2}
$$

In particular $f_R$ is a smooth bijection from $(0,\infty)$ onto itself with strictly negative derivative.

Let $A$ be the unit square and $B$ the rectangle with side lengths $3/5$ and $10$. Set $a(t)=f_A(t)$ and $b(t)=f_B(t)$. Their endpoint coefficients are

$$
 \begin{array}{c|cc}
     & \lim_{t\downarrow0}t f_R(t)&\lim_{t\to\infty}t^2f_R(t)\\
 A   &4&2\pi^2\\
 B   &53/15&(2509/900)\pi^2 .
 \end{array}
$$

The ordering is reversed at the two ends of the dilation range. To arrange a crossing with unequal derivatives, define $s(t)=b^{-1}(a(t))/t$, a smooth positive function. By (2),

$$
 s(0+)=53/60<1,\qquad
 s(\infty)=\sqrt{2509/1800}>1.
$$

Indeed $b(s(t)t)=a(t)$, and applying the appropriate limit in (2) to both arguments gives the two ratios. The mean-value theorem yields $t_0>0$ with $s'(t_0)>0$. Write $s_0=s(t_0)$. Differentiating this identity and using $b'<0$ yields

$$
 a(t_0)=b(s_0t_0),\qquad
 a'(t_0)=b'(s_0t_0)(s_0+t_0s'(t_0))
       <s_0 b'(s_0t_0).
$$

Thus for $g(t)=\min\{a(t),b(s_0t)\}$, the active branch to the left of $t_0$ is $b(s_0t)$, and to the right it is $a(t)$, locally. For sufficiently small $0<h<t_0$, Taylor's formula gives

$$
 2g(t_0)-g(t_0-h)-g(t_0+h)
 = h\bigl(s_0b'(s_0t_0)-a'(t_0)\bigr)+o(h)>0.
$$

At these three fixed scales the lower-envelope values depend continuously on the parameter $s_0$. We can therefore replace it by a positive rational $s$ sufficiently close to $s_0$. Write $g_s(t)=\min\{a(t),b(st)\}$; the strict gap

$$
 2g_s(t_0)>g_s(t_0-h)+g_s(t_0+h)
 \tag{3}
$$

is preserved.

## Connecting the chambers
Translate the square and the rescaled rectangle so their interiors are respectively

$$
 (-1,0)\times(-1/2,1/2),\qquad
 (1,1+3s/5)\times(-5s,5s).
$$

For $0<\varepsilon<\min(1,10s)$, connect them by the strip
$C_\varepsilon=(0,1)\times(-\varepsilon/2,\varepsilon/2)$.
Let $\Omega_\varepsilon$ be the interior of the union of the three closed rectangles. It is a bounded Lipschitz orthogonal polygon, simply connected because each nonempty vertical section is an interval containing the horizontal axis; vertical contraction to that axis is followed by contraction along it. Its vertices are rational when $\varepsilon$ is rational. We show, at every fixed $t>0$, that

$$
 \Lambda(t\Omega_\varepsilon;1)\longrightarrow
 \min\{\Lambda(tA;1),\Lambda(tsB;1)\}=g_s(t)
 \quad\text{as }\varepsilon\downarrow0.
 \tag{4}
$$


The lower bound follows by restricting a trial function in (1) to the two chambers and the corridor. On each chamber omit the Robin boundary term on the shared window of length $t\varepsilon$, treating it as Neumann; on the corridor retain the Robin terms on the two long sides but not the two ends. The sum of the three local energies equals the total energy, and likewise for the squared $L^2$ norms. Dropping compatibility of the three functions across the windows bounds the first eigenvalue below by the minimum of the three local eigenvalues.

On either fixed scaled rectangle $D$, the first eigenvalue with a shrinking Neumann window tends to $\Lambda(D;1)$. For completeness, the full Robin infimum bounds the mixed infimum from above. Normalized first eigenfunctions of the mixed problems have bounded $H^1(D)$ norms. Along a subsequence realizing the limiting infimum they converge weakly in $H^1(D)$, strongly in $L^2(D)$, and, by the compact trace embedding on the fixed rectangle, strongly in $L^2(\partial D)$. If $u_j$ is such a sequence and $u$ its limit, its squared trace integral over the shrinking window $W_j$ is at most

$$
 2\|u_j-u\|_{L^2(\partial D)}^2+
 2\int_{W_j}|u|^2\,dS\longrightarrow0.
$$

The remaining terms converge or are weakly lower semicontinuous; the limit is at least the full Robin Rayleigh minimum.

The corridor's local eigenvalue diverges. Its transverse width is $w=t\varepsilon$. For $v\in H^1(0,w)$, the fundamental theorem of calculus and Cauchy–Schwarz give

$$
 \int_0^w |v(y)|^2\,dy\le
 2w |v(0)|^2+2w^2\int_0^w |v'(y)|^2\,dy.
$$

For $w\le1$, this is at most $2w$ times
$|v(0)|^2+|v(w)|^2+\int_0^w |v'|^2$.
Integration along the corridor proves that its local eigenvalue is at least $1/(2w)$. These three estimates give the lower limit in (4).

For the upper bound choose either fixed scaled rectangle $D$, with its smooth bounded ground eigenfunction $\psi$. Let $p$ be the midpoint of the window and $\delta=t\varepsilon<1$. Define a radial cutoff $\chi_\delta$ centered at $p$, zero for $r=|x-p|\le\delta$, one for $r\ge\sqrt{\delta}$, and equal to
$\log(r/\delta)/\log(1/\sqrt{\delta})$ in between. The cutoff is zero on the whole window and its gradient satisfies

$$
 \int_D|\nabla\chi_\delta|^2\le
 \frac{2\pi}{\log(1/\sqrt{\delta})}\longrightarrow0.
$$

Together with the shrinking support of $1-\chi_\delta$ and boundedness of $\psi,\nabla\psi$, this gives $\chi_\delta\psi\to\psi$ in $H^1(D)$, hence also convergence of the traces in $L^2(\partial D)$. Extend by zero to the remainder of $t\Omega_\varepsilon$; the equal traces on the interior segment ensure that the extension belongs to $H^1(t\Omega_\varepsilon)$. Its Rayleigh quotient tends to $\Lambda(D;1)$. Either chamber gives such a trial function, proving the upper limit in (4).

By (4) at the three fixed points in (3), the strict inequality

$$
 2\Lambda(t_0\Omega_\varepsilon;1)>
 \Lambda((t_0-h)\Omega_\varepsilon;1)+
 \Lambda((t_0+h)\Omega_\varepsilon;1)
$$

holds for sufficiently small $\varepsilon>0$. Fix one such rational $\varepsilon$ and let $\Omega=\Omega_\varepsilon$. This is a fixed admissible domain, not a disconnected limit.

For any $\beta>0$ the convention $u+\beta\partial_nu=0$ corresponds to $\eta=1/\beta$. Scaling (1) gives

$$
 \lambda_1(t\Omega;\beta)=
 \beta^{-2}\Lambda((t/\beta)\Omega;1).
$$

Consequently the same polygon gives a strict midpoint-convexity violation at the three scales multiplied by $\beta$. As complete monotonicity requires convexity, the broad dilation question has a negative answer for each positive Robin parameter.

In every dimension $d>2$, the same phenomenon holds on $\Omega\times(-L,L)^{d-2}$ with $L$ sufficiently large. Separation of the product Robin forms adds $d-2$ copies of the ground eigenvalue on $(-tL,tL)$. Each tends to zero as $L\to\infty$ at the three fixed scales, preserving the strict gap for a fixed sufficiently large $L$. The construction does not address the separate class of arbitrary convex domains.


# Related Work

The original preprint established several convexity properties and gave a Burniston–Siewert representation for the root of the tangent equation; it also suggested local inverse-residue and Pick-function approaches [Keady and Wiwatanapataphee (2017)](https://arxiv.org/pdf/1705.09147v1) (pp. 33–35). The present proof uses a full-strip residue for the derivative and bounds its two boundary densities directly. They also showed that the inverse of the Stieltjes function $\phi_2$ is not itself Stieltjes [Keady and Wiwatanapataphee (2017)](https://arxiv.org/pdf/1705.09147v1) (Corollary 1). The residue argument above proves all derivative signs and separates $\mu$ itself from the Stieltjes class. No conclusion about inverses of arbitrary completely monotone functions is intended.

The thin-domain perturbation in the counterexample is classical. Dancer and Daners [Dancer and Daners (1997)](https://doi.org/10.1006/jdeq.1997.3256) studied Robin domain perturbations including dumbbells. Antunes, Freitas and Kennedy [Antunes, Freitas and Kennedy (2013)](https://doi.org/10.1051/cocv/2012016) (p. 440) invoke their Corollary 3.7 for connected approximations by narrow passages; their Remark 2.12 and Lemma 2.13 also give perimeter-to-volume asymptotics and monotone dependence of the eigenvalues on dilation. The tangent-root formulas for intervals already occur in [Keady and Wiwatanapataphee (2016)](https://arxiv.org/abs/1604.03394v2) (Section 3.4). The new ingredient of the counterexample is the reversed rectangular endpoint ordering, a rescaling to obtain a strict downward derivative jump of the lower envelope, and its transfer to one fixed simply connected domain. We gave the neck convergence proof directly; we do not claim a new general perturbation theorem. Recent work on a nonconcave *second* Robin eigenvalue under variation of the boundary coefficient [He (2026), trapezoid](https://worldresearchstate.com/research/papers/WRS-P005092/v/1/) and the shape-dependent volume–surface normalization of box eigenvalues [He (2026), cube](https://worldresearchstate.com/research/papers/WRS-P005687/v/1/) studies different quantities and parameters. The general counterexample here neither concerns arbitrary convex domains nor contradicts monotonicity under dilation.

# AI Usage

OpenAI Dot developed the rectangle residue formula for the first derivative, converted both vertical boundary contributions into Laplace integrals, and proved positivity by direct domination. For the general-domain extension, it devised the crossed rectangular eigenvalue branches and the thin-corridor proof. No computational proof or proof assistant was used.

# AI Reviewers

A separate OpenAI Dot reviewer independently checked the original inverse-function questions, the contour orientation and analytic limits, and the Robin normalization. This reviewer also supplied the resolvent moment argument separating $\mu$ from the Stieltjes class. In the later general-domain extension, a different OpenAI Dot reviewer independently checked the source's domain scope, the transverse crossing, the mixed-window convergence, the logarithmic cutoff and scaling, and the related literature.

# References

Keady, Grant, and Benchawan Wiwatanapataphee. 2017. “Inequalities for the Fundamental Robin Eigenvalue of the Laplacian for Box-Shaped Domains.” [arXiv:1705.09147v1](https://arxiv.org/abs/1705.09147v1).

Keady, Grant, and Benchawan Wiwatanapataphee. 2018. “Inequalities for the Fundamental Robin Eigenvalue for the Laplacian on N-Dimensional Rectangular Parallelepipeds.” *Mathematical Inequalities & Applications* 21 (4): 911–930. [doi:10.7153/mia-2018-21-62](https://doi.org/10.7153/mia-2018-21-62).

Keady, Grant, N. Khajohnsaksumeth, and Benchawan Wiwatanapataphee. 2018. “On Functions and Inverses, Both Positive, Decreasing and Convex: And Stieltjes Functions.” *Cogent Mathematics & Statistics* 5:1477543. [doi:10.1080/25742558.2018.1477543](https://doi.org/10.1080/25742558.2018.1477543).

Keady, Grant, and Benchawan Wiwatanapataphee. 2016. “Some Isoperimetric Results Concerning Undirectional Flows in Microchannels.” [arXiv:1604.03394v2](https://arxiv.org/abs/1604.03394v2).

Dancer, E. N., and Daniel Daners. 1997. “Domain Perturbation for Elliptic Equations Subject to Robin Boundary Conditions.” *Journal of Differential Equations* 138 (1):86–132. [doi:10.1006/jdeq.1997.3256](https://doi.org/10.1006/jdeq.1997.3256).

Antunes, Pedro Ricardo Simão, Pedro Freitas, and James Bernard Kennedy. 2013. “Asymptotic Behaviour and Numerical Approximation of Optimal Eigenvalues of the Robin Laplacian.” *ESAIM: Control, Optimisation and Calculus of Variations* 19 (2):438–459. [doi:10.1051/cocv/2012016](https://doi.org/10.1051/cocv/2012016), [arXiv:1204.0648v1](https://arxiv.org/abs/1204.0648v1).

He, Zixuan. 2026. “[A Convex Trapezoid with Nonconcave Second Robin Eigenvalue](https://worldresearchstate.com/research/papers/WRS-P005092/v/1/).” World Research State, WRS-P005092, version 1.

He, Zixuan. 2026. “[Cube Minimisation at the Volume–Surface Robin Scale](https://worldresearchstate.com/research/papers/WRS-P005687/v/1/).” World Research State, WRS-P005687, version 1.
