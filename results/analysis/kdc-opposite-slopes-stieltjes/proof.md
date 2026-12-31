# Sharp Stieltjes bounds with opposite endpoint slopes (2009)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 23 December 2026; revised 31 December 2026.

## The opposite-slope question

For a differentiable convex function $f:[a,b]\to\mathbb R$ and a nondecreasing function $u:[a,b]\to\mathbb R$, where $a<b$, Kikianty, Dragomir and Cerone [(2009)](https://doi.org/10.7153/jmi-03-53) study the discrepancy

$$
D(f,u)=\int_a^b f(t)\,du(t)
-\frac{u(b)-u(a)}{b-a}\int_a^b f(v)\,dv.
$$

Their Theorem 2 gives two bounds and obtains sharpness without further restrictions on the derivative. Corollaries 1 and 2, equations (4.5) and (4.6), specialize the bounds to $f'(a)=-f'(b)$; the second corollary assumes that $f''$ exists. The authors ask:

> Are the inequalities in Corollaries 1 and 2 sharp?
>
> Kikianty, Dragomir and Cerone, [Problem 2, p. 551 (2009)](https://files.ele-math.com/articles/jmi-03-53.pdf#page=9).

The question also occurs in Kikianty’s thesis [(2010, Open Problem 5.3.5, p. 94)](https://vuir.vu.edu.au/15793/1/EderKikiantyThesis.pdf). The affine functions used to establish the unrestricted sharpness in [(2009, Corollary 3)](https://doi.org/10.7153/jmi-03-53) do not have nonzero opposite slopes. We establish sharpness under this constraint and describe what can be improved when the integrator is fixed.

Let $\ell=b-a$, $m=(a+b)/2$, and write $\nu$ for the finite positive Stieltjes measure on $[a,b]$ of $u$, with $M=\nu([a,b])=u(b)-u(a)$. This convention includes jumps at either endpoint and does not require $u$ to be right-continuous. To be precise, the measure is defined by the right-continuous distribution function $F(t)=u(t+)-u(a)$ for $a\le t<b$, extended by $0$ below $a$ and $M$ on $[b,\infty)$. For every continuous $g$,

$$
\int_a^b g(t)\,du(t)=\int_{[a,b]}g(t)\,d\nu(t).\tag{1}
$$

Indeed, for the cumulative representative $c(a)=0$, $c(t)=F(t)$ for $a<t\le b$, the tagged sums are the sums over $[a,t_1]$ followed by $(t_i,t_{i+1}]$. Their errors relative to the integral are at most $M\omega_g(\delta)$, where $\omega_g$ is the modulus of continuity of $g$ and $\delta$ is the partition mesh. The difference $c(t)-[u(t)-u(a)]$ is zero at the endpoints and lies between $0$ and $\nu\{t\}$ at interior points. Summation by parts therefore bounds the difference of the two tagged sums by $M\omega_g(2\delta)$, which tends to zero. Conversely, every finite positive measure on the interval occurs through this cumulative representative.

We assume $M>0$ and write $f'(a)=-s$, $f'(b)=s$ with $s>0$, using one-sided endpoint derivatives. The case $s=0$ forces $f$ to be constant by convexity, and the case $M=0$ is trivial. Define

$$
h(t)=\frac{(t-a)^2+(b-t)^2}{2\ell},\qquad
D(f)=\int f\,d\nu-\frac M\ell\int_a^b f(v)\,dv.
$$

Here and below integrals against $\nu$ are over $[a,b]$. The two bounds of the source take the form

$$
L=-s\int h\,d\nu\ \le D(f)\le U(f)=\int(t-m)f'(t)\,d\nu(t).\tag{2}
$$

Indeed, $h(t)$ is the uniform average of $|t-v|$; averaging the tangent inequality at $t$ gives the upper bound, and averaging $f(v)\le f(t)+s|v-t|$ gives the lower. Integration by parts in (1) expresses $L$ as

$$
-\frac{s\ell M}{2}+\frac s\ell\int_a^b u(t)(2t-a-b)\,dt,
$$

the lower bound of (4.5) and (4.6). For smooth $f$, the upper bound becomes

$$
U(f)=\frac{s\ell M}{2}-\int_a^b u(t)
[f'(t)+(t-m)f''(t)]\,dt,
$$

exactly the upper bound of (4.6). Smooth extremizing functions consequently suffice for both corollaries.

## Exact envelopes for a fixed integrator

**Theorem 1.** Fix $a,b,s$ and $\nu$ as above. As $f$ ranges over differentiable convex functions with the prescribed slopes $-s,s$, the closure of the range of $D(f)$ is $H([a,b])$, where

$$
H(z)=s\left[\int |t-z|\,d\nu(t)-Mh(z)\right].\tag{3}
$$

Put $Z=\{z\in(a,b):\nu\{z\}=0\}$. Then

$$
\inf_f[U(f)-D(f)]=\frac s\ell\inf_{z\in Z}G(z),\tag{4}
$$

where

$$
G(z)=(z-a)^2\nu((z,b])+(b-z)^2\nu([a,z)).
$$

Both conclusions hold unchanged in the twice differentiable and $C^\infty$ classes.

The derivative of an admissible $f$ increases from $-s$ to $s$. Thus its varying curvature, after normalization, is a probability distribution, and $f$ is a mixture of absolute-value functions. Extremal values arise when that curvature concentrates near one point.

*Proof.* The derivative $f'$ is continuous on $[a,b]$: in the interior, monotonicity and the intermediate value property of derivatives preclude jumps; the finite one-sided slopes imply the same continuity at the endpoints. Its normalized Stieltjes measure $\eta=df'/(2s)$ is a nonatomic probability measure carried by $(a,b)$. Hence for a suitable constant $C$,

$$
f(t)=C+s\int_{(a,b)}|t-z|\,d\eta(z).\tag{5}
$$

In fact the derivative of the integral on the right, by bounded difference quotients and $\eta\{t\}=0$, is $s(2\eta((a,t))-1)=f'(t)$. The endpoint derivatives have the prescribed values.

By Fubini’s theorem, $D(f)=\int H(z)\,d\eta(z)$. The function $H$ is continuous, so its image on $[a,b]$ is a compact interval and contains every such average.

For the other expression in the theorem the same representation gives

$$
U(f)-D(f)=s\iint K(t,z)\,d\nu(t)\,d\eta(z),
$$

where, away from $t=z$,

$$
K(t,z)=(t-m)\operatorname{sgn}(t-z)-|t-z|+h(z)
=\begin{cases}
(z-a)^2/\ell & (t>z),\\
(b-z)^2/\ell & (t<z).
\end{cases}
$$

The diagonal has zero product measure since $\eta$ is nonatomic. Also the countable set of atoms of $\nu$ is $\eta$-null. It follows that

$$
U(f)-D(f)=\frac{s}{\ell}\int_Z G(z)\,d\eta(z),
$$

which gives the lower bound for the infimum in (4).

For sharpness of both envelopes, fix $a<z<b$. For $\varepsilon>0$ let

$$
r_\varepsilon(t)=\sqrt{(t-z)^2+\varepsilon^2},\quad
p=r_\varepsilon'(a),\quad q=r_\varepsilon'(b),
$$

and define the analytic convex function

$$
f_\varepsilon(t)=A r_\varepsilon(t)+Bt,\qquad
A=\frac{2s}{q-p},\quad B=-s-Ap .\tag{6}
$$

The normalization enforces both endpoint slopes exactly. As $\varepsilon\downarrow0$, $p\to-1$, $q\to1$, and $f_\varepsilon\to s|\cdot-z|$ uniformly on the interval. Therefore $D(f_\varepsilon)\to H(z)$. The endpoint values $H(a)$ and $H(b)$ are obtained by taking interior $z$ tending to the endpoints and using continuity of $H$.

When $z\in Z$, $f_\varepsilon'(t)\to s\operatorname{sgn}(t-z)$ for $\nu$-almost every $t$. Convexity and the endpoint slopes give $|f_\varepsilon'|\le s$. Bounded convergence now yields $U(f_\varepsilon)-D(f_\varepsilon)\to sG(z)/\ell$. This proves the reverse inequality for (4). The witnesses are analytic, so the closures and infima remain the same for twice differentiable and $C^\infty$ functions. ◻

## Sharp corrections and the historical answer

**Theorem 2.** Set $P=\nu/M$, $\alpha=\nu\{a\}$ and $\beta=\nu\{b\}$. Every admissible $f$ satisfies

$$
D(f)-L\ge\frac{sM}{\ell}\operatorname{Var}_{P}(t).\tag{7}
$$

$$
U(f)-D(f)\ge s\ell\frac{\alpha\beta}{\alpha+\beta}.\tag{8}
$$

with the last expression zero when $\alpha=\beta=0$. The coefficient in (7) is best possible, and (8) is optimal for each prescribed pair of endpoint masses. For fixed $\nu$, the lower bound in (2) is sharp if and only if $\nu$ is a point mass; the upper bound is sharp if and only if $\alpha\beta=0$. In particular both historical bounds are sharp, even for smooth integrands and smooth integrators.

*Proof.* For $t\ge z$ we have

$$
|t-z|+h(t)-h(z)
=\frac{(t-z)(t+z-2a)}{\ell}
\ge\frac{(t-z)^2}{\ell}.
$$

For $t\le z$, the same inequality follows with numerator $(z-t)(2b-t-z)$. Consequently

$$
H(z)-L\ge\frac{sM}{\ell}\int(t-z)^2\,dP(t)
\ge\frac{sM}{\ell}\operatorname{Var}_P(t).
$$

Theorem 1 gives (7). Vanishing variance for a probability measure on the real line is equivalent to being a point mass. If $\nu=M\delta_z$, then $H(z)=L$, and Theorem 1 proves sharpness in this case, even if $z$ is an endpoint.

To see that the coefficient cannot be increased, take $P=(1-\theta)\delta_a+\theta\delta_b$, $0<\theta<1$, and let the curvature concentrate near $a$. The limiting lower-bound surplus is $H(a)-L=sM\theta\ell$, whereas the correction in (7) is $sM\theta(1-\theta)\ell$. Their ratio tends to one as $\theta\downarrow0$.

For the upper bound we retain only the endpoint masses in $G(z)$:

$$
G(z)\ge\beta(z-a)^2+\alpha(b-z)^2
\ge\ell^2\frac{\alpha\beta}{\alpha+\beta}.
$$

The last inequality follows by completing the square when the denominator is positive; otherwise it is immediate. Equation (4) yields (8). For $\alpha+\beta>0$, take $\nu=\alpha\delta_a+\beta\delta_b$ and minimize this quadratic over $z$, allowing limits at endpoints. The minimum occurs at $(\beta a+\alpha b)/(\alpha+\beta)$ and realizes the correction as an infimum. For $\alpha=\beta=0$, a point mass at an interior point suffices.

If both endpoint masses are positive the correction is positive. If $\alpha=0$, choose interior nonatomic points $z\downarrow a$; then the first term of $G(z)$ tends to zero and the second tends to $\ell^2\nu\{a\}=0$. If $\beta=0$, use $z\uparrow b$ instead. Thus (4) gives the claimed sharpness criterion.

Finally, nonzero limiting values witness the universal sharpness of the original constants. Take $[a,b]=[0,1]$, $s=M=1$, and $\nu=\delta_{3/4}$. Formula (3) gives $L=-5/16$ and $H(3/4)=L$; concentrating curvature there in (6) approaches the lower bound. On the other hand, $H(0)=1/4$ and $G(z)\to0$ as $z\downarrow0$. Analytic functions from (6) therefore give $(D(f),U(f))\to(1/4,1/4)$ along a diagonal sequence. Multiplying either bound by any number less than one would violate it on such smooth tests, with the appropriate sign. For each fixed strict violation, replace $\delta_{3/4}$ by the normalized curvatures of (6) centered at $3/4$. These smooth probability densities concentrate there because the derivatives converge to $-1$ and $1$ on either side. All integrands in the discrepancy and the two bounds are continuous, so the strict violation persists. The cumulative integrator is then smooth on the closed interval. This answers Problem 2 for both corollaries. ◻

## Related Work

Dragomir and Fedotov [(1998, Theorem 2.1)](https://doi.org/10.5556/j.tkjm.29.1998.4257) introduced the discrepancy above and proved a sharp absolute bound for Lipschitz integrators and bounded integrands. Kikianty, Dragomir and Cerone [(2009, Theorem 2 and (4.2))](https://doi.org/10.7153/jmi-03-53) start from an Ostrowski inequality for convex functions, attributed there to Dragomir [(2003)](https://doi.org/10.5209/rev_REMA.2003.v16.n2.16807), and integrate it against a monotone integrator. Their unrestricted sharpness does not settle the opposite-slope constraint, asked again in [(2010)](https://vuir.vu.edu.au/15793/1/EderKikiantyThesis.pdf). More recently Gryszka [(2025, Proposition 3.3 and Theorem 3.5)](https://doi.org/10.1186/s13660-025-03297-4) gives Grüss–Ostrowski bounds through variation and bounding functions; these are absolute estimates rather than the fixed-integrator extremal envelopes considered here. The representation by a positive measure of curvature is classical; the conclusions here are the constrained sharpness and the exact envelopes and corrections, not a new unrestricted Grüss inequality.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/a5a41e9e84995e867ce5c8d432743648f2350674/results/analysis/kdc-opposite-slopes-stieltjes/lean) verifies the general Riemann–Stieltjes representation, both exact envelopes for differentiable, twice differentiable and smooth integrands, both sharpness criteria, the quantitative corrections and their optimality, and the nonzero sharpness examples, including smooth integrators. It constructs the normalized curvature measure and the calibrated analytic functions explicitly. All twenty-one modules have been independently replayed without additional theorem premises. An earlier [formalization of Riemann–Stieltjes integration by parts](https://github.com/Garald1/mathlib-at-ICERM26/blob/6219df7547e0afcb8e38d479357302c8c155a23c/Mathlib/Analysis/BoxIntegral/Stieltjes/IntegrationByParts.lean#L78) (November 2026) covers the general integration identity, not these sharpness statements; it is not imported here. The second-derivative expression in (4.6) is checked on analytic witnesses, which suffice for the original sharpness question; no new regularity assumption on arbitrary twice differentiable functions is asserted.

## AI Usage

OpenAI Dot developed the hinge extremization, the fixed-integrator sharpness criteria, the variance and endpoint corrections, and the formalization.

## AI Reviewers

Separate AI reviewers checked the source question, the mathematical proof and the formalization. An independent Lean replay checked all twenty-one modules.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis/kdc-opposite-slopes-stieltjes/note.pdf) gave the same extremal results. This revision makes the endpoint convention and tagged-sum argument explicit, uses calibrated analytic extremizers, separates the two sharpness criteria, adds related work and records complete formal verification. The results are unchanged.

## References

- Eder Kikianty, Sever S. Dragomir and Pietro Cerone. Inequalities of Grüss type involving the $p$-HH-norms in the Cartesian product space. *Journal of Mathematical Inequalities* 3(4):543–557, 2009. [doi:10.7153/jmi-03-53](https://doi.org/10.7153/jmi-03-53).
- Eder Kikianty. *Hermite–Hadamard inequality in the geometry of Banach spaces.* PhD thesis, Victoria University, 2010. [Thesis](https://vuir.vu.edu.au/15793/1/EderKikiantyThesis.pdf).
- Sever S. Dragomir and I. Fedotov. An inequality of Grüss’ type for Riemann–Stieltjes integral and applications for special means. *Tamkang Journal of Mathematics* 29(4):287–292, 1998. [doi:10.5556/j.tkjm.29.1998.4257](https://doi.org/10.5556/j.tkjm.29.1998.4257).
- Sever S. Dragomir. An Ostrowski like inequality for convex functions and applications. *Revista Matemática Complutense* 16(2):373–382, 2003. [doi:10.5209/rev_REMA.2003.v16.n2.16807](https://doi.org/10.5209/rev_REMA.2003.v16.n2.16807).
- Karol Gryszka. Grüss–Ostrowski inequalities and bounded variation. *Journal of Inequalities and Applications* 2025, article 125, 2025. [doi:10.1186/s13660-025-03297-4](https://doi.org/10.1186/s13660-025-03297-4).
