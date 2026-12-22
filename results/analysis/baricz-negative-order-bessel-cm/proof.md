# The questions

A smooth function $f$ is strictly completely monotone if $(-1)^k f^{(k)}(x)>0$ for $x>0$ and $k\ge0$. At the end of Section 2 of (Baricz 2010, 587), Baricz asks whether each of $$F_\nu(x)=x^\nu e^{-x}I_\nu(x),\qquad
  G_\nu(x)=x^{\nu+1}e^{-x}I_\nu(x),\qquad
  J_\nu(x)=\frac{x^{\nu+1}I_\nu(x)}{\sinh x}$$ is strictly completely monotone. The order range is $(-1,-1/2)$ for $F_\nu$ and $(-1,-1/2]$ for $G_\nu,J_\nu$.

#### Answer.

The answer for $F_\nu$ is yes throughout its stated range. For $G_\nu,J_\nu$ the answer is no at every interior order, even without strictness, and yes at $\nu=-1/2$.

# The inverse density

Fix $-1<\nu<-1/2$, and set $a=\nu+1$, $q=1-2a$. By the Poisson formula for $I_a$ (National Institute of Standards and Technology, n.d., Eq. 10.32.2), $$H(x)=x^{-a}e^{-x}I_a(x)
 =C\int_0^2 e^{-xs}[s(2-s)]^{-q/2}\,ds,\qquad
 C=\frac{2^{-a}}{\sqrt{\pi}\Gamma(a+1/2)}.$$ The Bessel derivative identity gives $F_\nu=x^{-q}\bigl(H+H'+(1-q)H/x\bigr)$. The gamma integral and multiplication of Laplace transforms therefore give $F_\nu(x)=\int_0^\infty e^{-xt}h(t)\,dt$, with $$h(t)=\frac{C}{\Gamma(q)}
 \int_0^{\min(t,2)}(t-s)^{q-1}[s(2-s)]^{-q/2}
 \left[1+\frac{(1-q)t-s}{q}\right]ds .$$ The convolution integrals are absolutely convergent against $e^{-xt}$ for each $x>0$, since the Poisson kernel has compact support and integrable endpoint singularities.

Let $S_t$ have density proportional to the positive factors of this integrand, excluding the bracket. Then $h(t)$ has the sign of $q+(1-q)t-\mathbb E S_t$. At $t=2$, $S_2/2$ is beta with parameters $1-q/2,q/2$, so $\mathbb E S_2=2-q$ and $h(2)=0$. For $t<2$, the density ratio of $S_t/t$ to $S_2/2$ is proportional to $((2-2u)/(2-tu))^{q/2}$, decreasing in $u$. Hence $$\mathbb E S_t\le t(1-q/2)<q+(1-q)t .$$ For $t>2$, the density ratio of $S_t$ to $S_2$ is proportional to $((t-s)/(2-s))^{q-1}$, decreasing in $s$. Thus $\mathbb E S_t\le2-q<q+(1-q)t$. Each mean comparison is the nonpositive covariance between the identity function and a decreasing likelihood ratio. These inequalities prove strict complete monotonicity of $F_\nu$ by differentiation under its Laplace integral.

The substitution $s=tu$ for $t<2$ also shows that $h$ is continuous on $(0,2)$ and $h(t)\to0$ as $t\uparrow2$. Indeed, near $t=2$, the integrand in $u$ is bounded by a constant times $u^{-q/2}(1-u)^{q/2-1}$, which is integrable.

# Failure for the other two functions

If $G_\nu=xF_\nu$ were completely monotone, the Bernstein–Widder theorem would represent it by a positive measure $\eta$. Dividing by $x$ convolves with Lebesgue measure on $[0,\infty)$, so uniqueness of the Laplace transform would imply $h(t)=\eta([0,t])$ almost everywhere. A continuous positive function on $(0,2)$ that tends to zero at $2$ cannot agree almost everywhere with a nondecreasing function. The same argument applies to $J_\nu$: its quotient by $x$ is $2F_\nu(x)/(1-e^{-2x})$, whose inverse density equals $2h(t)$ on $(0,2)$ by the geometric series and Tonelli.

At $\nu=-1/2$, $G_\nu(x)=(1+e^{-2x})/\sqrt{2\pi}$, and $J_\nu(x)=\sqrt{2/\pi}\coth x$. Both are strictly completely monotone, using $\coth x=1+2\sum_{j\ge1}e^{-2jx}$.

# Related Work

Baricz discusses Näsell’s complete monotonicity result for $x^{-\nu}e^{-x}I_\nu(x)$ when $\nu\ge-1/2$, a different order range and normalization. The three questions addressed here precede Section 3; they are distinct from the power-series transfer questions on p. 595.

# AI Usage

An OpenAI research agent derived the inverse density, identified its zero via the beta law, and used it to distinguish positivity from cumulative positivity.

# AI Reviewers

A separate OpenAI research agent checked the original order ranges, the Poisson and recurrence normalization, the two likelihood-ratio comparisons, the inverse-transform obstruction, and the half-integer boundary cases.





Baricz, Árpád. 2010. “Bounds for Modified Bessel Functions of the First and Second Kinds.” *Proceedings of the Edinburgh Mathematical Society* 53 (3): 575–99. <https://doi.org/10.1017/S0013091508001016>.





National Institute of Standards and Technology. n.d. “NIST Digital Library of Mathematical Functions.” <https://dlmf.nist.gov/10.32.E2>.




