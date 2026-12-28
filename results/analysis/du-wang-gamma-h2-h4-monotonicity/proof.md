# The monotonicity regimes of two gamma-function expressions (2022)

Alexey Kravatskiy, 28 December 2026

## Abstract
We settle Open Problems 1 and 3 of Du and Wang. The function $h_2$ has a unique maximum throughout the unresolved parameter interval. For $h_4$, we prove the unique maximum, strict increase, and unique minimum regimes, with transition parameters $1/2$ and $1$. The argument uses a single sign change of Laplace kernels and concavity in the parameter on the middle interval.

## Question
Du and Wang ([2022 preprint](https://arxiv.org/abs/2205.12530v1), pp. 10, 13; [2023 article](https://doi.org/10.7153/jmi-2023-17-67), pp. 1036, 1041) asked for the monotonicity of $h_2$ on the range $0<a<1/2$ and of $h_4$ on the range $0<a<(3+\sqrt{159})/12$. The following theorem resolves both questions.

## Theorem

Write $\psi=(\log\Gamma)'$, fix $a>0$, and set
$$
h_2(x)=\psi(x+a)-\frac{\log\Gamma(x+a)}x,\qquad
h_4(x)=\frac{x+a}{x}h_2(x).
$$
On $x>0$ the following assertions hold.

1. For $0<a<1/2$, $h_2$ is strictly increasing up to a unique critical point and strictly decreasing thereafter. This answers exactly OP1.
2. For every $0<a<2$, $h_4$ is strictly increasing up to a unique maximum and then strictly decreasing if $a<1/2$; strictly increasing everywhere if $1/2\le a\le1$; strictly decreasing up to a unique minimum and then strictly increasing if $1<a<2$. Du and Wang ([2023 article](https://doi.org/10.7153/jmi-2023-17-67), Lemma 6) already established the final regime for $(3+\sqrt{159})/12\le a<2$; the new part is the complete remaining range $0<a<(3+\sqrt{159})/12$ requested in OP3. They also handle $a\ge2$. Thus the theorem completes the previously missing regimes, not a claim that all parameters were open.

Both functions tend to $1$ as $x\to\infty$. The proof below also establishes strictness and uniqueness of the critical points.

## A sign-change fact for Laplace integrals

Let a continuous kernel $k(u)$ have one strict sign change at $u_0>0$, and assume the integrals below and their differentiated forms converge for $x\ge0$. If $k<0$ on $(0,u_0)$, $k>0$ on $(u_0,\infty)$, then
$$
e^{xu_0}\int_0^\infty k(u)e^{-xu}\,du
$$
is strictly decreasing, since its derivative has integrand $(u_0-u)k(u)e^{-x(u-u_0)}<0$. If the signs are reversed, it is strictly increasing. This elementary observation will be used with exponentially decaying kernels, so differentiation is justified locally uniformly for $x\ge0$.

## Open Problem 1

Set $t=x+a$ and
$$
J(x)=x^2h_2'(x)=x^2\psi'(t)-x\psi(t)+\log\Gamma(t).
$$
Du and Wang ([2023 article](https://doi.org/10.7153/jmi-2023-17-67), Lemma 4) already derived $J'=x(\psi'(t)+x\psi''(t))$, $J(0)=\log\Gamma(a)>0$ for $0<a<1/2$, and $J(x)\to-\infty$ at infinity. It remains to control the number of zeros.

Use the classical trigamma integral ([DLMF §5.15](https://dlmf.nist.gov/5.15)) $\psi'(t)=\int_0^\infty u e^{-tu}/(1-e^{-u})\,du$ and its differentiated form. Put
$$
F_a(u)=\frac{u e^{-au}}{1-e^{-u}}.
$$
Then
$$
\frac{J'(x)}x=\int_0^\infty(1-xu)F_a(u)e^{-xu}\,du
=-\int_0^\infty uF_a'(u)e^{-xu}\,du.
$$
The integration by parts uses $(u e^{-xu})'=(1-xu)e^{-xu}$; $F_a(0+)=1$ and $F_a$ decays exponentially at infinity.

The logarithmic derivative is
$$
F_a'(u)/F_a(u)=r(u)-a,\qquad r(u)=1/u-1/(e^u-1).
$$
The function $r$ decreases strictly from $1/2$ to $0$: the endpoint limits follow from the exponential series, and
$$
r'(u)=-1/u^2+1/(4\sinh^2(u/2))<0,
$$
because $2\sinh(u/2)>u$. Therefore $-uF_a'(u)$ changes sign exactly once from negative to positive for $0<a<1/2$. The sign-change observation implies that $J'(x)/x$ can change sign at most once, from positive to negative. Its continuous extension at zero is $\psi'(a)>0$. Since $J(x)\to-\infty$, the sign must eventually be negative. Thus $J$ increases then decreases, starts strictly positive, and tends to minus infinity. Its unique zero $x_a>0$ is on the decreasing branch. As $h_2'=J/x^2$, assertion 1 follows.

For completeness the standard Stirling expansions ([DLMF §5.11](https://dlmf.nist.gov/5.11)) at $t=x+a$ give $J(x)=(a-1/2)\log t+O(1)$, agreeing with Du and Wang. Strict logarithmic convexity of $\Gamma$, with $\Gamma(1)=\Gamma(2)=1$, implies $\log\Gamma(a)>0$ for $0<a<1$. These establish both endpoints independently.

## Open Problem 3

Again abbreviate $t=x+a$, and put $M=x^3h_4'(x)$. Direct differentiation (the numerator used by Du and Wang ([2023 article](https://doi.org/10.7153/jmi-2023-17-67), Lemma 6)) gives
$$
\begin{aligned}
M(x)&=tx^2\psi'(t)-(t^2-a^2)\psi(t)+(t+a)\log\Gamma(t),\\
M'(x)&=tx^2\psi''(t)+2x^2\psi'(t)-x\psi(t)+\log\Gamma(t),\\
M''(x)/x&=tx\psi'''(t)+(5x+2a)\psi''(t)+3\psi'(t).
\end{aligned}
$$
In particular $M(0)=2a\log\Gamma(a)$, $M'(0)=\log\Gamma(a)$.

Write $G(u)=u/(1-e^{-u})$, $F_a=e^{-au}G$, and $A(u)=G(u)-uG'(u)=u^2 e^{-u}/(1-e^{-u})^2>0$. In terms of the Laplace transform in $x$, polygamma integrals yield
$$
M''(x)/x
=\int_0^\infty e^{-xu}
 [ (x^2+ax)u^2F_a-(5x+2a)uF_a+3F_a]\,du.
$$
Integrating by parts twice for the term $x^2u^2F_a$ and once for the other terms with an $x$-factor, the boundary terms vanish: $uF_a(0)=u^2 F_a(0)=(u^2F_a)'(0)=0$, and all factors decay exponentially at infinity. The resulting kernel is
$$
\begin{aligned}
K_a(u)
&=(u^2F_a)''+a(u^2F_a)'-5(uF_a)'-2auF_a+3F_a\\
&=u^2(F_a''+aF_a')-uF_a'\\
&=e^{-au}uA(u)(a-R(u)),\qquad
R(u)=\frac{G'(u)-uG''(u)}{G(u)-uG'(u)}.
\end{aligned}
$$
Algebra using $G=u/(1-e^{-u})$ gives
$$
R(u)=\frac{e^u-1}{u^2}+\frac1u-\coth(u/2).
$$
The classical partial fraction expansion of the hyperbolic cotangent ([DLMF §4.36](https://dlmf.nist.gov/4.36)) (from Euler's product for $\sinh$) gives
$$
\coth(u/2)=2/u+4u\sum_{n\ge1}\frac1{u^2+4\pi^2n^2}.
$$
Using $\sum_{n\ge1}n^{-2}=\pi^2/6$ and expanding $e^u$ therefore gives
$$
R(u)=\frac12+\sum_{j\ge4}\frac{u^{j-2}}{j!}
+4u^3\sum_{n\ge1}\frac1{4\pi^2n^2(u^2+4\pi^2n^2)}.
$$
Each summand in both positive sums is strictly increasing on $u>0$, and the sums converge. It follows that $R$ increases strictly from $1/2$ to infinity, and $R(u)\ge1/2+u^2/24$.

Thus $M''(x)<0$ for every $x>0$ when $a\le1/2$. When $a>1/2$, $K_a$ changes sign exactly once, positive to negative, so $M''(x)$ can only change sign from negative to positive, at most once.

The endpoint behavior of $M'$ is important. By the classical Stirling expansions ([DLMF §5.11](https://dlmf.nist.gov/5.11))
$$
\psi(t)=\log t-\frac1{2t}+O(t^{-2}),\quad
\psi'(t)=\frac1t+\frac1{2t^2}+O(t^{-3}),\quad
\psi''(t)=-\frac1{t^2}-\frac1{t^3}+O(t^{-4}),
$$
$$
\log\Gamma(t)=(t-\tfrac12)\log t-t+\tfrac12\log(2\pi)+O(t^{-1}).
$$
The first two terms of $M'$ combine to $x^2/t+O(1/t)=t-2a+O(1/t)$, and the remaining two combine to $(a-\tfrac12)\log t-t+\tfrac12+\tfrac12\log(2\pi)+O(1/t)$. Hence
$$
M'(x)=(a-\tfrac12)\log t-2a+\tfrac12+\tfrac12\log(2\pi)+O(t^{-1}).
$$

If $a<1/2$, $M'$ decreases strictly, starts positive and tends to minus infinity; $M$ consequently increases then decreases from a positive value to minus infinity. The unique zero of $M$ gives the unique maximum of $h_4$.

If $1<a<2$, strict logarithmic convexity of gamma gives $\log\Gamma(a)<0$. Thus $M'(0)<0$, $M(0)<0$, while $M'\to+\infty$. The one-sign-change rule for $M''$ says $M'$ is increasing everywhere, or first decreases and then increases (a purely decreasing function cannot tend to positive infinity). Consequently $M'$ has one zero, and $M$ first decreases and then increases to positive infinity. Its unique zero gives the unique minimum of $h_4$.

It remains to show that $M>0$ for $1/2\le a\le1$; a single-crossing argument alone does not suffice in this interval. At $a=1/2$, $M''<0$ and the displayed asymptotic yields
$$
M'(x)\ge\frac12\log(2\pi)-\frac12,\qquad
M'(x)-\log\Gamma(1/2)\ge-\frac{1-\log2}{2}.
$$
At $a=1$, the kernel $K_1$ has signs positive then negative. At $x=0$ its integral, by the formula for $M''/x$ at zero, is
$$
3\psi'(1)+2\psi''(1)=3\zeta(2)-4\zeta(3)>0.
$$
For an elementary explicit bound, $\zeta(3)<1+1/8+1/27+1/18=263/216$, while $3\zeta(2)=\pi^2/2>4(263/216)$ by $\pi>3.14$. Thus the sign-change rule gives $M''(x)>0$ for all $x>0$ at $a=1$, and $M'(x)-\log\Gamma(1)=M'(x)>0$.

Now for fixed $u>0$, the map $a\mapsto K_a(u)$ is concave on $[1/2,1]$. Its second derivative has the sign of $u(a-R(u))-2$, and
$$
u(a-R(u))\le u/2-u^3/24\le2/3<2,
$$
the maximum of the cubic being at $u=2$. Because the measure $e^{-xu}du$ is positive, $a\mapsto M''(x)$ is concave for each $x>0$. Integrating with respect to $x$ from 0 to $x$, the function $M'(x)-\log\Gamma(a)$ is concave in $a$. Interpolation of the two endpoints (weight $2(1-a)$ at $1/2$) gives
$$
M'(x)\ge\log\Gamma(a)-(1-a)(1-\log2).
$$
The tangent inequality for convex $\log\Gamma$ at 1 gives $\log\Gamma(a)\ge\gamma(1-a)$, where $\gamma$ is Euler's constant. Moreover $\gamma>1-\log2$, since $H_n-\log(n+1)$ increases strictly from $1-\log2$ to $\gamma$. Hence $M'(x)>0$ throughout $1/2\le a<1$, and the endpoint $a=1$ was already handled. As $M(0)\ge0$, we have $M(x)>0$ for every $x>0$ and every $1/2\le a\le1$. This finishes the full classification of $h_4'$ and answers OP3.

All differentiations and parameter integrations above are over exponentially decaying kernels for $a$ in a compact subinterval of positive parameters. The endpoint $x=0$ is taken by continuity of the numerator functions; the quotient functions themselves need not extend finitely there. All strict sign changes give unique critical points, not merely nonmonotonicity.

## Related Work
The earlier result of Du and Wang covers the upper part of the $h_4$ minimum regime; the new proof completes the requested interval. Their intervening Open Problem 2, concerning $h_3$, is distinct and has been addressed by Pudim's June 2026 results ([Pudim project, APP0025 and APP0037](https://github.com/pudim-project/pudim-ai-demo-zetalaw/blob/main/APPLICATIONS.md)). No result about $h_3$ is claimed here.

## AI Usage
OpenAI Dot developed the Laplace-kernel representation, sign-change argument, and parameter-concavity proof.

## AI Reviewers
An independent OpenAI Dot reviewer checked both original questions, the proof, and scoped priority. An additional blind independent review checked Open Problem 1 only. No human or Lean review is claimed.
