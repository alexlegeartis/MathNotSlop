# The question and result

In their 2013 preprint (Baricz and Pogány 2013), final open problem on p. 8, Baricz and Pogány seek a generalization of Kanter’s inequality (3.4) for $$\Phi_\nu(x)=e^{-x}x^{-\nu}(I_\nu(x)+I_{\nu+1}(x)),$$ where $I_\nu$ denotes the modified Bessel function. The final journal version (Baricz and Pogány 2014) retains the Kanter comparison at order zero but omits the explicit question.



**Theorem 1**. *For $\nu\ge-1/2$ and $x\ge0$ (with continuous extension at zero), $$\Phi_\nu(x)\ge \frac{2^{-\nu}\Gamma((x+1)/2)}
                    {\sqrt\pi\,\Gamma(\nu+1+x/2)}.$$ The inequality is strict for $\nu>-1/2$ and $x>0$. Within $\nu>-1$ the range of orders is exact. For $\nu>-1/2$, the coefficient $1$ of $x$ in the gamma ratio is optimal: replacing $x$ there by $a x$ is valid for all $x\ge0$ exactly when $a\ge1$ (for $a>0$).*



# A stochastic comparison

Put $\alpha=\nu+1/2>0$. Let $T$ have probability density $C(1+t)(1-t^2)^{\alpha-1}$ on $(-1,1)$, where $C$ is its normalizing constant. The standard integral representation of $I_\nu$ and the derivative identity for $x^{-\nu}I_\nu(x)$ yield $$2^\nu\Gamma(\nu+1)\Phi_\nu(x)=\mathbb E e^{-x(1-T)}.$$ A beta integral, using the even part of the tilted density, gives $$\mathbb E |T|^x=\frac{\Gamma(\nu+1)\Gamma((x+1)/2)}
                         {\sqrt\pi\,\Gamma(\nu+1+x/2)}.$$ Write $Y=1-T$, $Z=-\log |T|$. Their densities satisfy, for $0<y<2$, $$\frac{f_Y(y)}{f_Z(y)}
  =\frac{\sinh y}{y}
       \left(\frac{y(2-y)}{1-e^{-2y}}\right)^\alpha,$$ because $f_Y(y)=C(2-y)[y(2-y)]^{\alpha-1}$ and $f_Z(y)=2Ce^{-y}(1-e^{-2y})^{\alpha-1}$ for $y>0$.

For $0<y\le1$ this ratio exceeds one: $e^{-y}>1-y$ and $\sinh y>y$. For $1<y<2$, write $L(y)=\log(\sinh y/y)>0$ and $A(y)=y+\log(1-y/2)$. The logarithm of the ratio is $$L(y)\left(1-\alpha+\alpha\frac{A(y)}{L(y)}\right).$$ The function $A$ is concave, strictly decreasing after $1$, and has a unique zero $y_0\in(1,2)$. On $(1,y_0]$ the ratio $A/L$ strictly decreases. On $(y_0,2)$, $-A$ is positive and strictly convex, so $$\frac{(-A)'(y)}{-A(y)}\ge\frac1{y-y_0}>\frac2y
 \ge \frac{L'(y)}{L(y)}.$$ The final inequality follows from Euler’s product $L(y)=\sum_{m\ge1}\log(1+y^2/(\pi^2m^2))$ and $u/(1+u)\le\log(1+u)$. Hence $A/L$ continues strictly decreasing to $-\infty$. The ratio $f_Y/f_Z$ crosses one exactly once, from above to below; $f_Y=0$ for $y\ge2$ while $f_Z>0$. Since both densities integrate to one, $F_Y(y)>F_Z(y)$ for every $0<y<\infty$. This strict stochastic dominance proves the desired Laplace transform comparison for $x>0$.

It proves more: the normalized difference of the two sides, divided by $x$, is the Laplace transform $$\int_0^\infty e^{-xy}(F_Y(y)-F_Z(y))\,dy .$$ Thus it is strictly completely monotone on the positive half-line, by differentiation under the integral.

# Sharpness

At $\nu=-1/2$ the half-order Bessel identities give both sides equal to $\sqrt{2/\pi}$. For any $-1<\nu<-1/2$, set $s=\nu+1\in(0,1/2)$. Normalize both sides to one at zero. The derivative of the left side is $-1+1/(2s)$, by the Bessel series. The derivative of the right is $(\psi(1/2)-\psi(s))/2$, where $\psi$ is the digamma function. Its convergent difference series has first summand $1/(2s)-1$ and strictly positive subsequent summands. Hence the desired inequality fails near zero. For $\nu>-1/2$, the Bessel and gamma asymptotics give the same leading term proportional to $x^{-\alpha}$ on the two sides. Replacing $x$ in the gamma ratio by $a x$ with $a<1$ makes the leading coefficient strictly larger. Such an inequality fails at large $x$; $a\ge1$ is sufficient because the gamma ratio is the Laplace transform of $Z\ge0$, hence decreasing.

# Prior work and scope

Order zero recovers the original Kanter case after the change $x=2r$; the original paper and Mattner–Roos (Mattner and Roos 2007) are credited. The beta integral and stochastic-order implication are standard tools. The new proof is the single-crossing order for all admissible $\nu$, including the sharp failure for smaller orders and complete-monotonicity consequence. Targeted current literature, the project catalogue and Left to Solve searches found no matching exact general-order result. This is a solution of the explicitly posed 2013 preprint generalization, not a claim that it was repeated in the final journal version.

# AI Usage

An OpenAI research agent found the density-ratio mechanism and derived the proof. OpenAI Dot prepared the note.

# AI Reviewers

An independent coordinating OpenAI Dot review checked the mathematical argument and primary-source scope. No formal proof-assistant verification is claimed.





Baricz, Árpád, and Tibor K. Pogány. 2013. “On a Sum of Modified Bessel Functions.” arXiv:1301.5429v1. <https://arxiv.org/abs/1301.5429v1>.





———. 2014. “On a Sum of Modified Bessel Functions.” *Mediterranean Journal of Mathematics* 11: 349–60. <https://doi.org/10.1007/s00009-013-0365-y>.





Mattner, Lutz, and Bero Roos. 2007. “A Shorter Proof of Kanter’s Bessel Function Concentration Bound.” *Probability Theory and Related Fields* 139: 191–205. <https://doi.org/10.1007/s00440-006-0043-0>.




