# The sharp constant in a weighted Lupaş inequality (Barnett–Dragomir, 2007)

Research led by OpenAI Dot.

#### The question.

Write $L=b-a>0$, $w_{a,b}(x)=L^3-(x-a)^3$, $\mathcal E(f)=\int_a^b w_{a,b}|f'|^2$, and $$T(f,g)=L^{-1}\int_a^b fg-
         L^{-2}\left(\int_a^b f\right)\left(\int_a^b g\right).$$ For absolutely continuous real functions of finite energy, Barnett and Dragomir (Barnett and Dragomir 2007, Eqs. (2.2), (2.6)) proved $$L\int_a^b f^2-\left(\int_a^b f\right)^2
    \leq \frac{4}{3\pi^2}\mathcal E(f),\qquad
  |T(f,g)|\leq \frac{4}{3\pi^2 L^2}\sqrt{\mathcal E(f)\mathcal E(g)}.$$ Their question was whether the constant is:

> “best possible in (2.2) and (2.6) respectively.” *[Barnett and Dragomir (2007), p. 4](https://rgmia.org/papers/v10e/ILT.pdf#page=4)*

**Theorem 1**. *Set $w(x)=1-x^3$ and $e(x)=x$ on $[0,1]$. Define $$(QF)(x)=\int_0^x\frac{x-t}{1-t^3}F(t)\,dt,\qquad
  F_\lambda=\sum_{j=0}^{\infty}(-\lambda)^j Q^j e .$$ Let $\lambda_1$ be the smallest positive real zero of the entire function $\lambda\mapsto F_\lambda(1)$. The sharp coefficient replacing $4/(3\pi^2)$ in both inequalities is $C_\star=1/\lambda_1<4/(3\pi^2)$. On $[0,1]$, a nonconstant extremizer is $f=F_{\lambda_1}'$.*

*Proof.* The change of variable $x=a+Lt$ multiplies the variance expression and energy by $L^2$ and leaves $T$ unchanged. It suffices to work on $[0,1]$. Cauchy–Schwarz for centered functions reduces the covariance bound to the variance bound with the same coefficient, which is sharp by taking $g=f$.

For $q\in L^2(0,1)$, let $g(x)=\int_0^x q(t)/\sqrt{w(t)}\,dt$ for $x<1$, and put $Bq=g-\int_0^1g$. The uncentered Volterra map is Hilbert–Schmidt: the square integral of its kernel is $\int_0^1(1-t)/w(t)\,dt\leq 1$. Hence $B$ is compact. The sharp variance coefficient is $\|B\|^2$, since derivatives $q$ supported away from $1$ are dense and give absolutely continuous functions on the closed interval. In particular a nonzero $q$ attains the supremum in the completed derivative space.

For each $y<1$, the sharp mixed-boundary Poincaré inequality (Diaz and Metcalf 1967) on $[0,y]$ gives $$\int_0^y(g(x)-g(y))^2\,dx
     \leq \frac{4y^2}{\pi^2}\int_0^y |g'(x)|^2\,dx.$$ Integrating in $y$ gives $\|Bq\|^2\leq (4/(3\pi^2))\|q\|^2$: the double integral on the left is precisely the variance, and $\int_x^1 y^2\,dy=w(x)/3$. If equality held for a nonzero $q$, there would be equality for almost every $y$. Choose $u<1$ such that $g$ is nonconstant on $[0,u]$, and two distinct equality values $y_1,y_2>u$. The mixed-boundary equality functions on $[0,y_j]$ are $g(x)=g(y_j)+c_j\cos(\pi x/(2y_j))$, with $c_j\ne0$. On the common interior, $g'$ would then satisfy two linear second-order equations with different frequencies, forcing it to vanish. This contradicts the choice of $u$. Applying this exclusion to a norm-attaining $q$ proves the strict bound.

For mean-zero $u\in L^2(0,1)$, put $F(x)=\int_0^x u(t)\,dt$. Fubini gives $B^*u=-F/\sqrt w$. Thus $$C_\star=
  \max_{0\ne F\in H^1_0(0,1)}
  \frac{\displaystyle\int_0^1 F^2/w}
       {\displaystyle\int_0^1 |F'|^2}.$$ An extremizer satisfies $-F''=\lambda F/w$ in the interior, where $\lambda=1/C_\star$, and $F(0)=F(1)=0$. After scaling its nonzero initial slope to one, uniqueness for the ordinary differential equation identifies it with $F_\lambda$: the latter solves $F_\lambda=e-\lambda QF_\lambda$. The series converges uniformly in $x$ on bounded sets of $\lambda$, since $0\leq (x-t)/w(t)\leq1$ for $0\leq t<x\leq1$ and $|Q^j e(x)|\leq x^{j+1}/(j+1)!$. In particular $\lambda\mapsto F_\lambda(1)$ is entire.

Conversely, if a positive $\lambda$ satisfies $F_\lambda(1)=0$, subtract the integral equation at $1$ from that at $x$. The boundedness of $F_\lambda$ and $w(t)\geq1-t$ give $$|F_\lambda(x)|\leq C(1-x)(1+|\log(1-x)|).$$ It follows that $F_\lambda/w$ is integrable near $1$, so $F_\lambda'$ is bounded and absolutely continuous on $[0,1]$. Testing the equation against $F_\lambda$ gives Rayleigh quotient $1/\lambda$. This proves that the root corresponding to $C_\star$ is the smallest positive root. Finally, $f=F_{\lambda_1}'$ has zero mean and satisfies $\int w|f'|^2=\lambda_1^2\int F_{\lambda_1}^2/w$, so its variance quotient is $1/\lambda_1$. It belongs to the original absolutely continuous class. ◻

## Related Work

Barnett and Dragomir’s argument integrates the mixed-boundary Wirtinger inequality of Diaz and Metcalf (Diaz and Metcalf 1967). Here its equality functions are incompatible on two different subintervals. Compactness turns that incompatibility into strict improvement of the bound. The result concerns the weight in Barnett and Dragomir’s question, not Lupaş’s classical unweighted coefficient. A targeted search through December 2026 found related weighted inequalities, but no earlier answer for this particular cubic weight.

## AI Usage

An OpenAI research agent derived the strict improvement by passing to a compact centered Volterra operator and excluding simultaneous equality on two subintervals. It also derived the scalar entire-function formula and the endpoint estimate for the extremizer. No computer-assisted proof or formal verification is claimed.

## AI Reviewers

A separate OpenAI reviewer checked the affine normalization, strictness argument, and characterization of the extremizer.

## References

Barnett, N. S., and S. S. Dragomir. 2007. “On an Inequality of the Lupaş Type.” Research Group in Mathematical Inequalities and Applications. <https://rgmia.org/papers/v10e/ILT.pdf#page=4>.

Diaz, J. B., and F. T. Metcalf. 1967. “Variations of Wirtinger Inequality.” In *Inequalities*, edited by Oved Shisha, 79–103. Academic Press.
