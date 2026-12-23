# The question

Write $w(x)=1-x^3$ on $[0,1]$. For absolutely continuous functions of finite energy $E(f)=\int_0^1 w|f'|^2$, Barnett and Dragomir (Barnett and Dragomir 2008) proved $$\operatorname{Var} f\le C E(f),\qquad
  |\operatorname{Cov}(f,g)|\le C\sqrt{E(f)E(g)},\qquad C=\frac4{3\pi^2},$$ where the moments are for uniform measure. The general interval in their paper follows by affine change of variable.

> It is an open problem whether or not the constant $\frac4{3\pi^2}$ is the best possible in (2.2) and (2.6) respectively. (Barnett and Dragomir 2008, 4, preprint)

The two sharp constants coincide by Cauchy–Schwarz and $g=f$.

# Why the constant is strictly too large

Let $\lambda_1$ be the minimum of $\int |v'|^2/\int v^2/w$ over $0\ne v\in H^1_0(0,1)$. The minimum exists: on an energy-bounded set we have local uniform compactness, and $$\int_{1-\eta}^1\frac{v^2}{w}\le\eta\int_0^1 |v'|^2,$$ by $v(1)=0$, Cauchy–Schwarz and $w\ge1-x$. The Euler equation is $-wv''=\lambda_1v$. Since $v(x)=O(\sqrt{1-x})$, this gives $v''\in L^1$ up to the singular endpoint and $v'$ is absolutely continuous. For any admissible $f$, testing its centered part against the derivatives of $H^1_0$ functions, exactly the centered $L^2$ tests, gives $$\|{f-\int f}\|_2
   =\sup_{\|g'\|_2=1,\ g\in H^1_0}\left|\int f g'\right|
   \le \sqrt{E(f)/\lambda_1}.$$ Equality holds for $f=v'$, since $\int f=0$ and $E(f)=\lambda_1^2\int v^2/w=\lambda_1\int |v'|^2$.

Now the published proof integrates the mixed-boundary Wirtinger inequality (Diaz and Metcalf 1967) $$\int_0^y(f(x)-f(y))^2\,dx
 \le \frac{4y^2}{\pi^2}\int_0^y |f'(x)|^2\,dx$$ over $0<y<1$. The integrated sides are exactly the variance and $4E(f)/(3\pi^2)$. Equality would therefore force the nonconstant extremizer just obtained to be, on almost every interval $[0,y]$, a constant plus a multiple of $\cos(\pi x/(2y))$, the first mixed-boundary mode. Choose two such endpoints beyond a point up to which $f$ is already nonconstant. The two nonconstant cosine profiles cannot coincide on the smaller interval: their derivatives would solve harmonic equations with different frequencies. Thus the original constant is strictly larger than the optimum.

# An exact value and a numerical enclosure



**Theorem 1**. *The common sharp constant is $1/\lambda_1$, where $\lambda_1$ is the smallest positive zero of $S(\lambda)=\sum_{n\ge1}a_n(\lambda)$, with $a_0=0$, $a_1=1$, and $$3n(n+1)a_{n+1}=[3n(n-1)-\lambda]a_n-(n-1)(n-2)a_{n-1}.$$ In particular $7.40797923370<\lambda_1<7.40797923372$.*





*Proof.* With $y=1-x$ the eigenfunction equation becomes $y(3-3y+y^2)F''+\lambda F=0$, $F(0)=F(1)=0$. Normalize the initial slope to one. The Volterra equation $$F(y)=y-\lambda\int_0^y\frac{(y-t)F(t)}{t(3-3t+t^2)}\,dt$$ gives uniqueness also at $0$: iteration applied to a solution with zero initial data and bounded $F(t)/t$ forces it to vanish. Consequently no nonzero eigenfunction has zero initial slope. Matching coefficients gives the stated recurrence. The Volterra series converges on every closed disk of radius $R<\sqrt3$: if $m=\min_{|z|\le R}|3-3z+z^2|$, its $j$th term in absolute value is at most $|y|(|\lambda y|/m)^j/[j!(j+1)!]$ by straight-segment integration. Thus $S=F(1)$ detects exactly the Dirichlet eigenvalues.

No two eigenvalues lie below 8. Indeed on a subinterval $[a,b]$ with zero endpoints, $$|v(x)|^2\le\frac{(x-a)(b-x)}{b-a}\int_a^b|v'|^2$$ by Cauchy–Schwarz with the centered indicator of $[a,x]$. Impose the single extra condition $v(2/3)=0$. Integrate the displayed bound against $1/w$ on each piece: on the left $w\ge19/27$ gives a coefficient $2/19$; on the right $w\ge(19/9)(1-x)$ gives $3/38$. The min–max principle yields $\lambda_2\ge19/2$.

To check the enclosure take $R=6/5$; then $m\ge(\sqrt3-R)^2>1/4$. For $|\lambda|\le8$, the absolute sum bound above is at most $R\exp(2\sqrt{4\cdot8R})<2^{20}$. Cauchy’s estimate makes the tail after degree 300 smaller than $5\cdot2^{20}(5/6)^{300}<10^{-17}$. At the two rational endpoints in the statement, truncating $10^{17}\sum_{n=1}^{300}a_n$ toward zero gives respectively $37702$ and $-71723$ (reproduction code accompanies the note). The signs persist after adding the tail; continuity and the second-eigenvalue bound complete the enclosure. ◻



# Related work and scope

The unweighted constant $1/\pi^2$ is due to Lupaş (Lupaş 1973). The weighted bound and its integrated-interval proof are those of Barnett and Dragomir. The argument here is specific to their derivative weight; the minimization, mixed Wirtinger inequality, and shooting principle are classical.

# AI Usage

OpenAI Dot developed the dual argument, characterized equality, derived the series and evaluated the rational certificate.

# AI Reviewers

A separate OpenAI Dot review checked the source question, attainment, conflicting equality cases, recurrence, spectral exclusion and tail. The reviewer independently reproduced the two rational sign checks. No human or proof-assistant verification is claimed.





Barnett, N. S., and S. S. Dragomir. 2008. “On an Inequality of the Lupaş Type.” *Demonstratio Mathematica* 41 (1): 57–62.





Diaz, J. B., and F. T. Metcalf. 1967. “Variations of Wirtinger’s Inequality.” In *Inequalities*, edited by O. Shisha, 79–103. Academic Press.





Lupaş, A. 1973. “The Best Constant in an Integral Inequality.” *Mathematica (Cluj)* 15: 219–22.




