# Original questions

In [Section 1.4, Open Problems (a)](https://dea.lib.unideb.hu/server/api/core/bitstreams/bdd4469f-1b1e-4996-9b90-73f5e1a6b0e8/content#page=41) of Baricz’s 2008 thesis (Baricz 2008), the generalized modulus for $0<a<c,\ 0<x<1$ is $$\mu_{a,c}(x)=\frac{B(a,c-a)}{2}
\frac{{}_2F_1(a,c-a;c;1-x^2)}{{}_2F_1(a,c-a;c;x^2)}.$$ The author asks whether it is strictly log-convex in $c$, and conjectures that $(c-a)_n/(c)_n$ is strictly concave in $c>a$ for every positive integer $n$. We affirm the first and give the sharp parameter range for the second. The related gamma-ratio question in (c) has a prior public counterexample; our discussion of it is a sharper auxiliary classification, not a new resolution of that question.

# A hypergeometric Bernstein function

A nonnegative smooth function $f$ on $(0,\infty)$ is Bernstein if $(-1)^{j-1}f^{(j)}\ge0$ for every $j\ge1$. A positive function is logarithmically completely monotone (LCM) if $(-1)^j(\log f)^{(j)}\ge0$ for every $j\ge1$.



**Theorem 1**. *For every $a,d>0$ and $0<y<1$, the function $$b\longmapsto\log {}_2F_1(a,b;b+d;y)$$ is Bernstein, with strict alternating derivative signs of every positive order. Consequently for every $a>0$ and $0<x<1$, $c\mapsto\mu_{a,c}(x)$ is strictly LCM on $(a,\infty)$.*



Write $F(y,b)={}_2F_1(a,b;b+d;y)$, $u=\partial_y\log F$, and set $A=y(1-y)$, $D=b+d-(a+b+1)y$. The hypergeometric differential equation gives $$A(u_y+u^2)+Du-ab=0.$$ All parameter derivatives are smooth for $b>0$, $0\le y<1$, by the convergent series or Euler integral. Let $u_j=\partial_b^j u$ and define the linear differential operator $$\mathcal L v=A v_y+(2Au+D)v.$$ The Euler integral represents $F=\mathbb E(1-yU)^{-a}$ for $U\sim\operatorname{Beta}(b,d)$. Thus $u$ is a tilted mean of $aU/(1-yU)$, so $u<a/(1-y)$ and $$\mathcal L u_1=a-(1-y)u>0.$$ At zero $u(0,b)=ab/(b+d)$; hence $u_1(0,b)=ad/(b+d)^2>0$. A differentiable solution cannot first cross from positive to nonpositive on $(0,1)$: at its first zero, the equation gives a strictly positive derivative. It follows that $u_1>0$. For $m\ge2$, differentiation gives $$\mathcal L u_m=-A\sum_{j=1}^{m-1}\binom mj u_j u_{m-j}
                     -m(1-y)u_{m-1}.$$ If $(-1)^{j-1}u_j>0$ for every $j<m$, each term on the right has sign $(-1)^{m-1}$. The initial value $u_m(0,b)=(-1)^{m-1}ad\,m!/(b+d)^{m+1}$ has that strict sign. The same first-zero argument applied to $(-1)^{m-1}u_m$ proves the claim by induction. Integrating $u$ from zero to $y$ proves the all-orders Bernstein statement for $\log F$, since $F(0,b)=1$ and $F(y,b)>1$.

Now take $d=a$, the zero-balanced case. For $0<y<T<1$, $\log F(T,b)-\log F(y,b)=\int_y^T u(t,b)\,dt$ has all the Bernstein derivative signs. The classical zero-balanced limit (“NIST Digital Library of Mathematical Functions,” n.d., 15.4.21) is $$F(T,b)\sim\frac{-\log(1-T)}{B(a,b)}\quad(T\uparrow1).$$ Subtracting the constant $\log[-\log(1-T)]$ from the difference gives the limit $$-\log[B(a,b)F(y,b)].$$ The alternating signs of every positive-order forward finite difference pass to a pointwise limit. Dividing by the step to that order and taking the step to zero gives the same derivative signs, since the limit is smooth in $b$. Thus $B(a,b)F(y,b)$ is LCM in $b$. Also $1/F(y,b)$ is strictly LCM by the first part. Products preserve the LCM property, with strict signs when one factor has strict signs. Taking arguments $1-x^2$ and $x^2$, and $b=c-a$, proves the modulus statement. In particular the second logarithmic derivative is strictly positive.

# The auxiliary concavity and its sharp range



**Theorem 2**. *The family $c\mapsto(c-a)_n/(c)_n$ is strictly concave on $(a,\infty)$ for every integer $n\ge1$ if and only if $0<a\le1$. More generally, for $a,b>0$ the gamma ratio $$R_{a,b}(z)=\frac{\Gamma(z+a)\Gamma(z+b)}{\Gamma(z)\Gamma(z+a+b)}$$ is Bernstein on $(0,\infty)$ if and only if $\min(a,b)\le1$.*



For $0<a\le1$, Gauss summation gives $$R_{a,b}(z)={}_2F_1(-a,b;z+b;1),\qquad
 1-R_{a,b}(z)=\sum_{k\ge1}\frac{-(-a)_k(b)_k}{k!(z+b)_k}.$$ Each summand is nonnegative and completely monotone as a function of $z$ (a positive product of reciprocal linear functions). The sum converges by Gauss summation. Its representation as a nonnegative Laplace transform, obtained by summing the individual Laplace representations, gives complete monotonicity; its first summand is strictly decreasing and strictly convex. Therefore $R_{a,b}$ is Bernstein and strictly concave. Symmetry in $a,b$ handles $b\le1$. Taking $b=n, z=c-a$ proves the positive part of the Pochhammer statement.

For $a,b>1$, the function $R_{a,b}$ has an analytic extension to $|z|<\min(a,b)$, with $R_{a,b}(0)=R_{a,b}(-1)=0$ by the reciprocal gamma factors. If it were Bernstein, its finite limit 1 at infinity (gamma-ratio asymptotics) would imply $1-R_{a,b}$ is a nonconstant completely monotone function. By the Laplace representation theorem it equals $\int e^{-zt}\,d\nu(t)$ with a finite positive measure, of mass 1 by the limit at zero. Monotone convergence as $z\downarrow0$ identifies all its moments with the signed derivatives at zero. Analyticity in a disk of radius greater than one, together with nonnegative moment terms, gives $\int e^t\,d\nu(t)=1-R_{a,b}(-1)=1$ by the Taylor series. But $\nu$ has positive mass on $(0,\infty)$, contradicting this equality. This establishes the sharp Bernstein region; the universal negative answer has earlier public examples (“Pudim AI Demo: Application Records APP-0017 and APP-0031” 2026), including $a=2,b=3$.

To show failure of concavity for some integer $n$ at every $a>1$, expand near $z=0$: $$R_{a,n}''(0)=2B(a,n)
  [\gamma+\psi(a)+\psi(n)-\psi(a+n)] .$$ This follows from $1/\Gamma(z)=z+\gamma z^2+O(z^3)$, where $\gamma$ is Euler’s constant and $\psi$ the digamma function. Since $\psi(a)+\gamma>0$ for $a>1$ and $\psi(n)-\psi(a+n)\to0$, the second derivative is positive for large integers $n$, and remains positive for small positive $z$. Hence the all-degree concavity conjecture fails outside the claimed region. Neither this proof nor the modulus theorem requires any claim about joint concavity in two parameters.

# AI Usage

An OpenAI Dot research agent derived the Riccati induction, modulus corollary and sharp auxiliary parameter classification, and checked the source questions and prior literature. OpenAI Dot prepared this manuscript.

# AI Reviewers

A separate coordinating OpenAI Dot review checked the parameter-derivative induction, limit by finite differences, gamma-ratio Laplace contradiction, auxiliary second derivative and original scope. This is AI mathematical review, not human peer review or formal verification.





Baricz, Árpád. 2008. “Turán Type Inequalities for Some Special Functions.” PhD thesis, University of Debrecen. <https://dea.lib.unideb.hu/server/api/core/bitstreams/bdd4469f-1b1e-4996-9b90-73f5e1a6b0e8/content>.





“NIST Digital Library of Mathematical Functions.” n.d. Section 15.4, Equation 15.4.21. <https://dlmf.nist.gov/15.4.E21>.





“Pudim AI Demo: Application Records APP-0017 and APP-0031.” 2026. Public GitHub repository, records dated 31 May and 3 June 2026. <https://github.com/pudim-project/pudim-ai-demo-zetalaw/blob/main/APPLICATIONS.md>.




