# The conjecture

For $\beta>\alpha>0$, define $$U_\alpha f(x)=\int_x^\infty (y-x)^{\alpha-1}f(y)\,dy.$$ Baernstein and Loss (Baernstein and Loss 1997, Conjecture 3, p. 11) ask whether $(a+bx)^{-(\beta-\alpha)/(p-1)}$, with $a,b>0$, maximizes the operator quotient from $L^p(x^{\beta-1}\,dx)$ to $L^q(x^{\beta-\alpha-1}\,dx)$ when $1<p,q<\infty$ and $p'=\beta q'/(\beta-\alpha)$. This is their weighted fractional-integral conjecture, not either of their other two conjectures.

#### Theorem.

The proposed functions do not maximize the quotient at $$(\alpha,\beta,p,q)
 =\left(\frac14,\frac{2501}{10000},\frac{2502}{2501},2502\right).$$ In fact, for each $0<\alpha<1/2$, the conjecture fails along $\beta=\alpha+\varepsilon,\ q=(\alpha+2\varepsilon)/\varepsilon,\ p=q'$ for every sufficiently small $\varepsilon>0$.

# Conditional expectation

Write $t=\alpha$, $\beta=t+\varepsilon$, $k=t+\varepsilon$, and take $p,q$ as in the theorem. Then $k=(\beta-\alpha)/(p-1)$ and the original exponent relation holds. Put $\mu=\mathrm{Dir}(\varepsilon,t,\varepsilon)$ for simplex coordinates $X,Y,Z$ and set $T=1-Z$. For $f(y)=(1+y)^{-k} h(y/(1+y))$, the substitution $w=y/(1+y)$ gives $$\|f\|_{L^p(y^{\beta-1}dy)}=
 B(t+\varepsilon,\varepsilon)^{1/p}\|h(T)\|_p.$$ For $z=x/(1+x)$, the same substitution in $U_\alpha$ gives $$U_\alpha f(x)=(1+x)^{-\varepsilon}B(t,\varepsilon)
     \mathbf E_\mu[h(T)\mid X=z].$$ Indeed $T\mid X=z$ has law $z+(1-z)V$, with $V\sim\mathrm{Beta}(t,\varepsilon)$. Changing variables in the output norm now gives the factor $B(t,\varepsilon) B(\varepsilon,t+\varepsilon)^{1/q}$ times $\|\mathbf E_\mu[h(T)\mid X]\|_q$. These factors cancel when comparing $h$ with $h\equiv1$. Since $q'=p$, the conjecture would imply $$\mathbf E_\mu[F(X)G(Z)]\le \|F(X)\|_p\|G(Z)\|_p$$ for all nonnegative $F,G$. Multiplication by a constant and horizontal dilation leave the original quotient unchanged, so testing $a=b=1$ covers all proposed choices.

# The explicit violation

Let $\nu=\mathrm{Dir}(1,1,1)$, let $R=d\nu_X/d\mu_X=d\nu_Z/d\mu_Z$, and put $F=G=R^\theta$, $\theta=1/p$. Both $p$-norms equal one. Writing $M=D(\nu_X\Vert\mu_X)$ and $L=D(\nu\Vert\mu)$ for relative entropies, Jensen’s inequality after changing measure gives $$\log\mathbf E_\mu[F(X)G(Z)]\ge 2\theta M-L.$$ The two endpoint marginals of $\nu$ are $\mathrm{Beta}(1,2)$. The logarithmic means under this law are $-3/2$ for the variable and $-1/2$ for its complement. Therefore $$\begin{aligned}
 M&=\log\!\big(2 B(\varepsilon,t+\varepsilon)\big)
      -\tfrac32(1-\varepsilon)-\tfrac12(2-t-\varepsilon),\\
 L&=\log\!\big(2 B(\varepsilon,t,\varepsilon)\big)
      -3(1-\varepsilon)-\tfrac32(1-t),
\end{aligned}$$ where the three-argument $B$ is the simplex beta integral.

For the rational example, take $t=1/4$, $\varepsilon=1/10000$. Set $E_M=\log\Gamma(1+\varepsilon)+\log\Gamma(t+\varepsilon)-\log\Gamma(t+2\varepsilon)$ and $E_L=2\log\Gamma(1+\varepsilon)+\log\Gamma(t)-\log\Gamma(t+2\varepsilon)$. The digamma function is increasing and lies between $-1$ and $1$ on $[1,2]$. Its recurrence therefore gives absolute bound $5$ on $[t,t+2\varepsilon]$. Consequently $|E_M|\le6\varepsilon$, $|E_L|\le12\varepsilon$. Expanding the beta functions gives $M<12$, using $\log 2<1$ and $\log 10000<10$, and $1-\theta<4\varepsilon$. Together, $$2\theta M-L
 =\log 2-\frac{1+t}{2}+\varepsilon+2E_M-E_L-2(1-\theta)M
 >\frac1{24}-120\varepsilon>0,$$ because $\log 2=\int_1^2 dx/x>2/3$. The input witness is $h(w)=R(1-w)^\theta$, with $R(z)=2 B(\varepsilon,t+\varepsilon)z^{1-\varepsilon}(1-z)^{2-t-\varepsilon}$. It is bounded, and the strict bilinear violation implies a strict improvement of the original quotient.

# A parameter interval

For fixed $t<1/2$, instead take $\nu=\mathrm{Dir}(1,A,1)$ with $A\ge1$. The endpoint marginals are $\mathrm{Beta}(1,A+1)$; the logarithmic means of $Y$ and $1-X$ are $-1/A-1/(A+1)$ and $-1/(A+1)$, respectively. The same entropy expression has limit $$\lim_{\varepsilon\downarrow0}(2\theta M-L)
   =\log(1+1/A)-\frac{A+t}{A(A+1)}.$$ Indeed the beta normalizing terms tend in this combination to $\log(B(1,A,1)/B(1,A+1)^2)=\log(1+1/A)$; the terms in $\mathbf E_\nu[\log X]$ cancel, and the other terms are $2(A+1-t)\mathbf E_\nu[\log(1-X)]-(A-t)\mathbf E_\nu[\log Y]$. The additional contribution $2(\theta-1)M$ tends to zero since $M=O(1+|\log\varepsilon|)$. The limit is positive for sufficiently large $A$, because $A(A+1)\log(1+1/A)-A=\int_0^1 A(1-r)/(A+r)\,dr\to1/2$. This proves the claimed interval without asserting that $1/2$ is a sharp threshold.

# Related Work

Baernstein and Loss record the Bliss case $\alpha=1$ and known Hardy–Littlewood–Sobolev cases (Baernstein and Loss 1997). The counterexamples here have $0<\alpha<1/2$, outside their integer-dimensional $k$-plane specialization $\alpha=k/2$. Sharp $k$-plane endpoint results such as (Drouot 2014) address that different setting.

# AI Usage

OpenAI Dot developed the Dirichlet conditional-expectation reformulation, found the relative-entropy witness, and derived the explicit rational-parameter certificate and its parameter extension. The proof uses no numerical search or computer-assisted bound.

# AI Reviewers

An independent OpenAI research agent checked the original parameter relations, the conditional Dirichlet change of variables, both norm factors, the entropy comparison, and the explicit logarithmic margin.





Baernstein, II, Albert, and Michael Loss. 1997. “Some Conjectures about $L^p$ Norms of $k$-Plane Transforms.” *Rendiconti Del Seminario Matematico e Fisico Di Milano* 67: 9–26. <https://doi.org/10.1007/BF02930488>.





Drouot, Alexis. 2014. “Sharp Constant for a $k$-Plane Transform Inequality.” *Analysis & PDE* 7: 1237–52. <https://doi.org/10.2140/apde.2014.7.1237>.




