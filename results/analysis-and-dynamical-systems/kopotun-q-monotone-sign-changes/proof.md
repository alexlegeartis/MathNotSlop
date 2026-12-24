# Original question

Slide 27 of Kopotun's Nashville invited presentation [@kopotun PDF p. 51] asks for a best approximant in the cone $\Delta^q$ with $O(N)$ residual sign changes for piecewise polynomial data, including extensions to piecewise $q$-monotone data. Slides 24--26 define $S_{N,r}$ as piecewise polynomials of order $r$ (degree at most $r-1$) and allow $r\ge q\ge2$, with continuous data, $0<p\le\infty$. Here $\Delta^q$ means nonnegative divided differences of order $q$; for the continuous representative this is equivalent to $D^q f\ge0$ distributionally.

::: theorem
**Theorem 1**. *There is $s\in S_{4,13}\cap C^2([-1,3])$ such that its unique best $L^2$ approximant $g\in\Delta^3$ has infinitely many strict residual sign changes on $(0,1)$, where $s$ is cubic. Thus the general finite-sign-change assertion is false.*
:::

# Geometric contact polynomial

Choose $\rho\in(3/10,1/3)$ solving $R=\rho^4-2\rho^3-3\rho^2-2\rho+1=0$; the endpoint signs are opposite. Define $$\begin{split}
 K&=\rho^6-\rho^5+\rho^4-4\rho^3+\rho^2-\rho+1,\\
 A&=\rho^4(\rho^2-\rho+1)/K,\\
 B&=-2\rho^3(\rho^3-\rho^2+\rho-2)/K,\\
 P(z)&=-z^2(1-z)^2(A+Bz+z^2).
 \end{split}$$ All $K,A,B$ are positive by the interval bounds on $\rho$. Direct expansion gives $P^{(j)}(0)=\rho^{6-j}P^{(j)}(1)$ for $0\le j\le4$: for $j=0,1,2,3$ the difference vanishes identically and for $j=4$ it equals $24(\rho-1)(\rho+1)(\rho^2+\rho+1)R/K$. Also $P^{(6)}=-720$ and $$J=P^{(5)}(0)-\rho P^{(5)}(1)
  =\frac{240(\rho+1)(\rho^2+\rho+1)(\rho^4-\rho^3-\rho^2-\rho+1)}{K}>0 .$$ Positivity follows, for example, by retaining $1-1/3-1/9-1/27>0$ in the final factor. These are the jet identities needed below.

On intervals $[\rho^{k+1},\rho^k]$, $k\ge0$, of lengths $L_k=(1-\rho)\rho^k$, set $$H(x)=L_k^6 P((x-\rho^{k+1})/L_k).$$ This function is nonpositive and vanishes at the knots. Derivatives through order four match by the jet identities; the fifth derivative jumps upward by $JL_k$ at $\rho^{k+1}$. The jumps are summable. The derivatives through fifth order obey $H^{(j)}(x)=O(x^{6-j})$ near zero, so the extension by zero to $x\le0$ introduces no atom in its sixth derivative.

For a finite patch at the right, let $H_0(x)=L_0^6P((x-\rho)/L_0)$ be the polynomial from the largest interval. For $1\le x\le2$ set, with $z=x-1$, $$H(x)=H_0(x)(1-z)^6(1+6z+21z^2+56z^3).$$ The multiplying polynomial is positive for $0<z<1$ and equals $1+O(z^4)$ near zero. Since $H_0$ has a double zero at one, this patch matches derivatives through order five there. It vanishes through order five at two, and is negative in the interior. Extend by zero for $x\ge2$. Thus on $[-1,3]$ we have compactly supported $H\le0$, with no extra atoms at patch endpoints. Let $\mu=\sum_{k\ge0}JL_k\delta_{\rho^{k+1}}$. The distribution $D^6H$ equals $-720\,dx+\mu$ on $(0,1)$ and has only bounded finite-piece polynomial density elsewhere. All atoms of $\mu$ lie where $H=0$.

# Projection and sign changes

Set $$g(x)=\int\frac{(x-t)_+^2}{2}\,d\mu(t),\qquad s=g-H''' .$$ Then $D^3g=\mu\ge0$. The distribution $D^3s=\mu-D^6H$ has no atoms and is constant 720 on $(0,1)$, with polynomial densities elsewhere. Integration gives $s\in C^2$ and four polynomial pieces on $[-1,0]$, $[0,1]$, $[1,2]$, $[2,3]$. Its maximum degree is twelve (the patch degree fifteen minus three). This proves the data regularity.

For any $u\in\Delta^3\cap L^2$, its third derivative is a positive distributional measure. Nonpositive smooth mollifications of the compactly supported $H$ converge uniformly to $H$, with third derivatives converging in $L^2$. Integration by parts against each mollification and passage to the limit show $$\langle s-g,u\rangle=-\int H'''u\,dx=\int H\,d(D^3u)\le0 .$$ Equality holds for $u=g$, because $\mu$ is supported on $H=0$. Hence $\|s-u\|_2^2\ge\|s-g\|_2^2+\|u-g\|_2^2$; $g$ is the unique best fit. On every shrinking geometric interval, both endpoint values of $H''$ are strictly negative, while $\int H''=0$ since $H'$ vanishes at the endpoints. Thus $H''$ is positive somewhere in the interior, and $H'''$ takes both positive and negative values there. Consequently $s-g=-H'''$ has infinitely many strict alternating sign samples in $(0,1)$.

The projection argument is classical. Related work on best convex approximation and uniqueness for given infinite-knot spline spaces includes [@marano; @damas]; no claim is made about general uniqueness or all other $p,q$. The new counterexample concerns finite polynomial input and unbounded residual alternation.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the contact construction, source checks, and symbolic verification of the jet identities.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent review checked the symbolic identities, distributional third derivatives, positive dual measure and projection inequality, and original question scope. No absolute priority or external refereeing is asserted.
