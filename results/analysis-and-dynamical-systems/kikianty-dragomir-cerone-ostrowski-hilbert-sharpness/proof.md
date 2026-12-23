# The conjectures

For $x,y$ in a real inner-product space and $p>1$, write $$h(t)=\|(1-t)x+ty\|^p,\quad J=h'(1)-h'(0),\quad I=\int_0^1 h(t)\,dt .$$ Thus $J=p\langle y-x,\|y\|^{p-2}y-\|x\|^{p-2}x\rangle$, with the duality map zero at the origin. Put $T=(h(0)+h(1))/2-I$ and $M=I-h(1/2)$. Convexity gives $T,M\ge0$. Let $c_T(p)$ and $c_M(p)$ be the least constants for $T\le c_TJ$ and $M\le c_MJ$ in all inner-product spaces. Kikianty, Dragomir and Cerone gave both bounds with factor $1/8$. Their Conjecture 11 reads (Kikianty, Dragomir, and Cerone 2007, 12):

> We conjecture that the constant $\frac18$ in (25) is not sharp for any $p>1$.

Conjecture 14 asks the same for the midpoint bound (29) on p. 15. These are inequalities (24) and (28) of the published paper (Kikianty, Dragomir, and Cerone 2008).



**Theorem 1**. *For each $p>1$, $c_T(p),c_M(p)<1/8$. Their values for $p$ outside $(2,3)$ are $$\begin{array}{c|cc}
 &c_T(p)&c_M(p)\\ \hline
1<p\le 2 & 1/[4(p+1)] & 1/[4p(p+1)]\\
p\ge 3 & 1/12 & 1/24 .
\end{array}$$ For $2<p<3$ and $0\le b\le1$, put $A_j=(1+b)^j+(1-b)^j$, $D=2pA_{p-1}$, and $L=A_{p+1}/[2(p+1)]$. Then $$c_T(p)=\max_{0\le b\le1}\frac{A_p/2-L}{D},\qquad
c_M(p)=\max_{0\le b\le1}\frac{L-b^p}{D}.$$ In this range $c_T(p)>1/12$ and $c_M(p)>1/24$. In all cases a real line suffices to attain or approach the sharp constants.*



# Why the improvements are strict

In the real span of $x$ and $y$, let $Z$ be standard Gaussian and $m_p=\mathbb E|N(0,1)|^p$. Then $m_p\|v\|^p=\mathbb E|\langle Z,v\rangle|^p$. Consequently $T,M,J$ are $m_p^{-1}$ times averages of the respective quantities for the scalar pairs $(\langle Z,x\rangle,\langle Z,y\rangle)$. Differentiation for $J$ is justified by a constant times $\|Z\|^p$ on compact $t$-intervals. Thus a sharp scalar bound is also sharp in all inner-product spaces. Realification gives the complex case as well.

For scalars $x\ne y$, let $a=-x/(y-x)$, so $h(t)=|y-x|^p|t-a|^p$. Its second derivative is integrable even for $1<p<2$ when the segment crosses zero. Subtracting the affine terms in $h(s)=h(0)+s h'(0)+\int_0^1(s-t)_+h''(t)\,dt$ shows that $T/J$ and $M/J$ are the respective expectations of $$K_T(t)=\tfrac12 t(1-t),\qquad K_M(t)=\tfrac12\min(t,1-t)^2$$ under the probability density proportional to $|t-a|^{p-2}$ on $[0,1]$. Each kernel equals $1/8$ only at $1/2$, so both expectations are strictly smaller. To make this strictness uniform in $a$, observe that the normalized densities are continuous in $a$ for the $L^1$ norm: locally one can translate an integrable compact truncation of $|\cdot|^{p-2}$. As $|a|\to\infty$ they converge uniformly to the constant density $1$. Their one-point compactification therefore attains both maxima, neither of which equals $1/8$.

# Computing the constants

Change variables to $s=2t-1$ and put $r=p-2$, $b=|2a-1|$. Reflection does not change expectations, so the density is proportional to $|s-b|^r$ on $[-1,1]$. The kernels are now $(1-s^2)/8$ and $(1-|s|)^2/8$, both decreasing in $|s|$.

If $-1<r<0$, $H(b)=\int_{-1}^1|s-b|^r\,ds$ is decreasing on $b\ge0$: away from $b=1$ its derivative is $(1+b)^r-|1-b|^r\le0$, and $H$ is continuous at $1$. For $0<u\le1$ the probability of $[-u,u]$ is $$u^{r+1}H(b/u)/H(b)\le u^{r+1},$$ the value at $b=0$. Hence both expectations are largest at $b=0$. Taking $x=-1,y=1$ gives $J=4p$, $T=p/(p+1)$ and $M=1/(p+1)$. For $r=0$ the density is uniform for every $b$.

If $r\ge1$, the radial weight $|b+s|^r+|b-s|^r$ is even and convex, hence increasing on $0\le s\le1$. Its normalized mass on $[0,u]$ is at most $u$. Both expectations are thus bounded by their uniform values $1/12$ and $1/24$. These are approached as $b\to\infty$.

Finally assume $0<r<1$. For $b\ge1$ the density of $|s|$ is proportional to $f(s/b)$, where $f(u)=((1+u)^r+(1-u)^r)/2$. On $(0,1)$, $f$ is positive, strictly decreasing and strictly concave. Consequently $\psi(u)=uf'(u)/f(u)$ is strictly decreasing, since $\psi'=f'/f+uf''/f-u(f'/f)^2<0$. For $1\le b<c$, $$\frac{d}{ds}\log\frac{f(s/b)}{f(s/c)}
 =\frac{\psi(s/b)-\psi(s/c)}s<0\qquad(0<s<1).$$ The normalized densities cross at most once, the smaller $b$ having greater mass near zero. Therefore both expectations are maximized over $b\ge1$ at $b=1$. At this point both strictly exceed their uniform values since $f$ is strictly decreasing. It remains to maximize over $[0,1]$: choosing $x=b-1$, $y=b+1$ gives $J=D$, $I=L$, $h(0)+h(1)=A_p$ and $h(1/2)=b^p$, exactly the displayed formulas.

# Related work and scope

The original paper (Kikianty, Dragomir, and Cerone 2007, 2008) gave the Hilbert identities at $p=2$, examples attaining $1/8$ at $p=1$, and sharp bounds for general normed spaces. The present improvement needs the inner-product assumption. Kikianty’s thesis repeats the trapezoid question as Conjecture 4.3.8 (Kikianty 2010, 78). The fixed-$p$ distinction matters: taking $p\downarrow1$ in the first row shows neither factor admits an improvement independent of $p$.

# AI Usage

OpenAI Dot developed the scalar reduction, compactness argument, radial comparison and sharp-constant formulas, and checked their scope against the original questions.

# AI Reviewers

An independent OpenAI Dot review checked both original conjectures, the Gaussian differentiation, compactness including the singular and infinite parameters, and the monotonicity arguments giving the sharp constants. No human review or proof-assistant verification is claimed.





Kikianty, Eder. 2010. “Hermite–Hadamard Inequality in the Geometry of Banach Spaces.” PhD thesis, Victoria University.





Kikianty, Eder, Sever S. Dragomir, and Pietro Cerone. 2007. “Sharp Inequalities of Ostrowski Type for Convex Functions Defined on Linear Spaces and Applications.” RGMIA Research Report Collection, vol. 10, no. 2.





———. 2008. “Sharp Inequalities of Ostrowski Type for Convex Functions Defined on Linear Spaces and Application.” *Computers & Mathematics with Applications* 56 (9): 2235–46. <https://doi.org/10.1016/j.camwa.2008.03.059>.




