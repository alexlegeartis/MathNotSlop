# Hyperbolic monotonicity of Cauchy powers and Gegenbauer zeros (2016)

Alexey Kravatskiy

## The conjecture
A smooth function $h$ on $(2,\infty)$ is $k$-monotone if
$$
 (-1)^jh^{(j)}(w)\ge0\qquad (0\le j\le k,\ w>2).
$$
For smooth functions this agrees with the definition of $k$-monotonicity in [Bondesson and Simon, p. 2](https://arxiv.org/pdf/1604.05267v1#page=2): for $k=1$ the function is nonnegative and nonincreasing, and for $k\ge2$ its signed derivatives through order $k-2$ are nonnegative, nonincreasing and convex. A positive function $f$ on $(0,\infty)$ is in $HM_k$ if for each $u>0$ the product $f(uv)f(u/v)$ is $k$-monotone as a function of $w=v+v^{-1}$.

Bondesson and Simon [2016 preprint, Remark 7(b), equation (20), p. 18](https://arxiv.org/pdf/1604.05267v1#page=18) considered
$$
 f_\alpha(x)=\frac{1}{1+2x\cos(\pi\alpha)+x^2},\qquad 0\le\alpha<1.
$$
They proved the desired criterion for $k=1,2,3$ and conjectured it for every order. Their Proposition 3 establishes the separate threshold for membership in $HM_k$ simultaneously for all positive powers.

**Theorem.** Let $p>0$, let $k\ge1$ be an integer, and let $\mu_{k,p}$ be the largest zero of $C_k^{(p)}$, with $\mu_{1,p}=0$. Then
$$
 f_\alpha^p\in HM_k
 \quad\Longleftrightarrow\quad
 \cos(\pi\alpha)\ge\mu_{k,p}.
$$

## A formula for the derivatives
Put $c=\cos(\pi\alpha)\in(-1,1]$. For $u>0$ and $w=v+v^{-1}>2$, let
$$
 h_u(w)=f_\alpha(uv)^p f_\alpha(u/v)^p=Q_u(w)^{-p}.
$$
Multiplying the two quadratic denominators, and using $v^2+v^{-2}=w^2-2$, gives
$$
 \begin{aligned}
 Q_u(w)&=u^2w^2+2cu(1+u^2)w+(1-u^2)^2+4c^2u^2\\
 &=B_u(w)^2+D_u,\\
 B_u(w)&=uw+c(1+u^2),\qquad
 D_u=(1-c^2)(1-u^2)^2.
 \end{aligned}
$$
Here $Q_u(w)>0$, since each original denominator is positive, and $D_u\ge0$. Define
$$
 z_u(w)=\frac{B_u(w)}{\sqrt{Q_u(w)}}\in[-1,1].
$$
The classical generating function for Gegenbauer polynomials
[Andrews–Askey–Roy, formula (6.4.10)](https://doi.org/10.1017/CBO9781107325937), also cited by Bondesson and Simon, is
$$
 (1-2zt+t^2)^{-p}=\sum_{j=0}^{\infty} C_j^{(p)}(z)t^j.
$$
For sufficiently small real $s$,
$$
 \frac{Q_u(w+s)}{Q_u(w)}
 =1+\frac{2uz_u(w)}{\sqrt{Q_u(w)}}s+\frac{u^2}{Q_u(w)}s^2.
$$
Comparing the Taylor coefficients in $s$, with $t=-us/\sqrt{Q_u(w)}$, yields
$$
 \boxed{(-1)^j h_u^{(j)}(w)
 =j!\,u^j Q_u(w)^{-p-j/2}C_j^{(p)}(z_u(w)).}
 \tag{1}
$$
All factors outside the polynomial are positive.

## The range of the polynomial argument
Suppose first that $c\ge0$. Since $B_u(w)>0$ and
$$
 B_u(w)\ge c(1+u^2)\ge c|1-u^2|,
$$
we have $B_u(w)^2(1-c^2)\ge c^2D_u$ and hence $z_u(w)\ge c$. If $c=1$ or $u=1$, then $D_u=0$ and $z_u(w)=1$ directly. Thus $z_u(w)\in[c,1]$ in all these cases.

If $0\le c<1$, then every $z\in(c,1)$ is attained by some $u>0,w>2$. Indeed,
$$
 \lim_{u\to\infty}z_u(2)=c.
$$
Choose $u>1$ large enough that $z_u(2)<z$. Since $D_u>0$ for this choice, the function $z_u$ is strictly increasing:
$$
 z_u'(w)=\frac{uD_u}{(B_u(w)^2+D_u)^{3/2}}>0.
$$
Its limit at infinity is $1$. Continuity gives the claimed value at some $w>2$.

## Proof of the threshold
For $p>0$, the Gegenbauer polynomials are orthogonal with respect to the positive integrable weight $(1-z^2)^{p-1/2}$ on $(-1,1)$. Their zeros are simple, real, interior to this interval, and strictly interlace between consecutive degrees; these are the standard zero properties of orthogonal polynomials [DLMF, §18.2(vi)](https://dlmf.nist.gov/18.2#vi). The leading coefficient of $C_j^{(p)}$ is $2^j(p)_j/j!>0$, where $(p)_j=p(p+1)\cdots(p+j-1)$ and $(p)_0=1$. Consequently the largest zeros strictly increase with $j$, starting from $\mu_{1,p}=0$, and $C_j^{(p)}$ is nonnegative on $[\mu_{j,p},1]$.

If $c\ge\mu_{k,p}$, all the arguments $z_u(w)$ lie in $[c,1]$. They lie to the right of, or at, the largest zero of every polynomial of degrees $1,\ldots,k$. With $C_0^{(p)}=1$, equation (1) gives all the signed derivative inequalities required for $f_\alpha^p\in HM_k$.

Conversely, if $c<0$, fix any $w>2$. For sufficiently large $u$, the term $cu^2$ dominates $B_u(w)$, so $z_u(w)<0$ and $C_1^{(p)}(z_u(w))=2pz_u(w)<0$. Even the first derivative inequality fails.

If $0\le c<\mu_{k,p}$, then $k\ge2$. Write $r$ for the second-largest zero of $C_k^{(p)}$ and choose
$$
 \max(c,r)<z<\mu_{k,p}.
$$
Exactly one of the simple roots of $C_k^{(p)}$ lies to the right of $z$, so $C_k^{(p)}(z)<0$. The preceding range argument gives $u>0,w>2$ with $z_u(w)=z$. Equation (1) now gives a negative signed $k$-th derivative. Thus $f_\alpha^p\notin HM_k$, which completes the proof. Equality at the threshold is included. □

## Related results
The generating function and the interlacing argument are classical; Simon [2014, Remark 2.1(b)](https://doi.org/10.1016/j.jat.2014.05.014) had already used them to formulate a separate conjecture about total positivity of Cauchy kernels. Bosch [2015](https://arxiv.org/abs/1402.1059) characterized hyperbolic complete monotonicity for densities of power transformations of a half-Cauchy random variable. Neither result asserts the finite-order criterion for pointwise powers proved here. The present theorem extends the explicit orders $1,2,3$ of Bondesson and Simon to every $k$ and $p>0$.

## AI Usage
OpenAI Dot developed the proof from the original question using the classical Gegenbauer generating function and the range of its argument.

## AI Reviewers
A separate OpenAI Dot researcher independently checked the original definition and conjecture, the derivative identity, the range and root arguments, all parameter endpoints, and related literature.
