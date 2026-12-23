# Original question

A zonoid is a Hausdorff limit of Minkowski sums of segments. The barrel $$B_{n,r}= B_2^n+r(B_2^n\cap e_n^\perp),\qquad r>0,$$ is the sum of the Euclidean unit ball and a disk in its equator. Lonke introduced it in 1997 (Lonke 1997b, sec. 2) and studied when its polar is again a zonoid. In a 2017 follow-up about the unit-radius barrel, he indicated the gap between the positive result in dimension four and the negative result starting in dimension six:

> “I never did get to check the case $n=5$.” *Lonke, [MathOverflow, March 6, 2017](https://mathoverflow.net/questions/180846/results-true-in-a-dimension-and-false-for-higher-dimensions/185821#185821)*



**Theorem 1**. *For $n\ge3$ and $r>0$, $B_{n,r}^\circ$ is a zonoid if and only if $n=3$ and $r\le\sqrt2$, or $n=4$ and $r\le1$. In dimension two all radii work by the classical planar zonoid property; $r=0$ gives a ball in every dimension.*



# The planar support calculation

Let $L=B_{n,r}^{\circ}$, with meridian coordinates $(\rho,z)$, $\rho\ge0$. Its exact inequality is $\sqrt{\rho^2+z^2}+r\rho\le1$, by the support functions of the two summands. In the first quadrant $\rho$ as a function of $z\in[0,1]$ is continuous and concave; $\rho(0)=1/(1+r)$, $\rho(1)=0$. Set $a=1-r^2,\ T=1/r$. The boundary equation is $z^2=1-2r\rho-a\rho^2$, with $r+a\rho\ge\min(1,r)>0$ along the whole arc. Thus $\rho'(z)=-z/(r+a\rho)$ through the endpoints, with $\rho'(1)=-T$. The dimension-independent homogeneous support profile is $$\phi(t)=h_L(e_1+t e_n)=\max_{0\le z\le1}(\rho(z)+tz),\qquad t\ge0.$$ It is even by reflection. For $t\ge T$, the concave function is maximized at $z=1$, giving $\phi(t)=t$. For $0<t<T$, the derivative at 0 is positive and at 1 negative, so a critical point exists. The equations $z=t(r+a\rho)$ and $a z^2+(r+a\rho)^2=1$ give $$r+a\rho=(1+a t^2)^{-1/2},\qquad z=\frac{t}{\sqrt{1+a t^2}} .$$ They hold also for $a=0$; the latter directly fixes $z$, hence $\rho$. In this range the unique smooth critical point is the maximizer, since $z\mapsto\rho(z)$ is concave. The envelope derivative is $\phi'(t)=z(t)$, as also follows by differentiating $\rho(z(t))+tz(t)$. For completeness $\phi(t)=(\sqrt{1+a t^2}-r)/a$ below $T$ if $a\ne0$, and $(1+t^2)/2$ if $a=0$. At $T$ the derivatives glue at 1 because $1+aT^2=1/r^2$, and at the equator they glue at 0. Thus there are no distributional atoms at $0,\pm T$ in $\phi''$, and $$d\nu(t)=k(t)\,dt,\quad k(t)=\tfrac12(1+a t^2)^{-3/2}\mathbf 1_{\{|t|<T\}},\qquad \phi''=2\nu .$$ Here $\nu$ is symmetric and has total mass 1 by the limiting slopes; $\phi(t)=\int|t-x|\,d\nu(x)$, since the second derivatives agree and both functions equal $t$ for $t\ge T$.

# Positive cosine measure and a radius mixture

For $m=n-1$, let $U$ be uniform on $S^{m-1}\subset\mathbb R^m$ and let $X=U_1$. We use the positive cosine-measure representation of zonoid support functions (Lonke 1997b, (2.2)). If $L$ is a zonoid, average a finite positive cosine measure on $S^{n-1}$ over all rotations of the first $m$ variables, leaving its support function unchanged. Equivalently, for $v_n=\lambda$ one replaces its transverse direction by $U$ in the integral. The mass at $\lambda=0$ contributes $c=\mu(\lambda=0)\mathbb E|X|$, while for $\lambda\ne0$ substitute $R=\sqrt{1-\lambda^2}/|\lambda|$ and use symmetry of $X$. The total $|\lambda|$-weighted mass is $h_L(e_n)=1$, so $$\phi(t)=c+\mathbb E|t+RX|$$ with $R$ independent of $X$. Since $\phi(T)=T$, Jensen gives $c=0$. For any fixed $R>T$, $X<-T/R$ has positive probability; then the conditional expectation of the absolute value strictly exceeds $T$. Hence $R\le T$ a.s. Likewise the polar component $R=0$ would give an atom at zero in $\phi''/2$, impossible. It follows that $\nu$ is exactly the law of $RX$.

Conversely, if $\nu$ is the law of $RX$ for an independent $R\in[0,T]$, the function $\mathbb E|\langle (w,z),(RU,1)\rangle|$ is the support function of a zonoid: put a bounded measure on the sphere using the directions and lengths of $(RU,1)$, then symmetrize. By homogeneity and transverse rotational invariance its value is $\|w\|\phi(z/\|w\|)$ when $w\ne0$, and $|z|$ when $w=0$, precisely $h_L(w,z)$. The general rotational marginal connection is classical; see (Lonke 2026, Lemma 2.2). Here the bound on the radius comes directly from the linear part of the support profile.

The first-coordinate density of $U$ is $c_m(1-x^2)^{(m-3)/2}$ on $(-1,1)$. This follows by the area of a latitude $S^{m-2}$ at radius $\sqrt{1-x^2}$ times the meridian Jacobian $1/\sqrt{1-x^2}$.

# Exclusion in all dimensions $n\ge5$

For $m\ge4$, the density of $X$ extends continuously by zero to $\mathbb R$. For $t>T/2$, radii $R<T/2$ have no contribution to the density. The remaining integrand $R^{-1}f_X(t/R)$ is continuous in $t$, and bounded uniformly by $2\|f_X\|_\infty/T$. Thus every radius mixture supported in $[0,T]$ has a continuous density on $(T/2,\infty)$, zero at $T$. This allows atoms in the radius distribution even at $T$: each conditional density there vanishes at its endpoint. The actual density $k$ has essential one-sided limits $r^3/2$ and zero at $T$, so no continuous version exists. This directly rules out $n=5$ and proves the $\,n\ge6$ result again.

# Dimension four

Now $X$ is uniform on $[-1,1]$. Writing $\gamma$ for the law of $R$, the density at positive $t$ must be $\tfrac12\int_{(t,T]}d\gamma(u)/u$, up to a.e. equality. Consequently $q(t)=2k(t)=(1+a t^2)^{-3/2}$ for $0<t<T$ must be nonincreasing, which means $a\ge0$ or $r\le1$. Conversely, in this range take $$d\gamma(u)=-u q'(u)\,du\quad(0<u<T),\qquad \gamma\{T\}=Tq(T-).$$ Its mass is 1 by integration by parts and $\int_0^T q(t)\,dt=\phi'(T)-\phi'(0)=1$. Its tail integral gives exactly $q(t)$, with the endpoint radius atom accounting for the jump. At $r=1$ this is the single radius $R=1$, consistent with the classical four-dimensional example.

# Dimension three: sharp radius $\sqrt2$

Now $X$ has arcsine density $1/(\pi\sqrt{1-x^2})$ on $(-1,1)$. Let $B=T^2=r^{-2}$ and $\sigma$ be the law of $R^2$, with no mass at zero. Put $g(s)=k(\sqrt s)$ on $0<s<B$. The projected-density relation becomes $$g(s)=\frac{1}{\pi}\int_{(s,B]}(v-s)^{-1/2}\,d\sigma(v)
 \quad\text{for a.e. }0<s<B .$$ The pushforward equality a.e. in $t$ gives equality a.e. in $s$ since $t\mapsto t^2$ is Lipschitz on $[0,T]$. Apply the Abel operator $A g(x)=\int_x^B g(s)(s-x)^{-1/2}\,ds$ for $0<x<B$. For any fixed $v>x$, the inner integrals are the beta integral $\int_x^v [(v-s)(s-x)]^{-1/2}ds=\pi$, and there is no contribution for $v=x$. Hence by Tonelli $Ag(x)=\sigma((x,B])$, whether or not $\sigma$ had a possible atom at the upper endpoint. Direct integration with $u=\sqrt{s-x}$ gives $$G(x):=Ag(x)=\frac{\sqrt{B-x}}{(1+ax)\sqrt{1+aB}}
 =\frac{r\sqrt{B-x}}{1+ax},\qquad
 -G'(x)=\frac{r(1+2aB-ax)}{2\sqrt{B-x}(1+ax)^2}.$$ Indeed $Ag=\int_0^{\sqrt{B-x}} (1+ax+au^2)^{-3/2}\,du$, with antiderivative $u/((1+ax)\sqrt{1+ax+au^2})$. The denominators are positive. If $a\ge0$, the numerator is positive throughout. If $a<0$, its infimum on the interval occurs at zero and is $2/r^2-1$. Thus $G$ is nonincreasing exactly when $r\le\sqrt2$. At equality the numerator is zero only at the left endpoint and positive inside; no endpoint atom is needed.

For sufficiency in the exact permissible range, take the probability $\sigma$ with density $-G'$, zero endpoint atoms, justified by $G(0+)=1$, $G(B-)=0$, differentiability inside, and finite integral. The last identity also shows from necessity that an atom at $B$ cannot work. If $\widetilde g$ is its actual mixture density as a function of $s$, the Tonelli calculation gives $A\widetilde g=G=Ag$. Apply $A$ once more to each nonnegative function; $A^2f(x)=\pi\int_x^B f(s)\,ds$ by the same beta integral. The tails are finite for every $x>0$ (both double transforms are explicitly finite from $G$); they agree for every $x$, hence the densities agree a.e. There is no atom at zero, and conditional arcsine laws have no atoms anywhere, so the resulting mixture equals $\nu$. This completes the exact threshold including $r=\sqrt2$.

# Related Work

Lonke’s original paper (Lonke 1997b, sec. 2, pp. 8–10) proves the four-dimensional threshold, gives the positive range $r\le1$ in dimension three, and rules out dimension six and higher. His 2017 post explicitly leaves dimension five unchecked (Lonke 2017). The follow-up on generating distributions (Lonke 1997a), cited in the barrel paper, concerns a related order problem; we had access only to its publisher abstract and make no priority assertion based on that source.

Lonke’s 2026 paper (Lonke 2026, Lemma 2.2 and §3) gives the general relation between rotationally symmetric $L_1$ norms and coordinate laws, and further inversion formulas in even dimensions. We apply the marginal principle, not a new general inversion theorem. Ryabogin and Zvavitch (Ryabogin and Zvavitch 2026) study different, Gaussian, rotational zonoids. Our classification does not address the separate question of whether general mutually polar nonsmooth zonoids exist in all dimensions.

# AI Usage

OpenAI Dot developed the radius-mixture proof of the five-dimensional exclusion and the sharp three-dimensional threshold, checked the exact historical source, and drafted the note. No exhaustive computation or formal verification was used.

# AI Reviewers

An independent OpenAI reviewer checked the source and the support calculation, the mixture at the endpoint, the four-dimensional radius atom, and the Abel inversion including the sharp three-dimensional endpoint.





Lonke, Yossi. 1997a. “On the Degree of Generating Distributions of Centrally Symmetric Convex Bodies.” *Archiv Der Mathematik* 69: 343–49.





———. 1997b. “On Zonoids Whose Polars Are Zonoids.” *Israel Journal of Mathematics* 102: 1–12. <https://doi.org/10.1007/BF02773792>.





———. 2017. “Answer to Results True in a Dimension and False for Higher Dimensions.”





———. 2026. “On Rotationally Symmetric Norms.”





Ryabogin, Dmitry, and Artem Zvavitch. 2026. “Zonoids Whose Polars Are Zonoids: The Banach–Mazur Distance Need Not Tend to One.”




