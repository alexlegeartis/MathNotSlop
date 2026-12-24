# The question

Let $K\subset S^n\subset\mathbb R^{n+1}$ be a closed spherical convex
body with nonempty spherical interior. Spherical convexity means that
its radial cone
$\operatorname{rad}K=\{\lambda x:\lambda\ge 0,\ x\in K\}$ is convex. It
is proper if contained in some open hemisphere. Following the convention
in [@bhps], write
$$K^*=\{w\in S^n:\langle w,x\rangle\le0\text{ for all }x\in K\},
 \qquad c_s(K)=
 \frac{\int_K y\,d\sigma(y)}{\big|\int_K y\,d\sigma(y)\big|},$$ where
$\sigma$ is spherical area. In the first concluding remark following
(5.3), Besau, Hack, Pivovarov and Schuster [@bhps Section 5] ask whether
$c_s(K)\in-\operatorname{int}K^*$ for every proper spherical convex body
when $n\ge3$. The affirmative assertion is that the open hemisphere
centered at $c_s(K)$ contains all of $K$.

::: theorem
**Theorem 1**. *For every proper spherical convex body $K\subset S^n$,
$n\ge1$, the spherical centroid exists and belongs to
$-\operatorname{int}K^*$.*
:::

::: proof
*Proof.* Fix $x\in K$. Put $K_\pm=\{y\in K:\pm\langle x,y\rangle>0\}$
and let $$R_x y=y-2\langle x,y\rangle x$$ be reflection in the
hyperplane perpendicular to $x$. If $y\in K_-$, then $R_xy$ is a
positive linear combination of $x$ and $y$, and thus lies in the convex
cone $\operatorname{rad}K$. Because $|R_xy|=1$ and
$\langle x,R_xy\rangle=-\langle x,y\rangle>0$, it follows that
$R_x(K_-)\subset K_+$. Reflection preserves $\sigma$, so
$$\left\langle x,\int_K y\,d\sigma(y)\right\rangle
 =\int_{K_+\setminus R_x(K_-)}\langle x,y\rangle\,d\sigma(y)\ge0.$$

In fact the integral is strictly positive. Properness gives
$-x\notin K$, hence $x\notin R_x(K)$. The latter set is compact. Thus
there is an open spherical neighborhood $N$ of $x$, disjoint from
$R_x(K)$, on which $\langle x,y\rangle>1/2$. A proper spherical convex
body is the closure of its spherical interior, as follows by gnomonic
projection into a containing open hemisphere. Consequently
$N\cap\operatorname{int}K$ is a nonempty open set of positive spherical
area, included in the residual integration domain above.

Hence $\langle x,\int_K y\,d\sigma(y)\rangle>0$ for every $x\in K$. In
particular the vector integral is nonzero. Continuity and compactness
give $\min_{x\in K}\langle c_s(K),x\rangle>0$, exactly
$c_s(K)\in-\operatorname{int}K^*$. ◻
:::

# Scope

The theorem furnishes the intrinsic choice $w=c_s(K)$ for the gnomonic
chart in (5.3) of [@bhps]. It agrees with the standard center of a
centrally symmetric spherical body by orthogonal equivariance of the
centroid. Hack's thesis [@hack19 Section 4.3] gives special sufficient
conditions including diameter at most $\pi/2$. A different notion of a
distinguished center, obtained by minimizing the volume of a gnomonic
image, is discussed by Besau and Werner [@bw24 Theorem 2.2]. Neither
convexity of the spherical centroid body itself nor the subsequent
inequalities (5.4)--(5.6) are at issue here. A targeted search found no
exact prior solution to the stated ordinary-centroid question.
