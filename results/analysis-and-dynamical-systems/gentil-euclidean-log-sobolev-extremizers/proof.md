# The question

Let $C:\mathbb R^n\to\mathbb R$ satisfy the strict convexity, smoothness
and superlinearity hypotheses of [@gentil Theorem 2.1], and suppose $C$
is positively $q$-homogeneous, $q>1$. Write $p=q/(q-1)$,
$L=\int e^{-C}$, and $C^*$ for the convex conjugate. Corollary 3.7 of
[@gentil] proves
$$\operatorname{Ent}_{dx}(e^g)\le\frac np\int e^g\log\left(\frac{p\int C^*(-\nabla g)e^g}{ne^{p-1}L^{p/n}\int e^g}\right),$$
where the logarithm is a scalar. Remark 3.9 asks whether
$g(x)=-bC(x-a)$, $b>0$, are the only extremizers (up to the arbitrary
additive constant inherent in this inequality). The question first
appeared in the 2007 preprint.

::: theorem
**Theorem 1**. *For every smooth $g$ with $0<\int e^g<\infty$, finite
entropy and finite energy, equality holds precisely for
$$g(x)=c-bC(x-a),\qquad a\in\mathbb R^n,\quad b>0,\quad c\in\mathbb R.$$*
:::

# Proof

Normalize $u=e^g/\int e^g$ and $\rho=e^{-C}/L$. Set $H=\int u\log u$,
$I=\int uC^*(-\nabla g)$. Strict convexity and positive homogeneity
imply $C$ and $C^*$ are comparable to $|x|^q$ and $|x|^p$, respectively:
use their positive continuous restrictions to the unit sphere.

In any orthonormal coordinate system, take the triangular increasing
transport $T$ from $u$ to $\rho$, constructed by successive conditional
quantiles. For almost every conditioning prefix the two conditional
densities are positive almost everywhere. Their cumulative functions are
strictly increasing and absolutely continuous, and the target inverse
cumulative function is locally absolutely continuous because its
derivative is positive almost everywhere before inversion. The
composition is locally absolutely continuous: both monotone absolutely
continuous functions preserve null sets on compact subintervals. The
conditional density identities give
$$u(x)=\rho(T(x))\prod_{i=1}^n a_i(x),\qquad a_i=\partial_iT_i>0\quad\text{a.e.}$$
Here the conditionals are understood only for almost every prefix. In
particular, $\mathbb E_u|T|^q=\mathbb E_\rho|Y|^q<\infty$ and
$\mathbb E_u|\nabla g|^p<\infty$. Applying one-dimensional integration
by parts to each coordinate with compactly supported cutoffs increasing
to one gives $$\mathbb E_u\sum_i a_i=-\mathbb E_u\nabla g\cdot T.$$
Indeed the left integrands are nonnegative, the right product is
integrable by Hölder, and the gradient-cutoff error is bounded by
$O(\mathbb E_u|T|/R)$ for a cutoff at radius $R$.

For every $\lambda>0$, the scalar inequality
$\log(\lambda a_i)\le\lambda a_i-1$ and Fenchel's inequality yield
$$\begin{aligned}
 H&=-\log L-\mathbb E_u C(T)+\mathbb E_u\sum_i\log a_i\\
 &\le-n\log(\lambda e)-\log L+
 \mathbb E_u[-C(T)-\lambda\nabla g\cdot T]\\
 &\le-n\log(\lambda e)-\log L+\lambda^p I .
\end{aligned}$$ All terms are well defined: the positive parts of
$\log a_i$ are bounded by $a_i$ and their sum is integrable by the
density identity and the assumed finite entropy. Finite energy gives
$I>0$, since zero energy would make the smooth positive density
constant. Minimizing in $\lambda$ gives
$$\lambda^p=\frac{n}{pI},\qquad H\le\frac np\log\left(\frac{pI}{ne^{p-1}L^{p/n}}\right).$$
This is Gentil's inequality after removing the normalization.

Suppose equality holds. At the optimal $\lambda$, both nonnegative
integrated deficits vanish. In particular $a_i=\lambda^{-1}$ almost
everywhere for each $i$. In any orthonormal coordinate system whose
first vector is a prescribed unit vector $e$, the first transport
component is a one-dimensional marginal quantile $T_e$. It is locally
absolutely continuous and has derivative $\lambda^{-1}$ almost
everywhere with respect to Lebesgue measure (the marginal density is
positive almost everywhere). Thus, for random vectors $X\sim u$ and
$Y\sim\rho$, $$e\cdot X/\lambda+d_e\ \stackrel{d}{=}\ e\cdot Y.$$ The
coordinate directions first show that $X$ has a finite first moment.
Consequently $d_e=e\cdot(\mathbb E Y-\mathbb E X/\lambda)$ for every
$e$. By the Cramér--Wold theorem the vectors themselves satisfy
$$X/\lambda+\mathbb E Y-\mathbb E X/\lambda\ \stackrel{d}{=}\ Y.$$
Writing $a=\mathbb E X-\lambda\mathbb E Y$ gives
$u(x)=\lambda^{-n}\rho((x-a)/\lambda)$, that is,
$g(x)=c-\lambda^{-q}C(x-a)$.

Conversely for this density the map $T=(x-a)/\lambda$ attains both the
logarithm and Fenchel equalities. Homogeneity gives
$C^*(\nabla C)=(q-1)C$ and $\mathbb E_\rho C(Y)=n/q$ by scaling the
partition integral. Hence $I=n/(p\lambda^p)$ and $\lambda$ is the
minimizing scale. This proves the converse. $\square$

# Related work

Agueh, Ghoussoub and Kang [@agueh Corollary 3.2] established the
inequality by mass transport and identified the displayed extremizers.
Gentil explicitly distinguishes sufficiency from uniqueness. The
triangular transport argument here uses the classical
change-of-variables and equality machinery; see [@santambrogio Section
2.5] for related equality arguments. The use of all rotated triangular
maps determines the full equality law without requiring symmetry of the
cost. We make no priority claim for special isotropic costs or for the
inequality itself.
