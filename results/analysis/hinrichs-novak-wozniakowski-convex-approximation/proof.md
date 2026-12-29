# Bounded convex approximation escapes the curse of dimensionality (2010)

Alexey Kravatskiy

## The problem
Let $\mu$ be the uniform probability measure on $[0,1]^d$, and write
$$
\begin{aligned}
F_d^{\mathrm{con}}&=\{f:[0,1]^d\to[0,1]:f\text{ is convex}\},\\
F_d^{\mathrm{mon}}&=\{f:[0,1]^d\to[0,1]:f\text{ is coordinatewise nondecreasing}\}.
\end{aligned}
$$
Hinrichs, Novak and Woźniakowski [Hinrichs–Novak–Woźniakowski (2011; arXiv version, p. 3)](https://arxiv.org/pdf/1011.3680v1#page=3) proved that deterministic approximation from point values suffers from the curse of dimensionality in $L^p$, $1\le p\le\infty$, for both classes. They asked whether the curse persists for deterministic algorithms using arbitrary linear functionals and for randomized approximation from point evaluations. The December 2010 author manuscript uses the same setting. An approximation may be an arbitrary $L^p$ function; it is not required to belong to the input class.

Information complexity is the number of input queries required to guarantee error at most $\varepsilon$. For randomized algorithms, we use the worst-case root-mean-square norm error
$$
\sup_{f\in F_d}\left(\mathbb E\|f-A(f)\|_p^2\right)^{1/2};
$$
the lower bounds below also hold for the worst-case expected norm error. The curse refers to exponential growth in $d$ at some fixed positive $\varepsilon$.

**Theorem.** Fix $0<\varepsilon<1/2$. For every fixed $1\le p<\infty$, deterministic arbitrary-linear and randomized point-information approximation of $F_d^{\mathrm{con}}$ have information complexity polynomial in $d$, with exponent depending on $p,\varepsilon$. For $F_d^{\mathrm{mon}}$ the complexity in both models is at most $\exp(O_{p,\varepsilon}(\sqrt d\log(2d)))$.

In $L^\infty$, fewer than $2^d$ queries for $F_d^{\mathrm{con}}$, or fewer than $\binom{d}{\lfloor d/2\rfloor}$ queries for $F_d^{\mathrm{mon}}$, incur worst-case error at least $1/2$ in either model, even with adaptive queries. If randomization is also allowed for arbitrary measurable linear information, an absolute positive error lower bound still holds with at most half these numbers of queries.

The earlier work of Kunsch [Kunsch (2017)](https://arxiv.org/abs/1704.08213v1); [Kunsch (2019)](https://doi.org/10.1016/j.jat.2019.01.003) establishes the finite-$p$ monotone noncurse, initially in $L^1$. The new ingredient for the convex class is the dimension-free estimate proved below. The theorem does not assert joint polynomial tractability in $d$ and $\varepsilon^{-1}$.

## Coordinate influence
All norms and integrals in this section use $\mu$. Boundary discontinuities of bounded convex functions do not affect these integrals. Convex functions are continuous in the interior, and bounded coordinatewise monotone functions are Lebesgue measurable: lower and upper grid-step approximants on a grid of mesh $1/m$ bound the function and differ in $L^1$ by at most $d/m$, by telescoping over coordinates. Thus the functions represent well-defined $L^p$ elements.

Let $E_i$ be the orthogonal projection in $L^2(\mu)$ that averages over coordinate $i$. For $S\subseteq\{1,\ldots,d\}$ put
$$
f_S=\left(\prod_{i\in S}(I-E_i)\right)
     \left(\prod_{i\notin S}E_i\right)f .
$$
These commuting projections give a finite orthogonal expansion $f=\sum_S f_S$. If $X$ is uniform on the cube and $X^{(i)}$ is obtained by independently resampling its $i$th coordinate, define
$$
\begin{aligned}
T(f)&=\sum_{i=1}^d\|f-E_if\|_2^2\\
&=\frac12\sum_{i=1}^d\mathbb E|f(X)-f(X^{(i)})|^2
=\sum_S |S|\|f_S\|_2^2 .
\end{aligned}
\tag{1}
$$
The second equality is the conditional-variance identity, and the third follows from orthogonality.

### The convex class
At almost every interior point $x$, a convex function $f$ is differentiable. Choose the vertex $v$ with $v_i=1$ if $\partial_i f(x)\ge0$ and $v_i=0$ otherwise. The supporting-plane inequality, also valid at $v$ by restricting to the segment $[x,v]$, gives
$$
\begin{aligned}
1-f(x)&\ge f(v)-f(x)\ge \nabla f(x)\cdot(v-x)\\
&=\sum_i\big((1-x_i)(\partial_i f(x))_+
+x_i(-\partial_i f(x))_+\big).
\end{aligned}
$$
Consequently,
$$
\sum_i x_i(1-x_i)|\partial_i f(x)|\le 1-f(x)\le 1 .
\tag{2}
$$
For a bounded convex univariate section $u:[0,1]\to[0,1]$, local absolute continuity on $(0,1)$ yields
$$
\begin{aligned}
\int_0^1\int_0^1|u(t)-u(s)|\,ds\,dt
&\le 2\int_{0<s<t<1}\int_s^t|u'(r)|\,dr\,ds\,dt\\
&=2\int_0^1r(1-r)|u'(r)|\,dr .
\end{aligned}
\tag{3}
$$
Since $|f(X)-f(X^{(i)})|^2\le |f(X)-f(X^{(i)})|$, applying (3) conditionally in each coordinate and using (2) gives
$$
T(f)\le\int_{[0,1]^d}\sum_i x_i(1-x_i)
|\partial_i f(x)|\,d\mu(x)\le1 .
\tag{4}
$$
Tonelli's theorem justifies the integration of these nonnegative quantities. In particular, (4) requires no uniform bound on the unweighted gradient.

### The monotone class
For a bounded nondecreasing $u:[0,1]\to[0,1]$ and independent uniform $U,V$,
$$
\mathbb E|u(U)-u(V)|=2\int_0^1(2t-1)u(t)\,dt
=4\,\operatorname{Cov}(u(U),U).
$$
Use this identity conditional on the other coordinates and sum. Equation (1), together with Cauchy–Schwarz, gives
$$
\begin{aligned}
T(f)&\le2\operatorname{Cov}\left(f(X),\sum_i X_i\right)\\
&\le2\sqrt{\tfrac14\cdot\tfrac d{12}}=\sqrt{d/12}.
\end{aligned}
\tag{5}
$$
This companion estimate also requires no smoothness.

## Approximation from a finite tensor basis
Let $P_i$ average the function over the bin containing coordinate $i$ in a fixed partition of $[0,1]$, holding the other coordinates fixed. These commuting orthogonal projections commute with the $E_j$ and satisfy $P_iE_i=E_iP_i=E_i$; equal bin lengths are not needed.

For finite $p$, set $\eta=\varepsilon^{\max(2,p)}$. For convex inputs use a geometrically graded partition. Put $\delta=\eta/(16d)$ and $h=\eta/8$. Keep the two endpoint bins $[0,\delta]$ and $[1-\delta,1]$. Starting at $a=\delta$, let each left-half interior bin end at $\min\{(1+h)a,1/2\}$, and reflect these bins about $1/2$. The total number of bins is
$
 m=2+2\left\lceil\frac{\log(1/(2\delta))}{\log(1+h)}\right\rceil
 =O\bigl(\eta^{-1}\log(d/\eta)\bigr).
$
Bin boundaries have measure zero. For a section $u:[0,1]\to[0,1]$ of a bounded convex function and an interior bin $I=[a,b]$ of length $\ell=b-a$, let $\bar u_I$ be its mean. Since $|u-\bar u_I|\leq1$, Jensen's inequality, local absolute continuity, and Tonelli's theorem give
$
\begin{aligned}
 \int_I|u-\bar u_I|^2
 &\leq \frac1\ell\int_I\int_I|u(s)-u(t)|\,ds\,dt\\
 &\leq \int_a^b\frac{2(r-a)(b-r)}{\ell}|u'(r)|\,dr .
\end{aligned}
$
The coefficient is bounded by $\ell/2$. For a left-half bin, $\ell\leq ha$ and $r(1-r)\geq a/2$, so it is bounded by $hr(1-r)$. Reflection gives the same estimate in the right half. Each endpoint bin contributes at most $\delta$ directly from the range constraint; no regularity at the endpoints is required. Integrating over the remaining coordinates, then summing and using (2), we obtain
$
 \sum_i\|f-P_if\|_2^2
 \leq 2d\delta+h\int\sum_i x_i(1-x_i)|\partial_i f(x)|\,d\mu(x)
 \leq 2d\delta+h=\eta/4 .
 \tag{6}
$
For monotone inputs retain $m=\lceil 8d/\eta\rceil$ equal bins. Each monotone section has variation at most $1$; the squared averaging error is bounded by the $L^1$ error, which is at most $m^{-1}$ times the sum of its bin oscillations, hence at most $1/m$. In particular the sum of the coordinate errors is at most $2d/m\leq\eta/4$.

Put $P=\prod_iP_i$, and let $Q_k$ be the orthogonal projection onto the components $f_S$ with $|S|\le k$. Then
$
 \|f-Pf\|_2^2\leq\sum_i\|f-P_if\|_2^2\leq\eta/4,
 \qquad \|f-Q_kf\|_2^2\leq T(f)/(k+1).
$
The second error vanishes for $k=d$. Set $B_d=1$ for convex inputs or $B_d=\sqrt{d/12}$ for monotone inputs, and choose $k=\min\{d,\lceil4B_d/\eta\rceil\}$. The projections $P,Q_k$ commute, so
$
 \|f-PQ_kf\|_2^2\leq\eta/4+T(f)/(k+1)\leq\eta/2,
 \tag{7}
$
with the second term omitted for $k=d$. Indeed, $(I-P)f$ and $P(I-Q_k)f$ are orthogonal.

In one coordinate, the grid-step space is spanned by the constant function $1$ and an orthonormal family of $m-1$ bounded zero-mean functions. Tensor products with at most $k$ nonconstant factors form an orthonormal basis $\{\phi_j\}_{j=1}^N$ of the range of $PQ_k$, where
$$
N=\sum_{j=0}^k\binom dj(m-1)^j .
\tag{8}
$$
This low-active-coordinate approximation is the same general mechanism as the Haar approximation used by Kunsch for monotone inputs [Kunsch (2019)](https://doi.org/10.1016/j.jat.2019.01.003). Equation (4) supplies the bound specific to bounded convex inputs.

### Deterministic arbitrary-linear information
Query the $N$ linear functionals
$$
c_j(f)=\int f(x)\phi_j(x)\,d\mu(x)
$$
and form $g=\sum_j c_j(f)\phi_j=PQ_kf$. These functionals are bounded on $L^p$, because the basis functions are bounded. Apply the clipping map $\chi(t)=\min(1,\max(0,t))$ pointwise. It cannot increase the error from $f\in[0,1]$. For $p\le2$ the $L^p$ norm is bounded by the $L^2$ norm. For $p>2$ the pointwise clipped error is at most $1$, so its $p$th power is bounded by its square. In both cases $\|f-\chi(g)\|_p\le\varepsilon$.

For convex inputs $m=O_{p,\varepsilon}(\log(2d))$ and $k=\min\{d,\lceil4/\eta\rceil\}$; thus $N\leq(k+1)(dm)^k=O_{p,\varepsilon}((d\log(2d))^k)$. One may use the smaller of this graded partition and the uniform partition with $\lceil 8d/\eta\rceil$ bins, for which the bounded convex section variation is at most $2$. For monotone inputs $m=O_{p,\varepsilon}(d)$ and $k=O_{p,\varepsilon}(\sqrt d)$, so the bound remains $\exp(O_{p,\varepsilon}(\sqrt d\log(2d)))$.

### Randomized point information
Take $n=\lceil 2N/\eta\rceil$ independent uniform points $X_1,\ldots,X_n$. Using the same $n$ point evaluations for every coefficient, set
$$
\widehat c_j=\frac1n\sum_{t=1}^n f(X_t)\phi_j(X_t),\qquad
g=\sum_j\widehat c_j\phi_j.
$$
The coefficients are unbiased, and $\operatorname{Var}(\widehat c_j)\le1/n$ since $|f|\le1$ and $\|\phi_j\|_2=1$. Orthogonality gives
$$
\mathbb E\|g-PQ_kf\|_2^2
=\sum_j\operatorname{Var}(\widehat c_j)\le N/n.
$$
The fixed projection error is orthogonal to $g-PQ_kf$ for every realization. After clipping,
$$
\mathbb E\|f-\chi(g)\|_2^2\le\eta/2+N/n\le\eta.
$$
For $p\le2$ this bounds the expected squared $L^p$ norm by $\varepsilon^2$. For $p>2$, bounded pointwise error and Jensen's inequality give
$$
\mathbb E\|f-\chi(g)\|_p^2
\le\mathbb E(\|f-\chi(g)\|_2^2)^{2/p}
\le\eta^{2/p}=\varepsilon^2 .
$$
The estimate is uniform over the input class. Thus the sample count has the same dimension dependence as (8), and the root-mean-square error is at most $\varepsilon$.

## The supremum norm
We embed a large coefficient cube into each input class, preserving the supremum distance.

For the convex class, at each vertex $v\in\{0,1\}^d$ define
$$
h_v(x)=(1-2\|x-v\|_1)_+ .
$$
On the cube $\|x-v\|_1$ is affine, so $h_v$ is convex. The strictly positive sets of distinct $h_v$ are disjoint, and each $h_v$ has essential supremum $1$. Hence for $c\in[0,1]^M$, $M=2^d$,
$$
f_c=\sum_v c_vh_v\in F_d^{\mathrm{con}},\qquad
\|f_c-f_{c'}\|_\infty=\|c-c'\|_\infty .
\tag{9}
$$
For the monotone class, write $S(x)=\{i:x_i\ge1/2\}$, $k_0=\lfloor d/2\rfloor$, and choose $c_A\in[0,1]$ for all $k_0$-subsets $A$. Define $f_c(x)$ to be $0$ for $|S(x)|<k_0$, $c_{S(x)}$ for $|S(x)|=k_0$, and $1$ otherwise. Coordinatewise increase enlarges $S(x)$; comparable sets of equal cardinality coincide. Thus the function is monotone. Each middle-layer cell has positive measure, giving the same isometry (9) with $M=\binom d{k_0}\ge 2^d/(d+1)$.

For an adaptive deterministic linear-information algorithm with $n<M$, consider its transcript at $c_0=(1/2,\ldots,1/2)$. Restricted to either coefficient cube, the queried functionals are affine in $c$. Their linear parts along this transcript have a nonzero common kernel vector $w$, normalized to $\|w\|_\infty=1$. The parameters $c_0\pm w/2$ belong to the cube and, inductively, yield identical transcripts. Their functions have distance $1$, so at least one error is $\ge1/2$.

For a randomized point-information algorithm, choose the $M$ coefficients as independent fair bits and fix the internal random seed. A point query reveals at most one bit, since it is in at most one positive hinge support or middle-layer cell. Given any transcript, the still-hidden bits therefore remain independent and fair, by induction over adaptive queries. If $n<M$, pair the compatible completions of the coefficients by flipping a hidden bit. Both inputs in each pair receive the same approximation and have distance $1$. The mean error of the pair is at least $1/2$, and the mean squared error is at least $1/4$. Average over transcript, inputs, and random seed. The worst-case mean and root-mean-square errors are both at least $1/2$.

For completeness, the broader interpretation of randomized arbitrary-linear information follows from Kunsch's Bernstein-number theorem [Kunsch (2017)](https://arxiv.org/abs/1704.08213v1). The identity on real $\ell_\infty^M$ has randomized worst-case mean error greater than $b_{2n}/30=1/30$ when $1\le2n\le M$. Simulate any proposed algorithm for the functions $f_c$ with $c=(1+y)/2$, $\|y\|_\infty\le1$, using linear functionals in $y$, adding known constants for the affine part. The recovered coefficient vector can be estimated from the output $g$ by applying a linear coordinate recovery map to $g-f_{c_0}$ and multiplying by $2$. In the convex case, the recovery map for coordinate $v$ averages over $\{h_v\ge1/2\}$, divided by the conditional average of $h_v$ there; its norm is at most $2$. In the monotone case average over the relevant middle-layer cell, with norm $1$. Thus the resulting $\ell_\infty$ error for $y$ is at most $4\|g-f_c\|_\infty$. The mean error on the function class is greater than $1/120$ when $1\le n\le M/2$. The zero-query case follows from two opposite coefficients. This proves the curse also for the broader randomized-linear model.

## Relation to earlier work
The monotone randomized $L^1$ noncurse is due to Kunsch [Kunsch (2017)](https://arxiv.org/abs/1704.08213v1); [Kunsch (2019)](https://doi.org/10.1016/j.jat.2019.01.003); clipping extends it to every fixed finite $p$, and querying the coefficient integrals yields deterministic arbitrary-linear information bounds. We included a direct proof to emphasize the difference from the convex class.

Ferreira Pinto Jr., Marcussen, Mossel and Nadimpalli [Ferreira Pinto Jr. et al. (2026)](https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2026.62) study approximation and proper agnostic learning for convex functions under a fixed Lipschitz bound, on Gaussian space with a stated extension to the uniform cube. Their low-degree approximation gives a polynomial sample count in dimension at fixed Lipschitz constant and error. The bounded convex input class considered here need not have a dimension-independent Lipschitz constant (or any finite global Lipschitz constant). Their results on convexity testing address a different task, as do the earlier bounds of Berman, Raskhodnikova and Yaroslavtsev [Berman–Raskhodnikova–Yaroslavtsev (2014)](https://doi.org/10.1145/2591796.2591887) for testing bounded functions. Earlier quadrature bounds for multivariate convex functions, such as those of Katscher, Novak and Petras [Katscher–Novak–Petras (1996)](https://doi.org/10.1006/jcom.1996.0003), concern scalar integration rather than reconstruction of the entire function.

The contribution here is the dimension-free bound (4), and its use to settle the bounded convex approximation problem for every finite $p$ in both stated information models, together with the supremum-norm distinction. In particular the deterministic point-information lower bound of [Hinrichs–Novak–Woźniakowski (2011; arXiv version, p. 3)](https://arxiv.org/pdf/1011.3680v1#page=3) is not contradicted.

## AI Usage
OpenAI Dot developed the weighted coordinate-influence argument, its approximation consequences and the supremum-norm lower bounds, and prepared this note. A subsequent OpenAI Dot research pass developed the graded partition refinement of the convex upper bound.

## AI Reviewers
An independent OpenAI Dot mathematical reviewer checked the original question, the weighted variation estimate, tensor projection and coefficient estimates, adaptive lower bounds, and the relation to earlier approximation and learning results. A separate independent OpenAI Dot reviewer verified the graded partition, its coordinate projection error, and the unchanged coefficient-estimation guarantees.
