# Bias of the Gamma test and the effect of positivity constraints (2007)

Alexey Kravatskiy

Research led by OpenAI Dot.

The ordinary least-squares Gamma-test estimator of residual variance has bias $O(M^{-3/d})$ for independent observations in dimension $d$, under a positive Lipschitz design density on a compact convex body, a regression function with Lipschitz gradient, and independent centered noise with finite variance. This holds for every fixed number $k\ge2$ of nearest-neighbor ranks and establishes the bias order conjectured by Liitiäinen, Corona and Lendasse in 2007 for the standard unconstrained estimator. The proof controls inverse moments of the random regression denominator as well as mean cancellation and fluctuations of the distance and response statistics. Imposing nonnegative intercept and slope instead changes the bias to $-\Theta(M^{-1/2})$ in a smooth one-dimensional linear Gaussian model with $k=2$. Strict positivity of both coefficients may even preclude attainment of the minimum.

## Original sources
- [Liitiäinen, Corona and Lendasse (2007), Nearest Neighbor Distributions and Noise Variance Estimation, Eq. (19), Conjecture 3.1, p. 71](https://research.cs.aalto.fi/aml/Publications/Publication73.pdf#page=5).
- [Liitiäinen, Lendasse and Corona (2007), Non-parametric Residual Variance Estimation in Supervised Learning, §5](https://research.cs.aalto.fi/aml/Publications/Publication76.pdf#page=7).
- [Liitiäinen, Verleysen, Corona and Lendasse (2009), Residual variance estimation in machine learning, §4.2](https://perso.uclouvain.be/michel.verleysen/papers/neurocomputing09el.pdf#page=4).

## 2. Result

Let $K\subset\mathbb R^d$, $d\ge1$, be compact and convex with nonempty interior. The iid design points $X_1,\dots,X_M$ have a density $p$ supported on $K$, Lipschitz on $K$, with $0<p_{\min}\le p(x)\le p_{\max}<\infty$ there. Let $f$ be continuously differentiable on a neighborhood of $K$ with Lipschitz gradient on $K$. The observed response is


$$
Y_i=f(X_i)+\varepsilon_i,
$$


where the noise variables are iid, independent of all design points, of mean zero and finite variance $\sigma^2$. Fix any integer $k\ge2$ independent of $M$, and take $M>k$. Let $N_i(j)$ be the index of the $j$-th nearest other point to $X_i$, using Euclidean distance. Ties occur with probability zero. For $j=1,\ldots,k$ define


$$
\delta_j=M^{-1}\sum_{i=1}^M\|X_i-X_{N_i(j)}\|^2,\qquad
 \gamma_j=(2M)^{-1}\sum_{i=1}^M(Y_i-Y_{N_i(j)})^2.
$$


Let $\widehat a$ be the intercept in ordinary least squares, minimizing $\sum_{j=1}^k(\gamma_j-a-b\delta_j)^2$ over $a,b\in\mathbb R$. For all sufficiently large $M$, the expectation is finite and


$$
|\mathbb E\widehat a-\sigma^2|\le C M^{-3/d}, \tag{T}
$$


where $C$ may depend on the displayed regularity parameters, $K,d,f,k$. This is the conjectured bias order for the standard estimator, in every dimension and all fixed $k\ge2$; the hypotheses include both source experiments. This is a bias theorem, not an $M^{-3/d}$ rate for random error, standard deviation, or MSE. The conjecture does not specify the sufficient regularity assumptions, so we state concrete broad assumptions matching the later consistency scope (with the additional natural Lipschitz gradient). No claim for arbitrary nonsmooth densities, non-iid design, increasing $k$, or heteroscedasticity.

If instead $a,b\ge0$ are imposed, the analogous bias bound fails in the one-dimensional model $X_i$ uniform on $[0,1]$, $f(x)=x$, iid independent centered Gaussian noise of variance $\sigma^2>0$, and $k=2$. In fact


$$
\mathbb E\widehat a_+-\sigma^2=-\Theta(M^{-1/2}). \tag{T+}
$$


Here $\widehat a_+$ is the intercept in the uniquely defined closed-quadrant constrained fit and $\Theta$ denotes two positive constant bounds for sufficiently large $M$. If the inequalities $a,b>0$ are interpreted literally, the minimization does not even have a solution with positive probability. The nonconstant smooth regression and the strictly positive noise variance remove degenerate interpretations of the correction.

## 3. Geometric and moment preliminaries

Write $r_{ij}=\|X_i-X_{N_i(j)}\|$ and $v_d$ for the volume of the Euclidean unit ball. Constants below can change at each occurrence.

The compact convex body contains a closed ball of radius $r_0>0$ centered at some $x_0$ and has finite diameter $L>0$. There is $c>0$ such that, writing


$$
F_x(r)=\int_{K\cap B(x,r)}p(y)\,dy,
$$


we have $c r^d\le F_x(r)\le C r^d$ for $x\in K$ and $0<r\le L$. Indeed the image of the inscribed ball by the homothety of ratio $r/L$ centered at $x$ is contained in $K\cap\overline B(x,r)$ by convexity, and the lower density bound gives the lower inequality (sphere boundaries have zero volume). Also the Lebesgue measure of the boundary strip of thickness $r$ is at most $Cr$ for all $r\le L$. For $r<r_0$, the homothetic copy $(1-r/r_0)K+(r/r_0)x_0$ lies at distance at least $r$ from $K^c$, by convexity and the inscribed ball, so the claimed estimate follows from the volume difference and the binomial bound. For larger $r$ enlarge the constant. The same strip estimate holds in design probability by bounded density.

Conditional on $X_i=x$, the other $M-1$ points are independent. Thus the tail of the fixed $j$-th nearest-neighbor distance is bounded uniformly in $x$ by


$$
\Pr(r_{ij}>r\mid X_i=x)
=\sum_{\ell=0}^{j-1}{M-1\choose\ell}F_x(r)^\ell(1-F_x(r))^{M-1-\ell}
\le C_j e^{-c M r^d},\quad 0\le r\le L, \tag{1}
$$


for sufficiently large $M$ with fixed $j$; absorb the bounded-degree polynomial in $M F_x(r)$ into the exponential using $1-z\le e^{-z}$. Consequently $ \mathbb E[r_{ij}^q\mid X_i=x]\le C_{q,j}M^{-q/d}$ for every fixed $q>0$, by integrating the tail, uniformly in $x$.

Writing $b(x)=\operatorname{dist}(x,K^c)$, we will use the stronger averaged bound


$$
\mathbb E[r_{ij}^2\mathbf1_{\{r_{ij}\ge b(X_i)\}}]
 =O(M^{-3/d}). \tag{2}
$$


To see this, condition on $x$ and use
$ \mathbb E[r_{ij}^2\mathbf1_{r_{ij}\ge a}\mid x]\le a^2\Pr(r_{ij}\ge a\mid x)+\int_a^L 2t\Pr(r_{ij}\ge t\mid x)dt$.
The second term integrates to at most $C\int_0^L t^2 e^{-cMt^d}\,dt=O(M^{-3/d})$ by the boundary strip estimate. For the first term use shells $b(x)\in[\ell M^{-1/d},(\ell+1)M^{-1/d})$, $\ell=0,1,\dots$. Their masses are at most $C(\ell+1)M^{-1/d}$; on the shell the integrand is at most $C(\ell+1)^2 M^{-2/d}e^{-c\ell^d}$. Summing the convergent series gives the bound.

For fixed $j$ and conditional on $X_i=x$, $U=F_x(r_{ij})$ is the $j$-th order statistic of $M-1$ independent uniforms and has beta $(j,M-j)$ law. This follows by the probability integral transform because the distances have continuous distributions; on the convex support with positive density the distance CDF is also strictly increasing until its finite endpoint. Thus


$$
\mathbb E[U^{2/d}\mid X_i=x]
 =\frac{\Gamma(j+2/d)\Gamma(M)}{\Gamma(j)\Gamma(M+2/d)}.
\tag{3}
$$


For $r<b(x)$, Lipschitz $p$ implies $F_x(r)=v_d p(x)r^d+O(r^{d+1})$ uniformly. Both $F_x(r)/r^d$ and $v_dp(x)$ are bounded above and away from zero, so applying the mean value theorem to $z^{2/d}$ on this compact positive interval gives


$$
|r^2-(F_x(r)/(v_dp(x)))^{2/d}|\le Cr^3\quad(r<b(x)).
$$


For $r\ge b(x)$ the same difference is bounded by $Cr^2$ using the volume and density bounds. Therefore for every bounded measurable $h$ on $K$,


$$
\mathbb E[h(X_i)r_{ij}^2]
 = c_{M,j}\int_K h(x)p(x)^{1-2/d}\,dx+O(\|h\|_\infty M^{-3/d}),\qquad
 c_{M,j}:=v_d^{-2/d}\frac{\Gamma(j+2/d)\Gamma(M)}{\Gamma(j)\Gamma(M+2/d)}.
\tag{4}
$$


This derivation uses (1)–(3); neither a density expansion beyond first order nor a smooth boundary is necessary. It is also compatible with the earlier nearest-neighbor moment asymptotic and boundary correction literature, which we credit below.

## 4. Mean cancellation for the rows of the Gamma fit

Put $g_j=(2M)^{-1}\sum_i(f(X_i)-f(X_{N_i(j)}))^2$, the signal part of the response statistic. Independence, zero means and common noise variance imply


$$
\mathbb E[\gamma_j\mid X_1,\ldots,X_M]=\sigma^2+g_j. \tag{5}
$$


This is an exact conditional identity. By the Lipschitz gradient, for $x,x+ru\in K$, $\|u\|=1$, the difference $f(x+ru)-f(x)=r\nabla f(x)\cdot u+O(r^2)$; its square differs from $r^2(\nabla f(x)\cdot u)^2$ by at most $Cr^3$ (use bounded gradient and diameter).

We need the averaged orientation term. Conditional on $X_i=x$ and a distance $r<b(x)$, the direction of the $j$-th nearest neighbor has density proportional to $p(x+ru)$ on the unit sphere: the joint density of the selected point is the product $p(y)$ times a factor depending only on $\|y-x\|$, obtained by choosing exactly $j-1$ of the remaining points in the smaller ball. Polar coordinates give the asserted conditional direction law, also for $d=1$ with the two equally weighted sphere points. Since $p$ is Lipschitz and uniformly positive, its normalized angular density relative to uniform sphere measure is $1+O(r)$ uniformly. The uniform sphere second moment is $I_d/d$ by orthogonal invariance and unit trace. Consequently the conditional directional square has expectation $\|\nabla f(x)\|^2/d+O(r)$. On the boundary event $r\ge b(x)$, both this direction term and the uniform-direction replacement are bounded, so the error after multiplication by $r^2$ is $O(r^2)$. By (1), (2) and (4),


$$
\begin{split}
 \mathbb E\delta_j&=c_{M,j} A+O(M^{-3/d}),\\
 \mathbb E g_j&=c_{M,j} B+O(M^{-3/d}),\\
 A&=\int_K p^{1-2/d}\,dx>0,\quad
 B=(2d)^{-1}\int_K\|\nabla f\|^2p^{1-2/d}\,dx.
 \end{split} \tag{6}
$$


In particular the common slope $\beta=B/A$ is independent of neighbor rank $j$. It is permitted to vanish, e.g. for constant $f$.

Define the scaled random vectors $D=(D_j)_{j=1}^k$, $G=(G_j)_{j=1}^k$ by $D_j=M^{2/d}\delta_j$, $G_j=M^{2/d}g_j$, and $E=G-\beta D$. Then (6) gives $\|\mathbb E E\|=O(M^{-1/d})$. Also $\mathbb E D_j$ converges to the strictly increasing sequence $A v_d^{-2/d}\Gamma(j+2/d)/\Gamma(j)$, by the standard gamma-ratio expansion. Strict increase follows since the ratio at $j+1$ divided by that at $j$ is $(j+2/d)/j>1$. This is the cancellation of the order $M^{-2/d}$ bias after regression, but by itself it is not a proof about the fitted intercept: the regression weights are random and may be large.

## 5. Fluctuations of the scaled rows

The Euclidean $j$-nearest-neighbor graph has deterministically bounded reverse degree for fixed $j,d$: any sample point $z$ can be among the first $j$ neighbors of at most $C_d j$ other points. For a proof, partition directions around $z$ into finitely many cones with pairwise angle strictly less than $\pi/3$ inside each cone (choose a finite cover of the unit sphere by small caps and partition by first containing cap). If more than $j$ points whose first $j$ neighbors include $z$ occur in a single cone, take the furthest of $j+1$ of them from $z$. Each of the $j$ closer points is strictly nearer to this point than $z$, by the cosine rule, a contradiction. This is the classical geometric bound used already in nearest-neighbor statistics.

Let $S_j$ be either $\delta_j$ or $g_j$. Write $S_j=M^{-1}H_j$, where $H_j$ sums the appropriate terms over starting vertices. Temporarily remove one observation $X_a$ and use the same sum functional on the remaining sample, without the $M^{-1}$ normalization. Removal deletes the term for $a$, and changes the $j$-th neighbor only for those starting vertices for which $a$ was among the first $j$ neighbors. For these vertices the new $j$-th neighbor is the old $(j+1)$-st, and there are at most $C_d j$ such vertices. A summand for either statistic is bounded by a constant times the squared distance involved, because $f$ is Lipschitz on the convex body. The square of the change in $H_j$ is therefore at most


$$
C\left(r_{aj}^4+\sum_{i\ne a}\mathbf1_{\{a\in \mathcal{N}_i(j)\}} r_{i,j+1}^4\right), \tag{7}
$$


where $\mathcal{N}_i(j)$ is the set of indices of the first $j$ neighbors. Here Cauchy–Schwarz uses the uniform bound on the number of affected terms. Under iid labels, for fixed $i$, the expectations $\mathbb E[\mathbf1_{\{a\in\mathcal{N}_i(j)\}}r_{i,j+1}^4]$ are identical over $a\ne i$; summing over $a$ gives $j\mathbb E r_{i,j+1}^4$. Thus the expectation of the right side in (7) for a fixed $a$ is $O(M^{-4/d})$ by (1).

Replace $X_a$ by an independent copy. The change is bounded in squared mean by twice the sum of the two removal changes (both full samples have the same law), so $\mathbb E|S_j-S_j^{(a)}|^2=O(M^{-2-4/d})$. The Efron–Stein inequality gives $\operatorname{Var}S_j=O(M^{-1-4/d})$. We have proved


$$
\mathbb E\Vert D-\mathbb E D\Vert^2
 +\mathbb E\Vert E-\mathbb E E\Vert^2=O(M^{-1}). \tag{8}
$$



## 6. The denominator of the random regression has controlled inverse moments

Let $J=D_2-D_1>0$ almost surely for $M\ge3$, as distances have no ties. Two estimates prevent bad conditioning from destroying the bias cancellation. First there are $c_0,c_1>0$ such that


$$
\Pr(J<c_0)\le e^{-c_1M} \quad\text{for all sufficiently large }M. \tag{9}
$$


Choose an interior cube in $K$ and at least $cM$ disjoint small cubes of side $\ell_M=c' M^{-1/d}$ within it. In each small cube choose three tiny fixed relative balls centered near three collinear locations: one at the center, one a distance $a\ell_M$ in the first coordinate direction, and one at $4a\ell_M$ from the center, with $a>0$ small enough that they remain near the center relative to the cube boundary. Choose their radii, say $a\ell_M/100$, so that if exactly one point lies in each ball and no other point lies in that cube, all three points have their first two neighbors within the triple. For the center point the first and second squared distances differ by at least $c\ell_M^2$. The first two points are mutual nearest neighbors, and neither is second-nearest to the other. This last property will also be useful in the constrained example.

For a Poisson point process on $K$ with intensity $M p(x)dx$, these events in the disjoint cubes are independent, and each occurs with probability bounded below by a fixed $\rho>0$ because the intensity masses of chosen tiny balls are bounded above and below by positive constants and the whole cube mass above by a constant. A Chernoff bound gives at least $cM$ successful cubes except with probability $e^{-c'M}$. Conditional on total number $M$, the points have the desired iid design distribution. Conditioning costs at most $1/\Pr(\operatorname{Poisson}(M)=M)=O(\sqrt M)$ by Stirling's formula, preserving an exponential bound. Each successful cube contributes at least $c\ell_M^2$ to $M(\delta_2-\delta_1)$, and every other starting point contributes nonnegatively. This proves (9).

We also need a bound at very small $J$. Fix any integer $h\ge1$. For all sufficiently large $M$ (depending on $h,d$), the collection of triples $\{i,N_i(1),N_i(2)\}$, $1\le i\le M$, contains $h$ pairwise disjoint triples. Indeed every vertex belongs to at most $1+2C_d$ triples by the reverse degree bound. Greedily selecting a triple removes at most $3(1+2C_d)$ triples, so at least a constant multiple of $M$ disjoint triples exist. If $J<u$, all the individual nonnegative squared-distance differences are less than $M^{1-2/d}u\le Mu$. For any three fixed distinct labels $a,b,c$, bounded support and density imply


$$
\Pr\left(\left|\|X_a-X_b\|^2-\|X_a-X_c\|^2\right|<z\right)
 \le C\sqrt z\quad(z>0).
$$


To verify this, condition on $X_a,X_b$, and integrate $X_c$ in a containing bounded rectangular box. Fix all except its first coordinate; the condition is that a squared real number lies in an interval of length $2z$. The union of at most two admissible real intervals has total length at most $C\sqrt z$, uniformly in the conditional positions and the other coordinates (if the interval meets zero use that endpoint; otherwise use the largest length for an interval adjacent to zero). The density is bounded. Disjoint predetermined triples are independent. Taking a union bound over at most $M^{3h}$ ordered selections of disjoint triples yields


$$
\Pr(J<u)\le C_h M^{(7/2)h}u^{h/2}. \tag{10}
$$


This holds even when the displayed bound is larger than one, and does not rely on treating randomly chosen nearest-neighbor triples as independent.

Equations (9)–(10) imply, for every fixed $q>0$, that for all large $M$


$$
\mathbb E[J^{-q}\mathbf1_{\{J<c_0\}}]\le e^{-c_q M}. \tag{11}
$$


Indeed use the tail identity


$$
\mathbb E[J^{-q}\mathbf1_{\{J<c_0\}}]
 \le c_0^{-q}\Pr(J<c_0)+q\int_0^{c_0}u^{-q-1}\Pr(J<u)\,du.
$$


Split the integral at $u_M=e^{-\alpha M}$ with $0<\alpha<c_1/(2q)$, use (9) above $u_M$, and (10) with any integer $h>2q$ below $u_M$. The resulting polynomial factors in $M$ are dominated by strictly decreasing exponentials. This proves (11), and in particular the needed finite inverse moments. No informal replacement of random ratios by ratios of their limits is used.

## 7. Expected fitted intercept

For $x\in\mathbb R^k$, write $\bar x=k^{-1}\sum_jx_j$, $\mathbf 1=(1,\ldots,1)$, $z=x-\bar x\mathbf1$, and for nonconstant $x$ define


$$
W(x)=k^{-1}\mathbf1-\bar x\,\frac{z}{\|z\|^2}.
$$


It satisfies $W(x)\cdot\mathbf1=1,\ W(x)\cdot x=0$. The fitted ordinary least squares intercept is $W(D)\cdot\gamma$, where $\gamma=(\gamma_j)$ and scaling the abscissae by a common nonzero factor leaves the intercept unchanged. We have $\|D-\bar D\mathbf1\|\ge J/\sqrt 2$ by the difference of the first two coordinates, and deterministically $\|D\|\le C M^{2/d}$. Thus the norm of the weight vector is bounded by $C(1+M^{2/d}/J)$; (11) gives exponential smallness of its moments on the bad event $J<c_0$. In particular (5) may be integrated after weighting: the conditional means of the nonnegative $\gamma_j$ are bounded by $\sigma^2+\sup_K f^2$ times a fixed constant, and $W(D)$ is integrable. We obtain the exact reduction


$$
\mathbb E\widehat a-\sigma^2
 =M^{-2/d}\mathbb E[W(D)\cdot G]
 =M^{-2/d}\mathbb E[W(D)\cdot E].\tag{12}
$$


The second equality uses the exact annihilation of $D$.

Let $D_0=\mathbb E D$, which is bounded with centered norm bounded away from zero by (6). Reduce $c_0$ if necessary while retaining (9), so that both $\|D_0-\bar D_0\mathbf1\|$ and the good-event centered norm of $D$ exceed a fixed $c_*>0$. The mapping $u\mapsto u/\|u\|^2$ is Lipschitz on $\|u\|\ge c_*$: in fact its difference norm at $u,v\ne0$ equals $\|u-v\|/(\|u\|\|v\|)$, by expanding the two squares. Decomposing the difference involving $\bar x z/\|z\|^2$ as


$$
(\bar D-\bar D_0)\frac{z}{\|z\|^2}
+\bar D_0\left(\frac{z}{\|z\|^2}-\frac{z_0}{\|z_0\|^2}\right)
$$


(with $z=D-\bar D\mathbf1,\ z_0=D_0-\bar D_0\mathbf1$) shows
$\|W(D)-W(D_0)\|\le C\|D-D_0\|$ on the good event, without any upper bound on the random $\bar D$. Hence Cauchy–Schwarz, (8) and the mean residual bound following (6) give


$$
\begin{split}
 \left|\mathbb E[W(D)\cdot E]\right|
 &\le C M^{-1/d}
   + C\,\mathbb E[\|D-D_0\|\|E-\mathbb E E\|]
   + C\,\mathbb E\|D-D_0\|\ \|\mathbb E E\|
   +O(e^{-cM})\\
 &=O(M^{-1/d}+M^{-1}).
\end{split}
\tag{13}
$$


In the first line the good-event error is bounded by unrestricted nonnegative expectations; the bad-event contribution is exponentially small by (11), the weight bound, and the deterministic bound $\|E\|=O(M^{2/d})$ from compact support and bounded $f$ (and the same bound for the constant-weight term). Since $d\ge1$, this is $O(M^{-1/d})$. Multiplying by $M^{-2/d}$ in (12) proves (T). Notice that the expectation of the noise contribution has canceled exactly at the level of random weights, rather than being bounded by a sampling standard deviation.

## 8. Why positive coefficients change the result

Take dimension one, uniform design on $[0,1]$, $f(x)=x$, and independent $N(0,\sigma^2)$ noise $\sigma^2>0$, with $k=2$. In this example $g_j=\delta_j/2$ on every design realization, so the ordinary Gamma estimator is exactly unbiased whenever its expectation exists, by (12). Its closed-quadrant analogue behaves differently.

Write $\Delta=\gamma_2-\gamma_1$ and let $\bar\gamma=(\gamma_1+\gamma_2)/2$, $\bar\delta=(\delta_1+\delta_2)/2$. The constrained optimum satisfies $\widehat a_+\le\bar\gamma$ since the intercept optimal at a given $b\ge0$ is $\max(0,\bar\gamma-b\bar\delta)$. If $\Delta\le0$, the unconstrained slope is nonpositive and minimizing in the closed quadrant gives $b=0,a=\bar\gamma$, since the least squares residual profiled over real $a$ is minimized at a nonpositive slope and is nondecreasing for $b\ge0$; the profile achieves its real-intercept minimum at $b=0$ with nonnegative $\bar\gamma$. If $\Delta>0$, then the unconstrained slope is $b=\Delta/(\delta_2-\delta_1)>0$. If its unconstrained intercept is nonnegative, the ordinary optimum is feasible. Otherwise a constrained optimum cannot be at both coordinates positive (would coincide with the unconstrained optimum), or at $b=0,a=\bar\gamma>0$ (the profiled derivative in the positive slope direction is negative), so it has intercept zero. Consequently for every data set with distinct distance abscissae,


$$
\frac{\Delta_+}{2}\le\bar\gamma-\widehat a_+
 \le \frac{\bar\delta}{\delta_2-\delta_1}\Delta_+,\qquad
 \Delta_+=\max(\Delta,0). \tag{14}
$$


Indeed if the unconstrained intercept is feasible the deficit is the right hand expression and $\bar\delta/(\delta_2-\delta_1)\ge1/2$; otherwise the deficit is $\bar\gamma$, which is at least $\Delta/2$ because both ordinates are nonnegative, and smaller than the right hand side because the unconstrained intercept is negative. The case $\Delta\le0$ is already established.

We show $\mathbb E\Delta_+\ge c M^{-1/2}$ and $\mathbb E\Delta^2=O(M^{-1})$. For the pure-noise contrast let


$$
Q=(2M)^{-1}\varepsilon^\top (L_2-L_1)\varepsilon,\quad
 L_j=\sum_i(e_i-e_{N_i(j)})(e_i-e_{N_i(j)})^\top.
$$


Here $e_i$ is the $i$-th coordinate vector and $\varepsilon=(\varepsilon_i)$. The matrices $L_j$ are symmetric and have trace $2M$, so conditional on the design, $\mathbb E[Q\mid X]=0$ and


$$
\operatorname{Var}(Q\mid X)=\frac{\sigma^4}{2M^2}\|L_2-L_1\|_F^2. \tag{15}
$$


The reverse-degree bound shows that the number of nonzero entries per row of $L_2-L_1$ and the absolute size of those entries are uniformly bounded, hence its squared Frobenius norm is at most $CM$. Each successful small cube in the construction proving (9) contains a mutual-nearest pair that is not mutual or one-way second-nearest. For these two labels $a,b$, the off-diagonal entry $(L_2-L_1)_{ab}$ is $+2$ (only these endpoints can contribute this pair, and they contribute twice in $L_1$ and zero in $L_2$). Distinct successful cubes give distinct entries. Thus except with probability $e^{-cM}$ the squared Frobenius norm is at least $cM$, and on this event the conditional variance in (15) is bounded below by $c/M$.

A centered Gaussian quadratic form $Q$ satisfies $\mathbb E[Q^4\mid X]\le C(\operatorname{Var}(Q\mid X))^2$: conditional on $X$ diagonalize the real symmetric matrix $L_2-L_1$, rotate the standard Gaussian noise, and write $Q$ as a linear combination of independent centered chi-square variables with one degree of freedom. On expanding the fourth power, only terms with each index repeated at least twice have nonzero expectation, yielding the bound by universal finite second and fourth chi-square moments. Hölder gives $\mathbb E[|Q|\mid X]\ge(\mathbb E[Q^2\mid X])^{3/2}/(\mathbb E[Q^4\mid X])^{1/2}$. Because its conditional mean is zero, the conditional positive and negative parts have equal expectations, both half the absolute one. Therefore $\mathbb E Q_+\ge cM^{-1/2}$ and the same for its negative part, and $\mathbb E Q^2=O(M^{-1})$.

The remaining terms in $\Delta-Q$ are the cross and squared design-difference terms in the two sums. By independence and (1) in dimension one, each averaged cross term has expected absolute value $O(M^{-1})$ and second moment $O(M^{-2})$ (Jensen bounds the square of the average by the average of squares; no independence of graph edges is needed). The design-square terms have expected absolute values $O(M^{-2})$ and second moments $O(M^{-4})$, again by Jensen and (1). Thus $\mathbb E|\Delta-Q|=O(M^{-1})$, $\mathbb E(\Delta-Q)^2=O(M^{-2})$. The Lipschitz property of positive and negative parts implies $\mathbb E\Delta_+\ge cM^{-1/2}$, and also $\mathbb E\Delta_-\ge cM^{-1/2}$ for all sufficiently large $M$. In particular $\Pr(\Delta<0)>0$, so the strict positive-slope definition then has its infimum at the excluded boundary and no minimizer.

The ratio in (14) is $\bar D/J$; its second moment is uniformly bounded in $M$. On $J\ge c_0$, this follows from bounded second moments of $D$ by (6) and (8); on the complement, use $\bar D=O(M^{2/d})$ and (11) with $q=2$. Therefore by (14) and Cauchy–Schwarz,


$$
c M^{-1/2}\le \mathbb E(\bar\gamma-\widehat a_+)\le C M^{-1/2}.
$$


Meanwhile by (5) and (1), $\mathbb E\bar\gamma=\sigma^2+O(M^{-2})$ in this linear model. Subtracting proves (T+). Thus positivity constraints genuinely destroy the improved bias order; the full ordinary result above is not a proof for a constrained algorithm.

## Related work and scope
The qualitative convergence theory and approximate regression law are due to [Evans and Jones (2002)](https://doi.org/10.1098/rspa.2002.1010) and [Jones, Evans, Margetts and Durrant (2002), Algorithm 1](https://doi.org/10.4018/978-1-930708-26-6.ch009). Raw nearest-neighbor distance moments and boundary correction are established by [Evans, Jones and Schmidt (2002)](https://doi.org/10.1098/rspa.2002.1011) and [Liitiäinen, Lendasse and Corona (2010)](https://doi.org/10.1002/rsa.20311); the separate residual-variance estimator and bounded reverse-neighbor argument in [Liitiäinen, Corona and Lendasse (2010)](https://doi.org/10.1016/j.jmva.2009.12.020) are also credited. The full [2010 Aalto dissertation](https://research.aalto.fi/en/publications/advances-in-the-theory-of-nearest-neighbor-distributions/) was inaccessible; however [Liitiäinen, Corona and Xia (2021), pp. 7–8](https://fkorona.github.io/Papers/CI_RVE_PP_1.25.pdf#page=7) distinguishes the thesis's asymmetric product estimator (13) from the relatively unexplored linear-weight Gamma-test direction. No absolute priority over inaccessible sources is asserted.

## AI Usage
OpenAI Dot developed the proof and assisted with exposition.

## AI Reviewers
Two independent OpenAI Dot research agents checked the mathematics, original question and available related literature; the second review was blind to the first verdict.
