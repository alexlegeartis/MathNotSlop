# The question and the two readings

Mandel and Rinott (Mandel and Rinott 2012, 25, following Cor. 2.1) ask whether, for renewal entrances,

> *sojourn times in a cross-sectional sample are independent if and only if entrances are governed by a Poisson process.*

The sample is reported in random order given its observed size, as in their corollary. The quantifier on the duration law matters: one fixed bounded law can hide part of every interarrival distribution; independence for *all* duration laws cannot. Our positive characterization concerns the stationary renewal model. The discrete entrance-cohort problem in (Mandel and Rinott 2014) is different. Liberman (Liberman 1985) and Gan and Yang (Gan and Yang 1989), suggested in the original paper, treat order statistics of the entrance epochs themselves, without survivor selection or concealed ages.

Let the stationary simple renewal process on the real line have gap law $F$ on $(0,\infty)$, finite mean $\mu$, and intensity $\lambda=1/\mu$. Write $\bar F(t)=1-F(t)$. Give the epochs independent positive durations $X$ of law $G$, independent of the process, with $m=\mathbb EX<\infty$. The support closure is $[0,L]$ if $L<\infty$ and $[0,\infty)$ otherwise. An entrance of age $a$ survives to the observation time if $X>a$. Thus on $I=(0,L)$ the retention probability $p(a)=\mathbb P(X>a)$ satisfies $0<p(a)<1$. The first intensity is Lebesgue measure times $\lambda$, so the convention at equality is immaterial. The number $N$ retained has mean $\lambda m$.



**Theorem 1**. *The sampled total durations are independent given each feasible $N=n$ if and only if one of the following holds:*

1.  *$F((0,L))=0$, so $N\leq1$ almost surely;*

2.  *for some $c>0$, $\bar F(t)=e^{-ct}$ for every $0<t<L$.*

*In both cases their conditional marginal for any $n\ge1$ is $xG(dx)/m$. In particular, for $L=\infty$ independence characterizes the Poisson process.*



# The counterexample and sufficiency

Take $L<\infty$. Keep an exponential gap of rate $c$ up to $L$, but conditional on a gap exceeding $L$ use $L+Y$ with $Y$ gamma of shape $2$ and rate $2c$. The mean is still $1/c$ but the gap is not exponential. In fact one can obtain a smooth strictly positive nonexponential density: add a sufficiently small nonzero multiple of the second derivative of a nonzero smooth bump supported in $(L+1,L+2)$ to the exponential density. Both its mass and first moment are unchanged by integration by parts.

To see why these gaps are undetectable, measure ages in increasing order. In a stationary renewal process the first age has density $\lambda\bar F(x)$ and the subsequent gaps have law $F$, independently. This is the equilibrium forward-gap formula, applied to the reversed process, whose Palm gaps are again iid. If $\bar F(t)=e^{-ct}$ on $I$, the density for exactly $k\ge1$ ordered ages $0<x_1<\cdots<x_k<L$ in the window is $$\lambda\bar F(x_1)\prod_{i<k}ce^{-c(x_{i+1}-x_i)}\bar F(L-x_k)
 =\lambda c^{k-1}e^{-cL}.$$ Thus given $k$, the unordered ages are iid uniform. With $\lambda=c$ the count probabilities, including the empty window, coincide with those of a rate-$c$ Poisson process. The entire marked snapshot then agrees for *any* duration law supported in $[0,L]$, including the uniform law with every sample size feasible.

Even if $\lambda\ne c$, conditioning the iid uniform-age, $G$-duration pairs on retention gives the common joint law $\mathbf1_{\{0<a<x\}}\,da\,G(dx)/m$. Given $N=n$ survivors and the original $k$, the randomly labeled survivors are iid with this law; it does not depend on $k$. Mixing over $k$ proves sufficiency. At $L=\infty$ the same conclusion follows from independent Poisson marking. In case (1) the first intensity formula alone gives the stated mark law.

# Necessity

#### Uncovering the ages.

Fix $n$ of positive probability and let $M_n$ be the law of the randomly labeled ages given $N=n$. Conditional on these ages, durations are independent with kernels $\mathbf1_{\{x>a\}}G(dx)/p(a)$: first condition on all epochs and retention indicators. Thus the joint density of the lengths relative to $G^n$ at $(x_1,\ldots,x_n)$ is the mass of $\prod_i(0,x_i)$ for the locally finite measure $dM_n/\prod_i p(a_i)$. The one-coordinate densities have the identical form. Independence of lengths makes the joint rectangle masses those of the product of the deweighted marginals, $G^n$-almost everywhere. Full support supplies a sequence of good points tending coordinatewise increasingly to every interior corner from below. Open-rectangle masses agree at every corner, hence the measures agree; reweighting proves the ages iid. Their marginal has a Lebesgue density $h_n$: the expected total retained-age measure is $\lambda p(a)\,da$.

#### Positivity.

If the essential infimum of a gap is $d>0$ but $F((0,L))>0$, two successive epochs fit in the window and both survive with positive probability. Indeed their expected number follows by integrating $\lambda p(x)p(x+u)\,dx\,F(du)$ over $x,x+u\in I$. Thus some $n\ge2$ occurs. But iid ages cannot stay distance at least $d$ apart: one of countably many intervals of diameter less than $d$ has positive marginal mass. We may therefore assume the essential infimum is zero.

Condition on a renewal at any interior age $x$ (its Palm law). With positive probability, $n-1$ successive older neighbors fit before $L$. Given the epochs, they and $x$ can all be retained while excluding every other one with positive probability. To justify the infinite product, the younger side is finite, and the expected sum of $p$ on the older side is finite even if $L=\infty$: ordinary renewal mass on a unit interval is bounded by $1+U((0,1])$, conditioning on its first renewal, where $U=\sum_{j\ge1}F^{*j}$. The latter quantity is finite since $\mathbb P(S_j\le1)\le e(\mathbb Ee^{-S_1})^j$ for successive gap sums $S_j$. The decreasing integrable $p$ has summable values at positive integers, and each individual exclusion probability is strictly positive. Campbell’s formula now gives $\mathbb P(N=n)>0$ for every $n$ and $h_n>0$ almost everywhere on $I$.

#### Two and three points force a common law.

Write $A(x)\,dx$ for the subprobability measure of the first retained age, $B(x)$ for the chance of no further retained epoch after a retained age $x$, and $K(x,dy)$ for the substochastic next-retained kernel. Regeneration after a retained epoch follows from independent marking and the ordinary renewal property. $A>0$ almost everywhere by the first moment formula under Palm conditioning and the possibility of rejecting all younger points; $B>0$ by the infinite-product argument. On ascending tuples, the unnormalized law for exactly $n$ retained points factors as $$A(x_1)\,dx_1 K(x_1,dx_2)\cdots K(x_{n-1},dx_n)B(x_n).$$ Since the labeled ages conditional on $N=n$ are iid, its density is $C_n\prod_i h_n(x_i)$, $C_n=n!\mathbb P(N=n)$. At $n=2$ this shows that $K(x,dy)=C_2 h_2(x)h_2(y)\,dy/[A(x)B(y)]$ for almost every $x$ and $y>x$, as a measure in $y$. In particular, iterating the kernel introduces no exceptional Lebesgue-null starting points. Substitution for $n=3$ yields $$\frac{C_2^2 h_2(x)h_2(y)^2 h_2(z)}{A(y)B(y)}
 = C_3 h_3(x)h_3(y)h_3(z)
 \quad\text{for a.e. }x<y<z.$$ If $r=h_3/h_2$, then $r(x)r(z)$ depends only on $y$. For each cut $s<L$, choose by Fubini a good pair $s<y<z$; $r$ is constant a.e. on $(0,s)$. Exhaustion and normalization give $r=1$. Hence $A(y)B(y)=d_0 h_2(y)$ for a positive constant $d_0$. With $\kappa=C_2/d_0^2$, the kernel becomes $K(x,dy)=\kappa B(x)A(y)\,dy$. All ordered densities therefore equal $\kappa^{n-1}d_0^n\prod_i h_2(x_i)$ for $n\ge1$. In particular the count has all moments and the conditional age law is now the same for every size.

#### Reading the interarrival law.

The first intensity identifies $h_2(a)=p(a)/m$. The common iid law then gives a second factorial measure on $a<b$ proportional to $p(a)p(b)\,da\,db$, with a positive constant. Independently thinning the stationary renewal gives instead $$\lambda p(a)p(b)\,da\,U(d(b-a)).$$ Cancel the positive factors and integrate the first age over any fixed interval of admissible positive length for a given compact interval of lags. This gives $U(dt)=c\,dt$ on $(0,L)$ for a single $c>0$. By the renewal identity $U=F+F*U$, $$F(dt)=c[1-F((0,t))]\,dt,\qquad 0<t<L.$$ Thus $F$ is locally absolutely continuous and $F(0)=0$ yields $\bar F(t)=e^{-ct}$. This proves Theorem <a href="#main" data-reference-type="ref" data-reference="main">1</a>. It makes no identification beyond $L$ and no assertion for arbitrary sparse-support marks or arbitrary nonstationary initial delays.

# AI Usage

OpenAI Dot developed the matched-window counterexample, the inversion of the survivor-mark kernels, and the argument from the two- and three-point densities to the renewal measure. The equilibrium gap law, Palm intensity formula, and renewal equation are standard inputs.

# AI Reviewers

A separate OpenAI Dot agent checked the factorization of the exact-count laws, the rank-one kernel argument and the visible-horizon characterization. No independent human or proof-assistant verification is claimed.





Gan, G., and S.-S. Yang. 1989. “An Elementary Proof of the Order-Statistics Characterization of the Poisson Process.” *The American Statistician* 43: 45–46.





Liberman, Uri. 1985. “An Order Statistic Characterization of the Poisson Renewal Process.” *Journal of Applied Probability* 22 (3): 717–22. <https://doi.org/10.2307/3213875>.





Mandel, Micha, and Yosef Rinott. 2012. “Cross-Sectional Sampling, Bias, Dependence, and Composite Likelihood.” 614. The Hebrew University of Jerusalem, Center for the Study of Rationality.





———. 2014. “Estimation from Cross-Sectional Samples Under Bias and Dependence.” *Biometrika* 101 (3): 719–25. <https://doi.org/10.1093/biomet/asu013>.




