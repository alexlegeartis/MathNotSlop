# The projection question

A law $F$ of finite mean $\mu$ on $\mathbb R^d$ is *$n$-completely mixable* ($n$-CM) if some $X_1,\ldots,X_n$ with this common marginal satisfy $\sum_iX_i=n\mu$ almost surely. They need not be independent. Every linear projection of an $n$-CM law is $n$-CM. Assuming this property of every proper subspace projection, Wang asked (R. Wang 2015, Open Problem 6):

> (With what extra conditions) is it sufficient for $F$ to be $n$-CM on $\mathbb R^d$?



**Theorem 1**. *There is a centered symmetric law on $\mathbb R^2$ with a strictly positive real analytic density and all moments finite that is not $3$-CM, although every line projection is $3$-CM.*



# Three intervals and two axes

Write $\mathrm U(I)$ for the uniform law on an interval $I$, allowing a singleton. Three uniform intervals whose centers sum to zero have a zero-sum coupling whenever their halfwidths satisfy the triangle inequalities: choose three planar vectors of these lengths with sum zero, and take their inner products with one uniform point of the unit sphere in $\mathbb R^3$. By the spherical zone area formula these are the required centered uniforms. Adding the centers gives the coupling. Randomly permuting a zero-sum triple gives a $3$-mix of the average of its marginals. One may also mix centered $3$-CM laws by first choosing a common mixture label.

Put $p=1/10$ and $w=9/20$. Take a planar law with the following three components: $$\begin{array}{c|c|c}
\text{axis}&\text{distribution along the axis}&\text{mass}\\ \hline
x&\frac12\mathrm U[-5,-3]+\frac12\mathrm U[3,5]&p\\
y&\mathrm U[-1,1]&w\\
y&\mathrm U[-4,4]&w .
\end{array}$$ A zero-sum triple cannot contain exactly one or two horizontal observations: one axis would then have just one nonzero entry. Three horizontal observations cannot sum to zero either, since $3+3>5$. This rules out a $3$-mix.

Now project by $(x,y)\mapsto sx+ty$ and put $a=|s|$, $g=|t|$. If $a=0$ we have a mixture of centered uniforms and a zero atom. Otherwise the horizontal component projects to the symmetric bands $\pm[3a,5a]$. Of the vertical halfwidths $g,4g$ at least one, denoted by $h$, satisfies $h\le 2a$ or $h\ge 8a$.

#### Small interval.

If $h\le 2a$, the intervals $[3a,5a]$, $[-5a,-3a]$, $[-h,h]$ admit a zero-sum coupling: their halfwidths are $a,a,h$. Its symmetrization, given mass $3p/2$, accounts for the two bands and consumes only $p/2\le w$ of the centered interval component. The remaining mass consists of centered uniforms.

#### Large interval.

If $h\ge 8a$, set $m=4a$, $k=\lfloor h/(2m)\rfloor$ and $r=h-2km$. The region $A=\{r<|u|<h\}$ occupies a fraction $\alpha=2km/h\ge1/2$ of the interval. Split $[r,h]$ into $k$ pairs of consecutive intervals $I,J$ in that order, each of length $m$. The three intervals $I,-J,[3a,5a]$ have center sum zero and halfwidths $m/2,m/2,a$, so their uniforms admit a zero-sum coupling. Choose a pair uniformly, reflect the triple with probability $1/2$, and permute its coordinates uniformly. A coordinate then has weight $1/3$ on the two bands and $2/3$ on the uniform law $\mathrm U(A)$. Giving this triple mass $3p$ uses up the horizontal component and consumes $2p$ of the available mass $w\alpha\ge9/40$. What remains of that vertical component is still a nonnegative mixture of centered uniforms: $$w\mathrm U[-h,h]-2p\mathrm U(A)
 =\Big(w-\frac{2p}{\alpha}\Big)\mathrm U[-h,h]
 +\frac{2p(1-\alpha)}{\alpha}\mathrm U[-r,r].$$ The other vertical component is untouched. Thus the scalar law is $3$-CM in every direction.

# An explicit smooth counterexample

Add independent $N(0,\sigma^2 I_2)$ noise, with $\sigma=10^{-4}$. This gives the density and moments stated in the theorem. Each projected Gaussian admits a zero-sum triple, for instance by projecting one planar standard Gaussian onto three equally spaced unit vectors and scaling. Adding independent zero-sum couplings preserves each projected $3$-mix.

Suppose the smoothed vector had a zero-sum triple. Conditional on each of its entries, sample the latent axis point and Gaussian noise from their joint law given their sum. Each marginal decomposition then has its prescribed law; independence across the triple is not required. Let $\delta=1/100$. Call an entry exceptional if the noise has sup norm greater than $\delta$, or if the latent point lies on the vertical axis within $3\delta$ of zero. Its probability is bounded by $$2\sigma^2/\delta^2 +3w\delta+3w\delta/4=0.017075.$$ Without any exception, three horizontal points have horizontal sum of absolute value at least $1$, and exactly one has absolute horizontal sum at least $3$. Exactly two leave an absolute vertical sum greater than $3\delta$. None can reach zero after the perturbations. Thus whenever the first point is horizontal some entry must be exceptional. The union bound would give $p\le 3(0.017075)$, a contradiction.

# When a projection does suffice



**Proposition 2**. *If a finite-mean law has countable support, almost every scalar projection detects its $n$-complete mixability. For $n=2$ and arbitrary finite-mean laws, all scalar projections together detect complete mixability.*





*Proof.* For countable support $S$, write $nS$ for the $n$-fold sumset. Choose a linear functional $\ell$ nonzero on each nonzero vector of $(S-S)\cup(nS-n\mu)$. The excluded directions lie on countably many proper hyperplanes. A scalar mix lifts through the measurable inverse of $\ell$ on $S$. Its sum lies in $nS$, and the projection of that sum is $n\ell(\mu)$, so the sum itself is $n\mu$. For $n=2$, mixability is central symmetry about the mean, witnessed by $(X,2\mu-X)$. Symmetry of every projected law gives symmetry of the vector law by the Cramér–Wold theorem. ◻



# Related work and scope

Wang’s Proposition 6 gives the forward projection implication (R. Wang 2015). His separate Open Problem 5 concerns uniform distributions on convex bodies; our density is not of that type. Earlier work treats joint mixability of interval uniforms and other univariate marginals (B. Wang and Wang 2016). Shmalo’s smooth counterexamples to scalar law-determined norm tests address Wang’s Open Problem 4 (Shmalo 2026). The condition here concerns every projected law itself, not just its norm inequalities. The counterexample and sufficient conditions do not classify all additional hypotheses one might impose.

# AI Usage

OpenAI Dot developed the two-axis construction, the two-scale couplings, the explicit smoothing bound and the countable-support test, and checked the original question and nearby results.

# AI Reviewers

An independent OpenAI Dot review checked the two interval regimes, their mixture masses, the obstruction before and after smoothing, and the countable-support argument against Wang’s question. No human or proof-assistant verification is claimed.





Shmalo, Yitzchak. 2026. “Law-Determined Norm Inequalities Do Not Imply Complete Mixability.” Zenodo. <https://doi.org/10.5281/zenodo.24199975>.





Wang, Bin, and Ruodu Wang. 2016. “Joint Mixability.” *Mathematics of Operations Research* 41: 808–26. <https://doi.org/10.1287/moor.2015.0755>.





Wang, Ruodu. 2015. “Current Open Questions in Complete Mixability.” *Probability Surveys* 12: 13–32. <https://doi.org/10.1214/14-PS250>.




