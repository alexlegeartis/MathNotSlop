# Question and answer

Zitikis’s Open Problem 7.3 (Zitikis 2002), after stipulating (6.2) but not (5.2), asks:

> *What is the asymptotic behaviour – in probability or almost surely – of the appropriately centered and normalized coefficient $\mathcal H_{n,p}(w)$ when $n\to\infty$?*

We give a first-order answer, not a classification of distribution-specific fluctuations. Let $X_1,X_2,\ldots$ be independent copies of $X\ge0$ with $0<\mu=\mathbb EX<\infty$, as in (3.3), (4.1) and Section 7 of (Zitikis 2002). For the quantile $Q$ and its empirical counterpart define the Lorenz curve and the Lorenz gap by $$L(t)=\mu^{-1}\int_0^t Q(u)\,du,\qquad h(t)=t-L(t),$$ and write $\mu_n,L_n,h_n$ for their sample analogues. An arbitrary convention before the first positive observation has no asymptotic effect. For $p>0$ and positive measurable $w$, set $N(g)=(\int_0^1|g|^pw)^{1/p}$, even for $p<1$. Assume $N(t(1-t))<\infty$. The population and empirical quantities are $$D=N(h),\quad D_n=N(h_n),\quad \ell_n(t)=\min\{t,(n-1)(1-t)\}.$$ $$B_n=N(\ell_n),\quad B=N(t),\quad H_n=D_n/B_n .$$ Here $\ell_n$ is the gap for a sample with a single nonzero income; hence $0\le h_n\le \ell_n$ and $0<B_n\uparrow B\le\infty$ for $n\ge2$.



**Theorem 1**. *If $B<\infty$, both $D_n/B$ and $H_n$ tend to $D/B$ almost surely. If $B=\infty$, then:*

1.  *$H_n\to0$ almost surely. For every unbounded deterministic $r_n\ge0$, there is an income distribution for which $\limsup r_n H_n=\infty$ almost surely and $(r_nH_n)$ is not tight.*

2.  *With the deterministic normalization $B_n$, $B_nH_n\to D$ in probability in $[0,\infty]$. If $D=\infty$, this divergence is almost sure. If $0<p\le1$, convergence is always almost sure.*

3.  *For every $p>1$ there is an admissible positive smooth weight and a positive integrable discrete income distribution with $D<\infty$ but $\limsup B_nH_n=\infty$ almost surely.*



Thus a universal rate for $H_n$ cannot be obtained by imposing extra centering: a constant income gives $H_n=0$, so any universal scaled centering that preserves tightness must itself be bounded. The theorem does not rule out sharper limits for specified income laws.

# The coefficient and its possible rates

Almost surely $L_n\to L$ uniformly, by the classical Lorenz curve theorem (Goldie 1977), or by empirical Wasserstein-$1$ convergence and the strong law for $\mu_n$. In the latter argument, truncate at a finite income, apply the empirical distribution theorem there, and bound the remaining integral by the empirical and population first-moment tails. For $B<\infty$, $h_n\le t$ gives the assertion by dominated convergence.

Suppose $B=\infty$. The probability measures $\ell_n^pw\,dt/B_n^p$ concentrate at $1$, because $t^pw$ is integrable on each $(0,1-\eta)$. On $[1-\eta,1-1/n]$, the ratio $h_n/\ell_n$ is at most $\sup_{t\ge1-\eta}h_n(t)/(1-\eta)$, whose upper limit tends to zero as $\eta\downarrow0$. On $[1-1/n,1)$ the ratio is constant, equal to $$c_n=\frac{M_n/\mu_n-1}{n-1},\qquad M_n=\max_{i\le n}X_i .$$ Finite mean implies $\sum_n\Pr(X>\epsilon n)<\infty$ and consequently $M_n/n\to0$ almost surely. Integrating $(h_n/\ell_n)^p$ gives $H_n\to0$.

Conversely, concavity of $h_n$ bounds it *below* by its chords through $0,1-1/n,1$: $h_n\ge c_n\ell_n$. Given unbounded $r_n$, choose $n_j\ge4n_{j-1}$ with $n_j\ge j^4$ and $r_{n_j}\ge j^4$. Starting sufficiently late, place mass $1/n_j$ at $x_j=n_j/j^2$ and the remaining mass at $1$. The mean is finite. The disjoint blocks $(n_{j-1},n_j]$ contain $x_j$ independently, each with probability at least $1-e^{-1/2}$. Infinitely often $M_{n_j}\ge x_j$, while $\mu_{n_j}\to\mu$. The bound $H_{n_j}\ge c_{n_j}$ then proves the stated limsup. The block probabilities remain bounded below even after subtracting $\Pr(\mu_{n_j}>2\mu)=o(1)$, proving non-tightness.

# The canonical normalization

Put $s=1-t$ and $S(x)=\Pr(X>x)$. The upper integrated quantile is $$T(s)=\int_{1-s}^1 Q(u)\,du=\int_0^\infty\min(s,S(x))\,dx .$$ Thus $h(1-s)=T(s)/\mu-s$, and likewise for the sample. In a quantile representation $X_i=Q(1-U_i)$ with independent uniform $U_i$, empirical survival $S_n(x)$ is bounded by the fraction of $U_i\le S(x)$. For ordered uniforms the probability that some $U_{(k)}<k/(Cn)$ is at most $$\sum_{k=1}^n {n\choose k}\bigl(k/(Cn)\bigr)^k
 \le \sum_{k\ge1}(e/C)^k .$$ Hence $S_n\le C_n S$ simultaneously at all $x$ for random $C_n\ge1$ bounded in probability, uniformly in $n$. The layer-cake identity gives $T_n\le C_nT$. If $D<\infty$, the function $T(s)^pw(1-s)$ is integrable near zero since $T=\mu(h(1-s)+s)$ and admissibility controls $s^pw(1-s)$. On $\{C_n\le C,\mu_n\ge\mu/2\}$, the contribution of $s\le\eta$ to $D_n^p$ is therefore at most $$(2C/\mu)^p\int_0^\eta T(s)^pw(1-s)\,ds .$$ This is arbitrarily small with arbitrarily high probability. On the complement of the small interval in the integration domain use $h_n\le t$ and uniform almost-sure convergence. If $D=\infty$, Fatou’s lemma already gives almost-sure divergence.

For $0<p\le1$, set $d(s)=T(s)-s\mu$. A nonconstant income law has $d(s)>0$ for all $0<s<1$: the nonzero nonnegative concave function $d$ vanishes at both endpoints. Let $v=Q(1-s)$ and $z_s(x)=(1-s)(x-v)_+ +s(v-x)_+$. The identity $T(s)=\inf_v\{sv+\mathbb E(X-v)_+\}$ is attained at this $v$ (split the upper fraction $s$, using the requisite fraction of any atom). Evaluating its empirical analogue at the population minimizer yields $\mathbb Ez_s(X)=d(s)$ and $d_n(s)\le n^{-1}\sum_i z_s(X_i)$. For $D<\infty$, the variable $$Z(x)=\int_0^1 d(s)^{p-1}z_s(x)w(1-s)\,ds$$ is nonnegative and integrable, with $\mathbb EZ(X)=\mu^pD^p$. The concave tangent inequality $y^p\le(1-p)d^p+p d^{p-1} y$ gives $$\mu_n^pD_n^p\le(1-p)\mu^pD^p+
 \frac p n\sum_{i=1}^n Z(X_i).$$ The scalar strong law and Fatou’s lower bound prove the claim. Constant incomes are immediate.

# Why the power threshold is sharp

For $p>1$ let $\theta=(1-1/p)/2$, $n_j=2^{j^4}$, $a_j=2^{-j^2}$ and $x_j=n_ja_j$, $j\ge2$. Assign probability $1/(j n_j)$ to each $x_j$, and the remaining mass to $1$. In $s=1-t$ coordinates set $w(1-s)$ equal to $1$ plus smooth nonnegative bumps of masses $W_j=j^{\theta p}a_j^{-p}$ supported on $[1/n_j,2/n_j]$. The supports are locally finite, $\sum W_j=\infty$, but $\sum W_j(2/n_j)^p<\infty$; thus $B=\infty$ and the weight is admissible. On bump $j$, the upper fraction has average contribution at most $$T(s)\le s x_{j-1}+\sum_{k\ge j} a_k/k \le C a_j/j$$ (with $x_1=1$). The last inequality follows from $2x_{j-1}/n_j=o(a_j/j)$ and the geometric decay of successive $a_k$. Weighted population contributions sum to at most a constant times $\sum j^{p(\theta-1)}<\infty$, and the unit baseline contributes finitely. Yet the independent blocks $(n_{j-1},n_j]$ contain $x_j$ with probabilities asymptotic to $1/j$. Infinitely often $T_{n_j}(s)\ge a_j$ on the entire bump, whereas $s\mu_{n_j}=o(a_j)$ almost surely. Hence $D_{n_j}\ge cW_j^{1/p}a_j=c j^\theta$ infinitely often. This shows failure in the full class, not failure for each weight or for each unbounded income distribution.

# Related Work

Goldie’s uniform consistency (Goldie 1977) already yields the regular-normalizer case of Zitikis’s Problem 7.1 by domination; we do not claim that consequence as new. Zitikis’s unweighted $E$-Gini results (Zitikis 2003) and recent inference for integrated quantiles (Gribkova, Wang, and Zitikis 2026) give important classical and pointwise precedents. Here it is accumulation under an arbitrary singular weight at an endpoint that determines the mode of convergence. Problem 7.2 on normalized fluctuations is not addressed.

# AI Usage

OpenAI Dot developed the endpoint estimates and the sparse tail and weight constructions, checked the primary question and prepared this note. No formal proof assistant was used.

# AI Reviewers

A separate OpenAI Dot review checked the source scope, the uniform survival bound, the tangent argument for the strong law, both rare-atom constructions and the stated limitations on fluctuation conclusions. No human review is claimed.





Goldie, Charles M. 1977. “Convergence Theorems for Empirical Lorenz Curves and Their Inverses.” *Advances in Applied Probability* 9: 765–91. <https://doi.org/10.2307/1426700>.





Gribkova, Nadezhda V., Mengqi Wang, and Ričardas Zitikis. 2026. “Fundamentals of Non-Parametric Statistical Inference for Integrated Quantiles.” *Risk Sciences* 2: 100026. <https://doi.org/10.1016/j.risk.2025.100026>.





Zitikis, Ričardas. 2002. “Analysis of Indices of Economic Inequality from a Mathematical Point of View.” *Jurnal Matematika Atau Pembelajarannya* 8: 772–82. <https://www.comptes.math.carleton.ca/trs/pdffiles/TRS366.pdf>.





———. 2003. “Asymptotic Estimation of the e-Gini Index.” *Econometric Theory* 19: 587–601. <https://www.cambridge.org/core/journals/econometric-theory/article/abs/asymptotic-estimation-of-the-egini-index/12F845FE45060962032CD72169BA5410>.




