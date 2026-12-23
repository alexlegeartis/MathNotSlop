# Question and related work

Writing $R_{n,K}$ for the number of strict increases of the collective running maximum (initial value zero), Wergen, Majumdar and Schehr (Wergen, Majumdar, and Schehr 2012, 3, eq. (64), Fig. 5) wrote:

> *We were however unable to compute this asymptotic distribution analytically and it remains a challenging open problem.*

They obtained the limiting mean $4/\sqrt\pi$ and numerically exhibited a distribution apparently independent of $\mu$. Their Weibull fit was not asserted to be exact. For one walk the rescaled count converges to $|N(0,2)|$, irrespective of the tail, by the classical symmetric survival formula and ladder renewals (Majumdar and Ziff 2008). Adding the starting point to the count has no effect on our limit.



**Theorem 1**. *Suppose all increments $\xi$ are iid, symmetric and atomless, and $H(x)=\mathbb P(|\xi|>x)=x^{-\mu}L(x)$, with $L$ slowly varying and $0<\mu<2$. As $n,K\to\infty$ along any sequence, $$R_{n,K}/\sqrt n\ \Rightarrow\ S,\qquad
 \mathbb P(S\in dx)=\frac{x^2e^{-x^2/4}}{2\sqrt\pi}\,dx,\quad x>0.$$ Every fixed positive moment converges as well.*



# A bound uniform in the number of walkers

Fix the unordered absolute values of $m$ jumps. Almost surely no nonempty signed subsum vanishes. The order and signs are uniform, and the chance that all partial sums are positive is $q_m=4^{-m}\binom{2m}{m}$, independently of this list. Indeed, condition on which entries occur before the unique maximum time $j$. For a given partition, the reversed first $j$ steps and sign-reversed last $m-j$ must separately have positive partial sums and are independent signed permutations. The contributions at $j=0,m$ are the same unknown survival probability. Induction therefore gives the recursion $\sum_{j=0}^m q_j q_{m-j}=1$ with $q_0=1$, equivalently the generating function $(1-z)^{-1/2}$. For the one-walk count $A_m$ this yields, for every integer $p\ge1$, $$\mathbb E[A_m^p\mid\text{unordered magnitudes}]\le C_p m^{p/2}.$$ At distinct record times $j_1<\cdots<j_\ell$, the reversed partial sums within each successive segment must be positive. Conditional on the allocation to segments, the probability is at most $\prod_i q_{j_i-j_{i-1}}$, $j_0=0$. Sum over times and expand ordinary powers in factorial moments.

For a single walk let $B$ and $D$ be its running maxima up to $m$ and $2m$ respectively, and $A'$ the fresh one-walk record count in its second block of $m$ jumps, started at zero. We claim uniformly in $m,x\ge0$ (with $m\ge1$) that $$\label{weighted}
 \mathbb E[(A')^p\mathbf{1}_{D>x}]\le C_p m^{p/2}\mathbb P(B>x).$$ Condition on the unordered magnitudes in each block. The part with any jump exceeding $x$ in absolute value contributes at most $C_p m^{p/2}\,2mH(x)$. On the complement bound the indicator by $D^2/x^2$ for $x>0$. Conditional Cauchy–Schwarz, the record estimate at $2p$, and the signed-walk fourth-moment maximal bound $\mathbb E[D^4\mid\text{magnitudes}]\le C(\sum_i|\xi_i|^2)^2$ give a contribution at most $C_p m^{p/2}(2m/x^2)\mathbb E[\xi^2\mathbf{1}_{|\xi|\le x}]$. The maximal bound follows from Doob’s inequality given the order, then the signed fourth-moment formula. Truncated second moments are $O(x^2 H(x))$ by regular variation with $\mu<2$ (enlarge the constant on bounded $x$). Also the unconditional bound $C_pm^{p/2}$ holds. Finally $2\mathbb P(B>x)\ge 1-(1-H(2x))^m$: a jump greater than $2x$ forces a position outside $[-x,x]$. By unbounded support and regular variation $H(2x)\ge cH(x)$, proving <a href="#weighted" data-reference-type="eqref" data-reference="weighted">[weighted]</a>, including $x=0$ by the unconditional bound.

For each walker $i$ contributing to collective records in $(m,2m]$, we must have $D_i>\max_{j\ne i}B_j$ and its contribution is $\le A'_i$. Expand the $p$th power of the resulting sum. For a fixed collection of $\ell$ distinct indices, put $T=\max_{j\notin\mathrm{collection}}B_j$. Dropping constraints between indices and applying <a href="#weighted" data-reference-type="eqref" data-reference="weighted">[weighted]</a> independently conditional on $T$, their contribution is $\le C_p m^{p/2}\mathbb E[\mathbb P(B>T\mid T)^\ell]$, where $B$ is fresh. This last expectation is at most $\binom{K}{\ell}^{-1}$ by exchangeability: all designated draws would have to be strictly above all remaining draws. If $\ell=K$, use the unconditional bounds instead. Summing and applying Minkowski over the blocks $(1,2],(2,4],\ldots$ (extend the final block to the next power of two) yields $$\label{uniform}
 \sup_{n,K}\mathbb E[(R_{n,K}/\sqrt n)^p]<\infty.$$

# Where the last records occur

Take $a=a_{nK}$ with $nKH(a)\to1$. For a fixed $h>0$, mark array entries with magnitude $>ha$. With probability tending to one no row contains two marks, by the bound $Kn^2H(ha)^2=O_h(1/K)$. Ties of marked times have probability $O_h(1/n)$. After replacing the marked entries by zeros, all residual partial sums in all rows are bounded by $\delta a$ in absolute value except with limiting upper probability $Ch^{2-\mu}/\delta^2$. This follows from Doob’s $L^2$ inequality, symmetry, a union bound and the truncated second-moment estimate. For fixed $b>0$, among the positive entries $>ba/2$ the chance that two normalized heights differ by at most $5\delta$ tends to zero as $\delta\downarrow0$, after the array limit. Indeed their count has a Poisson limit, and conditional exceedances have a continuous Pareto limiting law.

Set $\tau_0=n+1$ and recursively let $\tau_j$ be the time of the largest raw (signed) increment strictly before $\tau_{j-1}$, or zero when no time remains. The maxima at the separate times are iid continuous. The relative ranks form a uniform permutation; given a prefix maximum position the preceding order remains uniform. Hence for fixed $J$, $$(\tau_j/n)_{j\le J}\Rightarrow
 \left(\prod_{\ell\le j}U_\ell\right)_{j\le J}$$ with independent uniform $U_\ell\in(0,1)$. Fix $J$ and a desired error probability. Choose $\varepsilon$ small so $\tau_J>\varepsilon n$ with the desired high probability; then $b$ small so a positive increment $>ba$ occurs before $\varepsilon n$ with that probability (failure tends to $\exp(-\varepsilon b^{-\mu}/2)$). All last $J$ prefix champions then exceed $ba$. Next take $\delta<b/10$ sufficiently small for height separation, finally $h<b/2$ small for residual control. All parameters are fixed before $n,K\to\infty$.

On these good events each champion at $\tau_j$ sets a collective record. Throughout $[\tau_j,\tau_{j-1})$, every different row’s running maximum is at most its largest positive raw mark plus $\delta a$ (or $\delta a$ without one). The champion’s height is its mark within $\delta a$. All smaller previous or intervening marks are separated from the champion by $> 2\delta a$, including marks below $ba/2$. Consequently all post-entry collective records in this interval are exactly the records of the champion row relative to its entry position.

#### Independence without conditioning on good behavior.

Using only the marked positions and values, select the last $J$ successive positive prefix champions, allowing empty intervals if necessary. Replace each marked entry by an independent fresh draw conditional on $|\xi|\le ha$, leaving unmarked entries as they were. Given the marked list, this filled array consists of independent truncated symmetric atomless jumps. Construct a proxy by counting the initiating record plus the fresh one-walk records after entry in each nonempty chosen interval. Conditional on the marked list those counts are independent and have the universal one-walk laws for their respective lengths. On the good event the selected times are the unrestricted $\tau_j$ and the champion row has no second mark; the proxy equals the actual terminal count $T_J$ from $\tau_J$ through $n$. Likewise the mixture of independent universal counts over the marked interval lengths can be coupled to that over the unrestricted lengths, by the same independent random seeds; mismatch probability is at most the probability that the lengths differ. These two comparisons avoid assuming independence conditional on the good event.

Since its error probability can be made arbitrarily small, the one-walk limit and the random length convergence give $$T_J/\sqrt n\Rightarrow \sum_{j=1}^J\sqrt{L_j}\,Y_j,\qquad
  L_j=(1-U_j)\prod_{\ell<j}U_\ell,$$ where $Y_j$ are iid $|N(0,2)|$, independent of the $U_j$. Each limiting proportion is positive, so each count has diverging length in probability. The $J$ initiating records are negligible. The discarded earlier segment is bounded in probability: for $z>0$, $$\mathbb P((R_{n,K}-T_J)/\sqrt n>z)
 \le \mathbb P(\tau_J>\varepsilon n)+C\sqrt\varepsilon/z$$ by <a href="#uniform" data-reference-type="eqref" data-reference="uniform">[uniform]</a> at the deterministic cutoff. Let $n,K\to\infty$, then $J\to\infty$, then $\varepsilon\downarrow0$. The limiting series $S=\sum_{j\ge1}\sqrt{L_j}Y_j$ converges in every $L^p$ for $p\ge1$, since $\mathbb E L_j^{p/2}=(1+p/2)^{-j}$. Uniform integrability of any prescribed moment follows from <a href="#uniform" data-reference-type="eqref" data-reference="uniform">[uniform]</a> at a larger integer.

# Identifying the law

By the residual stick proportions, $S\stackrel d=\sqrt U S'+\sqrt{1-U}\,Y$ with independent copies on the right, $U$ uniform. Put $c_m=\Gamma(1+m/2)\mathbb E S^m/m!$. The same expression with $Y$ in place of $S$ is one by Gaussian moments and duplication. Expanding the fixed point and integrating the beta weights gives $(1+m/2)c_m=\sum_{k=0}^m c_k$. Thus $c_0=1$ and $c_m=m+1$. These are exactly the normalized moments of $\sqrt2\,\chi_3$; that law is moment determinate. In particular its mean is $4/\sqrt\pi$ as in the original calculation. No fixed-$K$ limiting distribution is asserted. The joint limit also forces the upper and lower iterated limits (first $n$, then $K$) to agree at every continuity point.

# AI Usage

OpenAI Dot developed the signed-permutation bounds, extreme-increment coupling, and limiting recursion and wrote the note.

# AI Reviewers

Two independent AI reviews checked the signed-permutation bounds, order of cutoffs, filled-array coupling and Maxwell law. No human or formal verification is asserted.





Majumdar, Satya N., and Robert M. Ziff. 2008. “Universal Record Statistics of Random Walks and lévy Flights.” *Physical Review Letters* 101: 050601. <https://doi.org/10.1103/PhysRevLett.101.050601>.





Wergen, Gregor, Satya N. Majumdar, and Grégory Schehr. 2012. “Record Statistics for Multiple Random Walks.” *Physical Review E* 86: 011119. <https://doi.org/10.1103/PhysRevE.86.011119>.




