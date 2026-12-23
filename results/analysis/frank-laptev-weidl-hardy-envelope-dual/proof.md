# Question and answer

Frank, Laptev and Weidl (Frank, Laptev, and Weidl 2022) ask in [Section 3, p. 330](https://www.ma.imperial.ac.uk/~alaptev/Papers/FLW.pdf#page=9) for the exact weighted dual of their improved Hardy envelope. For $p>1$ write $$K(r,s)=\max(r,s)^{-p},\quad M_f(r)=\sup_{s>0} K(r,s)f(s),
\qquad
D(g)=\sup_{f\ge0,\ \int_0^\infty M_f\le1}\int_0^\infty fg.$$ Nonnegative measurable functions and extended integrals are understood. The ordinary supremum can be replaced by the essential supremum without changing $D(g)$.



**Theorem 1**. *For nonnegative a.e.-finite measurable $g$, define $R_\lambda$ for $\lambda>0$ as the increasing limit of the Picard iterates $$R_{\lambda,0}(s)=0,\qquad
R_{\lambda,j+1}(s)=\int_0^s\frac{g(t)}{\lambda}
              \max\{R_{\lambda,j}(t),t\}^{p}\,dt.$$ Use $0\cdot\infty=0$. Then $$D(g)=\inf\{\lambda>0:R_\lambda(s)<\infty\text{ for }g(s)\,ds\text{-a.e. }s\}.$$ The infimum of the empty set is infinity. Divergence at a last support endpoint is allowed.*



The criterion is a scalar greedy differential equation where finite: while $R\le s$, integrate $R'=g(s)s^p/\lambda$; while $R\ge s$, integrate $(R^{1-p})'=-(p-1)g(s)/\lambda$.

# The exact allocation rule

By homogeneity it suffices to prove that $D(g)\le1$ is equivalent to the criterion at $\lambda=1$. First consider finitely many distinct target sites $0<s_1<\cdots<s_m$ with positive demands $w_i$. Set $r_0=0$ and allocate intervals in order, choosing $r_i\ge r_{i-1}$ to satisfy $$\int_{r_{i-1}}^{r_i}K(r,s_i)\,dr=w_i.$$ This is an elementary inversion since the integral from zero is $r/s_i^p$ for $r\le s_i$ and $ps_i^{1-p}/(p-1)-r^{1-p}/(p-1)$ otherwise. Failure means the remaining capacity is below the demand; equality at the end of the final positive demand is allowed.

We claim that this allocation succeeds if and only if $$\sum_i a_iw_i\le\int_0^\infty\max_i a_i K(r,s_i)\,dr
 \qquad(a_i\ge0).$$ Success immediately gives the inequality by disjoint allocation. Conversely suppose the first failed demand is $i$. Ignore later sites. Choose $a_1>0$ and for $j<i$ set $$a_{j+1}=a_j K(r_j,s_j)/K(r_j,s_{j+1}),$$ with ratio one at infinity. For $s_j<s_{j+1}$, the ratio $K(r,s_j)/K(r,s_{j+1})$ decreases in $r$: it is $(s_{j+1}/s_j)^p$ below $s_j$, $(s_{j+1}/r)^p$ between sites, and one above $s_{j+1}$. Consequently the selected multipliers make $a_j K(r,s_j)$ a maximum on each interval $[r_{j-1},r_j]$, by chaining adjacent comparisons. On the final remaining interval $r\ge r_{i-1}$ the maximum is $a_iK(r,s_i)$ (the interval is empty if $r_{i-1}=\infty$). The integral of the maximum is strictly less than $\sum_{j\le i}a_jw_j$ by failure, proving the claim.

# Passage to arbitrary weights

Suppose $D(g)\le1$. Testing indicators of compact intervals away from zero gives local integrability there. Restrict $g$ to $[2^{-j},2^j)$ and call the restriction $g_j$; on that range let $h_j(t)=2^{-j}\lfloor 2^jt\rfloor$. Both the restrictions and the lower dyadic approximations increase to their limits. Taking $f$ constant of value $a_i$ on each bin, the envelope is the maximum of the bin’s left-endpoint kernels because $K(r,s)$ is nonincreasing in $s$. This holds also for the essential supremum. Thus the finite rule with demands given by the bin integrals of $g_j$ succeeds. The corresponding allocation curve $R_j(s)$, as defined by cumulative demand on each bin, is the solution of $$R_j'(s)=g_j(s)\max(R_j(s),h_j(s))^p,qquad R_j(0)=0.$$ It equals the minimal Picard limit with those coefficients by the separated integral inversion on each bin and local uniqueness while finite. Monotone convergence on each Picard iterate, then interchange of the two increasing suprema, gives $R_j\uparrow R_1$.

All later demands after $s$ are allocated in the range $r\ge R_j(s)$, where every kernel is at most $r^{-p}$. Hence whenever $R_j(s)>0$, $$\int_s^\infty g_j(t)\,dt
               \le \frac{R_j(s)^{1-p}}{p-1}$$ with right side zero if $R_j(s)=\infty$. If $R_1(s)=\infty$, the limit shows $g((s,\infty))=0$, where the notation denotes the integral of the density. Since $R_1$ is nondecreasing and the measure $g(s)ds$ is atomless, this proves the required finiteness almost everywhere, including a possible blowup exactly at the last support endpoint.

Conversely, if $R=R_1$ is finite $g(s)ds$-almost everywhere, monotone convergence in the Picard equation gives the integral equation. On any $[0,S]$ where $R(S)<\infty$, it is absolutely continuous with $R'=g\max(R,s)^p$ almost everywhere. By change of variables for a nondecreasing absolutely continuous function, $$\int_0^S f(s)g(s)\,ds
 =\int_0^S f(s)K(R(s),s)R'(s)\,ds
 \le\int_0^{R(S)} M_f(r)\,dr.$$ Take $S$ to the first divergence endpoint (or infinity). The rest has zero $g$-mass, which proves $D(g)\le1$.

# Equivalence and the doubly weighted inequality

For nonnegative continuous $f$, the envelope is recovered exactly: $$\int_0^\infty M_f(r)\,dr=\sup_{D(g)\le1}\int_0^\infty f(s)g(s)\,ds.$$ Indeed, fix a finite set of target sites and a finite range $[0,b]$ for $r$. A maximizing index for the finite envelope is nondecreasing, choosing the greatest index on ties, by the kernel ratio comparison. Each nonempty index interval can be mapped by a strictly increasing affine map into a small neighborhood of its target site, with the neighborhoods ordered and disjoint. Write the resulting map as $s_\epsilon(r)$. Push forward $K(r,s_\epsilon(r))dr$ on $[0,b]$ by that map to an absolutely continuous nonnegative weight $g_\epsilon$. Its integral against any test $F\ge0$ is bounded by $\int M_F$, so $D(g_\epsilon)\le1$. By continuity, its integral against $f$ tends to the finite maximum integral as the neighborhoods shrink. Increase the finite set through a dense set and then $b$ to infinity, using monotone convergence. This proves the equality needed for continuous functions, in particular $|u|^p$ from the Hardy inequality.

Let $V$ be the derivative weight of (Frank, Laptev, and Weidl 2022, Theorem 1.2): nonnegative a.e.-finite and such that $$H(s)=\int_0^s V(t)^{-1/(p-1)}dt<\infty$$ for finite $s$. In the criterion replace $t$ by $H(t)$, and $g$ by $W$; denote the characteristic by $D_V(W)$. The change of coordinate $\rho=H(s)$ transforms the derivative energy to the unweighted one, with pushed-forward density $W(s)ds$. If the range of $H$ is finite, extend the transformed function constantly past its endpoint, exactly as in the source’s Section 4. Applying its improved envelope inequality gives, for locally absolutely continuous $u$ with $\liminf_{s\downarrow0}|u(s)|=0$, $$\int_0^\infty W|u|^p\le
 \left(\frac p{p-1}\right)^p D_V(W)
             \int_0^\infty V|u'|^p .$$ Conversely for $V=1$, taking the supremum of this family over $D(W)\le1$ recovers the improved envelope inequality by the exact recovery formula.

The two old weighted characteristics after factoring out $(p/(p-1))^p$ are $$(p-1)\sup_{s>0} H(s)^{p-1}\int_s^\infty W,
 \qquad \sup_{s>0} H(s)^{-1}\int_0^s W(t)H(t)^p\,dt.$$ The full envelope dominates each one-sided envelope; the source’s dual formulas therefore imply that $D_V$ is bounded by the minimum of these characteristics. Both can be strictly improved: for $V=1$ and unit-mass uniform $W_\epsilon$ on $[1,1+\epsilon]$, the new characteristic tends to $(p-1)/p$, whereas the old characteristics tend to $p-1$ and 1. To see the new limit, test $f=1_{[1,1+\epsilon]}$ for the lower bound, and use $f(s)\int_0^\infty K(r,s)dr\le\int M_f$ on that interval for the upper bound. The global prefactor cannot be improved: $V=1,W=s^{-p}$ is admissible via $R=s$, and the classical Hardy constant is sharp. We characterize the exact dual of the improved envelope, not the best constant in every ordinary weighted Hardy inequality.

# AI Usage

The OpenAI Dot research agent formulated the greedy allocation and scalar integral equation, proved the exact dual, and checked the primary question and existing weighted inequalities. OpenAI Dot drafted the manuscript.

# AI Reviewers

An independent coordinating OpenAI Dot review checked the single-crossing dual certificate, monotone approximation and endpoint blowup, reverse recovery, transformed energy and sharpness scope. No human peer review or proof-assistant verification is claimed.





Frank, Rupert L., Ari Laptev, and Timo Weidl. 2022. “An Improved One-Dimensional Hardy Inequality.” *Journal of Mathematical Sciences* 268: 323–42. <https://doi.org/10.1007/s10958-022-06199-8>.




