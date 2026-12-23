# Original questions

In their 2005 review, Balabdaoui and Wellner discuss boundary estimators.

> Can we get an upper bound for $\tilde f_n(0)$ that is bounded in probability? *Balabdaoui and Wellner, [*Mixtures and monotonicity*](https://sites.stat.washington.edu/jaw/RESEARCH/PAPERS/dfbw-f2.pdf#page=21), §5, p. 21 (2005).*

They further ask about the all-$k$ Poisson upper bound, tightness of LSE/MLE right derivatives, and a high-probability convex first-touch lower bound $\tau_1\ge c n^{-1/3}$ (paraphrases, pp. 23–24 (Balabdaoui and Wellner 2005)). We prove height tightness with a continuous-time Poisson bound. The Poisson functional at arrival times displayed in their lower bound cannot itself give a constant-multiple stochastic upper bound.

Fix $k\ge2$ and let $X_1,\ldots,X_n$ have a $k$-monotone density $f_0$ on $(0,\infty)$ with $a=f_0(0+)\in(0,\infty)$. Write $g_n$ for either the cone least squares estimator or the density maximum likelihood estimator, and $P_n$ for the empirical measure.



**Theorem 1**. *Set $K_s(x)=k(1-x/s)_+^{k-1}/s$ and $B_n=\sup_{s>0}P_nK_s$. Then $$B_n\le g_n(0+)\le c_k B_n,\qquad
 c_k=\frac{2k-1}{k}\ \text{for least squares},
 \qquad c_k=2^k\ \text{for likelihood}.$$ For a unit-rate Poisson process with arrival times $S_j$, the statistic $B_n$ converges in law to $$a Z_k,\qquad
 Z_k=\sup_{u>0}\frac{k}{u}
          \sum_{j\ge1}(1-S_j/u)_+^{k-1}.$$ For every $1\le j\le k-1$, $|g_n^{(j)}(0+)|=O_p(n^j)$ but not $o_p(n^j)$. In the convex case, for every $c>0$ the probability of $\tau_1\ge c n^{-1/3}$ is bounded away from $1$ for all sufficiently large $n$.*



# Truncated mixture bound

The estimator characterizations (Balabdaoui and Wellner 2010, Lemma 3 and Appendix A) express each fit as a finite mixture $g_n=\sum_\ell w_\ell K_{s_\ell}$ with $w_\ell>0$. For least squares, $\int g_n K_s\ge P_nK_s$; for likelihood, $P_n(K_s/g_n)\le1$. In each case equality holds at the active scales $s_\ell$. All active scales exceed $X_{(1)}=\min_i X_i$: otherwise $P_n K_{s_\ell}=0$, incompatible with either equality. The likelihood fit is positive at the sample points. Using $g_n(x)\le g_n(0+)$ in either inequality gives $P_nK_s\le g_n(0+)$ for all $s$.

For a cutoff $d\ge0$, let $A_n(d)=\sum_{s_\ell\ge d}
w_\ell k/s_\ell$ be the contribution to the height from scales at least $d$; put $B_n(d)=\sup_{s\ge d,\ s>0}P_nK_s$. If there is such an active scale, let $t$ be the smallest. For $0<x<t$ the corresponding part of the mixture is at least $A_n(d)(1-x/t)^{k-1}$. Using least squares equality at $t$ proves $$P_nK_t\ge A_n(d)\int_0^t K_t(x)(1-x/t)^{k-1}\,dx
          =\frac{k}{2k-1}A_n(d).$$ For likelihood, $K_t/g_n\le k/(t A_n(d))$ when $x<t$ and is zero otherwise. Equality gives $A_n(d)\le kF_n(t)/t$, for $F_n$ the empirical cdf. Since $P_nK_{2t}\ge 2^{-k}kF_n(t)/t$, in both cases $A_n(d)\le c_k B_n(d)$. This also holds if there is no active scale above $d$. Take $d=0$ to complete the finite height bound.

# The Poisson envelope

The original review uses the Rényi coupling for the Grenander case. Use it here too: jointly over the order statistics at each $n$ we may take $X_{(j),n}=F_0^{-1}(S_j/S_{n+1})$, where $F_0$ is the true cdf. Since $F_0(x)\le ax$, we have $anX_{(j),n}\ge nS_j/S_{n+1}$, and for fixed $j$ the left side tends almost surely to $S_j$. For $u=ans$, the kernel expression is decreasing in each scaled observation. Substituting $v=uS_{n+1}/n$ gives $$\frac{B_n}{a}\le\frac{S_{n+1}}{n}
 \sup_{v>0}\frac{k}{v}\sum_{j=1}^n(1-S_j/v)_+^{k-1}
 \le\frac{S_{n+1}}{n}Z_k .$$ Here $Z_k\le k\sup_j j/S_j<\infty$ almost surely. At every fixed $u>0$, keeping any finite number of summands gives the converse lower limit at that $u$; take the supremum. Thus $B_n/a\to Z_k$ almost surely on this coupling. This proves an envelope limit, not a limit law for the estimators themselves.

The arrival-time-restricted functional in the review is $$Z_k^{\mathrm{arr}}=\sup_{m\ge1}\frac{k}{S_m}
                 \sum_{j<m}(1-S_j/S_m)^{k-1}.$$ It is the printed integrated Poisson count, by integrating $k-1$ times. It is at most $\sup_{m\ge2} k(m-1)/S_m$. The Poisson bound $\Pr(S_m< k(m-1)/y)\le(ek/y)^m$ gives $\Pr(Z_k^{\mathrm{arr}}>y)=O_k(y^{-2})$. In contrast, $Z_k\ge e_k/S_1$ with $e_k=(1-1/k)^{k-1}$, by taking $u=kS_1$. Each subsequential law of $g_n(0+)$ therefore has a tail bounded below by a constant times $1/y$. No finite constant times $a Z_k^{\mathrm{arr}}$ can dominate such a law. The continuous-time bound and the obstruction for the literal arrival-restricted bound are compatible.

# Derivative orders and the first touch

For $1\le j\le k-1$, differentiating the finite mixture gives $$\label{eq:der}
 (-1)^j g_n^{(j)}(0+)
 =(k-1)_{\underline j}\sum_\ell
              (w_\ell k/s_\ell)s_\ell^{-j},$$ where the underline denotes falling factorial. As $s_\ell>X_{(1)}$ and $anX_{(1)}$ converges in law to a unit-rate exponential, height tightness gives the stated upper orders.

To show the matching non-little-oh statement, the same exponential coupling gives $$\frac{B_n(R/(an))}{a}
 \le k\,\frac{S_{n+1}}{n}
       \sup_{v\ge R S_{n+1}/n}\frac{N(v)}{v},$$ where $N(v)$ counts arrivals up to $v$. For any $\epsilon>0$, choose fixed $R$ large: the right side is at most $4k$ with probability at least $1-\epsilon$ for all large $n$, by $N(v)/v\to1$ and $S_{n+1}/n\to1$. But $B_n\ge e_k/(nX_{(1)})$ by using $s=kX_{(1)}$. For fixed sufficiently small $\delta>0$, $anX_{(1)}<\delta$ forces $B_n>(4kc_k+1)a$. This event has probability approaching $1-e^{-\delta}>0$. Choose $\epsilon$ less than half that probability. With positive probability uniformly for large $n$, the total height exceeds $(4kc_k+1)a$ while the contribution of scales $s\ge R/(an)$ is at most $4kc_k a$. Thus smaller scales contribute at least $a$. By <a href="#eq:der" data-reference-type="eqref" data-reference="eq:der">[eq:der]</a>, their contribution to the $j$th derivative magnitude is at least $(k-1)_{\underline j}a(an/R)^j$.

On the same event, the first active knot is below $R/(an)$. The first least squares touch occurs no later than the first active knot, and so the convex first touch cannot exceed $c n^{-1/3}$ with probability tending to one for any fixed $c>0$. These arguments do not give the limit distribution of the first knot or of the scaled derivatives.

# Related Work

Balabdaoui (Balabdaoui 2007) had already shown qualitative inconsistency and derivative non-tightness for the convex least squares fit at zero, and studied consistent modified estimates away from the boundary. The new input is the finite-sample bound using the least active scale above an arbitrary cutoff. It applies to both estimators and every $k$, gives the Poisson envelope, and controls the derivative orders. We do not address the separate interior interpolation conjectures.

# AI Usage

OpenAI Dot developed the mixture bounds, Poisson comparison and derivative and first-touch arguments, and checked the sources.

# AI Reviewers

An independent OpenAI agent checked both estimator characterizations, the inequalities, Poisson coupling and scope.





Balabdaoui, Fadoua. 2007. “Consistent Estimation of a Convex Density at the Origin.” *Mathematical Methods of Statistics* 16: 77–95. <https://doi.org/10.3103/S1066530707020019>.





Balabdaoui, Fadoua, and Jon A. Wellner. 2005. “Mixtures and Monotonicity: A Review of Estimation Under Monotonicity Constraints.” <https://sites.stat.washington.edu/jaw/RESEARCH/PAPERS/dfbw-f2.pdf>.





———. 2010. “Estimation of a $k$-Monotone Density: Characterizations, Consistency and Minimax Lower Bounds.” *Statistica Neerlandica* 64: 45–70. <https://doi.org/10.1111/j.1467-9574.2009.00438.x>.




