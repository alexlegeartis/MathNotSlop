# Question and related work

Sroysang (Sroysang 2013, sec. 4) asked

> *how to generalize the integral inequality (13) if $\psi$ may not satisfy the property $\psi(x)\ge x$ for all $x>0$.*

His Theorem 2 assumes conjugate $p,q>1$, $0<a,b<1$ and $0<\lambda\le\min((1-b)p/q,(1-a)q/p)$. In particular $\lambda^2\le(1-a)(1-b)<1$. The test functions $F,G$ are primitives of nonnegative functions, so are nondecreasing. By integration by parts, $$\int_0^T(T-t)F(t)^{p-1}F'(t)\,dt=\|F\|_p^p/p$$ when $F(0)=0$, and similarly for $G$. Thus the right side in (13) is a kernel coefficient times $T^{1-\lambda}\|F\|_p\|G\|_q$. We characterize boundedness with this scaling, *not* preservation of the same numerical best constant. Sulaiman (Sulaiman 2008) treats untransformed homogeneous kernels. Reduction of inequalities on cones of monotone functions is classical (Gogatishvili and Stepanov 2013); we give the elementary discretization needed here.

# A scalar test

Let $0<\lambda<1$, $1<p<\infty$, $q=p/(p-1)$, $s=\min(p,q)$, $s'=s/(s-1)$, and let $\psi:(0,\infty)\to(0,\infty)$ be measurable. Write $$I_j(R)=[R(1-2^{-j}),R(1-2^{-j-1})),\qquad L_j=|I_j(R)|,\quad j=0,1,\ldots$$ and form $$B=\sup_{R>0} R^{-(2-\lambda-1/s)}
 \left(\sum_{j\ge0}\left[L_j^{-1/s}\int_{I_j(R)}
                   \frac{r\,dr}{\psi(r^\lambda)}\right]^{s'}\right)^{1/s'}.$$



**Theorem 1**. *The following are equivalent:*

1.  *For every positive coordinatewise nondecreasing homogeneous kernel $K$ of degree $\lambda$, every $T>0$ and all nonnegative nondecreasing $F,G$ on $(0,T)$, $$\int_0^T\!\int_0^T\frac{F(u)G(v)}{\psi(K(u,v))}\,du\,dv
     \le C\frac{T^{1-\lambda}}{K(1,1)}\|F\|_p\|G\|_q$$ with a single finite $C$.*

2.  *The same estimate holds for $K(u,v)=\max(u,v)^\lambda$.*

3.  *$B<\infty$.*

*In either inequality the optimal multiplier is comparable to $B$ up to $p,\lambda$ factors. The uniform criterion remains the same if strictly increasing kernels are required.*



In particular the original kernel coefficient $K_1^{1/p}K_2^{1/q}$ can be used up to a multiplier: the defining angular integrals with weights $t^{a-1}$ and $t^{b-1}$ on $(0,1)$ give $K_1\ge1/(aK(1,1))$ and $K_2\ge1/(bK(1,1))$. They are finite at the test kernel.

#### Dual test on a line.

For a nonnegative $h$ let $D_v(R;h)$ be the supremum of $\int_0^R f h$ over nonnegative nondecreasing $f$ of $L^v$ norm at most one, $v>1$. It is comparable, within factors $2^{\pm1/v}$, to the $\ell^{v'}$ norm of $b_j=L_j^{-1/v}\int_{I_j}h$. Indeed $f$ on $I_j$ is at most $L_{j+1}^{-1/v}\|f\|_{L^v(I_{j+1})}$, giving the upper estimate by Hölder. Conversely for nonnegative finitely supported $(\alpha_j)$ take on $I_k$ the maximum of $\alpha_j L_j^{-1/v}$ over $j\le k$. Its pairing with $h$ is at least $\sum_j\alpha_j b_j$ and its $v$th norm power is at most $\sum_j\alpha_j^v L_j^{-1}\sum_{k\ge j}L_k=2\sum_j\alpha_j^v$. Duality gives the converse. Nonnegative step tests are valid also in the primitive formulation: approximate each upward jump from below by linear ramps, including a jump just to the right of zero, and pass by monotone convergence.

#### Necessity and sufficiency.

Put $h(r)=r/\psi(r^\lambda)$ and $b_v=\sup_R R^{-(2-\lambda-1/v)}D_v(R;h)$. The preceding calculation gives $b_s\asymp B$. For $v\ge s$, Hölder on $(0,R)$ gives $b_v\le b_s$. With the max kernel, testing $G=1$ below the diagonal gives $$\int_0^T F(r)h(r)\,dr\le C T^{1-\lambda+1/q}\|F\|_p.$$ Swapping the tests gives $b_q\le C$ as well as $b_p\le C$, proving necessity. For any $c>0$, substitution $\rho=c^{1/\lambda}r$ gives $$\int_0^T F(r)\frac{r\,dr}{\psi(cr^\lambda)}
 \le b_p c^{-1}T^{2-\lambda-1/p}\|F\|_p .$$ On the lower triangle set $(u,v)=(r,tr)$. Then $c=K(1,t)\ge K(1,1)t^\lambda$, and $G(tr)\le [T(1-t)]^{-1/q}\|G\|_q$ by monotonicity. The remaining angular integral is bounded by $K(1,1)^{-1}\int_0^1t^{-\lambda}(1-t)^{-1/q}\,dt$, finite since $\lambda<1$. The upper triangle gives the same estimate with $p,q$ interchanged. These bounds prove the theorem. For the strict-kernel convention take $K_\epsilon=(\max(u,v)+\epsilon\min(u,v))^\lambda/(1+\epsilon)^\lambda$. Its normalized angular coefficients are uniformly bounded for $0<\epsilon<1$. To recover the max test for merely measurable $\psi$, truncate $1/\psi$ at $M$ and take bounded continuous primitive tests. Along each ray change variables $\rho=K_\epsilon(1,t)^{1/\lambda}r$ (or the symmetric counterpart), moving the dilation off the measurable transform. Dominated convergence first in radius and then in angle gives the max test; let $M\uparrow\infty$.

# Examples and an individual kernel

For nondecreasing $\psi$, the exact condition simplifies to $\inf_{u>0}\psi(u)/u>0$. Indeed constant tests at the max kernel give $T^2/\psi(T^\lambda)\le C T^{2-\lambda}$; the converse follows from domination. For general $\psi$ this condition is unnecessary. Take $0\le\chi\in C_c^\infty(0,1)$ with maximum one, $A>s'$, $w_j=2^j2^{-Aj}$ and $$\psi(u)=u\left(1+\sum_{j\ge1}2^j\chi((u-2^j)/w_j)\right)^{-1}.$$ It is smooth and positive, but the ratio has essential infimum zero. In the annulus $2^j\le r^\lambda<2^{j+1}$ the affected width is $O_\lambda(2^{j/\lambda}2^{-Aj})$, so the contribution to $\int h^{s'}$ from the amplification is at most $O_\lambda(2^{(s'-A)j})$ times the baseline annulus integral of $r^{(1-\lambda)s'}$. Summing geometrically, also bounding a partial last annulus by its full integral, gives $\int_0^R h^{s'}\le C R^{1+(1-\lambda)s'}$. Ordinary Hölder bounds $b_s$ uniformly. For a specified kernel one can also test it directly rather than uniformly over its class. Form $$A_{jk}(T)=L_j^{-1/p}L_k^{-1/q}
 \int_{I_j(T)}\!\int_{I_k(T)}\frac{du\,dv}{\psi(K(u,v))}$$ with $u$ in $I_j$ and $v$ in $I_k$. The optimal bilinear coefficient at $T$ (prior to extracting its power of $T$) lies between $\tfrac12\|A^\top\|_{\ell^p\to\ell^p}$ and $2\|A^\top\|_{\ell^p\to\ell^p}$. Apply the next-shell estimate in both variables for the upper bound. For the lower, apply the running-max construction in both variables to finite nonnegative $\ell^p,\ell^q$ test vectors: the two norm losses multiply to $2$. Positive matrix norms are suprema over these finite tests. Thus a fixed kernel has the scale-invariant inequality exactly when $\sup_T T^{\lambda-1}\|A(T)^\top\|<\infty$.

# AI Usage

OpenAI Dot developed the max-kernel reduction, the scalar test, the measurable-transform approximation and the smooth counterexample to pointwise necessity. No numerical experiment or formal proof assistant was used.

# AI Reviewers

A separate OpenAI Dot review checked scaling, the monotone-cone discretization, the angular integrals, approximation by strictly increasing kernels, the spike example and the single-kernel matrix test.





Gogatishvili, A., and V. D. Stepanov. 2013. “Reduction Theorems for Weighted Integral Inequalities on the Cone of Monotone Functions.” *Russian Mathematical Surveys* 68 (4): 597–664. <https://doi.org/10.1070/RM2013v068n04ABEH004849>.





Sroysang, Banyat. 2013. “A Generalization on Some New Types of Hardy–Hilbert’s Integral Inequalities.” *Journal of Function Spaces and Applications* 2013. <https://doi.org/10.1155/2013/925464>.





Sulaiman, Waad T. 2008. “A Study on Some New Types of Hardy–Hilbert’s Integral Inequalities.” *Banach Journal of Mathematical Analysis* 2 (1): 16–20.




