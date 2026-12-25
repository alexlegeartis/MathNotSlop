# Failure of radius monotonicity in nearest-neighbor searching (1996)

## Original question

Let $X$ be uniform on $H=[0,m]^d$, with $m\ge2$ an integer and the unit-cell grid. Let $u$ be the radius of the $\ell_\infty$ ball about $X$ whose intersection with $H$ has volume one, and $N$ the number of cells it meets in positive volume. Arya, Mount and Narayan conjecture:

> $E[N\mid u=r]$, is a monotonically decreasing function of $r$.

[Original 1996 paper, Conjecture 1, p. 162](https://link.springer.com/content/pdf/10.1007/BF02716805.pdf#page=8); [author manuscript](https://cse.hkust.edu.hk/~arya/pub/boundary.pdf#page=8).

## Theorem

The mean conditional cell count strictly increases near $r=1$ for every $d\ge3,m\ge2$. Monotonicity also fails for $d=2,m\ge3$, and holds in $d=1$ and $(d,m)=(2,2)$ under the positive-volume overlap convention.

## Conditional law

Set $a_i=\min(X_i,m-X_i)$, independent uniform on $[0,m/2]$. If $r\in(2^{-1/d},1)$, every $a_i<r$; otherwise the volume is at least $2r^d>1$. Thus the truncated side lengths $L_i=r+a_i$ have product one. Each overlaps one or two unit intervals according as $L_i<1$ or $L_i>1$. Put $t=-d\log r\in(0,\log 2)$ and parametrize the level surface by simplex coordinates $y_i\ge0,\sum y_i=1$ through $L_i=r e^{ty_i}$, $a_i=r(e^{ty_i}-1)$. These give all level-surface points uniquely.

Use $y_d=1-\sum_{i<d}y_i$. The derivative in the $r$-column has entries $e^{ty_i}(1-dy_i)-1$, and the $y_j$-column entries $rt e^{ty_i}(\delta_{ij}-\delta_{id})$. Factoring $e^{ty_i}$ from each row and $rt$ from the $d-1$ simplex columns, summing rows leaves $-\sum_i e^{-ty_i}$ in the first column and zeros elsewhere. Hence the absolute determinant is $r^{-1}t^{d-1}W_t(y)$ with $W_t=\sum_i e^{-ty_i}$. The conditional simplex law is proportional to $W_t$ relative to uniform simplex law $\nu$, and the radius density is positive on the interval. Writing $K(y)=\#\{i:y_i>1/d\}$, the count is $N(y)=2^{K(y)}$. Thus
$$F_d(t)=E[N\mid u=r]=\frac{E_\nu[N(Y)W_t(Y)]}{E_\nu[W_t(Y)]}.$$

## Strict covariance sign

Let $S_2=\sum Y_i^2$. Uniformly $W_t=d-t+t^2S_2/2+O(t^3)$, so analyticity gives
$$F_d(t)=E_\nu N + \frac{t^2}{2d}\operatorname{Cov}_\nu(N,S_2)+O(t^3).$$
Expand $2^K=\prod_i(1+\mathbf1_{Y_i>1/d})$ as the sum of indicators $A_S=\{Y_i>1/d:i\in S\}$. Let $k=|S|<d$, $q=1-k/d$. By simplex scaling $\nu(A_S)=q^{d-1}$ and $Y_i=\mathbf1_{i\in S}/d+qZ_i$ conditionally, for uniform $Z$. Since $EZ_i=1/d$, $EZ_i^2=2/[d(d+1)]$,
$$E[S_2\mid A_S]-E S_2=-\frac{(k/d)(d-3+2k/d)}{d(d+1)}.$$
The differences for $1\le k<d$ are strictly negative when $d\ge3$, proving $\operatorname{Cov}(N,S_2)<0$ by summation (the event $k=d$ is null). Thus the derivative of $F_d$ is negative at all sufficiently small $t>0$. Since $t=-d\log r$ decreases in $r$, the conditional mean strictly increases near $r=1$. Its continuity and positive radius density rule out any a.e.-equal nonincreasing version. In $d=3$ the expansion is $8/3-(2/27)(\log r)^2+O(|\log r|^3)$.

## Low dimensions

For $d=2,r>1/2$, at least one coordinate lies near an outer face. If both do, the two lengths have product one and exactly one exceeds one a.s., giving $N=2$. With exactly one interior coordinate, its length is $2r$ and the boundary length is $1/(2r)<1$. This case occurs for $1/2<r<1/\sqrt2$ and has positive conditional probability $w(r)$. The interior coordinate ranges uniformly over $[r,m-r]$. There are three cells instead of two on $m-2$ disjoint intervals of total length $(m-2)(2r-1)$; hence
$$E[N\mid u=r]=2+w(r)\frac{(m-2)(2r-1)}{m-2r}.$$
The radius density is positive since the boundary distance $a=1/(2r)-r$ varies with nonzero derivative. When $m\ge3$ the mean exceeds two yet tends to two as $r\downarrow1/2$, contradicting monotonicity. When $m=2$, the continuous mean is two and the atom at $r=1/2$ has mean four. In $d=1$, the atom at $1/2$ has $N=2$ a.s.; for $r>1/2$ the interval is length one attached to the boundary, meeting one cell in positive volume. Closed-cell endpoint conventions do not affect nonincrease or higher-dimensional conclusions.

## Related Work

The [primary paper](https://doi.org/10.1007/BF02716805) uses a log-volume derivative in §5 and explicitly does not rely on Conjecture 1 for the refined asymptotic analysis. The present finite-dimensional conditional-density proof does not address the separate limiting curve in Fig. 6. Literature searches through December 2026 and Left to Solve found no exact later refutation.

## AI Usage

OpenAI Dot developed the corner-simplex density and covariance argument.

## AI Reviewers

OpenAI Dot independently checked the original conjecture, the Jacobian, Dirichlet moment calculation and signs, and low-dimensional cases. No human peer review or Lean formalization is claimed.
