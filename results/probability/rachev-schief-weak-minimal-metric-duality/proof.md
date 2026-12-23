# The question

Let $(U,d)$ be a separable metric space, $P,Q$ Borel probability
measures with finite $p$-th moments, $p>1$, and $r=p-1$. In Open Problem
2 of (Rachev and Schief 1992, 318), Rachev and Schief ask for the dual
of the quantity
$$\Lambda(P,Q)=\inf_{\pi\in\Pi(P,Q)}\sup_{t>0}t^r\pi\{d(x,y)>t\},$$
which is the $p$-th power of their weak minimal metric $\lambda_p$. They
compare it to the pointwise relaxation
$$Y(P,Q)=\sup_{t>0}t^r\inf_{\pi\in\Pi(P,Q)}\pi\{d(x,y)>t\}.$$ We prove a
mixture formula in place of the generally invalid interchange of infimum
and supremum.

<div class="theorem">

**Theorem 1**. *The exact value of $\Lambda(P,Q)$ is
$$\sup\left\{\int f\,dP+\int g\,dQ:\quad
 f(x)+g(y)\le \sum_{i=1}^{m}a_i t_i^r\mathbf1_{d(x,y)>t_i}
 \right\},$$ where the supremum is over all finite lists
$t_i\in\mathbb Q_{>0}$, $a_i\ge0$ with $\sum_i a_i=1$, and bounded
Lipschitz functions $f,g:U\to\mathbb R$.*

</div>

<div class="proof">

*Proof.* First suppose $U$ is Polish. Couplings form a weakly compact
convex set. For each fixed rational threshold the function
$F_t(\pi)=t^r\pi(d>t)$ is affine and lower semicontinuous by the
open-set Portmanteau inequality. The supremum over rational positive
thresholds is unchanged: approach a given real threshold from below, so
the mass of the larger events is at least the desired mass. The full
supremum is lower semicontinuous, hence attains its infimum on the
compact coupling set.

For any $b<\Lambda$ the closed subsets $\{\pi:F_t(\pi)\le b\}$ have
empty intersection. Thus some finite subfamily has empty intersection.
Its upward image
$$C=\{x\in\mathbb R^m:\exists\pi,\quad F_{t_i}(\pi)\le x_i
 \ (1\le i\le m)\}$$ is closed and convex by compactness, lower
semicontinuity and affinity. Strictly separate $b\mathbf1$ from $C$. The
separating vector can be taken nonnegative because $C$ is upward closed.
Normalize its sum to one to obtain $\inf_\pi\sum_i a_i F_{t_i}(\pi)>b$.
Conversely every such mixture is bounded by the supremum over
thresholds. We conclude that
$$\Lambda=\sup_{m,t_i,a_i}\inf_{\pi}\int c\,d\pi,
 \qquad c(x,y)=\sum_i a_i t_i^r\mathbf1_{d(x,y)>t_i}.$$

Each such bounded lower semicontinuous cost $c$ is an increasing
pointwise limit of bounded Lipschitz costs
$c_k=\sum_i a_i t_i^r\min\{1,k(d-t_i)_+\}$. Compactness of the coupling
set makes their minima converge to the minimum of $c$: choose
minimizers, take a convergent subnet or subsequence, and compare against
every fixed continuous $c_k$. For each Lipschitz cost the standard
Kantorovich duality theorem (Villani 2009) gives bounded continuous
potentials whose value approaches the minimum. Taking the two successive
cost transforms $f(x)=\inf_y(c_k(x,y)-g(y))$ and
$g'(y)=\inf_x(c_k(x,y)-f(x))$ increases the dual objective without
violating the constraint. Both transformed potentials are bounded and
Lipschitz since the cost has these properties uniformly in each
coordinate. They are feasible also for $c$. Taking the limit in $k$
gives the asserted mixture dual. Weak duality follows directly by
integration against any coupling.

For a separable metric space not necessarily complete, embed $U$
isometrically in its Polish completion $\overline U$. Push the laws to
the completion; the completed primal is no larger than the original.
Conversely partition the completion into countably many Borel cells of
diameter at most $\delta$ and use their restrictions to $U$. Given a
completion coupling, first sample its pair of cells, then draw
independently from the two original conditional laws within those
occupied cells. This gives a coupling on $U$. On the auxiliary product
realization the old and new distances differ by at most $2\delta$. If
$L$ is the original completion coupling’s threshold supremum, then for
$0<t<\sqrt\delta$ the new weighted tail is at most $\delta^{r/2}$. For
$t\ge\sqrt\delta$ and small $\delta$, it is at most
$(1-2\sqrt\delta)^{-r}L$ by comparison to the old threshold
$t-2\delta>0$. Letting $\delta\downarrow0$ shows the two infima agree.
Restricting feasible dual potentials from the completion to $U$ yields
the same value, because weak duality still applies. This proves the
theorem on the stated separable space. ◻

</div>

# A sharp separation from the pointwise relaxation

For integer $N\ge2$, consider the usual distance on the real line and
$P$ uniform on $\{0,\ldots,N-1\}$ and $Q$ uniform on $\{1,\ldots,N\}$.
For $0<t<1$ the least possible tail is $1/N$: match the common points
identically and send $0$ to $N$. For $t\ge1$ the coupling sending each
integer to its successor gives tail zero. Hence $Y=1/N$.

Every coupling has $\mathbb E|X-Y|\ge|\mathbb E(Y-X)|=1$. Its distances
are integers at most $N$. Approaching the integer threshold $k$ from
below yields $$1\le\sum_{k=1}^{N}\Pr(d\ge k)
 \le \left(\sup_t t^r\Pr(d>t)\right)\sum_{k=1}^{N}k^{-r}.$$ Consequently
$\Lambda/Y\ge N/(\sum_{k=1}^N k^{-r})\to\infty$ for every $r>0$.

The same example has matching orders. For $0<r<1$, the single long jump
coupling gives $\Lambda\le N^{r-1}$. For $r>1$, the unit shift gives
$\Lambda\le1$. For $r=1$ take $N=2^m$. For each $j=0,\ldots,m$,
partition the $N$ source integers into consecutive blocks of length
$2^j$; within each block send the first point to its successor block
endpoint at distance $2^j$, leaving all other points fixed. Each
resulting coupling sends a fraction $2^{-j}$ of its mass by distance
$2^j$. Average these $m+1$ couplings. At any $t>0$ its weighted tail
$t\sum_{2^j>t}2^{-j}/(m+1)$ is at most $2/(m+1)$. Thus $\Lambda$ has
order $(\log N)^{-1}$ in this case, matching the harmonic-sum lower
bound. This quantifies why mixtures are needed even on a finite subset
of the line.

# Related work

The original paper provides the dual for its integrated $L_p$-minimal
metric, and notes the distinction between the weak minimal metric and
the pointwise relaxation. The present proof uses classical compact
convex separation and Kantorovich duality as reductions, and gives the
finite-threshold mixture needed for the exact weak metric. Targeted
searches did not locate an earlier formula for this exact open problem.
No new general Kantorovich duality theorem is claimed.

# AI Usage

OpenAI Dot located the original question, derived the finite-mixture
dual and the sharp finite separation example, and screened primary
literature.

# AI Reviewers

Independent OpenAI Dot mathematical review checked the original
threshold functional, separation, monotone cost dual, completion
approximation and sharp-order example. No formal verification is
claimed.

<div id="refs" class="references csl-bib-body hanging-indent"
entry-spacing="0">

<div id="ref-rs" class="csl-entry">

Rachev, Svetlozar T., and Alexander Schief. 1992. “On $L_p$-Minimal
Metrics.” *Probability and Mathematical Statistics* 13 (2): 311–20.
<https://www.math.uni.wroc.pl/~pms/files/13.2/Article/13.2.12.pdf>.

</div>

<div id="ref-villani" class="csl-entry">

Villani, Cédric. 2009. *Optimal Transport: Old and New*. Springer.

</div>

</div>
