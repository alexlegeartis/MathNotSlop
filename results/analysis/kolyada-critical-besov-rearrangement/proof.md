# The endpoint

Cianchi (Cianchi 2001) proved boundedness of decreasing rearrangement below smoothness $1+1/p$. Kolyada (Kolyada 2007), p. 49, immediately after Theorem 4.2, explicitly leaves the endpoint $\theta=\infty,\alpha=1+1/p$ open on $[0,1]$. For a function $f$ on this interval we use the norm $$\|f\|_{B_{p,\infty}^{\alpha}}
 =\|f\|_p+\sup_{0<h<1/k}h^{-\alpha}
             \|\Delta_h^k f\|_{L^p([0,1-kh])},$$ where $k$ is the least integer strictly larger than $\alpha$.



**Theorem 1**. *There is a positive continuous function $f:[0,1]\to\mathbb R$ such that for every $1\le p<\infty$, $$f\in B_{p,\infty}^{1+1/p}[0,1],
 \qquad f^*\notin B_{p,\infty}^{1+1/p}[0,1].$$*



# The staircase

Let $a_j=2^{-j}$, $L_j=2^{2j}$ and $r_j=2^{-j-4}$ for $j\ge1$. Use consecutive blocks of length $4r_j$ from the left endpoint; their total length is less than one. Define $$\ell_j(x)=\min\{L_j,\log_+(r_j/|x|)\},
 \qquad d_j=2a_jr_j(1-e^{-L_j}).$$ The value at $x=0$ is $L_j$. Let $H_1=2$ and $H_{j+1}=H_j-d_j$. On the first half (length $2r_j$) of block $j$, take the descending connector from height $H_j$ to $H_{j+1}$ with derivative $-a_j\ell_j$ centered at its midpoint. The integral of $\ell_j$ is $2r_j(1-e^{-L_j})$, and symmetry gives midpoint height $M_j=(H_j+H_{j+1})/2$. On the second half use a bump from $H_{j+1}$ to $M_j$ and back, given in its rescaled coordinate $u\in[0,1]$ by $H_{j+1}+(d_j/2)\sin^2(\pi u)$. After the accumulation point let $f$ be constant at $\lim_j H_j>0$. This defines a positive absolutely continuous function: the total variation is bounded by $2\sum_j d_j$, and the connecting derivatives integrate to exactly the prescribed changes.

# Input regularity

For $\ell(x)=\min(L,\log_+(r/|x|))$ there are constants independent of $r,L$ such that $$\|\ell\|_{L^p(\mathbb R)}\le C_pr^{1/p},\qquad
 \|\Delta_h\ell\|_p\le C_ph^{1/p}\quad(p>1),\qquad
 \|\Delta_h^2\ell\|_1\le Ch.$$ Here is a direct proof. Rescaling the first integral reduces to the finite integral of $\log^p(1/x)$ on $(0,1)$. For the first difference use the fact that truncation to $[0,L]$ is a contraction. On the region within distance $2h$ of zero, differences are bounded by differences of the untruncated logarithms; rescale by $h$ and integrate their logarithmic singularities. Away from that region the difference is bounded by $Ch/|x|$, whose $p$th power integrates to $O_p(h)$ for $p>1$.

For the second difference in $L^1$ use its centered version. On $|x|\le2h$ subtract the common constant $\ell(h)$ from all three terms. Since clipping is a contraction, $\left|\ell(y)-\ell(h)\right|\le|\log(h/|y|)|$ for $y\ne0$; the rescaled integral is $O(h)$. On $|x|>2h$ the centered second difference is the convolution of $D^2\ell$ with a triangular kernel of mass $h^2$, restricted to $|y|>h$. There the absolutely continuous part of the derivative measure has total variation $O(1/h)$ by the bound $1/y^2$, and jumps at the clipping boundaries $|y|=r,r e^{-L}$ contribute only when their radii exceed $h$, each of size at most $1/h$. Thus the outside integral is $O(h)$.

Extend each connector derivative by zero to the real line. Each bump derivative extended by zero has magnitude $O(a_j)$, support length $2r_j$, and Lipschitz constant $O(a_j/r_j)$. Its first difference has $L^p$ norm at most $C_pa_j r_j^{1/p}\min(1,h/r_j)\le C_pa_j h^{1/p}$; the second $L^1$ difference is at most twice the first. Summing these bounds and the corresponding connector bounds by Minkowski, using $\sum_j a_j<\infty$, gives $g=f'$ with $$\|\Delta_h g\|_p\le C_p h^{1/p}\quad(p>1),
 \qquad \|\Delta_h^2g\|_1\le Ch .$$ Integrating a finite difference of $g$ over an interval of length $h$ gives the next-order difference of $f$. Consequently $\|\Delta_h^2f\|_p\le C_p h^{1+1/p}$ for $p>1$ and $\|\Delta_h^3 f\|_1\le Ch^2$. This proves the asserted input membership at all endpoints.

# The rearranged corners

Put $s_j=|\{x:f(x)>M_j\}|$. Earlier blocks lie above $M_j$, later blocks below, and the only level crossings near $M_j$ lie in block $j$. Immediately above $M_j$, the connector is linear with slope $-A_j=-a_jL_j$, and the bump does not cross the level. Thus the distribution function has derivative $-1/A_j$ on that side. Immediately below $M_j$, there are two additional bump crossings; the sum of their inverse slope magnitudes diverges as the level increases toward $M_j$, by the nondegenerate maximum of the sine-squared bump. The continuous inverse defining $f^*$ therefore has one-sided slopes $-A_j$ and $0$ at $s_j$. All these points are interior to $[0,1]$.

At an interior point with finite one-sided derivatives whose difference has magnitude $A$, the rescaled functions $(u(s+hz)-u(s))/h$ converge uniformly on compact $z$-intervals to a two-sided affine kink. For any integer $k\ge2$ its $k$th unit forward difference is a nonzero compactly supported piecewise linear function of $z$, of $L^p$ norm $c_{p,k}A>0$ (the affine part cancels). Restricting the original $k$th differences to the rescaled interval around the kink gives $$\liminf_{h\downarrow0}
 h^{-1-1/p}\|\Delta_h^k u\|_p\ge c_{p,k}A.$$ Apply this at each $s_j$ with $k=2$ for $p>1$ and $k=3$ for $p=1$. Since $A_j=2^j$ diverges, the endpoint Besov seminorm of $f^*$ is infinite. The result concerns membership itself, stronger than just the failure of a uniform operator bound.

# AI Usage

OpenAI Dot identified the endpoint and developed the logarithmic staircase and kink argument.

# AI Reviewers

An independent OpenAI Dot review checked the original endpoint, clipped logarithm estimates, height bands and critical finite-difference lower bound. No formal proof assistant was used.





Cianchi, Andrea. 2001. “Rearrangements of Functions in Besov Spaces.” *Mathematische Nachrichten* 230: 19–35.





Kolyada, Viktor I. 2007. “On Embedding Theorems.” In *Nonlinear Analysis, Function Spaces and Applications*, edited by Jiří Rákosník, 8:35–94. Institute of Mathematics, Academy of Sciences of the Czech Republic. <https://dml.cz/handle/10338.dmlcz/702492>.




