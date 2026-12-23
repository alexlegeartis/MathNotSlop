# The original question

For a continuous map $\gamma:[0,\infty)\to\mathbb R^2$ with image of nonempty interior, its footprint at time $t$ is $K_t=\gamma([0,t])$. Bochi and Milet (Bochi and Milet 2016) construct such a curve with $C^\infty$ Jordan boundaries $\partial K_t$, each containing $\gamma(t)$ and tangent everywhere to a common line field $\Lambda$ on $\mathbb R^2\setminus\{\gamma(0)\}$. They ask for the “optimal moduli of regularity” of the field and the curve, in particular local Hölder regularity for each ([§1, p. 2](https://arxiv.org/pdf/1407.5204v1#page=2)).

For this note a modulus $\omega$ is continuous, nondecreasing and concave, with $\omega(0)=0$ and $\omega(r)>0$ for $r>0$. Local $\omega$ continuity allows a multiplicative constant on each neighborhood, for every pair of points there. Within these standard classes the two exact, separate answers are: $$\begin{aligned}
 \gamma\text{ can have modulus }\omega
 &\quad\Longleftrightarrow\quad
 \lim_{r\downarrow0}\frac{\omega(r)}{r^\alpha}=\infty
                    \quad\text{for every }\alpha>0,\\
 \Lambda\text{ can have modulus }\omega
 &\quad\Longleftrightarrow\quad
 \int_0 \frac{dr}{\omega(r)}<\infty .
\end{aligned}$$ The conditions concern the positive times and punctured plane, respectively. They are not a simultaneous criterion for arbitrary prescribed pairs. The separate all-subinterval convexity question is not involved. The filling and gluing constructions are Bochi and Milet’s; the changes below concern their subdivision and clock estimates.

# Why the time modulus must dominate every power

Put $A(t)=|K_t|$ and $\mu=dA$. The sets $K_t$ are nested, and $$K_t\setminus K_s\subseteq\gamma([s,t]) \qquad (s<t).
 \tag{1}$$ Continuity of the curve and the disk area bound imply that $A$ is continuous, so $\mu$ is atomless. Choose a positive time $\tau\in\operatorname{supp}\mu$ with $A(\tau)>0$ and a compact interval $I$ about $\tau$ on which the curve has the proposed local modulus. In all estimates below its multiplicative constant is absorbed into constants independent of the two times.

Put $p=\gamma(\tau)$. In axes horizontal along $\Lambda(p)$ choose a small rectangle in which the tangents to $\Lambda$ all have slope of absolute value at most one. Choose it small enough that $\partial K_\tau$ crosses it as a single smooth left-to-right graph, away from the top and bottom. Shrink $I$ so that $\gamma(I)$ lies in a fixed much smaller disk strictly inside this rectangle. By (1), outside the small disk every $K_t$ for $t\in I$ agrees with $K_\tau$. Inside the rectangle, therefore, each boundary enters and leaves through the same two fixed side points. Any component of the boundary inside must travel strictly monotonically in horizontal coordinate because it has nonvertical tangent. It cannot be closed inside the rectangle, touch the other sides, or revisit one side. There is exactly one graph $y=f_t(x)$ on a fixed closed horizontal interval. Orient the vertical coordinate so that the footprint lies below it. The graphs are ordered and their Lipschitz constants are uniformly at most one. In particular $$A(t)-A(s)=\int (f_t(x)-f_s(x))\,dx,\qquad s\le t\text{ in }I .
 \tag{2}$$ The graph map is continuous in the uniform norm: each sequence of the equi-Lipschitz bounded graphs has a uniformly convergent subsequence, and Hausdorff continuity of $K_t$ identifies its limit uniquely with $f_t$. Indeed differing graph heights would give a point strictly between the graphs, inside the rectangle, contradicting Hausdorff convergence of their subgraphs. Away from the small disk all the graphs agree.

Let $E=\operatorname{supp}(\mu|_I)$. For any fixed integer $k\ge1$, the sets where $\|f_t^{(k)}\|_\infty\le N$, $N=1,2,\ldots$, are closed in $E$ and cover it. Closedness follows by expressing the bound as $|\Delta_h^k f_t(x)|\le N|h|^k$ for every forward difference inside the chart. Baire’s theorem on $E$ gives an open subinterval $U$ strictly inside $I$ with $\mu(U)>0$ and a uniform $N$ on $E\cap U$. Using the support of the area-growth measure, rather than all of time, ensures that this interval has positive growth.

For $s,t\in E\cap U$, (1) confines $g=f_t-f_s$ to a horizontal interval of length $O(\omega(t-s))$. Its derivatives of order below $k$ vanish at the left endpoint of its support and $\|g^{(k)}\|_\infty\le2N$. Taylor’s theorem and (2) give $A(t)-A(s)\le C_k\omega(t-s)^{k+1}$. On a closed interval $J\subset U$ with $\mu(J)>0$ the same estimate holds for arbitrary $s,t\in J$: replace the endpoints by the first and last points of $E$ between them, since $A$ is constant in the complementary intervals and continuous. Partitioning $J$ into $O(1/r)$ pieces of lengths at most $r$ yields $\omega(r)\ge c_k r^{1/(k+1)}$ for every sufficiently small $r$. Given $\alpha>0$, take $1/(k+1)<\alpha$.

# Realizing every time modulus in this class

Use Bochi and Milet’s unchanged equal vertical $n_j$-slicing followed by horizontal bipartition at depth $j$ (Definitions 2.4 and 2.6). The horizontal width of every essential depth-$k$ lune is a fixed initial width times $(2/3)^k$. Define $P_k=\prod_{j=1}^k n_j$. A depth-$k$ gap is the original gap times $k$ cutoffs divided by $P_k$. The $j$th cutoff is rescaled from the fixed transition on a width proportional to $(2/3)^{j-1}$. For each fixed derivative order $m$, the product rule bounds every such gap in $C^m$ by $$C_m(k+1)^m(3/2)^{km}/P_k.
 \tag{3}$$ Indeed at most $m$ factors have derivatives and the sum of their orders is $m$; all undifferentiated cutoffs are at most one. As soon as $n_j\to\infty$ these bounds are exponentially summable for each fixed $m$, regardless of how slowly $n_j$ diverges.

This summability substitutes for their stronger Eq. (2.1). A child lower ceiling differs from its parent’s by a multiple of the parent gap, with coefficient between zero and one, plus at most one half-slice gap at the child depth. Thus (3) gives uniform Cauchy tails in every fixed $C^m$ for the lower and upper ceilings, and these share the same limit on each branch. The same estimates give continuity in each $C^m$ on Cantor times and, since the adjacent endpoint ceilings agree, on the bridges as well (Lemmas 2.10–2.15). All gaps and lower-ceiling slopes are uniformly bounded, and the gap thickness is $O(P_k^{-1})$. Thus the actual Euclidean diameter of the essential lune is $O((2/3)^k)$. The original cell containment, uniform Peano-curve convergence and surjectivity arguments (Lemmas 2.19–2.25) now apply unchanged.

Every depth-$k$ time cell and every gap created at that depth has length $\delta_k=\prod_{j=1}^k(4n_j-1)^{-1}$. A bridge created at depth $j$ follows a fixed ceiling across horizontal distance $O((2/3)^{j-1})$. Use a fixed rescaled smooth increasing parametrization, so its speed is $O((2/3)^{j-1}/\delta_j)$. The depth-$k$ partition consists of depth-$k$ cells and older bridges, each of length at least $\delta_k$. A time interval of length less than $\delta_k$ meets the interiors of at most two pieces. In a depth-$k$ cell its displacement is at most that cell’s Euclidean diameter, and on an older bridge it is at most $C(2/3)^{j-1}\delta_k/\delta_j\le C'(2/3)^k$, since $\delta_k/\delta_j\le3^{-(k-j)}$. This gives the same bound across the common endpoint of two neighboring pieces.

Write $H(x)=-\log\omega(e^{-x})$. The required power domination is exactly $H(x)=o(x)$. Choose nondecreasing $b_k\ge \log3$ tending to infinity sufficiently slowly that $H((k+1)b_k)\le k\log(3/2)$ for every large $k$. Such a sequence exists by first fixing each integer value of $b_k$ and waiting for its inequality to hold at all subsequent $k$. Take $n_j=\lfloor(e^{b_{j-1}}+1)/4\rfloor$. Then $n_j\to\infty$ and $-\log\delta_{k+1}\le(k+1)b_k$, whence $\omega(\delta_{k+1})\ge(2/3)^k$. For $\delta_{k+1}\le r<\delta_k$ the displacement bound above is therefore $O(\omega(r))$. This is the actual Peano clock. The two-lune, finite-cylinder and locally finite annular concatenations in Propositions 3.1–3.2 and the final gluing preserve this local modulus, as do the affine time rescalings and the polar diffeomorphism.

# The exact field condition

If $\int_0 dr/\omega(r)=\infty$, a locally $\omega$-continuous common field has unique integral graphs in every nonvertical chart: the difference of two graphs through one point satisfies $|g'|\le C\omega(|g|)$, and integrating its reciprocal from zero would take infinite time. Intersecting smooth footprint boundaries must then coincide by continuation around their connected curves. Every point of a positive-area boundary $C_t$ is visited by time $t$, and at its time of visit $s>0$ is on $C_s$, hence $C_s=C_t$. Visiting two distinct points of $C_t$ therefore requires a nontrivial interval of times of that same boundary, by nesting. This is impossible for the uncountably many distinct boundaries implied by continuous growth of area. This is the Osgood obstruction.

For the converse, choose a subordinate function $\theta=o(\omega)$ near zero, positive and nondecreasing with $\theta(r)/r$ nonincreasing, such that $$\int_0\frac{dr}{\theta(r)}<\infty,\qquad
 \theta(r)\le r(\log(1/r))^2.
 \tag{4}$$ Here is an explicit selection. Write $B(u)=e^u\omega(e^{-u})$. It increases to infinity and $1/B$ is integrable at infinity. Choose increasing thresholds $X_j$ so sparse that the integral of $1/B$ over $\{B\ge X_j\}$ is at most $2^{-j}$. Let $\ell$ be nondecreasing and unbounded with $\ell(x)/x$ nonincreasing by ramping from $j$ to $j+1$ proportionally to $x$ on $[X_j,(1+1/j)X_j]$ and otherwise keeping it constant. Then $\ell(B)\le1+\sum_j \mathbf{1}_{\{B\ge X_j\}}$ and $\ell(B)/B$ is integrable. Take $\theta(r)$ to be the minimum of $\omega(r)/\ell(\omega(r)/r)$ and $r(\log(1/r))^2$ for small $r$. Both have the desired monotonicity and quotient condition, and reciprocal integrability follows by bounding the reciprocal of the minimum by the sum of the reciprocals.

A smooth flat cutoff can be made with derivative controlled by $\theta$. Set $G(u)=e^u\theta(e^{-u})$, a nondecreasing function bounded by $u^2$ at infinity. Smooth it from below by a unit one-sided convolution to obtain $h$ with $G(u-1)\le h(u)\le G(u)$ and every derivative $O_m(u^2)$. Invert $x=\int_u^\infty dv/h(v)$ to get $b(x)=\exp(-u(x))$. Then $b'(x)=b(x)h(u(x))\le\theta(b(x))$, and all derivatives vanish at zero, since each is $e^{-u}$ times a polynomial in $h$ and its derivatives. Continue this germ smoothly and increasingly for $x>0$. The transition $$\eta(s)=\frac{b(s)}{b(s)+b(1-s)}\qquad (0<s<1),$$ extended constantly at both ends, is smooth and increasing, and both $w=\eta$ and $w=1-\eta$ satisfy $|w'|\le C\theta(w)$. Near each zero this follows from $b'\le\theta(b)$, comparability of the transition to the small $b$, and $\theta(Cr)\le C\theta(r)$ for $C\ge1$; away from zeros it follows by boundedness. Extend $\theta$ constantly beyond its small-argument range. Use rescalings of this transition for the bipartition cutoff and the two initial lune gaps, normalized to at most one.

As before each depth-$k$ gap $q$ is a product of the original gap and the rescaled cutoffs, times $P_k^{-1}$. The inequality $c\theta(w)\le\theta(cw)$ for $0\le c\le1$ and the product rule give $|q'|\le C(3/2)^k\theta(q)$, also for any fixed multiple between zero and one of that gap. Choose the permissible $n_k$ so large that $\theta(a)\le4^{-k}\omega(a)$ for $0\le a\le\|G_0\|_\infty/P_k$, where $G_0$ is the initial lune gap. This is possible since $\theta=o(\omega)$, and does not interfere with the original convergence bounds. These depth-$k$ gaps then cost at most $C(3/8)^k\omega(q)$.

Between two finite ceiling boundaries at any depth, group the complete children recursively. At each depth at most two parents are only partly covered, the ones at the boundary cuts. In each such parent the consecutive complete children consist of a run of whole vertical slices and at most two unpaired half-slices. The whole slices combine into one constant multiple of the parent gap, while the two half-slices are child gaps. Hence there are at most six nonnegative gap terms per depth. Each term is at most the total difference $D$ at that argument. Summing the geometric estimates, with the parent terms at the preceding depth, gives $|D'|\le C\omega(D)$. This passes to arbitrary ceiling pairs by the original $C^1$ convergence of endpoint ceilings and equality of ceilings on the intervening bridges.

This proves the vertical comparison of slopes. To compare two different angles, first follow one graph and then adjust its height. The horizontal Lipschitz bounds for the slopes and the heights on each compact annular stack come from uniform $C^2$ bounds. Vertical segments crossing the two-lune interface or finitely many annular boundaries can be split there; concavity and monotonicity give the same local modulus with changed constants. The smooth polar change of coordinates preserves it. This completes the sufficiency of the field condition. In particular any $\omega(r)=r^\alpha$, $0<\alpha<1$, is possible for the field, but no positive Hölder exponent is possible for the curve.

# Sharp simultaneous logarithmic moduli

The two criteria do not automatically give a simultaneous choice. For field modulus $\omega_F(r)=r(\log(1/r))^p$, $p>1$, and time modulus $\omega_T(r)=(\log(1/r))^{-\beta}$, the exact simultaneous criterion is $\beta\le p-1$.

For necessity, a nonnegative difference $g$ of two ceilings satisfies $|g'|\le C\omega_F(g)$ and vanishes off an interval of width $O(\omega_T(\delta))$, with $\delta$ elapsed time. Integrating from a zero gives $\int_0^{g(x)}du/\omega_F(u)\le C'\omega_T(\delta)$. Hence the area increment is at most $$C''\omega_T(\delta)
        \exp\bigl(-c\omega_T(\delta)^{-1/(p-1)}\bigr).$$ For $\beta>p-1$ this is $o(\delta)$ uniformly in a small growth window, and partitioning contradicts positive growth.

For the endpoint put $a=1/(p-1)$ and use the smooth flat transition $$\Phi_L(s)=
 \frac{\exp(-Ls^{-a})}{\exp(-Ls^{-a})+\exp(-L(1-s)^{-a})},
 \qquad 0<s<1,\quad L\ge1,$$ extended constantly at both ends. For $w=\Phi_L$ or $1-\Phi_L$, $$|w'|\le C L^{1-p}w(L+\log(1/w))^p,\qquad
 \|w\|_{C^m}\le C_m L^m.
 \tag{5}$$ To see the first bound for $\Phi_L$ on $s\le1/2$, put $f=s^{-a}$ and $f_*=(1-s)^{-a}$. The relative derivative is $(1-w)L(|f'|+|f_*'|)$, with $|f'|=a f^p$ and $f_*$ bounded. Also $\log(1/w)\ge L(f-f_*)$. On $s\ge1/2$ the factor $1-w\le e^{-L(f_*-f)}$ absorbs polynomial growth of the derivatives. Reflection handles $1-\Phi_L$. For the second bound use the chain rule on the logistic function of $L(f-f_*)$: the derivatives of $f,f_*$ are bounded in a central compact interval, and near either endpoint all their polynomial growth is absorbed by the exponential decay of every positive-order logistic derivative.

Use $L_k=(3/2)^{k/(p-1)}$ and $n_k=\lceil\exp(L_k-L_{k-1})\rceil$ at depth $k\ge1$. Use the rescaled cutoff $\Phi_{L_k}$ at that level and $\Phi_{L_0}$ for the starting gap. Then $\log P_k=L_k+O(k)$, with the same estimate for $-\log\delta_k$. By (5) the fixed-order gap bound (3) only gains a factor $L_k^m$ and remains summable. The clock gives displacement $O((2/3)^k)=O(L_k^{-(p-1)})$ in each bin $[\delta_{k+1},\delta_k)$, which is the desired time modulus.

For the field, the relative derivative of a complete gap $q$ is a sum of the relative derivatives of its cutoff factors $w_j$, including the root factor. The spatial rescaling $(3/2)^j$ cancels $L_j^{1-p}$ in (5), giving $$|q'|/q \le C\sum_{j=0}^k(L_j+\log(1/w_j))^p
        \le C'(1+\log(1/q))^p.$$ We used $\sum_{j\le k}L_j=O(L_k)$ and $\log(1/q)=\log P_k+\sum_j\log(1/w_j)$ after normalizing the root gap to at most one. A multiple at most one of a gap obeys the same estimate. In the complete-gap decomposition between two ceiling boundaries, let $d$ be the total gap at the given angle. A term at depth $k$ has amplitude at most $Ce^{-L_{k-1}}$ (the parent block accounts for the shift). There are $O(1+\log\log(1/d))$ terms before the level $L_{k-1}\ge4\log(1/d)$. For these $N$ terms concavity gives total derivative bound $CN\omega_F(d/N)=O(\omega_F(d))$. For the subsequent levels there are at most six terms per level; their bounds sum to $O(d^2)$ by geometric growth of $L_k$. This proves the vertical field estimate. The same limit to arbitrary ceiling pairs, horizontal graph comparison, and annular gluing finishes the simultaneous endpoint. No general simultaneous characterization is claimed.

# AI Usage

OpenAI Dot derived the support-measure obstruction, the time bound including connecting bridges, and the non-Osgood cutoff construction. The original filling and gluing are due to Bochi and Milet. No numerical search or formal verification was used.

# AI Reviewers

Independent OpenAI reviewers checked the local chart and support-restricted Baire argument, the exact slow-clock convergence and bridge bounds, the subordinate non-Osgood modulus and ceiling-gap grouping, and the sharp simultaneous logarithmic threshold, including its endpoint.





Bochi, Jairo, and Pedro H. Milet. 2016. “Peano Curves with Smooth Footprints.” *Monatshefte Für Mathematik* 180: 693–712. <https://doi.org/10.1007/s00605-016-0899-8>.




