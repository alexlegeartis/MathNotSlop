# Nonconvex Riemann-Sum Limit Sets in $c_0$ (1987)

**Alexey Kravatskiy**  
Assisted by OpenAI Dot.  
Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/)  
December 16, 2026

## Original Question

For bounded $f:[0,1]\to X$, let $I(f)$ be all norm limits of ordinary Riemann sums

$$
R(f,P)=\sum_{i=1}^s(x_i-x_{i-1})f(t_i),
\qquad 0=x_0<\cdots<x_s=1,\quad t_i\in[x_{i-1},x_i],
$$

along tagged partitions $P$ whose mesh tends to zero. [V. Kadets, 1987, printed p. 13](https://www.researchgate.net/profile/Vladimir-Kadets/publication/255685950_Riemann_integral_sums_and_Banach_space_geometry/links/0deec525044316d1ef000000/Riemann-integral-sums-and-Banach-space-geometry.pdf#page=2) listed $c_0$ as an unsettled case of the convexity question. Kadets and Kadets returned to the question in their [1997 book, Appendix, pp. 131 and 138](https://link.springer.com/content/pdf/bbm:978-3-0348-9196-7/1#page=13); [Rodríguez's 2016 preprint, Problem 3.3, p. 9](https://arxiv.org/pdf/1607.07787v1#page=9) asks it explicitly:

> Is the set $I(f)$ convex for any bounded function $f:[0,1]\to c_0$?

## The result

**Theorem 1.** There is a bounded Borel $f:[0,1]\to c_0$, zero off a countable set, for which $I(f)=[0,e_1]\cup[0,e_2]$. Hence $I(f)$ need not be convex.

**Theorem 2.** Let $E$ be a separable Banach space and let $K\subset E$ be nonempty, bounded, and norm closed, with $[0,v]\subset K$ for all $v\in K$. There is a bounded Borel $f:[0,1]\to E\oplus_\infty c_0$, zero off a countable set, for which $I(f)=K\times\{0\}$.

### The construction

Choose a sequence $v_n\in K$ with every tail dense in $K$. Starting from $m_1=2$, put $M_j=\sum_{n\le j}m_n$, take $N_j$ to be the least power of two at least $2^{j+10}M_j$, and put $m_{j+1}=2N_j$. Each $N_j$ divides all subsequent $N_k$ and $m_n$. Let $D_n$ be the $m_n$ midpoints of the corresponding equal subintervals of $[0,1]$. The sets $D_n$ are disjoint, since reduced denominators are $2m_n$ within a level and distinct between levels.

Let $\mathcal U_j$ be the finite family of unions of half-open cells of the $N_j$-cell grid on $[0,1)$. Use pairs $(j,U)$ with $U\in\mathcal U_j$ to index $c_0$. At $t\in D_n$ put

$$
f(t)=(v_n,g(t)),\qquad
g(t)_{(j,U)}=\mathbf 1_{\{j<n\}}\bigl(\mathbf 1_U(t)-|U|\bigr).
$$

Here $|U|$ is Lebesgue measure. Set $f=0$ outside the union of the $D_n$. Each $g(t)$ has finite support, since only finitely many finite families $\mathcal U_j$ are active; $f$ is bounded and Borel. The midpoint partition at level $n$ gives exactly $(v_n,0)$: for $j<n$ each $U$ contains exactly $m_n|U|$ of those midpoints, whereas coordinates with $j\ge n$ are inactive. Thus $K\times\{0\}\subset I(f)$.

For a tagged partition $P$, let $w_n$ be the total length of the intervals with a tag in $D_n$ and put $w=\sum_n w_n\le 1$, $A_j=\sum_{n\le j}w_n$, and $\eta_j=8M_j/N_j\le2^{-(j+7)}$. Because each tag can occur in at most two intervals, there are at most $2M_j$ intervals tagged in the first $j$ levels, and $A_j\le2M_j\operatorname{mesh}(P)$.

**Lemma 3.** For every $P$ and $j$ there is a $U\in\mathcal U_j$ such that $|U|\ge A_j-\eta_j$ and $R(f,P)_{(j,U)}=-|U|(w-A_j)$.

**Proof.** Take the union of grid cells whose closures lie in the interior of an early-tagged interval. At most $2/N_j$ of length is lost at each of its two ends; summing over at most $2M_j$ intervals proves the measure bound. No later tag lies in this union, including tags at shared endpoints. Early tags contribute zero to coordinate $(j,U)$ by the definition of $g$; later tags contribute $-|U|$ times their interval lengths. $\square$

**Lemma 4.** If a sequence of sums converges in norm along partitions of shrinking mesh, the auxiliary limit is zero and $w-\max_n w_n\to0$.

**Proof.** Fix $(j,U)$. For each $k>j$ the same $U$ belongs to $\mathcal U_k$. The two corresponding coordinates of a sum differ by at most $A_k$, which tends to zero for fixed $k$. In the auxiliary limit $(j,U)$ thus agrees with infinitely many distinct coordinates $(k,U)$, so it is zero because the limit belongs to $c_0$.

If $w-b\ge2\delta>0$ along a subsequence, where $b=\max_n w_n$, take the first $j$ with $A_j\ge\delta$. Then $j\to\infty$ since $A_j\le2M_j\operatorname{mesh}(P)$ for fixed $j$. Minimality gives $A_j\le\delta+b\le w-\delta$. Lemma 3 supplies an auxiliary coordinate of magnitude at least $(\delta-\eta_j)\delta\ge\delta^2/2$ eventually, contradicting convergence to zero in the auxiliary norm. $\square$

**Proof of Theorem 2.** Choose an index $n$ of maximal weight, allowing $n$ to depend on $P$. With $B=\sup_{v\in K}\|v\|$,

$$
\left\|\sum_k w_kv_k-wv_n\right\|\le 2B(w-\max_k w_k).
$$

Since $0\le w\le1$ and $wv_n\in K$, Lemma 4 and closedness give the reverse inclusion $I(f)\subset K\times\{0\}$. $\square$

**Proof of Theorem 1.** Take $E=\ell_\infty^2$ and $K=[0,e_1]\cup[0,e_2]$, identifying the two $E$ coordinates with the first coordinates of $c_0$. $\square$

In fact the midpoint is at least $1/100$ from every tagged sum in this example. A sum closer than that gives weight greater than $0.49$ to each type of level, according to the axis of $v_n$ (zero vectors may be assigned either type). Thus $w>0.98$ and no individual level has weight exceeding $0.51$. At the first $j$ with $A_j\ge1/4$ we have $A_j\le0.76$ and $w-A_j>0.22$. Lemma 3 then gives a coordinate of magnitude greater than $0.24\cdot0.22$, a contradiction. An isomorphic embedding of $c_0$ into any Banach space preserves convergence of the sums and nonconvexity of the limit set.

## Related Work

[V. Kadets, Theorem 2 (1988)](https://www.mathnet.ru/links/2f0660af7dbc9e3bc8ea396f437585fc/ivm8015.pdf#page=2), also [Kadets and Kadets, Theorem 5, p. 133](https://link.springer.com/content/pdf/bbm:978-3-0348-9196-7/1#page=15), proves that weak sequential limit sets are always convex precisely in spaces without an isomorphic copy of $\ell_1$. The space $c_0$ contains no such copy because it has separable dual and $\ell_1$ does not; use Hahn–Banach to pass from the separable dual to the dual of any closed subspace. Theorem 1 thus also refutes Kadets's [Hypothesis 2, p. 45 (1988)](https://www.mathnet.ru/links/2f0660af7dbc9e3bc8ea396f437585fc/ivm8015.pdf#page=8), repeated as [Conjecture 2, p. 138 (1997)](https://link.springer.com/content/pdf/bbm:978-3-0348-9196-7/1#page=20), that weak and norm convexity of Riemann-sum limit sets are equivalent Banach-space properties.

The earlier [Kadets–Kadets result, Theorem 2 (1984)](https://www.mathnet.ru/eng/mzm5631) gives a nonconvex example in $\ell_1$, not $c_0$. [Slobodianiuk, arXiv:2308.03178, p. 2 (2023)](https://arxiv.org/pdf/2308.03178#page=2) records the $c_0$ question while treating a different, Hausdorff limit notion for multifunctions. The result here uses ordinary tagged sums and norm convergence. [Kadets (1991), pp. 60–67](https://www.researchgate.net/publication/258222618_The_starness_of_the_domain_of_limits_of_Riemann_integral_sums_of_a_vector-valued_function) showed that such limit sets in separable spaces are star-shaped. Theorem 2 realizes bounded closed star-shaped sets in a prescribed complemented summand. [Artstein and Kadets, Theorem 3.1 (2025)](https://doi.org/10.68381/jca32005) characterize spaces in which Minkowski averages of arbitrary bounded sets approach their convex hulls in Hausdorff distance. That uniform convexification property does not characterize the tagged sums of a fixed function. We do not characterize the full class of spaces with convex norm limit sets.

## AI Usage

OpenAI Dot (GPT-6.3 Astra, Max reasoning) developed the construction, located the sources, and drafted the proof.

## AI Reviewers

A separate OpenAI Dot review independently checked the auxiliary-coordinate limit, the dyadic cut bound, and the exact realization theorem.
