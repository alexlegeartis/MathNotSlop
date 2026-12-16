# Coincidence of Weak and Norm Riemann-Sum Limits in Spaces Containing $\ell_1$ (1988)

**Alexey Kravatskiy**  
Assisted by OpenAI Dot.  
Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/)  
December 16, 2026

## Original Conjecture

[Kadets, Hypothesis 1, printed p. 43 (1988)](https://www.mathnet.ru/links/2f0660af7dbc9e3bc8ea396f437585fc/ivm8015.pdf#page=6) formulated the conjecture. The [English restatement, Conjecture 1, p. 136 (1997)](https://link.springer.com/content/pdf/bbm:978-3-0348-9196-7/1#page=18) reads:

> If $X$ contains an isomorphic copy of $\ell_1$ but does not have the Schur property, then $X\notin\mathrm{COIN}$.

## The result

A real or complex Banach space containing an isomorphic copy of $\ell_1$ has the coincidence property for Riemann-sum limit sets if and only if it has the Schur property. Here the coincidence property means that every bounded $f:[0,1]\to X$ has the same weak and norm sequential limit sets $WI(f)$ and $I(f)$ of ordinary tagged Riemann sums along partitions of mesh tending to zero.

## Proof

The Schur property gives coincidence immediately. Otherwise choose a normalized weakly null sequence. Fix a closed subspace $Y\cong\ell_1$ and let $q:X\to X/Y$ be the quotient map. On a subsequence $(g_n)$ we have $\|qg_n\|\ge a>0$. Indeed, if distances to $Y$ tend to zero on a subsequence, approximate its terms in norm by elements of $Y$. The approximants are weakly null in $Y$ by Hahn–Banach, so by Schur they converge in norm, contradicting normalization.

Set $\varepsilon=a/16$. Start with $m_1=2$. Given $m_1,\ldots,m_j$, let $M_j=\sum_{n\le j}m_n$, take $N_j$ to be the least power of two at least $16M_j/\varepsilon$, and put $m_{j+1}=2N_j$. The $N_j$ divide all later $m_n$. Let $D_n$ be the midpoints of the $m_n$ equal subintervals of $[0,1]$, disjoint across $n$ by their distinct reduced denominators $2m_n$.

Index the coordinates of $\ell_1$ by $\{\ast\}\sqcup\bigcup_nD_n$, with unit vectors $e_\ast,e_t$. Fix an isomorphism $T:\ell_1\to Y$ with $\|Th\|\ge c\|h\|_1$ for some $c>0$. Put

$$
u_n=\frac1{m_n}\sum_{t\in D_n}e_t,\qquad
L=\frac4{c\varepsilon^2},\qquad
f(t)=
\begin{cases}
g_n+L T(u_n-e_t),&t\in D_n,\\
L T e_\ast,&t\notin\bigcup_nD_n .
\end{cases}
$$

The function is bounded and Borel, constant off a countable set. The equal partition tagged by $D_n$ has sum $g_n$, so $0\in WI(f)$.

For any tagged partition $P$, define $\alpha_t$ as the total length of intervals with tag $t\in\bigcup_nD_n$. Write $w_n=\sum_{t\in D_n}\alpha_t$, $w=\sum_n w_n$, $b=\max_n w_n$, and $A_j=\sum_{n\le j}w_n$, with $A_0=0$. Its sum is

$$
R(f,P)=\sum_n w_ng_n+LTh,\qquad
h=(1-w)e_\ast+\sum_n\left(w_nu_n-\sum_{t\in D_n}\alpha_te_t\right).
$$

If $1-w\ge\varepsilon$, then $\|h\|_1\ge\varepsilon$ from its $\ast$ coordinate. If $w-b\ge2\varepsilon$, take the first $j$ with $A_j\ge\varepsilon$, so $\varepsilon\le A_j\le\varepsilon+b\le w-\varepsilon$. Take the union $U$ of half-open $1/N_j$ grid cells whose closures are in the interior of an interval tagged in one of the first $j$ levels. There are at most $2M_j$ such intervals and at most $2/N_j$ of length is lost at each end, giving $|U|\ge A_j-8M_j/N_j\ge\varepsilon/2$. No later tag of $P$ lies in $U$. Each later $D_n$ has exactly $m_n|U|$ points in $U$, by the divisibility of the grids. Their coordinates in $h$ all equal $w_n/m_n$. Summing them gives $\|h\|_1\ge |U|(w-A_j)\ge\varepsilon^2/2$. In either case $\|R(f,P)\|\ge Lc\varepsilon^2/2-1=1$.

Otherwise $b>1-3\varepsilon$ and $w-b<2\varepsilon$. Applying $q$ kills the correction, so using a maximizing index gives

$$
\|R(f,P)\|\ge ab-(w-b)>a(1-3\varepsilon)-2\varepsilon\ge a-5\varepsilon>a/2 .
$$

Thus no sequence of tagged sums can converge in norm to zero. This proves the conjecture.

## Related Work

The original [1988 paper (p. 43)](https://www.mathnet.ru/links/2f0660af7dbc9e3bc8ea396f437585fc/ivm8015.pdf#page=6) constructs the corresponding failure in $\ell_1\oplus\ell_2$. The proof here does not assume that the copy of $\ell_1$ is complemented: the correction controls the mixed-scale case, and the quotient detects the nearly single-scale case. [Artstein and Kadets, Theorem 3.1 and Lemma 3.2 (2025)](https://doi.org/10.68381/jca32005) reuse the infratype selection lemma from the 1988 article for convexification of Minkowski averages, a different property. The present result does not address the coincidence property in spaces without $\ell_1$.

## AI Usage

OpenAI Dot (GPT-6.3 Astra, Max reasoning) developed the argument, located the sources, and drafted the proof.


## AI Reviewers

A separate OpenAI Dot review checked the quotient argument and the uniform separation of mixed and nearly single-level Riemann sums. There is no Lean formalization.
