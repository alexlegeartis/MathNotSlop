::: slopquestion
Let $m_j$ be meromorphic functions mapping both half-planes strictly into themselves, with the number of poles in every positive-length subinterval $J\subset I\subset\mathbb R$ tending to infinity. For fixed $g$ analytic near $I$ and each open complex neighborhood $U$ of $J$, the two questions ask whether $$\#\{\text{zero of }(m_j-g)\text{ in }U\}\to\infty$$ and whether, with a constant independent of $j$, $$\left|\#\{\text{zero of }(m_j-g)\text{ in }U\}
 -\#\{\text{pole of }m_j\text{ in }U\}\right|\le C .$$
:::

# Rational counterexample to the first assertion

Fix $I=(-1,1)$, $J=[-1/2,1/2]$, and $U=\{z:|z|<1\}$. We use Nevanlinna functions in the strict sense of the question. Set $$B(z)=\frac{z-2i}{z+2i},\qquad
 m_j(z)=i\frac{1+B(z)^j}{1-B(z)^j},\qquad g(z)=i .$$ These are rational functions with removable value $-i$ at $-2i$. For nonreal $z$, the sign of $\operatorname{Im}m_j(z)$ is that of $1-|B(z)|^{2j}$, which is the sign of $\operatorname{Im}z$. At real $x$, all finite poles are simple and satisfy $B(x)^j=1$. Since the continuous phase $\theta(x)$ of $B(x)$ satisfies $\theta'(x)=4/(x^2+4)$, for every positive-length subinterval $K\subset I$, $$\lim_{j\to\infty}\frac{\#\{\text{poles of }m_j\text{ in }K\}}j
 =\frac1{2\pi}\int_K\frac{4\,dx}{x^2+4}>0 .$$ Endpoint conventions alter each count by at most two. However $$m_j-i=\frac{2iB^j}{1-B^j}$$ has its only finite zero at $2i$, outside $U$. Thus both assertions fail in the literal scope, even for rational $m_j$.

# Arbitrarily many extra zeros for a real Nevanlinna target

::: theorem
**Theorem 1**. *For any nonnegative sequence $A_j$, there exist rational strict Nevanlinna functions $m_j$ and a fixed meromorphic strict Nevanlinna function $g$, real-valued and analytic near $I$, such that:*

1.  *the normalized pole count on every positive-length $K\subset I$ tends to $|K|$;*

2.  *$m_j\to g$ locally uniformly on $\mathbb C\setminus\mathbb R$;*

3.  *in the fixed disk $U$, the number of distinct real zeros of $m_j-g$ exceeds the number of poles of $m_j$ by more than $A_j$.*
:::

::: proof
*Proof.* Put $a_k=k+3$, $c_k=2^{-k}$, and $$g(z)=\sum_{k\ge1}\frac{c_k}{a_k-z}.$$ The series converges locally uniformly away from its discrete poles. All its coefficients are positive, so it has the required strict half-plane signs and is real on $I$. It is analytic near the closed unit disk.

For each $j$, let $$P_j=\{l/j:l\in\mathbb Z,\ -j<l<j\},\qquad
 H_j(z)=\sum_{p\in P_j}\frac1{p-z}.$$ There are $2j-1$ grid points, all in $U$, and their count in $K$ is $j|K|+O(1)$. Choose an integer $L_j\ge2j+A_j+1$, and choose $L_j$ distinct real points $t_h$ in $(-1/2,1/2)\setminus P_j$. Around them choose disjoint closed intervals $[u_h,v_h]$ inside this latter set, each containing exactly one chosen point in its interior. Define the proper rational function $$r_j(z)=
 \frac{\prod_{h=1}^{L_j}(z-t_h)}
 {\prod_{k=1}^{L_j+1}(a_k-z)}
 =\sum_{k=1}^{L_j+1}\frac{d_{j,k}}{a_k-z}.$$ The partial-fraction coefficients $d_{j,k}$ are real. The endpoint signs of $r_j$ on every chosen interval are opposite. Let $\delta_j=\min_h\{|r_j(u_h)|,|r_j(v_h)|\}>0$.

Choose $\lambda_j>0$ so small that $$|\lambda_j d_{j,k}|\le 2^{-j-1}c_k\quad (1\le k\le L_j+1).$$ Choose $M_j\ge\max(j,L_j+1)$ sufficiently large that the tail $T_j(z)=\sum_{k>M_j}c_k/(a_k-z)$ satisfies $\sup_{x\in J}|T_j(x)|\le \lambda_j\delta_j/4$. Choose $\eta_j>0$ such that$$\eta_j(2j-1)\le2^{-j},\qquad \eta_j\max_h\{|H_j(u_h)|,|H_j(v_h)|\}\le\lambda_j\delta_j/4.$$ Finally set $$m_j(z)=\sum_{k=1}^{M_j}\frac{c_k}{a_k-z}
       +\lambda_j r_j(z)+\eta_jH_j(z).$$ Every coefficient at a real pole is strictly positive in this reciprocal convention. Consequently $m_j$ is a rational strict Nevanlinna function. Its only poles in $U$ are the $2j-1$ grid points, so the normalized density is exactly as stated.

At each chosen endpoint the error in replacing $m_j-g$ by $\lambda_jr_j$ is at most $\lambda_j\delta_j/2$. The opposite signs therefore persist. The intermediate value theorem gives one distinct real zero in each interval. None is a pole. Thus the excess is at least $L_j-(2j-1)>A_j$. The zero count in the disk is finite since the difference extends meromorphically past its closure and is not identically zero.

On any compact $E\subset\mathbb C\setminus\mathbb R$ at distance $d>0$ from $\mathbb R$, the three differences have bounds $$|\lambda_j r_j|\le 2^{-j-1}/d,\quad
 |\eta_jH_j|\le 2^{-j}/d,\quad
 |T_j|\le d^{-1}\sum_{k>M_j}c_k .$$ All tend to zero uniformly. This proves local uniform convergence and finishes the proof. ◻
:::

# The real-target repair of the first assertion

For a meromorphic function mapping both half-planes strictly into themselves, its finite real values are real by continuity. Every real pole must be simple with negative residue: Schwarz reflection gives a real leading Laurent coefficient $b$, and the leading imaginary part along $z=p+re^{i\theta}$, $0<\theta<\pi$, is $-b r^{-d}\sin(d\theta)$. For $d\ge2$ it changes sign, while $d=1$ forces $b<0$.

Hence on each interval between consecutive real poles, $m_j$ tends to $-\infty$ at the left endpoint and $+\infty$ at the right. If $g$ is real-valued and analytic on $I$, it is finite near these poles and $m_j-g$ has a real zero in each such gap. The pole-count premise gives arbitrarily many such gaps in any positive-length compact interval inside $J$. This proves the first assertion under the real-target hypothesis. The preceding theorem shows that the same hypothesis does not repair the second.

# Related literature and scope

The exact 2015 source [@marletta2015] specifies only that $g$ is analytic near $I$, not real-valued on $I$. Its final sentence reports the case of existing normalized pole-density limits as known, without stating additional hypotheses. Both examples above satisfy these limits on every positive-length subinterval, so that statement cannot hold in its literal printed generality. We do not infer the hypotheses of the prior unnamed result. The Cayley transform, interlacing and partial-fraction decomposition are standard. The stronger construction keeps all pole coefficients positive while permitting arbitrarily many prescribed sign changes of the difference from a fixed target. The organizer's problem index lists the question without an update. Targeted searches of later publications and solution collections did not locate an exact earlier resolution; this is not a claim of exhaustive priority.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed both rational constructions and the real-target distinction, checked the exact primary problem statement and screened related literature and current solution archives. The proof uses elementary analytic arguments; no numerical evidence or formal verification is asserted. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot mathematical reviewer verified both constructions, the strict half-plane signs, the rational phase pole count, the real-target partial-fraction positivity and endpoint sign preservation, and the classical interlacing repair. This is AI review, not independent human peer review.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
