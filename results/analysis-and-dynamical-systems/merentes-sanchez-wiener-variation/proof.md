# The questions

Write $V_p(t)=\sup\sum_i|f(t_i)-f(t_{i-1})|^p$, the supremum over partitions of $[0,t]$, with no $p$th root; $BV_p$ means $V_p(1)<\infty$. Merentes and Sánchez (Merentes and Sánchez 2011/2012, 181, 187) ask whether $f\in BV_p\cap\mathrm{Lip}_{\alpha/p}$ forces $V_p\in\mathrm{Lip}_\alpha$, $0<\alpha<1$, and request a continuous $g\in BV_p$ for $p>1$ such that

> no homeomorphism $\tau:[a,b]\to[a,b]$ makes $f=g\circ\tau$ differentiable.

Here $\mathrm{Lip}_\beta$ denotes $\beta$-Hölder continuity. The first answer is negative and the requested example in the second exists.

# A sharp modulus dichotomy

Let $\omega$ be a continuous, nondecreasing, nonzero concave modulus on $[0,1]$ with $\omega(0)=0$, and write $\omega_f(h)=\sup_{|s-t|\le h}|f(s)-f(t)|$. Let $M=\sup_{h>0}\omega(h)^p/h$.



**Theorem 1**. *If $M<\infty$, every $\omega_f\le\omega$ satisfies $$\omega_{V_p}(h)\le Mh+p\,\mathrm{osc}(f)^{p-1}\omega(h).$$ The guaranteed order $O(\omega)$ cannot be improved. If $M=\infty$, then for every target modulus $\eta$ positive on $(0,1]$, some $f\in BV_p$ with $\omega_f\le\omega$ satisfies $\limsup_{h\downarrow0}\omega_{V_p}(h)/\eta(h)=\infty$.*





*Proof.* If $M<\infty$, the variation on a subinterval of length $h$ is at most $Mh$ by summing the increment bounds. Fix $s<t$ and a partition up to $t$. If it contains $s$, the desired estimate follows. Otherwise, in the edge $u<s<v$ replace the right endpoint by $s$. Its cost decreases by at most $p\,\mathrm{osc}(f)^{p-1}\omega(t-s)$, and all edges strictly after $v$ cost at most $M(t-s)$. Take the supremum. The nondecreasing function $f(t)=\omega(1)-\omega(1-t)$ has modulus at most $\omega$ by subadditivity, and $V_p(t)=f(t)^p$. Across $[1-h,1]$ its variation increment is asymptotic to $p\omega(1)^{p-1}\omega(h)$. Concavity gives $h=O(\omega(h))$.

Now suppose $M=\infty$. Put $m_j=2^{-j}$. Take disjoint blocks $[2^{-j},2^{-j}+\ell_j]$ with $0<\ell_j<2^{-j-2}$ and $\eta(\ell_j)\le2^{-2j}$. Choose $\delta_j>0$ with $a_j=\omega(\delta_j)$ satisfying $a_j^p\le m_j/4$ and $a_j^p/\delta_j\ge4m_j/\ell_j$; the ratios are unbounded arbitrarily near zero. In block $j$ place $N_j=\lfloor m_j/(2a_j^p)\rfloor$ contiguous nonnegative triangular teeth of height $a_j$ and half-width $\delta_j$. They fit since $2N_j\delta_j\le\ell_j$. Set $f=0$ elsewhere. On a single tooth its increments are at most $\min(a_j,a_jh/\delta_j)\le\omega(h)$ by concavity. Points on distinct teeth have a zero between them; since values are nonnegative their difference is at most the larger of the two increments to zero. This also handles the origin.

For nonnegative $a,b$, $|a-b|^p\le a^p+b^p$. Thus inserting separating zeros between different teeth never decreases a partition sum. Each single tooth costs at most $2a_j^p$, and the bound is attained by its endpoints and peak. Consequently $V_p(1)\le\sum_j 2N_j a_j^p\le\sum_jm_j$, while appending the full partition of block $j$ to any partition of its past gives $$V_p(2^{-j}+\ell_j)-V_p(2^{-j})\ge2N_j a_j^p\ge m_j/2.$$ Division by $\eta(\ell_j)$ proves the assertion. ◻



In particular $\omega(h)=h^{\alpha/p}$ gives the negative answer. At $\alpha=1$ the first part gives the sharp exponent $1/p$, not Lipschitz regularity as asserted in (Merentes and Sánchez 2011/2012, Theorem 1(a)) for $p>1$. The missing point is that unrooted $p$-variation is superadditive across a cut, not generally additive. The reverse implication holds, since $|f(t)-f(s)|^p\le V_p(t)-V_p(s)$.

# An obstruction invariant under all time changes



**Theorem 2**. *For every concave modulus $\omega$ as above with $\omega(h)/h\to\infty$, there is $T$ with $\omega_T=O(\omega)$ in every $BV_p$, $p>1$, such that the upper absolute difference quotient of $T\circ\tau$ is infinite on a residual set for every interval homeomorphism $\tau$.*





*Proof.* Choose strictly increasing nonnegative integers $n_j$ with $2^{n_j}\omega(2^{-n_j})\ge j+1$. Define the uniformly convergent sparse Takagi series $$T(t)=\sum_{j\ge1}2^{-n_j}\operatorname{dist}(2^{n_j}t,\mathbb Z).$$ For $2^{-n_{j+1}}\le h\le2^{-n_j}$ its first $j$ terms contribute at most $jh$, and the ranges of the remaining terms total at most $2^{-n_{j+1}}\le h$. Concavity gives the prescribed modulus. Splitting instead at every dyadic scale yields $\omega_T(h)=O(h\log(e/h))$, so $T$ is $1/p$-Hölder and belongs to $BV_p$ for every $p>1$.

Every interval contains a dyadic interval $J$ of generation $k$. On its grid of generation $n_m+1$, later terms vanish. Terms with $n_j<k$ have constant total slope $c$ on $J$. For $k\le n_j\le n_m$ the successive tent derivatives are independent Rademacher signs on normalized Lebesgue measure on $J$ (they read distinct binary digits). The ordinary partition variation is $|J|\,\mathbb E|c+S_l|$, where $S_l$ is a sum of $l\to\infty$ such signs. Symmetry gives $\mathbb E|c+S_l|\ge\mathbb E|S_l|$. Interpolating the first, second and fourth moments and using $\mathbb E S_l^2=l$, $\mathbb E S_l^4\le3l^2$, gives $\mathbb E|S_l|\ge\sqrt{l/3}$.

Thus $T$, and hence $u=T\circ\tau$, has infinite ordinary variation on every interval. Each closed set $$E_m=\{x:\ |u(x)-u(y)|\le m|x-y|\ \text{for every }y\in[0,1]\}$$ has empty interior; otherwise $u$ would be Lipschitz on a subinterval. Every point with finite upper absolute difference quotient is in some $E_m$: boundedness of $u$ extends the local estimate away from that point. The complement of their union is residual. ◻



The ordinary Takagi series already gives existence; sparseness lets the modulus be prescribed. At the Lipschitz endpoint continuous functions of bounded variation can be reparametrized to have bounded derivative (Bruckner and Goffman 1976).

# Related Work

Breneis (Breneis 2020) already proved the arbitrary-target negative result for ordinary variation ($p=1$); no novelty is claimed there. The extension to $p>1$ must control increments crossing a partition cut. The time-change obstruction uses classical properties of Takagi series (Allaart and Kawamura 2011/2012); the strengthening preserves an arbitrary concave modulus strictly weaker than Lipschitz. Neither obstruction contradicts the Hölder reparametrization theorem of (Merentes and Sánchez 2011/2012).

# AI Usage

OpenAI Dot developed the threshold and examples, checked the ordinary-variation predecessor and prepared this note.

# AI Reviewers

An independent OpenAI Dot review checked the two source questions, the cut-edge estimate, monotone endpoint example, tooth counts, sparse Takagi variation and residual-set obstruction. No human or formal verification is claimed.





Allaart, Pieter C., and Kiko Kawamura. 2011/2012. “The Takagi Function: A Survey.” *Real Analysis Exchange* 37 (1): 1–54. <https://doi.org/10.14321/realanalexch.37.1.0001>.





Breneis, Simon. 2020. “On Variation Functions and Their Moduli of Continuity.” *Journal of Mathematical Analysis and Applications* 491 (2): 124349. <https://doi.org/10.1016/j.jmaa.2020.124349>.





Bruckner, A. M., and C. Goffman. 1976. “Differentiability Through Change of Variables.” *Proceedings of the American Mathematical Society* 61: 235–41.





Merentes, Nelson, and José L. Sánchez. 2011/2012. “BV$_p$-Functions and Change of Variable.” *Real Analysis Exchange* 37 (1): 177–88. <https://doi.org/10.14321/realanalexch.37.1.0177>.




