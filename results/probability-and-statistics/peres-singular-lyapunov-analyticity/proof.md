# A discontinuous simple finite top Lyapunov exponent (1992)

## The historical question

Question 4 of (Peres 1992, 147) asks whether the nonnegativity or invertibility restrictions can be removed. In particular, Peres asks whether

> *"the condition $\gamma_1>\gamma_2$ suffices to guarantee (local) real-analytic dependence of $\gamma_1$ on $(p_1,\ldots,p_b)$."*
>
> [Original question, 1992](https://www.numdam.org/item/AIHPB_1992__28_1_131_0.pdf#page=18)

We refute that explicit conjecture by varying probabilities while keeping the matrices fixed.

## A critical approximation series

Let $Q_1=16$, and recursively define $$Q_{j+1}=Q_j2^{\lceil 2^{Q_j}/Q_j^2\rceil},\qquad
 \alpha_j=\sum_{i=1}^j\frac1{2Q_i},\qquad \alpha=\lim_j\alpha_j .$$ All $Q_j$ are powers of two, $Q_{j+1}\ge4Q_j^2$, and the integer $2Q_j\alpha_j=m_j$ is odd. The tail $\delta_j=\alpha-\alpha_j$ lies between $1/(2Q_{j+1})$ and $1/Q_{j+1}$. The number $\alpha$ is irrational: a fixed rational denominator $d$ would give distance at least $1/(2dQ_j)$ from the strictly smaller rational $\alpha_j$, contradicting the tail bound. Put $\theta=\pi\alpha$ and $L_k=-\log|\cos(k\theta)|$. At $k=Q_j$, $Q_j\alpha_j=m_j/2$ is half-integral. Hence $$L_{Q_j}\ge \log(Q_{j+1}/Q_j)-\log\pi
 \ge(\log2)2^{Q_j}/Q_j^2-\log\pi .$$ For any $q>1/2$, $q^{Q_j}L_{Q_j}\to\infty$, so the nonnegative series $\sum_{k\ge0}q^kL_k$ diverges. For $Q_j\le k<Q_{j+1}$, the distance of $k\alpha_{j+1}$ to a half-integer is at least $1/(2Q_{j+1})$: the numerator $m_{j+1}$ is odd and coprime to its power-of-two denominator, and an exact half-integer would require $k\equiv Q_{j+1}$ modulo $2Q_{j+1}$. The perturbation is at most $Q_{j+1}/Q_{j+2}\le1/(4Q_{j+1})$. The bound $\sin(\pi x)\ge2x$ for $0\le x\le1/2$ gives $L_k\le\log(2Q_{j+1})$. For $0\le k<Q_1$ the same argument with $\alpha_1$ gives $L_k\le\log(2Q_1)$. Therefore $$\sum_{k\ge0}2^{-k}L_k
 \le2\log32+\sum_{j\ge1}2^{1-Q_j}\log(2Q_{j+1})<8 .$$

Indeed $\log(2Q_{j+1})\le2\cdot2^{Q_j}/Q_j^2$ for $Q_j\ge16$, so the second term is at most $4\sum_jQ_j^{-2}\le1/48$.

## Matrix products

Let $P=\mathrm{diag}(1,0)$ and let $R$ be rotation by $\theta$ on $\mathbb R^2$. Choose $R$ with probability $q$ and $P$ with probability $1-q$, independently. Successive projections separated by $k$ rotations satisfy $PR^kP=\cos(k\theta)P$. Leading and trailing rotations preserve norms. The completed independent gaps have distribution $\Pr(K=k)=(1-q)q^k$, and their number per time step tends to $1-q$ almost surely. Consequently the top exponent of this block is $$f(q)=-(1-q)^2\sum_{k\ge0}q^k L_k$$ with value $-\infty$ when the series diverges. This follows from the strong law, applied to truncated nonnegative $L_K$ for the infinite-mean case. The second exponent of the block is $-\infty$ after the first projection. We have $f(1/2)>-2$, $f(q)=-\infty$ for $q>1/2$ and $f(q)\to f(1/2)$ from below by monotone convergence of the series. Now take $$A=P\oplus[e^{-3}]\oplus[e^{-4}],\qquad
 B=R\oplus[e^{-3}]\oplus[e^{-4}].$$ Both are real normal contractions. The two largest Lyapunov exponents are the largest two of $f(q),-3,-4,-\infty$, by sorting the singular values of the diagonal blocks. Near $1/2$ on the left and at $1/2$, these are $f(q)>-3,-3$; on the right they are $-3,-4$. Thus the top two are finite, strictly separated throughout a neighborhood, and the first jumps at $1/2$. The norm of each product of length $n$ lies in $[e^{-3n},1]$; dominated convergence gives the same top exponent in the expected-log-norm convention of (Peres 1992).

## Related work

The rank-one regeneration method is classical (Key 1987; Fan and Verbitskiy 2025). Earlier discontinuities in (Lima and Rahibe 1994) vary matrix entries, rather than the probabilities of a fixed alphabet. Analyticity under invertibility (Peres 1992; Amorim, Durães, and Melo 2026) is unaffected. Volkmer (Volkmer 1999) answers adjacent convexity questions; its full text was unavailable in the priority check so we do not claim absolute priority for the probability jump. The explicit half-integer construction fixes the probability threshold and the direct sum ensures a finite strict gap.

## AI Usage {#ai-usage .unnumbered}

An OpenAI Dot research agent developed the mathematical argument and checked the original question and related literature.

## AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot reviewer checked the mathematical proof and its scope, including half-integer approximation, critical series and renewal formula, direct-sum gap and bounded expectations. No human verification or formalization is claimed.

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-adm .csl-entry}
Amorim, Artur, Marcelo Durães, and Aline Melo. 2026. "[Analyticity of the Lyapunov exponents of random products of matrices]{.nocase}." *Ergodic Theory and Dynamical Systems* 46: 1653--79. <https://doi.org/10.1017/etds.2026.10287>.
:::

::: {#ref-fan .csl-entry}
Fan, Aihua, and Evgeny Verbitskiy. 2025. "[Computation of Lyapunov exponents of matrix products]{.nocase}." *Expositiones Mathematicae* 43: 125733.
:::

::: {#ref-key .csl-entry}
Key, Eric S. 1987. "[Computable examples of the maximal Lyapunov exponent]{.nocase}." *Probability Theory and Related Fields*. <https://doi.org/10.1007/BF00320084>.
:::

::: {#ref-kravatskiy2026slop .csl-entry}
Kravatskiy, Alexey, and Ivan Oseledets. 2026. "SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale." <https://mathnotslop.github.io/overview/>.
:::

::: {#ref-earlier .csl-entry}
Lima, R., and M. Rahibe. 1994. "[Exact Lyapunov exponent for infinite products of random matrices]{.nocase}." <https://doi.org/10.1088/0305-4470/27/10/019>.
:::

::: {#ref-peres .csl-entry}
Peres, Yuval. 1992. "[Domains of analytic continuation for the top Lyapunov exponent]{.nocase}." *Annales de l'Institut Henri Poincaré, Probabilités Et Statistiques* 28: 131--48. <https://www.numdam.org/item/AIHPB_1992__28_1_131_0/>.
:::

::: {#ref-volkmer .csl-entry}
Volkmer, Hans. 1999. "[Convexity of the Lyapunov exponent]{.nocase}." *Linear Algebra and Its Applications* 294: 35--48. <https://doi.org/10.1016/S0024-3795(99)00043-9>.
:::
:::
