# A reflexive Banach space with property $(D_1)$ (1996)

Alexey Kravatskiy  
Assisted by OpenAI Dot.

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

## Abstract

Dilworth and Girardi asked whether an infinite-dimensional reflexive Banach space can have property $(D_1)$. We show that the dual of Figiel and Johnson's implicit-norm Tsirelson space does. After truncations on summably rare sets, the norms of a subsequence share an integrable upper tail. A block estimate in the dual Tsirelson space then makes the scalar exceptional probabilities summable.

## Original Question

Here $X$ has $(D_1)$ if every sequence of strongly measurable $f_n:[0,1]\to X$ with $\sup_n\int\|f_n\|<\infty$ and $x^*f_n\to0$ in measure for every $x^*\in X^*$ admits one subsequence $(f_{n_k})$ such that $x^*f_{n_k}\to0$ almost everywhere for every $x^*\in X^*$. The exceptional null set may depend on $x^*$. The version with a strongly measurable scalar limit other than zero is equivalent by [Corollary 1.3 of Dilworth–Girardi](https://arxiv.org/pdf/math/9604212v1#page=4) and subtraction.

Dilworth and Girardi showed that many classical reflexive spaces, including $\ell_q$ for $1<q<\infty$, fail $(D_1)$. In the [remark after Corollary 4.11, p. 18 of their 1996 preprint](https://arxiv.org/pdf/math/9604212v1#page=18), they note that they know of no reflexive example. José Rodríguez asks explicitly in [Problem 5.9, p. 15 of his 2016 preprint](https://arxiv.org/pdf/1607.07787v1#page=15):

> Are there reflexive (infinite-dimensional) Banach spaces with property $(D_1)$?

## Theorem

Let $T$ be the implicit-norm Tsirelson space of Figiel and Johnson. Its dual $T^*$ is infinite-dimensional, reflexive, and has property $(D_1)$.

## Proof

**Lemma 1 (an integrable upper tail).** If $(Z_n)$ are nonnegative random variables with $M=\sup_n\mathbb E Z_n<\infty$, then there are increasing $n_k$, levels $R_k>0$, and a nonnegative integrable random variable $Y$ on an auxiliary probability space with
$$
\sum_k\mathbb P(Z_{n_k}>R_k)<\infty,\qquad
\mathbb P(\min(Z_{n_k},R_k)>t)\le\mathbb P(Y>t)\quad(t\ge 0).
$$

*Proof.* Markov's inequality gives tightness, hence a weakly convergent subsequence of the laws. Its limit is the law of some $V\ge0$ with $\mathbb E V\le M$, by testing bounded truncations. Write $H_n(t)=\mathbb P(Z_n>t)$ and $H(t)=\mathbb P(V>t)$. On the weakly convergent subsequence $H_n(t)\to H(t)$ at all continuity points of $H$. Choose $R_k$ such that $M/R_k\le 2^{-k}$ and $\int_{R_k}^{\infty}H(t)\,dt\le 2^{-k}$, then choose $n_k$ increasing along the subsequence with $\int_0^{R_k}|H_{n_k}(t)-H(t)|\,dt\le 2^{-k}$ by dominated convergence.

On an auxiliary uniform interval, let $Q_k$ and $Q$ be the quantile functions of $\min(Z_{n_k},R_k)$ and $V$. At every $t\ge0$, the two quantiles exceed $t$ on terminal intervals of respective lengths $\mathbf 1_{\{t<R_k\}}H_{n_k}(t)$ and $H(t)$. Integrating the length of their symmetric difference gives
$$
\int_0^1 |Q_k(u)-Q(u)|\,du
 =\int_0^\infty |\mathbf 1_{\{t<R_k\}}H_{n_k}(t)-H(t)|\,dt
 \le 2^{1-k}.
$$
Thus $Y=Q+\sum_k|Q_k-Q|$ is integrable and dominates every $Q_k$. This is a coupling of the separate laws only; it does not change the original variables. Markov's inequality gives the first conclusion. $\square$

**Admissible blocks.** In the convention of [Figiel–Johnson, §2, pp. 180–182](https://www.numdam.org/article/CM_1974__29_2_179_0.pdf#page=3), the space $T$ is reflexive with a $1$-unconditional basis. If $I_1<\cdots<I_m$ are successive nonempty finite intervals with $m<\min I_1$, admissibility in their implicit norm gives
$$
\frac12\sum_{i=1}^m\|P_{I_i}z\|_T\le\|z\|_T.
$$
The coordinate functionals are a $1$-unconditional basis of $X=T^*$ since the basis in $T$ is shrinking. If each $u_i\in T^*$ is supported on $I_i$, testing $\sum_i u_i$ against $z\in T$ gives
$$
\Big\|\sum_{i=1}^m u_i\Big\|_X\le2\max_i\|u_i\|_X.
$$

**Lemma 2 (weak-$\ell_1$ bound).** Let $I_1<I_2<\cdots$ be such intervals with $\min I_k>k$ for each $k$. Write $E_k$ for its coordinate span in $X$, and let $a_k=\|x^*|_{E_k}\|$ for $x^*\in X^*$. Then
$$
\#\{k:a_k>t\}\le 4\|x^*\|/t\qquad(t>0).
$$

*Proof.* If $m\le k_1<\cdots<k_m$, choose unit vectors from each $E_{k_i}$ attaining the restriction norms and align their signs or phases. The admissible upper estimate gives $\sum_i a_{k_i}\le 2\|x^*\|$. For $m=\lfloor 2\|x^*\|/t\rfloor+1$, at most $m-1$ indices $k\ge m$ can have $a_k>t$. At most $m-1$ further indices lie below $m$. $\square$

**Proof of the theorem.** Start with $(f_n)$ as in the definition, and apply Lemma 1 to $Z_n=\|f_n\|$. Radially truncating $f_{n_k}$ at norm $R_k$ gives $h_k$ with norm stochastically dominated by $Y$. The change occurs only on a set of measure at most $2^{-k}$, so the modified sequence stays scalarly null in measure and agrees eventually with the original subsequence almost everywhere.

Let $b_0=1$. After $b_{j-1}$ has been chosen, its finite initial projection of $h_k$ converges to zero in norm in measure, by scalar convergence of the finitely many coordinates. Take $k_j>k_{j-1}$ large enough that the initial projection of $h_{k_j}$ has norm $>2^{-j}$ on a set of measure at most $2^{-j}$. With $k_j$ fixed, the basis tails tend pointwise to zero. Choose $b_j>b_{j-1}$ so the tail after $b_j$ satisfies the same bound. Set $I_j=(b_{j-1},b_j]$ and $g_j=P_{I_j}h_{k_j}$. The first Borel–Cantelli lemma yields $\|h_{k_j}-g_j\|\to0$ almost everywhere, and $\min I_j>j$. The projection is contractive, so $\|g_j\|$ is still stochastically dominated by $Y$.

Fix $x^*\in X^*$, take $a_j$ from Lemma 2, and let $\lambda$ denote Lebesgue measure. For every $\varepsilon>0$, using Tonelli's theorem and Lemma 2 gives
$$
\begin{aligned}
\sum_j \lambda\{|x^*g_j|>\varepsilon\}
 &\le \sum_j\mathbb P(a_jY>\varepsilon)
  = \mathbb E\,\#\{j:a_jY>\varepsilon\}\\
 &\le 4\|x^*\|\mathbb E Y/\varepsilon<\infty.
\end{aligned}
$$
Where $Y=0$ the count is zero; elsewhere use $t=\varepsilon/Y$. Borel–Cantelli and countably many thresholds give $x^*g_j\to0$ almost everywhere. The subsequence was chosen independently of $x^*$. Returning from the blocks and truncation gives $x^*f_{n_{k_j}}\to0$ almost everywhere, proving $(D_1)$. $\square$

The real space already answers the question. The same construction works for complex scalars: the corresponding implicit norm of $x+iy$ lies between $\max(\|x\|_T,\|y\|_T)$ and $\|x\|_T+\|y\|_T$, so the complex space is reflexive as well.

## Related Work

[Dilworth and Girardi](https://arxiv.org/pdf/math/9604212v1) introduced the property, used a gliding-hump extraction in Lemma 3.7, and used scalar Borel–Cantelli in Theorem 4.5. At $p=1$, their positive criterion requires a global upper $c_0$ estimate on every blocking. The estimate here only holds on admissible blocks and yields weak-$\ell_1$, not summability of the functional restriction norms. The common integrable tail compensates for this difference. Their Theorem 4.6 excludes many other reflexive spaces, including $\ell_q$ for $1<q<\infty$ by Corollary 4.8. [Rodríguez's Problem 5.9](https://arxiv.org/pdf/1607.07787v1#page=15) restates the original existence question. Search by exact wording and by the Tsirelson-space formulation located these close antecedents, but not another resolution. No priority claim is made.

## AI Usage

OpenAI Dot, using GPT-6.3 Astra with Max reasoning, assisted with finding and writing the proof and checking references.

## AI Reviewers

A separate OpenAI Dot reasoning pass reviewed the common-tail argument, admissible block estimate, and application of Borel–Cantelli.
