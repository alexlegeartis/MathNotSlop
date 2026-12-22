# Original question

Let $X$ be a stationary finite irreducible reversible continuous-time chain with stationary law $\pi$, gap $\gamma>0$, and $\tau_2=1/\gamma$. For $\pi g=0$ and $\pi g^2=1$, put $$S_t=\int_0^t g(X_s)\,ds,\qquad
 \sigma^2=\lim_{t\to\infty}t^{-1}\operatorname{Var}_{\pi}(S_t).$$ Write $d_{\mathrm{K}}$ for Kolmogorov distance and $Z$ for standard normal. Aldous and Fill (Aldous and Fill 2002) ask:

> “Is there some explicit function $\psi(b,s)\to0$ as $s\to\infty$, not depending on the chain, such that for standardized $g$ and continuous-time chains” $$d_{\mathrm{K}}\bigl(S_t/(\sigma\sqrt t),Z\bigr)
>  \le \psi\bigl(\|g\|_\infty,t/\tau_2\bigr)?$$ *[Aldous–Fill, Open Problem 4.30, Chapter 4 draft dated 1994 (compiled 2002)](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch4.S4.html)*

We use $\sigma$ for the standard-deviation parameter, the positive square root of the asymptotic variance rate $\sigma^2$.

# A four-state counterexample

For $0<p<1/4$, take independent stationary processes. Let $Y\in\{0,1\}$ jump at rates $p$ from 0 to 1 and $1-p$ in reverse, and let $A\in\{-1,1\}$ be a symmetric sign flipping at rate $1/(2p^2)$. The product is reversible and irreducible, with gap exactly one: the two factor gaps are $1$ and $p^{-2}$. Set $$a_p=2p+\sqrt{(1-p)(1-4p)},\qquad
 c_p=2-\sqrt{\frac{1-4p}{1-p}},\qquad
 g_p(A,Y)=a_pA+c_p(Y-p).$$ The two coefficients are positive and tend to one. Since $Y$ is Bernoulli with parameter $p$, $\pi g_p=0$ and $a_p^2+c_p^2p(1-p)=1$ by substitution. The largest absolute value is exactly $a_p+c_p(1-p)=2$. The stationary covariance is $a_p^2e^{-s/p^2}+c_p^2p(1-p)e^{-s}$, giving $$\sigma_p^2=2a_p^2p^2+2c_p^2p(1-p)\sim2p.$$ At every time $t$, the variance of the integrated $a_p A$ is at most $2a_p^2p^2t$. Dividing by $\sigma_p^2 t$ shows this part is negligible in $L^2$ as $p\downarrow0$.

Now set $t=p^{-1/2}$. The probability that $Y$ takes value one before time $t$ is at most $p+pt$: the initial mass is $p$, and the jump intensity from zero is at most $p$. On its complement the integrated $c_p(Y-p)$ is $-c_ppt$, which is $o(\sigma_p\sqrt t)$. Hence $S_t/(\sigma_p\sqrt t)\to0$ in probability, even though $t/\tau_2\to\infty$ and $\|g_p\|_\infty=2$ exactly. Its Kolmogorov distance to $Z$ tends to $1/2$: outside any $[-\eta,\eta]$ its mass tends to zero, bounding the limsup by $\Phi(\eta)$; its CDF at $\eta>0$ bounds the liminf below by $1-\Phi(\eta)$. Let $\eta\downarrow0$. This disproves the proposed uniform bound.

# The corrected scale and its sharp order



**Theorem 1**. *The same family, at deterministic times $pt_p\to r\in(0,\infty)$, has limit $$W_r=\frac{\sum_{j=1}^{N_r}B_j-r}{\sqrt{2r}},
 \qquad N_r\sim {\mathrm{Poi}}(r),\quad B_j\sim{\mathrm{Exp}}(1),$$ with independent variables. Over the chains and standardized observables in the original question, the worst Kolmogorov error at fixed $R=\gamma^2\sigma^2t/\|g\|_\infty^2$ is of order $R^{-1/2}$ as $R\to\infty$.*



Conditional on starting $Y$ at zero, an event of probability $1-p$, couple its successive zero and one sojourns as $D_j/p$ and $B_j/(1-p)$ using independent rate-one exponential arrays. Multiplied by $p$, the start and end of the $j$-th one sojourn both converge to $\sum_{i\le j}D_i$. These arrival times diverge and almost surely none is $r$. Thus eventually exactly the finitely many one sojourns with limiting arrival times below $r$ contribute in full. They have total duration tending to $\sum_{j\le N_r}B_j$. The centering tends to $r$, the sign part still vanishes, and $\sigma_p\sqrt{t_p}\to\sqrt{2r}$. This proves the claimed limit; its atom at $-\sqrt{r/2}$ rules out a normal law at each fixed $r$.

For the upper order, Lezaud’s finite-state Berry–Esseen inequality (Lezaud 2001, Theorem 3.1) gives, from stationarity, $$d_{\mathrm{K}}\bigl(S_t/(\sigma\sqrt t),Z\bigr)
 \le 26R^{-1/2}+\pi_{\mathrm{circ}}^{-1}e^{-\gamma t},$$ where $\pi_{\mathrm{circ}}=3.14159\ldots$. The standard spectral bound $\sigma^2\le2/\gamma$ for the unit-variance observable and $\|g\|_\infty\ge1$ give $R\le2\gamma t$.

For sharpness of the order, the characteristic function of $W_r$ is $$\varphi_r(u)=\exp\!\left(r\left[
 (1-iu/\sqrt{2r})^{-1}-1-iu/\sqrt{2r}\right]\right).$$ Taylor expansion gives, uniformly on $1\le u\le2$, $$\sqrt r\,\operatorname{Im}\varphi_r(u)\longrightarrow
 -\frac{u^3e^{-u^2/2}}{2\sqrt2}.$$ Take a nonzero, smooth, nonnegative function $h$ supported in $(1,2)$. Define $$F(x)=\int h(u)\sin(ux)\,du.$$ Then $F$ is bounded and odd, and $F'$ is integrable (two integrations by parts in $u$ give decay $O(x^{-2})$). CDF integration by parts gives $$\bigl|\mathbb E F(W)-\mathbb E F(Z)\bigr|
 \le \|F'\|_1\,d_{\mathrm{K}}(W,Z).$$ Because $\mathbb E F(Z)=0$, integrating the uniform characteristic-function limit shows that $\sqrt r\,|\mathbb E F(W_r)|$ tends to a strictly positive constant. For each fixed $R$, use the four-state chains at $t_p=4R/\sigma_p^2$. Their corrected scale is exactly $R$ and $pt_p\to2R$. Since $F$ is bounded continuous, their expectations tend to $\mathbb E F(W_{2R})$. The supremum of their Kolmogorov errors is therefore at least a constant times $R^{-1/2}$ for all sufficiently large $R$.

# Related work

Lezaud already proved an explicit reversible continuous-time upper bound by operator perturbation, and the classical finite-chain CLT holds on each fixed chain. We do not change either result. The example resolves the proposed uniform bound negatively, identifies the missing variance scale, and shows that the known variance-dependent order cannot be uniformly improved. The compound-Poisson argument uses elementary renewal structure of the slow two-state factor.

# AI Usage

OpenAI Dot constructed the fast-sign and rare-occupation product, imposed exact unit variance and a fixed supremum norm, and derived the crossover law and characteristic-function test for sharpness.

# AI Reviewers

An independent OpenAI research agent checked the original hypotheses, normalization, compound-Poisson limit, variance-dependent bound and lower-bound transfer.





Aldous, David, and James Allen Fill. 2002. *Reversible Markov Chains and Random Walks on Graphs*. <https://www.stat.berkeley.edu/users/aldous/RWG/book.pdf>.





Lezaud, Pascal. 2001. “Chernoff and Berry–Esséen Inequalities for Markov Processes.” *ESAIM: Probability and Statistics* 5: 183–201. <https://www.numdam.org/item/PS_2001__5__183_0/>.




