# The conjecture

Let $X_k$ be the current state of a stationary Metropolis–Hastings chain with target $\mu$ and proposal $Y_k\sim P(X_k,\cdot)$, conditionally on the history immediately before proposing. Assume the target is dominated by the proposal as in (Rudolf and Sprungk 2020). With normalized importance weight $W_k=(d\mu/dP(X_k,\cdot))(Y_k)$ and bounded real observable $f$, the estimator using every proposal is $$A_n=\frac{\sum_{k\le n}W_k f(Y_k)}{\sum_{k\le n}W_k}.$$ The common normalization need not be known to compute the ratio. If the denominator vanishes, use $A_n=f(X_1)$. Write $g=f-\mu f$ and $\sigma^2=\mathbb E[W_1^2g(Y_1)^2]$, the variance in the authors’ central limit theorem. Their 2018 preprint, Remark 21 (Rudolf and Sprungk 2018), and the published Remark 3.8 (Rudolf and Sprungk 2020) propose the bound $n\,\mathbb E(A_n-\mu f)^2\le\sigma^2$:

> *We conjecture that the estimate actually holds with $\sigma_A^2(f)$ instead of this upper bound.*

# Why finite-sample domination fails

On $\{-1,0,1\}$ let $f(y)=y$, let $\mu=(d/2,1-d,d/2)$ for $0<d<1$, and use the state-independent proposal $Q=(1/4,1/2,1/4)$. Draw $X_1\sim\mu$. The proposals are independent with law $Q$, regardless of the acceptances. Here $\mu f=0$, the normalized weights are $2d$ and $2(1-d)$, and $\sigma^2=2d^2$. If every proposal is nonzero, an event of probability $2^{-n}$, the estimator is the mean of $n$ fair independent signs. Thus $$\frac{n\,\mathbb EA_n^2}{\sigma^2}\ge\frac{2^{-n}}{2d^2}.$$ For each fixed $n$ this is unbounded as $d\downarrow0$.

The inequality need not even hold eventually for a fixed problem. Take the uniform target on $\{-1,1\}$, $f(y)=y$, and an independent proposal with mass $q\ne1/2$ at $1$, $0<q<1$. If $J$ is the number of positive proposals, put $\delta=J/n-q$, $v=q(1-q)$, $s=1-2q$. Direct normalization gives $$A_n=\frac{\delta}{2v+s\delta},\qquad \sigma^2=(4v)^{-1}.$$ The denominator is bounded below by $\min(q,1-q)$. Since $J$ is binomial, $\mathbb E\delta^2=v/n$, $\mathbb E\delta^3=vs/n^2$ and $\mathbb E\delta^4=3v^2/n^2+O_q(n^{-3})$. Expanding the squared ratio through degree four, with remainder $O_q(|\delta|^5)$, gives $$n\,\mathbb EA_n^2=\frac{1}{4v}+\frac{5s^2}{16v^2 n}+O_q(n^{-3/2}).$$ Here $\mathbb E|\delta|^5=O(n^{-5/2})$ follows by integrating the binomial tail bound. The correction is strictly positive.

# What the variance does control



**Theorem 1**. *Assume the stationary sampling conditions above and $\sigma^2<\infty$. Put $B=\|g\|_\infty$ (the pointwise bound) and $a=\mu|g|$. If $a>0$, then $$n\,\mathbb E(A_n-\mu f)^2\le
 \frac{B^2}{a^2}\bigl(\sigma+\sqrt{\sigma^2-a^2}\bigr)^2
 \le 4(B/a)^2\sigma^2 .$$ Moreover $n\,\mathbb E(A_n-\mu f)^2\to\sigma^2$, without any second moment assumption on $W_1$. If $a=0$, the error is almost surely zero for every $n$.*





*Proof.* The conditional expectations of $H_k=W_kg(Y_k)$, $Z_k=W_k|g(Y_k)|$ and $W_k$ given the pre-proposal history are $0,a,1$. In particular $H_k$ and $Z_k-a$ are martingale differences with second moments $\sigma^2$ and $\sigma^2-a^2$. Write bars for their $n$-term averages. If $\bar W>0$, then $\bar Z|A_n-\mu f|\le B|\bar H|$ since $\bar Z\le B\bar W$. If $\bar W=0$, both sides are zero. Since $|A_n-\mu f|\le B$ in either case, $$\label{eq:key}
 a|A_n-\mu f|\le B\bigl(|\bar H|+|\bar Z-a|\bigr).$$ Orthogonality of martingale differences and the triangle inequality in $L^2$ give the finite-sample bound. If $a=0$, every weighted deviation vanishes almost surely and $g(X_1)=0$ almost surely by stationarity; this covers the fallback too.

For completeness, the squares of the normalized sums $n^{-1/2}\sum_{k\le n}D_k$ of any stationary square-integrable martingale differences are uniformly integrable. Indeed truncate $D_k$ at level $L$ (setting it to zero on $|D_k|>L$) and subtract its predictable conditional mean. The resulting bounded differences have normalized sums with bounded fourth moments uniformly in $n$ for each $L$, by the bounded-differences inequality. By orthogonality the squared $L^2$ error of the normalized approximation is at most $\mathbb E[D_1^2\,;\,|D_1|>L]$. Cauchy–Schwarz gives uniform $L^1$ approximation of the squares, proving the claim. Applied to $H$ and $Z-a$, <a href="#eq:key" data-reference-type="eqref" data-reference="eq:key">[eq:key]</a> yields uniform integrability of $n(A_n-\mu f)^2$.

Finally $\bar W\to1$ in probability. For instance, truncate $W_k$ at $L$ and center conditionally: the average of the bounded differences tends to zero in $L^2$, and the discarded centered tails have average $L^1$ norm at most $2\mathbb E[W_1\,;\,W_1>L]$. Meanwhile $\sqrt n\,\bar H$ is bounded in $L^2$. Thus $\sqrt n(A_n-\mu f)-\sqrt n\,\bar H\to0$ in probability. The difference of their squares tends to zero in probability as well, by tightness, and in $L^1$ by the uniform integrability just proved. Since $\mathbb E[n\bar H^2]=\sigma^2$ identically, the asserted limit follows. ◻



The dependence on $B/a$ is optimal in order at each $n$. Keep the first target and replace its proposal by $((1-e)/2,e,(1-e)/2)$ with $0<e<1$. Now $B/a=1/d$, $\sigma^2=d^2/(1-e)$, and the same all-nonzero event gives $n\,\mathbb EA_n^2/\sigma^2\ge(1-e)^{n+1}(B/a)^2$. This does not identify the optimal universal constant in the upper bound.

# Related Work

Rudolf and Sprungk established the estimator’s law of large numbers, central limit theorem and a different nonasymptotic mean squared error bound (Rudolf and Sprungk 2020). None is contradicted by the examples. The conjecture concerns replacing the constant in that finite-sample inequality by the smaller CLT variance. Convergence of second moments does not follow from the CLT alone; the additional estimate here uses the absolute centered observable to control the random denominator.

# AI Usage

OpenAI Dot constructed the finite-state examples, derived the fixed-model expansion and proved the replacement bound and second-moment limit.

# AI Reviewers

Two independent OpenAI Dot reviews checked the original conjecture, the counterexamples, the expansion and the martingale uniform-integrability proof. The second review also checked the zero-denominator convention. No human or formal verification is claimed.





Rudolf, Daniel, and Björn Sprungk. 2018. “On a Metropolis–Hastings Importance Sampling Estimator.”





———. 2020. “On a Metropolis–Hastings Importance Sampling Estimator.” *Electronic Journal of Statistics* 14 (1). <https://doi.org/10.1214/20-EJS1680>.




