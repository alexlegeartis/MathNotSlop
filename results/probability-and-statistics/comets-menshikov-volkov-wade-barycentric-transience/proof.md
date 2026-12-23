# Original question

For a path $X_1,X_2,\ldots$, set $G_n=n^{-1}\sum_{j=1}^nX_j$ and consider its displacement $X_n-G_n$. Comets, Menshikov, Volkov and Wade impose bounded jumps, uniform ellipticity, and an asymptotically radial conditional drift of magnitude proportional to $\|X_n-G_n\|^{-\beta}$, with $\beta\ge0$. They conjecture:

> $\|X_n\|\to\infty$ a.s. if and only if $\|X_n-G_n\|\to\infty$ a.s. *Comets, Menshikov, Volkov and Wade, §2.4: [2010 preprint](https://arxiv.org/pdf/1003.3121v1) and [2011 version](https://arxiv.org/pdf/1003.3121).*

The original paper already proves the implication from relative escape to absolute escape in dimension one (Comets et al. 2011, Theorem 2.3). Here the other implication fails even for a fixed nearest-neighbor increment kernel in that dimension.

# Counterexample



**Theorem 1**. *There is a walk satisfying the hypotheses of (Comets et al. 2011) with $d=1$, $\beta=0$ and $\rho=-1/2$, for which almost surely $$\liminf_{n\to\infty}|X_n-G_n|<\infty,
  \qquad X_n\ge70\log n-C$$ for all sufficiently large $n$, with $C$ a finite random constant.*





*Proof.* Start at $X_1=0$. Write $Y_n=X_n-G_n$, set $K=200$, and choose $\Delta_n=X_{n+1}-X_n\in\{-1,1\}$ to move toward $K$ from $Y_n$ with probability $3/4$, away with probability $1/4$, and use a fair sign at equality. All jumps have magnitude one and both signs have probability at least $1/4$. The conditional first moment is $-\frac12\operatorname{sgn}(Y_n-K)$, which coincides with $-\frac12\operatorname{sgn}(Y_n)$ for $|Y_n|>K$, and the second moment is $1$. This checks (A1) and also the optional one-dimensional second-moment hypothesis (A2). The rule depends only on the current $X_n,G_n$, as required in the first preprint, and not explicitly on $n$.

The two exact recursions are $$Y_{n+1}=\frac{n}{n+1}(Y_n+\Delta_n),
  \qquad G_{n+1}-G_n=\frac{Y_{n+1}}n .$$ Averaging $|X_n-X_i|\le n-i$ gives $|Y_n|\le(n-1)/2$; consequently $|Y_{n+1}-Y_n|\le2$. Put $W_n=(K-Y_n)_+$, $V_n=(Y_n-K)_+$, and let $E_n$ denote expectation conditional on the walk through time $n$. Fix $N=4K+1$. When $n\ge N$ and $W_n\ge2$, the next step cannot cross below zero in the unclipped deficit, and $$E_n(W_{n+1}-W_n)
 =-\frac{n}{2(n+1)}+\frac{Y_n}{n+1}\le-\frac14.$$ When $V_n\ge2$, the same calculation with the reversed sign of $Y_n$ gives $E_n(V_{n+1}-V_n)\le-1/4$. Both excursions change by at most two.

For either excursion $Z=W,V$, write $\theta=1/32$. On $Z_n\ge2$, the exponential Taylor bound gives $$E_n e^{\theta(Z_{n+1}-Z_n)}
 \le 1-\theta/4+2\theta^2 e^{2\theta}\le 1-1/256 .$$ On $Z_n<2$, $e^{\theta Z_{n+1}}\le e^{4\theta}$. Iteration after $N$ proves $\sup_n E e^{\theta Z_n}<\infty$. In particular, Fatou’s lemma and $\sup_n E|Y_n|<\infty$ give $\liminf_n |Y_n|<\infty$ almost surely. Markov’s inequality and Borel–Cantelli also give $W_n\le96\log n$ eventually almost surely.

Now let $D_n=W_{n+1}^2-W_n^2$. The drift and bounded jumps give $E_nD_n\le4-W_n/2$ for $W_n\ge2$, and $E_nD_n\le16$ otherwise. Thus $E_nD_n\le17-W_n/2$ for $n\ge N$. Since $|D_n|\le4W_n+4$, the exponential moment bound implies that $$\sum_{n\ge N}\frac{D_n-E_nD_n}{n-1}$$ is an $L^2$-bounded martingale series and converges almost surely. On the other hand, summation by parts gives $$\sum_{n=N}^m \frac{D_n}{n-1}
 =\frac{W_{m+1}^2}{m-1}-\frac{W_N^2}{N-1}
  +\sum_{n=N+1}^m\frac{W_n^2}{(n-2)(n-1)}
 \ge -\frac{W_N^2}{N-1}.$$ Combining these estimates yields $\sum_{n=N}^m W_n/(n-1)\le34\log m+C_1$ for a finite random $C_1$. Since $Y_n\ge K-W_n$, the recursion for $G_n$ now gives $G_n\ge(K-34)\log n-C_2$. Using the pointwise bound on $W_n$ once more gives $X_n\ge(K-130)\log n-C_3$ eventually almost surely. With $K=200$, this proves the claim. ◻



# Related work and scope

The relative recurrence in this parameter range also follows from the original theorem (Comets et al. 2011, Theorem 2.2). The new point here is that a bounded modification of the restoring drift can leave that recurrence intact while changing the absolute walk’s behavior: the small motions of its center accumulate with harmonic weights. The lower bound is not an asymptotic equivalent, and the separate angular question in §2.4 is not addressed.

# AI Usage

OpenAI Dot constructed the fixed-offset kernel and obtained the escape estimate by combining an exponential excursion bound with a weighted squared-deficit martingale. No simulations or formal verification were used.

# AI Reviewers

An independent OpenAI review checked the exact §2.4 conjecture, admissibility of the homogeneous kernel, the exponential and weighted martingale estimates, and the almost-sure bounds.





Comets, Francis, Mikhail V. Menshikov, Stanislav Volkov, and Andrew R. Wade. 2011. “Random Walk with Barycentric Self-Interaction.” *Journal of Statistical Physics* 143 (5): 855–88. <https://doi.org/10.1007/s10955-011-0218-7>.




