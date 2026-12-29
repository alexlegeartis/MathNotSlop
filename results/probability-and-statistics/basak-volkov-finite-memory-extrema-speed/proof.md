# Exact speed of a finite-memory walk perturbed at one extremum (2011)

Alexey Kravatskiy

Research led by OpenAI Dot

## The question

Basak and Volkov, [*Snakes and perturbed random walks*, Section 4, pp. 12–13 (2011)](https://arxiv.org/pdf/1112.0934v1#page=12), consider a nearest-neighbour integer walk that moves up with probability $p$ at a weak maximum of its current and previous $L$ positions, with probability $q$ at a weak minimum, and with probability $1/2$ elsewhere. Here $L\ge1$ and $p,q\in(0,1)$; the first step is fair.

Their Lemma 1 gives the almost-sure speed

$$
\Delta_L(p,q)=(2p-1)\pi_L(\max;p,q)+(2q-1)\pi_L(\min;p,q),
$$

where the two probabilities refer to the stationary length-$L$ increment chain. Their Theorem 2 gives transience precisely when $p+q\ne1$.

They conjecture a one-sided formula $\pi_L(\max;p,1/2)=1/[1+(1-p)a_L]$ with square-root dependence of $a_L$ on $L$. They also suggest a universal logarithmic correction to speed and conjecture that speed is not determined solely by $p+q-1$.

## Theorem

Let

$$
b_L=2^{-L}\binom{L}{\lfloor L/2\rfloor},\qquad
a_L=2(b_L^{-1}-1).
$$

For every $L\ge1$ and $0<p<1$,

$$
\pi_L(\max;p,1/2)=\frac1{1+(1-p)a_L},\qquad
\Delta_L(p,1/2)=\frac{2p-1}{1+(1-p)a_L}.
$$

Furthermore $a_L\sim\sqrt{2\pi L}$ and

$$
\lim_{L\to\infty}\sqrt L\,\Delta_L(p,1/2)
=\frac{2p-1}{(1-p)\sqrt{2\pi}}.
$$

Reflection gives, for $0<q<1$,

$$
\pi_L(\min;1/2,q)=\frac1{1+qa_L},\qquad
\Delta_L(1/2,q)=\frac{2q-1}{1+qa_L}.
$$

## Proof

Let $A_n$ be the event that the position at time $n\ge L$ is at least as large as each of the previous $L$ positions. The reversed length-$L$ increment vector is an irreducible and aperiodic finite-state Markov chain: any prescribed sequence of $L$ increments has probability bounded below by a positive constant, and the all-positive state has a self-loop. The empirical frequency of $A_n$ therefore converges almost surely to $\pi_L(\max;p,q)$.

Fix $q=1/2$. Let $T_0$ be the first time $n\ge L$ satisfying $A_n$, and recursively let $T_{j+1}$ be the next such time strictly after $T_j$. Each is finite because a run of $L$ positive increments forces a maximum, and the conditional probability of such a run in the next $L$ steps is at least $\min(p,1/2)^L$. Waiting times have a geometric tail on blocks of length $L$.

At $t=T_j$, a positive step creates another maximum immediately, with probability $p$. If the step is negative, let $S_i=X_{t+i}-X_t$. For $1\le i\le L$, time $t$ still belongs to the window, and all surviving earlier positions are at most $X_t$. Thus $A_{t+i}$ holds exactly when $S_i=\max_{0\le h\le i}S_h$. For $i>L$ the window is entirely after $t$, and the corresponding test is $S_i=\max_{i-L\le h\le i}S_h$. In both cases the test depends only on the increments after $t$.

Until the next maximum, increments after the first negative step are fair, since $q=1/2$. Let $D_L$ be the first time $i\ge1$ satisfying

$$
S_i=\max_{\max(0,i-L)\le h\le i}S_h
$$

for the path $S_0=0,S_1=-1$ with independent fair increments thereafter. It is at least two and has finite mean by the block argument. Independent innovations at the stopping time $T_j$ therefore give the conditional law of $H_j=T_{j+1}-T_j$ as

$$
p\delta_1+(1-p)\mathcal L(D_L).
$$

This law is independent of the entire history up to $T_j$, so the successive intervals are independent and identically distributed. Temporarily set $a_L=\mathbb E D_L-1$. The mean interval is $1+(1-p)a_L$. By the strong law and inversion of the renewal times, the frequency of all weak maxima is its reciprocal: if $T_j\le n<T_{j+1}$, the convergence $T_j/j\to\mathbb E H_j$ implies $j/n\to1/\mathbb E H_j$. Consecutive and tied maxima are all counted. Comparison with the stationary frequency proves the conjectured rational formula.

At $p=q=1/2$, the reversed increments are independent fair signs. For nonnegative terminal height $h$ with parity $L$, the reflection principle counts the paths with every partial sum nonnegative as

$$
\binom{L}{(L+h)/2}-\binom{L}{(L+h)/2+1}.
$$

The second term counts paths that cross $-1$: reflecting the initial segment to the first such visit maps them to paths ending at $h+2$. Summing telescopes to $\binom{L}{\lfloor L/2\rfloor}$. Dividing by $2^L$ gives $b_L$. Since $b_L=1/(1+a_L/2)$, the coefficient is exactly $a_L=2(b_L^{-1}-1)$. Stirling's formula yields $b_L\sim\sqrt{2/(\pi L)}$ for both parities and hence $a_L\sim\sqrt{2\pi L}$. In particular $a_1=a_2=2$.

The source speed identity gives the first speed formula and its asymptotic. Reflection $X_n\mapsto-X_n$ exchanges maxima and minima and transforms $(p,q)$ to $(1-q,1-p)$, negating the speed. The other formulas follow.

## Consequences

For $p=3/4,q=1/2$ the speed is asymptotic to $2/\sqrt{2\pi L}$. Its product with $\sqrt{2L\log\log L}$ diverges to positive infinity, contradicting the universal logarithmic correction. The specific $p=q=0.6$ case shown in Figure 2 of the original paper is not addressed.

For any $0<r<1/2$, the pairs $(1/2+r,1/2)$ and $(1/2,1/2+r)$ have equal drift parameter $r$ but speeds

$$
\frac{2r}{1+(1/2-r)a_L},
\qquad
\frac{2r}{1+(1/2+r)a_L}.
$$

The first is strictly greater for every $L\ge1$ because $a_L>0$. Their leading square-root coefficients also differ. The one-sided formula has the proposed square-root order, with coefficient $\sqrt{2\pi}$ rather than one. No general two-sided stationary formula or extrema-frequency asymptotic is proved.

## Related work

The original Basak–Volkov paper already proves the Markov-chain speed law and transience criterion and uses regeneration at all-positive memory states. Here the return intervals at every weak maximum renew when the minimum is unperturbed. Calibration uses the classical ballot count (Feller, *An Introduction to Probability Theory and Its Applications*, vol. II), which gives the precise fair-walk coefficient $\sqrt{2/\pi}$ for the weak $L$-increment event. Davis (1999) and the Kosygina–Zerner [survey, Section 1.4](https://arxiv.org/pdf/1204.1895v2#page=5) concern the infinite-memory/global-extrema model and its relation to excited random walks.

## AI Usage

OpenAI Dot developed the proof and exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original question, mathematical proof and related literature.

[References](refs.bib)
