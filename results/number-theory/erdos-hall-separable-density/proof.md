# The density of separable integers (1978)

## Abstract

Three close divisors force an interlocking partner to be close to the original integer. Two small divisors then force a factorization into comparable factors. We prove that separable integers have natural density zero. The proof below includes an elementary argument for the close divisors used in the [Lean formalization](lean/README.md).

## The question

Two positive integers *interlock* if strictly between any two divisors larger than one of either integer there is a divisor of the other. It suffices to check consecutive pairs. An integer is *separable* if it has such a partner. Write $A(x)$ for the number of separable positive integers up to $x$.

> We should like to prove the innocent-looking relation $A(x)=o(x)$, but have been unable to do so.
>
> [Erdős and Hall (1978), §2, pp. 481–482](https://www.renyi.hu/~p_erdos/1978-26.pdf#page=4).

**Theorem.** We have $A(x)=o(x)$ as $x\to\infty$.

## Reflecting a cut

**Lemma.** If $m,n$ interlock and $a<b<c$ divide $n$, then

$$
\max(m/n,n/m)\le c/a.
$$

For $t>0$, let $L_n(t)$ count the divisors of $n$ at most $t$ and $H_n(t)$ those at least $t$. At any cut the two lower counts differ by at most one, and so do the two upper counts. The gaps between successive nonunit divisors on one side of a cut require distinct witnesses on that side. The unit contributes equally to both lists.

Put $R=\max(m/n,n/m)$. The involution $d\mapsto n/d$ gives $L_n(t)=H_n(n/t)$. Thus for $m\ge n$,

$$
L_n(t)\le L_m(t)+1=H_m(m/t)+1\le H_n(m/t)+2=L_n(t/R)+2.
$$

For $m\le n$ use

$$
L_n(t)=H_n(n/t)\le H_m(n/t)+1=L_m(t/R)+1\le L_n(t/R)+2.
$$

Thus $(t/R,t]$ contains at most two divisors of $n$. Take $t=c$.

## Proof of the theorem

For every fixed $\eta>0$, almost every integer has divisors $a<b<c$ with $c/a<1+\eta$. One quick proof uses [Maier and Tenenbaum (2009), Theorem 1.4](https://doi.org/10.1017/S0305004109002631). The maximum number of log divisors in an interval of length one tends to infinity in density. Subdivide this interval into a fixed number of pieces of length less than $\log(1+\eta)$. The next section gives the elementary proof used in Lean.

Fix $\varepsilon>0$. Outside a set of upper density at most $\varepsilon$, the integer $n$ has two nonunit divisors at most a fixed $P$. Indeed the number of primes $p\le P$ dividing $n$ has limiting mean $\sum_{p\le P}1/p$ and variance at most this mean by independence modulo their product. Apply Chebyshev’s inequality and let $P$ grow.

Take such an $n>2P$ with a triple as above for $\eta=1/P$. If $m$ interlocks with $n$, then $R<1+1/P$ by the lemma. Both integers exceed $P$, and both least prime factors are at most $P$, since $m$ has a divisor between the two small divisors of $n$.

Write $u\le v$ for the two integers and $p,q$ for their respective least prime factors. They cannot share a least prime, since the smallest divisor above it in the combined lists would leave an empty gap. If $p<q$, some divisor of $v$ lies strictly between $u/p$ and $u$. Hence

$$
v/q>u/p,\qquad v/u>q/p\ge 1+1/P,
$$

a contradiction. Thus $q<p$ and $u<v$. The nonunit list for $v$ starts and ends outside the list for $u$. Counting those endpoints and one witness per gap of $u$ gives $\tau(v)\ge\tau(u)+1$. Reverse separation gives equality. One integer is a square, since the divisors of a nonsquare come in complementary pairs.

Call $n=ab$ *balanced* for $K$ if $a\le Kb$ and $b\le Ka$. A square $n$ is balanced. Otherwise $m=s^2$ and its least prime $r\le P$ divides $s$. Between the divisors $s$ and $rs$ of $m$ lies a divisor $d$ of $n$. Thus $n/2<m<d^2<P^2m<2P^2n$ and $n=d(n/d)$ is balanced for $K=2P^2$.

### Balanced products are rare

Fix $K\ge1$ and a finite prime set $S$. Put $f(n)=(3/2)^{\#\{p\in S:p\mid n\}}$. Each balanced $n\le x$ has a factorization with both factors at most $Y=\lfloor\sqrt{(K+1)x}\rfloor$. If $B$ counts these integers, Cauchy–Schwarz gives

$$
B^2\le\left(\sum_{n\le x}f(n)\right)\left(\sum_{a,b\le Y}f(ab)^{-1}\right).
$$

We can include every pair in the second sum since all terms are positive. For $p\in S$ the limiting probabilities of divisibility are $z_p=1/p$ for $n$ and $2z_p-z_p^2$ for $ab$. Let $x\to\infty$ for fixed $S$. By the Chinese remainder theorem,

$$
\limsup_{x\to\infty}(B/x)^2
\le (K+1)\prod_{p\in S}\left(1+\frac{z_p}{2}\right)
\left(1-\frac{2z_p-z_p^2}{3}\right)
\le (K+1)\prod_{p\in S}\left(1-\frac1{8p}\right).
$$

The local product is $1-(z_p-z_p^3)/6$. Since $\sum_p1/p$ diverges, $B=o(x)$. Thus $\limsup A(x)/x\le\varepsilon$ for every $\varepsilon>0$.

## Three close divisors by finite prime sampling

For a suitable absolute $c\ge1$ put $w(n)=(\log n)/c$. We may arrange

$$
\left|\sum_{w(p)\le X}\frac{w(p)}p-X\right|\le1\qquad(X\ge0). \tag{1}
$$

Here and below $p$ runs over primes. In $\log N!$ the coefficient of $\log p$ is between $N/p-1$ and $N/(p-1)$ for $p\le N$. Use $\sum_{p\le N}\log p\ll N$ (Chebyshev), $\sum_p\log p/(p(p-1))<\infty$ and $\log N!=N\log N+O(N)$. Thus $\sum_{p\le N}\log p/p=\log N+O(1)$. Take $N=\lfloor e^{cX}\rfloor$ and $c$ large.

In any finite set of primes select each $p$ independently with probability $1/p$. This is exactly the limiting law of prime divisibility in that set for a uniform integer up to $x$. For a selection $T$ write

$$
M_T=\prod_{p\in T}p,\qquad W_T=\sum_{p\in T}w(p),\qquad
\mathcal D_T=\{w(a)-w(b):a,b\mid M_T\}.
$$

A positive element of $\mathcal D_T$ is a *gap*. Call $T$ successful if it has a gap at most $4$.

**Lemma.** For every $K\ge1$ there is a finite set of primes with $w(p)>K$ on which the probability of success is at least $10^{-30}$.

### Growth by three translates

Take $L=10^{40}K$. For $X\ge L$ sample the primes with $L<w(p)\le X$. Let $S$ be a largest subset of $\mathcal D_T$ with mutual distances at least one and put $s=|S|$. Since $\mathcal D_T\subset[-W_T,W_T]$,

$$
\mathbb E\log s\le\log(1+2\mathbb E W_T)\le\log(2X+5). \tag{2}
$$

We claim that for some $X$,

$$
\mathbb P(s>10^{-6} X)>0.01. \tag{3}
$$

To see the gain from $X$ to $1.01X$, fix $T$ and denote the new band of primes by $B$. By (1), $0.0098\le\mu=\sum_{p\in B}1/p\le0.011$. Adjoining $p$ gives the three translates of $S$ by $0,\pm w(p)$. Delete an $x\in S$ if for some $y\in S$ the distance $|x-y|$ is less than one unit away from $w(p)$ or $2w(p)$. Let $b_p$ count deletions. For each ordered pair, the exceptional weights lie in two intervals of lengths at most two. On each such interval in the band, $\sum 1/p\le4/X$ by (1). Thus

$$
\sum_{p\in B} b_p/p\le 8s^2/X.
$$

The new maximum $s_p$ is at least both $s$ and $3(s-b_p)$, since all three translates of the remaining points are separated. By $\log(3s/s_p)\le 3s/s_p-1$ we get

$$
\log(s_p/s)\ge\log3-3b_p/s.
$$

The probability that $p$ alone is selected in the new band is at least $(1-\mu)/p$. Other outcomes never decrease $s$. When $s\le10^{-6}X$ the conditional expected gain in $\log s$ is at least

$$
(1-\mu)(\mu\log3-24s/X)>0.0103.
$$

If (3) always failed, the mean gain at every step would exceed $0.99\cdot0.0103>\log1.01$. Iteration from $X=L$ contradicts (2). The key inequality is $\log3>1$.

### Inserting one prime

Fix such an $X$ and sample the full band $K<w(p)\le1001X$, calling the selection $U$ and its restriction to $(L,X]$ again $T$. With probability greater than $0.007$ we have simultaneously

$$
s>10^{-6}X,\qquad W_T\le1000X,\qquad W_U\le10^6X.
$$

Indeed the expectations of the two weights are at most $X+2$ and $1001X+2$ by (1). Apply Markov’s inequality.

Put $h=10^{-7}X$. At least $7\cdot10^{-7}X$ points $x$ of $S$ satisfy $|x|>h$, since at most $2h+1$ lie in $[-h,h]$. For each such $x$ take all primes with $|x|<w(p)\le |x|+4$. Their reciprocal sum is at least $2/(1001X)$ by (1). Each prime occurs at most ten times by separation on either side of zero. The union therefore has reciprocal sum at least $10^{-10}$. Primes already in $U$ contribute at most $W_U/h^2\le10^{-12}$, since $w(p)\le p$.

Inserting any remaining prime $p$ makes the selection successful, since $w(p)-|x|$ is now in the difference set. Independence gives the identity

$$
\mathbb E\sum_p \frac{F(p,U\cup\{p\})}{p}=\mathbb E\sum_{p\in U}F(p,U),
$$

where the left sum is over the full band. Use the indicator that the selection is successful, its weight is at most $2\cdot10^6X$, and $w(p)>h$. The left side is at least $0.007\cdot10^{-12}$. The right side is at most $2\cdot10^{13}$ times the success probability. This proves the lemma.

### From a bounded gap to three divisors

Repeat the lemma on disjoint prime sets above any cutoff. We can make the probability of a positive gap at most $4$ as close to one as desired. Suppose the same holds at tolerance $r$. Take two disjoint such experiments. If both gaps exceed $r/2$, their absolute difference is in $(0,r/2]$. The two ratios cannot coincide, since they exceed one and use disjoint sets of primes. Cross multiplication realizes the new gap among divisors of the combined product. This proves the assertion for $r/2$ and hence for every $r>0$.

Finally take pairs $a<b$ and $u<v$ from disjoint experiments with gaps at most $r/2$. Then $au<bu<bv$ are divisors with total gap at most $r$. Choose $cr<\log(1+\eta)$. The experiment is finite, so the divisors are bounded in terms of $\eta$ and the allowed failure probability. The limiting law above proves the triple assertion for arbitrary integers.

## Related Work

[Erdős and Hall (1978), Theorem 4](https://www.renyi.hu/~p_erdos/1978-26.pdf#page=4), give $A(x)>c_0x/\log\log x$ for large $x$ and some $c_0>0$. [Cambie and van Doorn (2026), v2, p. 1, Lemma 1 and Theorems 2, 6 and 9](https://arxiv.org/pdf/2510.19727v2#page=1), record the alternation rule, settle the separate questions on powers of two and primorial products, and identify the density question as the most important one remaining.

[Maier and Tenenbaum (2009), Theorem 1.4](https://doi.org/10.1017/S0305004109002631), prove much stronger concentration than the fixed-width assertion used here. [Ford, Green and Koukoulopoulos (2023), Theorem 1 and §1.2](https://arxiv.org/pdf/1908.00378#page=2), improve that bound and discuss combining pairs on disjoint prime sets. [Mao and Song (2026), v2, Theorem 1.2](https://arxiv.org/pdf/2609.22296v2#page=3), study shrinking widths for a fixed number of divisors. Our finite argument uses the growth of a separated subset of log ratios and the insertion of one prime. The reflected cut then relates the width to a second integer.

## AI Usage

OpenAI Dot developed the initial proof. OpenAI Codex supplied the reflected-cut argument, the two elementary estimates and the [Lean proof](https://github.com/alexlegeartis/MathNotSlop/blob/486de11fbfc9ea241dae74796d25e9dbd593b2b4/results/number-theory/erdos-hall-separable-density/lean/ErdosHall.lean#L91-L104).

## AI Reviewers

A separate OpenAI Dot review checked the original argument using divisor concentration. Lean checked the revised argument.
