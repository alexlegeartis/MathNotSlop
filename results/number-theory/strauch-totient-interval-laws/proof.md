# The original question

Let $F_{k,N}(x)=N^{-1}|\{k<n\le k+N:\varphi(n)/n\le x\}|$ on $[0,1]$. Let $g_0$ be the continuous ordinary limit distribution, equivalently the law of the product of $(1-1/p)$ over independent Bernoulli selections of probability $1/p$ for primes $p$. Its existence and continuity are classical. Strauch (Strauch 2013), §1.11 Open Problem 4, printed p. 136, asks for all limit distribution functions of $F_{k,N}$ as $k,N$ grow. The preceding work (Baláž, Liardet, and Strauch 2010) provides the necessary ordinary lower envelope and scaled-law constructions, not the converse below.



**Theorem 1**. *The weak limits are precisely the probability laws on $[0,1]$ whose CDF $G$ satisfies $G(x)\ge g_0(x)$. More strongly, the possible pointwise limits on $[0,1]$ are exactly the nondecreasing functions $g$ with $g(0)=0$, $g(1)=1$, and $g\ge g_0$, allowing arbitrary permitted values at discontinuities.*



# Finite blocks

Necessity follows since $\varphi(n)/n\le\prod_{p\le P,\ p\mid n}(1-1/p)$. This finite product is periodic; its distribution on any growing interval converges to the finite independent prime product by the Chinese remainder theorem. As $P\to\infty$ the products converge to the ordinary law. Its continuity implies $\liminf F_{k,N}(x)\ge g_0(x)$ on the interior; the endpoint conditions are automatic. Weak limit CDF dominance follows at continuity points and then everywhere by right continuity.



**Lemma 1**. *Fix $N$ and the residues $r_p\pmod p$ of $k$ for all primes $p\le N$. Put $a_i=\prod_{p\le N:\ r_p\equiv-i}(1-1/p)$, $1\le i\le N$. Every vector $(b_i)\in\prod_i[0,a_i]$ is approximated arbitrarily closely by $(\varphi(k+i)/(k+i))_i$ for arbitrarily large $k$ with these residues.*



Given a tolerance $\epsilon>0$, choose $M>N$ so large that $N\sum_{p>M}p^{-2}<\epsilon/4$ and $1/M<\epsilon/4$. For $N<p\le M$ choose residues avoiding all $-i$. For each $i$ choose disjoint finite sets $S_i$ of primes $p>M$ whose products $\prod_{p\in S_i}(1-1/p)$ approximate $b_i/a_i$ within $\epsilon/4$. This is possible by divergence of reciprocal prime sums and the arbitrarily small individual decrements; for a zero target use a sufficiently small product. Impose $k\equiv-i\pmod p$ for $p\in S_i$. No such prime divides a second offset since $p>N$. All requirements give one progression $k=k_0+Qt$.

For the unassigned primes, average over $1\le t\le T$ the sum of $1/p$ over all such prime divisors of $k+i$. Each unassigned $p>M$ divides a fixed offset for at most $T/p+1$ values. The expectation of the sum is bounded by $$N\sum_{p>M}p^{-2}+\frac NT
           \sum_{p\le k_0+QT+N}p^{-1}
 \le\epsilon/4+O_Q(N\log T/T).$$ Consequently arbitrarily large $t$ have total additional loss less than $\epsilon/2$. The loss of the remaining product is at most the sum of its decrements. This proves the lemma. Necessity of the boxes for any convergent finite-block vector follows by extracting one residue pattern.

# All limit laws

Let $g$ be an admissible monotone function. Take increasing finite threshold sets exhausting the rationals in $(0,1)$ and the countably many discontinuities of $g$. For each set, construct a finitely supported target law with a point strictly inside each bin between thresholds and masses given by the successive increments of $g$. Approximate these masses by a sorted list of $N$ target values $c_j$ with empirical CDF $G_N$. Choose the small-prime residues $r_p=0$, so the ordinary base multiset is $a_i=\varphi(i)/i$. Sort the base and assign targets in the same rank order. Set $b_i=\min(a_i,c_{\operatorname{rank}(i)})$. The CDF of this multiset is exactly $\max(F_{0,N},G_N)$, since the two lower initial segments of ranks are nested. At each selected threshold, choose a positive tolerance smaller than the distance of all target values to the threshold, and small enough that $g_0$ changes negligibly within that tolerance. For sufficiently large $N$, the ordinary CDF is within a prescribed small error of $g_0$ at the shifted thresholds. Apply the lemma to approximate the entire multiset within the tolerance with arbitrarily large $k$. The resulting empirical CDF is squeezed between the two shifted maximum CDFs, hence approximates $g$ at the chosen thresholds. A diagonal sequence converges at every threshold and then everywhere by monotonicity. Weak limits follow by taking $g$ equal to the CDF on the interior, with the pointwise endpoint convention. The same threshold-separation argument works for strict cutoff distribution definitions.

# Exact logarithmic-moment budget at a prescribed shift scale

Write $c_p=-\log(1-1/p)$ and $m_0=\sum_p c_p/p<\infty$.



**Theorem 2**. *Prescribe $\lambda\in[0,\infty)$ and require $k,N\to\infty$ with $\log\log\log k/N\to\lambda$. The possible weak limits are precisely the laws $\mu$ above satisfying $$\int_{[0,1]}-\log x\,d\mu(x)\le m_0+\lambda .$$ For $\lambda=\infty$ all the earlier dominated weak laws are possible.*



For necessity, the average contribution to $-\log(\varphi(n)/n)$ from primes $p\le N$ is $m_0+o(1)$ uniformly over the interval, by elementary divisor counts with error at most $N^{-1}\sum_{p\le N}c_p$. Primes $p>N$ hit at most one offset. Put $A=\prod_{i=1}^N(k+i)$ and $Y=\max(N,\log A)$. Their total logarithmic contribution is bounded by $$\sum_{N<p\le Y}c_p+\frac{2\log A}{Y\log Y}
 \le\log\log Y-\log\log N+O(1),$$ by Mertens’ estimate and $c_p\le2/p$. Since $\log A\le N\log(k+N)$, division by $N$ bounds this part by $\lambda+o(1)$; when $k\le N$ it is $o(1)$. Portmanteau for $-\log x$ yields the necessary moment inequality.

For sufficiency let $v_i$ be the sorted values of $-\log(\varphi(i)/i)$, and let $w_i$ be the lower quantile grid of the target law of $-\log x$. The ordinary logarithm law and its empirical versions converge in Wasserstein distance of order one: weak convergence and the mean convergence follow from the absolutely summable series $\sum_p c_p/p$ and exact divisor counts. The quantile grids of the integrable target also converge in that distance by lower Riemann sums. The target stochastically dominates the ordinary logarithm law, so pairing ranks gives $$\frac1N\sum_i(w_i-v_i)_+\longrightarrow
 \int-\log x\,d\mu-m_0=:D\le\lambda,$$ and the paired maximum values converge in the same distance to the desired logarithm law.

Set $r_p=0$ for $p\le N$. In original offset order, allocate consecutive primes above $N$ greedily to each offset until their logarithmic loss reaches the required increment $(w_i-v_i)_+$ (using the inverse rank order); overshoot at most $2/N$ per offset. With final prime $L$ (or $L=N$ if none needed) impose these residues by CRT. Put $Q=\prod_{p\le L}p$. By Mertens’ estimate, $\log\log L/N\to D$, and by Chebyshev bounds on $\sum_{p\le L}\log p$, $\log\log\log Q^2/N\to D$. For $k=k_0+Qt$, average over $T\le t\le2T$ with $T\ge Q$. The mean additional logarithmic loss per offset from unassigned primes is at most $$\sum_{p>L}c_p/p+T^{-1}\sum_{p\le3QT+N}c_p=o(1).$$ Choose an offset with mean loss $o(1)$. For the prescribed scale take $$T=\max\{Q,\lceil\exp(\exp(\exp(\lambda N)))/Q\rceil\}.$$ Then all these $k$ have the required triple-logarithmic limit, and the actual logarithm law converges in Wasserstein distance of order one to the target. Its exponential pushforward gives the weak limit. For infinite scale the unrestricted finite-block construction permits arbitrarily late progression samples, enforcing an arbitrarily large scale without changing the limiting CDF. This proves the theorem.

# Scope and prior work

The original 2010 paper (Baláž, Liardet, and Strauch 2010) and the 2013 survey credit Schoenberg’s ordinary law and Schinzel–Wang’s scaled distribution construction. The later sampler (Strauch and Porubský 2018) records the ordinary lower bound and partial special-scale results. The converse finite-block lemma, full pointwise/weak-law classification and sharp finite-scale moment constraint are the contributions here; no claim is made about the adjacent joint-law problem. Targeted literature, current catalogue and Left to Solve searches found no matching converse, but priority remains provisional.

# AI Usage

An OpenAI research agent derived the CRT finite-block realization, distribution construction and logarithmic scale analysis. OpenAI Dot prepared the note.

# AI Reviewers

An independent coordinating OpenAI Dot mathematical review checked the exact scope and proofs. No formal proof-assistant verification is claimed.





Baláž, Vladimír, Pierre Liardet, and Oto Strauch. 2010. “Distribution Functions of the Sequence $\varphi(m)/m$, $m\in(k,k+N)$ as $k,N$ Go to Infinity.” *INTEGERS* 10: 705–32. <https://doi.org/10.1515/INTEG.2010.053>.





Strauch, Oto. 2013. “Unsolved Problems.” *Tatra Mountains Mathematical Publications* 56: 109–229. <https://doi.org/10.2478/tmmp-2013-0029>.





Strauch, Oto, and Štefan Porubský. 2018. *Distribution of Sequences: A Sampler*. <https://www.mat.savba.sk/musav/O_Strauch-S_Porubsky_Distribution_of_Sequences_A_Sampler-20180118.pdf>.




