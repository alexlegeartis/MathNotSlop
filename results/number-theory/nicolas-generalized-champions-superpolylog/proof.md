# Superpolylogarithmically many generalized champions (1988)

Nicolas asked whether the number of strict champions of any prime-independent multiplicative function is bounded by a power of the logarithm, even when the ratio of its first two logarithmic slopes is Liouville. We construct a counterexample with increasing, strictly concave prime-power log values and subpower growth. Simultaneously tied exponents in blocks produce exponentially many strict records.

A strict $\delta$-champion is an integer $n$ with $\delta(m)<\delta(n)$ for every positive $m<n$.

<div class="theorem">

There is a positive prime-independent multiplicative function $\delta$, with $\delta(n)=n^{o(1)}$, whose logarithmic prime-power increments are strictly decreasing and positive, whose first two increment ratio is Liouville, and for which $$\limsup_{X\to\infty}\frac{\log Q_\delta(X)}{\log\log X}=\infty.$$

</div>

<div class="proof">

*Proof.* Let $p_i$ be the $i$-th prime and choose a Liouville number $0<\xi<1$. Set $s_1=1,s_2=\xi$. Construct further strictly decreasing positive slopes in finite blocks. At stage $j$, suppose slopes through index $M$ are fixed; set $c_j=\min(s_M/2,1/j)$. For an integer $k$ to be chosen large, put $P=p_k$, $\lambda_j=c_j/\log P$, and append the $k$ slopes $$s_{M+h}=\lambda_j\log p_{k+1-h},\qquad h=1,\ldots,k.$$ The first is $c_j<s_M$ and the last is $\lambda_j\log2>0$. Future slopes all lie below that last slope. Set $g(0)=0$, $g(a)=\sum_{t=1}^a s_t$ and $$\delta(n)=\exp\left(\sum_p g(v_p(n))\right).$$ It is positive and multiplicative, with the required slope ratio $\xi$.

For this stage, maximize $\delta(n)n^{-\lambda_j}$ over positive integers. The local logarithmic objective at prime $p$ and exponent $a$ is $g(a)-a\lambda_j\log p$, with successive increments $s_t-\lambda_j\log p$. Since the increments are strictly decreasing and eventually negative, every local optimum is the exponent given by the count of positive increments, with a second adjacent optimum if an increment is zero. For each of the $k$ primes $p\le P$, the appended slopes give exactly such a tie. Every prime $p>P^{1/c_j}$ has unique optimum zero because the largest slope is one. All other optimal exponents are at most $M+k$, unaffected by future slopes by the last-slope property. Thus there are at least $2^k$ global maximizers, with a finite common maximum $L_j>0$, all bounded by $$X_j=\prod_{p\le P^{1/c_j}}p^{M+k}.$$ Every such maximizer $n$ is a strict champion: for $m<n$, $\delta(m)\le L_jm^{\lambda_j}<L_jn^{\lambda_j}=\delta(n)$. Counting all integers rather than primes and using $p_k=O(k\log k)$ gives $$\log X_j\le (M+k)P^{1/c_j}(\log P)/c_j.$$ At stage $j$, $M,c_j$ are fixed independently of $k$, so the right-hand side is bounded by a polynomial in $k$. Choose $k\ge j$ large enough that $2^k>(\log X_j)^j$. Induction now fixes every slope and ensures $X_j\to\infty$. We obtain $Q_\delta(X_j)>(\log X_j)^j$.

Finally the slopes tend to zero, hence $g(a)/a\to0$. For any $\varepsilon>0$, at all sufficiently large primes use $g(a)\le a\le\varepsilon a\log p$. For the remaining finitely many primes use $g(a)\le\varepsilon a\log p+C_\varepsilon$, with constant independent of $a$, by the slope limit. Summing yields $\log\delta(n)\le\varepsilon\log n+O_\varepsilon(1)$. Because $\varepsilon$ was arbitrary, $\delta(n)=n^{o(1)}$. ◻

</div>

# Related work and scope

The maximizing objective $\delta(n)n^{-\lambda}$ is the classical superior-champion technique of Ramanujan and Nicolas . Our contribution is constructing blocks of exact simultaneous ties. We refute the broad 1988 question, not the polylogarithmic bounds for the ordinary divisor function. No matching prior resolution was identified.

## AI Usage

OpenAI Dot constructed the tied-slope blocks and derived the growth estimates.

## AI Reviewers

Independent OpenAI Dot review checked the exact scanned question and Liouville ratio, the strict-champion property, stability under future slopes, and the subpower bound.

[Complete PDF](note.pdf) · [TeX source](note.tex) · [References](refs.bib).
