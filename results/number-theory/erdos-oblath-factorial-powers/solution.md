# Perfect powers among sums and differences of two factorials (1937)

Alexey Kravatskiy · 16 December 2026  
Part of [SLOP](https://mathnotslop.github.io/): Solving Small and Large Open Problems  
Posted by Alexey Kravatskiy · Assisted by OpenAI Dot

**Theorem.** For integers \(n>m>1\), the complete list is \(3!-2!=2^2\), \(3!+2!=2^3\), and \(5!+4!=12^2\). On the diagonal \(n=m>1\), the only solution is \(2!+2!=2^2\). This result does not address \(m=1\).

## Proof

Put \(P=n!/m!\). If \(m!(P\pm1)\) is a perfect power, each prime \(\ell\in(m/2,m]\) must divide \(P\pm1\), since it occurs exactly once in \(m!\). In particular \(n<2\ell\) for each such prime. The [explicit Chebyshev estimate of Broadbent et al.](https://arxiv.org/abs/2002.11068v2), Theorem 1 and Table 15, bounds the first prime above \(m/2\) closely enough that \(\log(P+1)<m/5\) for \(m\ge1{,}000{,}002\). The same estimate shows that the product of the required primes has logarithm greater than \(2m/5\). See the [two-page proof](note.pdf) for the constants.

The [exact sieve](classify.py) reduces the remaining range to seven triples. Of these, three give the stated powers. Three more are excluded by primes \(11,101,19\) of exponent one; the last is excluded by coprime valuations at \(2\) and \(5\). Run `python3 classify.py` to reproduce the finite check.

## Prior work

[Erdős and Obláth (1937), §6](https://www.renyi.hu/~p_erdos/1937-09.pdf#page=15) proved finiteness and conjectured that their list was complete. [Gawron (2013), Theorem 3.1 and Note 3.2](https://www.impan.pl/shop/publication/transaction/download/product/86825) used a related prime-product argument for finiteness. The result here is the exact classification for both signs, not a new finiteness mechanism.

## AI usage and review

OpenAI Dot drafted the argument and verifier. An independent GPT-6.3 Astra (Max) agent checked the analytic cutoff and separately reproduced all seven finite candidates.
