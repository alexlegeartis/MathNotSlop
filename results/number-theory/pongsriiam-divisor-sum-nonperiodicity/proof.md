# Nonperiodicity of the relatively prime subset divisor sum (2013)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

## The question

Let $f(n)$ count nonempty subsets of $\{1,\ldots,n\}$ with greatest common divisor one, and let $\Phi(n)$ count nonempty subsets $A$ for which $\gcd(A\cup\{n\})=1$. Define

$$
D(n)=\sum_{d\mid n}f(d).
$$

Pongsriiam asked in [Comment 3.5, p. 9 (2013)](https://cs.uwaterloo.ca/journals/JIS/VOL16/Pongsriiam/pong2.pdf#page=9):

> Are the sequences $D(n)$ and $\Phi(n)$ periodic modulo a prime $p$?

We use the eventual-periodicity convention of Ayad and Kihel: a sequence $a(n)$ is eventually periodic modulo $m$ if there exist $N_0,T\geq1$ such that $a(n+T)\equiv a(n)\pmod m$ for all $n\geq N_0$. Pure periodicity requires $N_0=1$.

**Theorem.** For every integer $m>1$, the sequence $D(n)$ is not eventually periodic modulo $m$.

For completeness, $\Phi(n)$ is eventually periodic modulo a prime $p$ exactly when $p\in\{2,3\}$, with eventual value zero in both cases. It is not purely periodic modulo any prime. These companion conclusions follow from the earlier work of Ayad and Kihel, as explained below.

## Preliminaries

Write $\mu$ for the Möbius function and $\tau$ for the divisor-counting function. Nathanson's identities are

$$
\begin{aligned}
f(n)&=\sum_{d\leq n}\mu(d)(2^{\lfloor n/d\rfloor}-1),\\
\Phi(n)&=\sum_{d\mid n}\mu(d)(2^{n/d}-1).
\end{aligned}
$$

For $n\geq2$, the constant terms in the second sum vanish. Subtracting the first identity at consecutive indices gives

$$
2(f(n)-f(n-1))=\Phi(n)\qquad(n\geq2). \tag{1}
$$

This is also Ayad and Kihel's Lemma 1.

## Proof of nonperiodicity

It suffices to treat a prime modulus $p$, since reduction modulo any prime divisor preserves an eventual period. Suppose $D$ has an eventual period $T$, valid from $N_0$ onwards modulo $p$.

**Lemma.** Let $q$ be a prime satisfying $q\equiv1\pmod T$. If $q\nmid b$ and $R^2\mid b$ for some prime $R>N_0$, then $f(qb)\equiv0\pmod p$.

**Proof.** Möbius inversion of $D(n)=\sum_{d\mid n}f(d)$ and $q\nmid b$ give

$$
f(qb)=\sum_{d\mid b}\mu(b/d)\{D(qd)-D(d)\}. \tag{2}
$$

If $d\geq N_0$, the difference vanishes by eventual periodicity, since $qd\equiv d\pmod T$ and $qd\geq d$. If $d<N_0$, then $R\nmid d$ and hence $R^2\mid b/d$, so the Möbius coefficient is zero. Every term in (2) vanishes modulo $p$. This proves the lemma.

### The case $p\geq5$

Choose a prime $q>p$ with $q\equiv1\pmod{T(p-1)}$. Choose distinct primes $R,S>\max(N_0,q)$ and distinct primes $r_j>q$ for $j=2,\ldots,q$, with $r_j\equiv1\pmod{p-1}$, all different from $R,S$. Dirichlet's theorem provides these primes.

Impose the congruences

$$
\begin{aligned}
P&\equiv q+1\pmod{q^2},\\
P&\equiv-1\pmod{p-1},\\
P&\equiv1\pmod{R^2},\\
P&\equiv1-q\pmod{S^2},\\
P&\equiv1-j\pmod{r_j}\qquad(2\leq j\leq q).
\end{aligned}
$$

The moduli are pairwise coprime. Each residue is coprime to its modulus: in particular, $S>q$ and $r_j>q\geq j$ ensure that the negative residues in the final two conditions are nonzero modulo the relevant primes. The Chinese remainder theorem specifies a reduced residue class modulo the product of the moduli. Dirichlet's theorem supplies an arbitrarily large prime $P$ in that class.

Set $b=(P-1)/q>0$. The congruence modulo $q^2$ gives $b\equiv1\pmod q$, so $q$ divides neither $b$ nor $b+1$, because $q>2$. The congruences modulo $R^2,S^2$ give $R^2\mid b$ and $S^2\mid b+1$. The lemma gives

$$
f(qb)\equiv f(q(b+1))\equiv0\pmod p. \tag{3}
$$

The first point of the block $qb+1,\ldots,q(b+1)$ is $P$. Hence

$$
\Phi(P)=2^P-2\equiv2^{-1}-2=-3/2\not\equiv0\pmod p.
$$

Every other point $qb+j=P+j-1$ is divisible by $r_j$. If a prime $r\equiv1\pmod{p-1}$ divides $n=r^a u>1$ with $r\nmid u$, the Möbius formula gives

$$
\Phi(n)=\sum_{e\mid u}\mu(e)
\left(2^{r^a u/e}-2^{r^{a-1}u/e}\right)\equiv0\pmod p,
$$

since each pair of exponents agrees modulo $p-1$. Thus only the first point of the block contributes a nonzero residue to the sum of $\Phi$. Summing (1) gives

$$
0\not\equiv\sum_{j=1}^q\Phi(qb+j)
=2(f(q(b+1))-f(qb))\pmod p,
$$

contradicting (3).

### The case $p=2$

Choose a prime $q>2$ with $q\equiv1\pmod T$, distinct primes $R,S>\max(N_0,q)$, and distinct primes $r_j>q$ for $j=2,\ldots,q$, different from $R,S$. This time impose

$$
\begin{aligned}
P&\equiv q+1\pmod{q^2},\\
P&\equiv1\pmod{R^2},\\
P&\equiv1-q\pmod{S^2},\\
P&\equiv1-j\pmod{r_j^2}\qquad(2\leq j\leq q).
\end{aligned}
$$

These conditions again specify a reduced residue class, so there is an arbitrarily large prime $P$ satisfying them. With $b=(P-1)/q$, exactly the same application of the lemma gives (3).

For $n\geq2$, reducing the Möbius formula for $f$ modulo two gives

$$
f(n)-f(n-1)\equiv\mu(n)\pmod2.
$$

Exactly one integer of the block $qb+1,\ldots,q(b+1)$ is squarefree: the prime $P$. Every other point $qb+j$ is divisible by $r_j^2$. Therefore

$$
f(q(b+1))-f(qb)
\equiv\sum_{j=1}^{q}\mu(qb+j)\equiv1\pmod2,
$$

contradicting (3).

### The case $p=3$

Pongsriiam's Theorem 10 already gives

$$
D(n)\equiv-\tau(n)-1\pmod3
$$

for every $n\geq1$. Choose distinct primes $a,c\geq N_0$, both congruent to $1$ modulo $T$. Then $a$ and $ac$ lie in the periodic tail and are congruent modulo $T$, while $\tau(a)=2$ and $\tau(ac)=4$. Thus $D(a)\equiv0$ and $D(ac)\equiv1\pmod3$, a contradiction. This case is an immediate consequence of the original paper's congruence.

All primes are covered, proving the theorem for every modulus greater than one.

## The companion sequence and earlier work

For $p=2$, all terms in the Möbius formula for $\Phi$ after removal of the constant terms are even when $n\geq2$. For $p=3$, Ayad and Kihel's Lemma 2 gives $\Phi(n)\equiv0\pmod3$ for all $n\geq3$. In both cases $\Phi(1)=1$, excluding pure periodicity.

For $p\geq5$, suppose $\Phi$ has an eventual period $T$. By Dirichlet's theorem take distinct sufficiently large primes $a,c$ with

$$
a\equiv1\pmod{T(p-1)},\qquad
c\equiv-1\pmod{T(p-1)}.
$$

Then $ac\equiv c\pmod T$, but

$$
\begin{aligned}
\Phi(ac)&=2^{ac}-2^a-2^c+2\equiv0\pmod p,\\
\Phi(c)&=2^c-2\equiv-3/2\not\equiv0\pmod p.
\end{aligned}
$$

This is the argument already used by Ayad and Kihel in the proof of their Theorem 3, not a new periodicity result.

The Möbius identities are due to Nathanson. Ayad and Kihel established the increment identity, the parity mechanism for $f$, and nonperiodicity of $f$ for prime moduli other than three. The new argument concerns the divisor sum $D$ for $p=2$ and $p\geq5$, rather than the function $f$ or its increments alone. Pongsriiam's later work on local behaviors treats sign comparisons and ratios, not this periodicity question.

## References

- P. Pongsriiam, [Relatively prime sets, divisor sums, and partial sums](https://cs.uwaterloo.ca/journals/JIS/VOL16/Pongsriiam/pong2.html), Journal of Integer Sequences 16 (2013), Article 13.9.1; [arXiv:1306.4891v1](https://arxiv.org/abs/1306.4891v1).
- M. B. Nathanson, [Affine invariants, relatively prime sets, and a phi function for subsets of $\{1,2,\ldots,n\}$](https://arxiv.org/abs/math/0608150), Integers 7 (2007), Article A1.
- M. Ayad and O. Kihel, [The number of relatively prime subsets of $\{1,2,\ldots,n\}$](https://doi.org/10.1515/INTEG.2009.015), Integers 9 (2009), 163–166.
- P. Pongsriiam, [Local behaviors of the number of relatively prime sets](https://doi.org/10.1142/S1793042116500962), International Journal of Number Theory 12 (2016), 1575–1593.

## AI Usage

OpenAI Dot developed the proof and its exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original question, the complete proof, and the related literature. No human peer review or Lean verification is claimed.
