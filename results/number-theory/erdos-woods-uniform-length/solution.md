# The Erdős–Woods conjecture: 72 consecutive terms (1981)

Posted by Alexey Kravatskiy · 16 December 2026  
Assisted by OpenAI Dot.  
Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

**Proof via reduction.** We use OpenAI’s December 14 spectral estimate for simple prime factors. The remaining finite check uses exact integer arithmetic and evaluates only fixed constants. No Lean formalization is claimed.

## Original question

Erdős exhibited infinitely many distinct starts whose first two successive prime supports agree, and asked for other two-term examples in [his 1963 Problem 60, p. 126](https://users.renyi.hu/~p_erdos/1963-14.pdf#page=46). The uniform uniqueness question is associated with [Woods’s 1981 thesis](https://web.stanford.edu/group/cslipublications/cslipublications/site/9781575867236.shtml). [Cégielski and Richard, §§2 and 6](https://www.lacl.fr/cegielski/papers/Cegielski_R_2013.pdf#page=4) give the exact uniform question, with offsets \(0,\ldots,k\); [Balasubramanian, Shorey and Waldschmidt, §1, p. 225](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/ActaMathHungar54-1989.pdf#page=1) ask whether some fixed \(k\) has the following property:

> if \(x\) and \(y\) are positive integers such that for \(1\le i\le k\), the two numbers \(x+i\) and \(y+i\) have the same prime factors, then \(x=y\).

We prove that 72 terms suffice, or \(k=71\) if the last offset is called \(k\). We do not settle the proposed length three, [Erdős Problem #850](https://www.erdosproblems.com/850). The question also differs from the endpoint coprimality condition used to define Erdős–Woods numbers and from equality of the prime supports of whole block products.

## Theorem

For all positive integers \(x,y\), if the integers \(x+i\) and \(y+i\) have the same prime divisors for every \(0\le i<72\), then \(x=y\).

## Consequence for definability

Addition and multiplication on the natural numbers are first-order definable using only successor and the coprimality predicate. This is Woods's implication (iv) ⇒ (ii) in [Grigorieff–Richard (1989), §4.7, p. 151](https://www.e-periodica.ch/cntmng?pid=ens-001%3A1989%3A35%3A%3A81#page=5), since 72 terms suffice. The support of 0 consists of all primes and cannot match the support of a positive integer.

## Proof

Write \(k=72\), \(m=24\), let \(q_j\) be the \(j\)-th prime, and set \(Q_j=\prod_{a=1}^j q_a\). Assume \(1\le x<y\) and put \(R=\operatorname{rad}\left(\prod_{i=0}^{k-1}(y+i)\right)\), where the radical is the product of the distinct prime divisors. Each \(p\mid R\) divides some \(y+i\) and hence \(x+i\), so \(R\mid y-x\) and \(R<y\). A block of \(k\) consecutive integers contains a multiple of every prime at most \(k\), hence \(Q_{20}\mid R\) because \(\pi(72)=20\).

### Lower bound from the distinct primes of the block

For each \(p\le k\), choose one index at which \(v_p(y+i)\) is maximal, and discard the union of the chosen indices. At least \(k-\pi(k)=52\) indices remain. For each prime power \(p^a\) there are at most \(1+\lfloor(k-1)/p^a\rfloor\) indices in the full block divisible by it. If \(p\le k\) and there is such an index, the one chosen for \(p\) was among those indices. Thus at most \(\lfloor(k-1)/p^a\rfloor\) remain. Summing over \(a\ge1\), the product of the parts supported on primes at most \(k\) of the remaining terms divides \(71!\). This is the usual deletion argument of Balasubramanian, Shorey and Waldschmidt, Lemma 2.3.

A remaining term supported only on these small primes is at least \(y\). The exact comparison \(Q_{20}^4>71!\) and \(y>Q_{20}\) therefore allow at most three such terms. So at least 49 of the remaining terms each have a prime factor greater than 72. Those primes must be distinct: a prime greater than 72 cannot divide two distinct terms whose difference is at most 71. Together with all 20 small primes, this yields \(R\ge Q_{69}\). The exact comparison \(Q_{69}>71!\) gives \(y>71!\), so there are in fact no remaining terms supported only on the small primes. All 52 remaining terms yield distinct large primes, and therefore
\[
y>R\ge Q_{72}.
\]

### Upper bound from simple prime factors

Write \(P(a)=\prod_{p\parallel a}p\), with \(P(1)=1\). [OpenAI, *The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions*, Theorem 1.2(ii), pinned source](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L246-L268) gives, for every integer \(N\ge2\),
\[
P(N-1)P(N)P(N+1)>N^\chi/1173,\qquad
\chi=5/3-\sqrt{5/2}.
\]
It does not require the three terms to be powerful. Apply it to the disjoint triples with centers \(N=y+3j+1\) for \(0\le j<24\). All centers are at least 3. Multiplying gives
\[
\frac{y^{24\chi}}{1173^{24}}<
\prod_{i=0}^{71}P(y+i).
\]
For \(p\le72\), at most \(1+\lfloor71/p\rfloor\) block terms are divisible by \(p\), and at least \(\lfloor72/p^2\rfloor\) are divisible by \(p^2\). Thus the exponent of \(p\) in the right side is at most \(1+\lfloor71/p\rfloor-\lfloor72/p^2\rfloor\). A prime \(p>72\) is counted at most once. As every counted prime divides \(R\), it follows that
\[
\prod_{i=0}^{71}P(y+i)\le RC,\qquad
C=\prod_{p\le72}p^{\max(0,\lfloor71/p\rfloor-\lfloor72/p^2\rfloor)}.
\]
This is a simple-factor refinement of the familiar overlap estimate for the product of the radicals.

Using \(R<y\), we get \(y^{24\chi-1}<1173^{24}C\). Now \(\chi>171/2000\) because \(9487^2>90{,}000{,}000\), and \(24\cdot171-2000=2104\). Since \(y>Q_{72}\), clearing denominators gives
\[
Q_{72}^{2104}<1173^{48000}C^{2000}.
\]
The exact integer comparison goes in the opposite direction. The companion verifier checks each numerical inequality, using the primes up to \(q_{72}=359\), and reports the final bit lengths \(1{,}017{,}092>982{,}920\). This rules out distinct starts.

### Reproduce the check

Run the accompanying JavaScript with `node verify.js`. It uses BigInt trial division only for primes at most 359, exact factorials and integer exponentiation. It does not search over block starts, use floating-point logarithms, or factor any hypothetical block term.

## Related work

- [Balasubramanian–Shorey–Waldschmidt (1989), §4](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/ActaMathHungar54-1989.pdf#page=6) bound a matching length in terms of a start and study the required separation. They already record the divisibility \(R\mid y-x\) and attribute a bound via the sharp Hall conjecture to Woods. The deletion step above is their Lemma 2.3, tracing to Erdős’s earlier product arguments.
- [Langevin (1996)](https://doi.org/10.1216/rmjm/1181072035) and [Shorey–Tijdeman (2016), §9 and Theorem 9.1](https://arxiv.org/pdf/1612.05438#page=13) describe ordinary abc finiteness and the sharp length-three conclusion under Baker’s stronger explicit abc conjecture, respectively. The present bound uses the separate explicit spectral estimate, with no unevaluated exceptional range.
- [Lebowitz–Lockard (2025), Theorems 4 and 6](https://arxiv.org/pdf/2507.09899v1#page=2) bounds the length in terms of the larger start and counts matching pairs. [Hercher (2025)](https://cs.uwaterloo.ca/journals/JIS/VOL28/Hercher3/hercher15.pdf) studies the two-term computational census. [Cinna Davis’s 2026 research record](https://itsdavis.com/solved-conjectures/docs/erdos-woods-research/#counting-matches-by-averaging-both-coordinates) uses the overlap estimate for a counting bound and also obtains finiteness on each fixed algebraic curve. [Althöfer–Müller (December 2026)](https://arxiv.org/abs/2612.20200v1) give implications for a hypothetical length-three match via abc gains, not an absolute matching length. This proof does not rely on those computations or imply their sharp length-three target.

## AI Usage

OpenAI Dot (GPT-6.3 Astra, Max reasoning) developed the reduction, checked sources, and drafted the proof and certificate.

## AI Reviewers

A separate OpenAI Dot independently checked the use of the spectral theorem and replayed the exact integer certificate.
