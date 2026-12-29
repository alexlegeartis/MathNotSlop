# A binomial formula for generalized Genocchi numbers modulo prime powers (2017)

Alexey Kravatskiy · 28 December 2026

## Original problem and notation

Guo-Niu Han and Jing-Yi Liu, *Combinatorial proofs of some properties of tangent and Genocchi numbers*, European Journal of Combinatorics 71 (2018), 99–110, DOI [10.1016/j.ejc.2018.02.041](https://doi.org/10.1016/j.ejc.2018.02.041). The [July 27, 2017 arXiv v1](https://arxiv.org/pdf/1707.08882v1#page=3), headed *Divisibility properties of the tangent numbers and its generalizations*, already contains Problem 3, and the revised author's PDF [dated 26 February 2018](https://irma.math.unistra.fr/~guoniu/papers/p100tan.pdf#page=3) contains the same question. These precise archive texts, not an uninspected final journal page, are the source references.

For k≥2 let L_{kn+1}^{(k)} be the number of increasing labelled complete ordered k-ary trees with kn+1 vertices. The source defines the integer
\[
 M_{k^2n-kn+k}^{(k)}
 =\frac{(k^2n-kn+k)!L_{kn+1}^{(k)}}{(k!)^{kn+1}(kn+1)!}.
\]
A complete k-ary tree has k children at each nonleaf vertex; increasing labeling means parents have smaller labels than descendants. The source establishes integrality and for prime powers k=p^t, t≥2, M≡1 mod p². Problem 3 asks to evaluate m_n modulo k for k=p^t, p prime, t≥3, and conjectures that “the sequence (m_n)_{n≥0} is always periodic for any p and t.” It gives four sample periodic patterns. We answer the entire requested range and all indices, not just periodicity or a special congruence. Problems 1 and 2 (alternative divisibility proof and combinatorial models) are separate and not claimed.

## Theorem

For every prime p, t≥3, k=p^t, and n≥1, the exact residue is
\[
\boxed{m_n\equiv(-1)^{(k-1)(n-1)}\binom{kn-1}{k-1}\pmod{k}.}
\]
Also m_0=1. The sequence is periodic from n=0 with period P=p^{t-1}, meaning m_{n+P}=m_n for every n≥0. The period need not be the least; the original question did not ask to find the least period. The formula evaluates a single explicit binomial coefficient rather than a product of length growing with n. In particular the entire period can be computed independently of n.

## Proof

The source's equations (4.12)–(4.14) establish for every n≥1 that
\[
m_n\equiv \left[\prod_{i=0}^{(k-1)n} \binom{ki+k-1}{k-1}\right]
\left[\prod_{j=0}^{n-1}\binom{kj+k-1}{k-1}\right]\pmod{k}.
\tag{1}
\]
This is a cited ingredient, not rediscovered. It follows from weighting the k-ary tree configurations by their hook products, each hook congruent to 1 mod k, and the Fuss–Catalan enumeration. We only simplify their exact product and prove its periodicity.

Write R=Z/p^t Z, and interpret fractions with denominators prime to p in this ring. For every integer i, define a unit
\[
 B(i)=\prod_{j=1}^{k-1}(1+ki/j)\pmod{k}.
\]
To interpret the fractions at j divisible by p, write j=p^v u with u coprime to p and 0≤v≤t−1, and use 1+p^{t-v}iu^{-1} as the factor in R. For i≥0 this agrees with the binomial coefficient in (1) by the ordinary factorial product. Every factor is 1 modulo p, so all B(i) are units. This definition also makes sense for every negative i, without needing factorials of negative integers.

Let P=p^{t−1}. Shifting i by P leaves each factor fixed modulo p^t, since p^{t-v}P is a multiple of p^t. Thus B(i+P)=B(i). Replacing j by k−j in the product also gives the identity
\[
 B(-i-1)=(-1)^{k-1}B(i).
\tag{2}
\]
Indeed ki+k−j has the same denominator product after reversing j, and the numerator for B(-i-1) contains −(ki+k−j) for each j. Equality is valid as rational products with their p-cancelled denominators and hence in R.

Set C=∏_{i=0}^{P−1}B(i). We claim that C^p=1 in R. For a fixed j=p^v u, rearrange the finite product of j's factors across i. As i varies over the P integers, i modulo p^v is uniform. Hence these factors run equally often through the set
\[
 H_j=\{1+p^{t-v}x:x\in Z/p^vZ\}\subset R^\times,
\]
a multiplicative subgroup. It is closed under multiplication, contains 1, and its elements are units; finite closure implies closure under inverses. The product of all elements of any finite abelian group has square 1, because inversion permutes the group. Repeating each element P/p^v times therefore gives a product whose square is 1, and multiplying over j gives C²=1. Also C≡1 mod p. If p is odd, C+1 is a unit, so (C−1)(C+1)=0 implies C=1. If p=2, then C^p=C²=1 directly. This proves the claim for both parities without any cyclicity assumption on the group of odd units.

Define F on all integers by F(0)=1 and the recursion F(m+1)=F(m)B(m), valid in both directions because B(m) is a unit. Thus for m>0 F(m)=∏_{i=0}^{m−1}B(i); for m<0 F(m)=(∏_{i=m}^{−1}B(i))^{-1}. By periodicity, every P consecutive factors have product C and F(m+P)=C F(m) for every integer m. Since k=pP and C^p=1, it follows that
\[
 F(m+k)=F(m)
\tag{3}
\]
for every integer m.

Now (1) says m_n=F((k−1)n+1)F(n) in R. Equation (3) replaces the first F argument by 1−n, because the arguments differ by kn. For n≥1,
\[
 F(1-n)=\left[\prod_{i=1-n}^{-1}B(i)\right]^{-1}
 =\left[(-1)^{(k-1)(n-1)}F(n-1)\right]^{-1},
\]
by (2), including the empty product when n=1. Multiplying by F(n) yields
\[
 m_n=(-1)^{(k-1)(n-1)}B(n-1),
\]
as asserted.

For n=0, L_1^{(k)}=1 and the definition gives M_k^{(k)}=k!/k!=1. For n≥1 the closed formula has period P: B has period P, and the sign factor does as well, since k odd gives sign +1 and k even gives p=2, hence P even for t≥3. Finally at n=P, B(P−1)=B(-1)=(-1)^{k−1}B(0)=(-1)^{k−1}, so m_P=(-1)^{(k−1)P}=1=m_0. Thus periodicity starts already at index zero.

The formula independently reproduces the source examples, as exact residues:
- k=8: 1,1,5,5 repeating;
- k=27: 1,1,10 repeating;
- k=625: 1,1,126,376,126 repeating;
- k=16: 1,1,13,5,9,9,5,13 repeating.
These are checks, not used as evidence in the proof.

## Source and scope

The two linked primary versions give the identical question and product equations (4.12)–(4.14). Han and Liu's product formula is the prior ingredient; the contribution here is the single-binomial formula and the uniform period. No exact earlier solution was located in the related literature or citation records examined. Citation-index access was incomplete, and no exhaustive priority claim is made. No least-period claim or answer to Problems 1 and 2 is made.

## AI Usage

OpenAI Dot developed the argument and prepared the note.

## AI Reviewers

A separate OpenAI Dot agent independently checked the proof, original source and related literature. No human or Lean verification is claimed.
