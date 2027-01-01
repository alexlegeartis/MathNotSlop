# Complete classification of binary binomid recurrences (2023)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 26 December 2026; revised 1 January 2027.

## Abstract

We classify the nonzero integer sequences satisfying a second-order integral recurrence that are binomid, or binomid at every level. The answer to Shapiro's 2023 classification question reduces to geometric and Lucas sequences and four characteristic-root cases governed by finite divisibility tests involving at most fifteen terms. Zixuan He (2026) had already given a counterexample to both implications to divisibility. We give another counterexample as a direct application of the finite criterion and distinguish the broader zero-parameter case.

Let $f=(f(1),f(2),\ldots)$ have nonzero integer terms, with $f(n+2)=P f(n+1)-Qf(n)$ for every $n\ge1$, where $P,Q\in\mathbb Z$. The characteristic polynomial is $x^2-Px+Q$. The sequence is *binomid* if all its generalized binomial coefficients are integers. Equivalently, writing 

$$
B(s,h)=\prod_{j=1}^h f(s+j)\qquad(s,h\ge0),
$$

 we require $B(0,h)\mid B(s,h)$ for every $s,h$. The $c$-th positive-indexed column of the binomid triangle is $g_c(n)=B(n-1,c)/B(0,c)$. The sequence is binomid at every level if these columns are all nonzero integer sequences and binomid. See Shapiro [5, Definitions 1, 2, 4 and Corollary 10].

In §4.4, Eq. (3), Shapiro uses the recurrence for $n\ge1$, discusses the $Q=0$ case separately, and thereafter assumes $Q\ne0$. The open question in that section is the following.

> Classify the binomid sequences satisfying the recurrence. Does either ordinary or every-level binomidness imply divisibility (meaning $f(m)\mid f(n)$ whenever $m\mid n$)?

[Shapiro, §4.4, Open Questions 27(1), p. 21 (2023)](https://arxiv.org/pdf/2302.02243v1#page=21); [journal Open Questions 29(1), p. 18 (2023)](https://math.colgate.edu/~integers/x57/x57.pdf#page=18) [5] (paraphrased).

Zixuan He [4, Theorem 3, pp. 4--5] already answered both implications negatively in a preprint dated 30 November 2026, leaving the classification separate in §6. Our main result is the structural classification and its finite tests, including binomidness at every level. For $Q\ne0$ the uniquely determined backward value is $f(0)=(P f(1)-f(2))/Q$, which need not be an integer. Only its vanishing matters.

**Theorem 1.** Suppose $Q\ne0$. The sequence $f$ is binomid precisely in the following (possibly overlapping) cases:

1.  $P f(1)=f(2)$, or $f(n+1)=D f(n)$ for all $n\ge1$ and some $D\in\mathbb Z$. In either case it is binomid at every level.

2.  The characteristic roots $\alpha,\beta$ are distinct and nonzero and $\alpha/\beta$ is a root of unity of order $r\in\{2,3,4,6\}$. Then $C=\alpha^r=\beta^r$ is a nonzero integer, $f(n+r)=C f(n)$, and $f$ is binomid if and only if 

$$
B(0,h)\mid B(s,h)\qquad (0\le s<r,\quad1\le h<r).
    \tag{1}
$$

 It is binomid at every level if and only if 

$$
R_c(0,h)\mid R_c(s,h)\qquad
     (1\le c,h<r,\quad 0\le s<r),
    \tag{2}
$$

 where $R_c(s,h)=\prod_{j=1}^h B(s+j-1,c)$.

The table below gives an equivalent integer coefficient formulation of Case 2. At most the first $3r-3\le15$ terms enter (1) or (2).

| $r$ | Coefficient condition ($Q\ne0$) | $C$ |
|---:|:---:|:---:|
| 2 | $P=0$ | $-Q$ |
| 3 | $Q=P^2$ | $-P^3$ |
| 4 | $P^2=2Q$ | $-Q^2$ |
| 6 | $P^2=3Q$ | $-Q^3$ |

For the broader class $Q=0$, both binomid properties hold if and only if $f(1)\mid f(2)$. In particular they hold automatically if the recurrence is imposed also at $n=0$ with an integral initial $f(0)$. That extra initialization must not be inferred from equation (3).

*Proof.* The key reason to expect a finite classification is that binomidness forces a strong restriction on the prime divisors of the terms. Once the non-geometric, non-Lucas possibilities are reduced to finite-period drift, block divisibility itself allows each index in the test to be reduced to a single period.

First observe that multiplying all terms by an integer $D\ne0$ does not change either binomid property, or the finite tests. Each product on the two sides of a block condition gains the same factor $D^h$; for a rectangle the factor is $D^{ch}$. The equivalence between the every-level property and unrestricted rectangular divisibility follows as well: the width-one test is ordinary binomidness, which makes the columns integral, and 

$$
R_c(s,h)=B(0,c)^h\prod_{j=1}^h g_c(s+j).
$$

 Since $B(0,c)\ne0$, the common factor cancels from each column's block divisibility condition.

When $Q=0$, the terms from $f(2)$ onward form a divisor chain because $f(n+1)=P f(n)$ for $n\ge2$. The binomid condition applied to blocks of length one requires $f(1)\mid f(2)$; conversely, that comparison makes the whole sequence a divisor chain. Every product sequence $n\mapsto B(n-1,c)$ is then also a divisor chain, so all rectangular tests hold. The sequence $(2,3,3,\ldots)$ with $P=1,Q=0$ demonstrates why the comparison cannot be dropped. It cannot satisfy the same recurrence at $n=0$, even allowing a rational value there, since that equation would force $f(2)=f(1)$.

For $Q\ne0$ define the initialized integer sequence $F$ by $F(0)=P f(1)-f(2)$ and $F(n)=Q f(n)$ for $n\ge1$. Direct substitution shows that the same recurrence holds for $F$ at every $n\ge0$. We may therefore prove the classification first under an integral initialization and then apply it to $F$. Multiplication by $Q$ preserves the conditions, geometricity and the finite tests. For an initialized sequence with initial term zero, uniqueness for the recurrence gives $F(n)=F(1)U_{P,Q}(n)$ where $U_{P,Q}(0)=0,\ U_{P,Q}(1)=1$. The positive-index terms of the normalized Lucas sequence $U_{P,Q}$ are nonzero by assumption on $F$; $P,Q$ cannot both vanish. Shapiro [5, Lemma 16 and Theorem 15] shows that these terms are binomid at every level. A geometric sequence with integral ratio is likewise a divisor chain, as are all its block-product sequences.

It remains to classify a binomid initialized sequence $F$ with $QF(0)\ne0$. Let $p$ be any prime not dividing $QF(0)$. Write $u(n)$ for $F(n)$ reduced modulo $p$. If the recurrence has a first zero at $a$, then $a>0$. No adjacent pair of zeros is possible: the recurrence runs both forwards and backwards over $\mathbb F_p$ since $Q\ne0\bmod p$, and such a pair would force $u(0)=0$.

In fact none of the next $a$ terms is zero. Otherwise $u(a+d)=0$ for some $1\le d\le a$. The two sequences 

$$
v(n)=u(a+1)u(n+d),\qquad w(n)=u(a+d+1)u(n)
$$

 satisfy the same recurrence and agree at indices $a,a+1$. Forward and backward uniqueness makes them equal at every $n\ge0$. Evaluating at $a-d$ gives $u(a+d+1)u(a-d)=0$. The first factor is nonzero, contradicting minimality of $a$. Hence $F(1)\cdots F(a)$ is divisible by $p$ whereas $F(a+1)\cdots F(2a)$ is not. Binomidness forbids this. Consequently *every prime divisor of any $F(n)$ divides the fixed nonzero integer $M=QF(0)$*.

Let $H=F(0)F(2)-F(1)^2$. The recurrence gives $F(1)F(3)-F(2)^2=QH$. If $H=0$, the length-one test gives $F(2)=D F(1)$ with integral $D$; cancellation in the determinant identity then gives $F(3)=D F(2)$. The recurrence propagates the equality $F(n+1)=D F(n)$ to all positive indices.

Suppose $H\ne0$. If $P^2=4Q$, then $P=2a,\ Q=a^2$ for a nonzero integer $a$ (the parity of $P$ follows from $4\mid P^2$). Induction yields 

$$
F(n)=\bigl(aF(0)+n(F(1)-aF(0))\bigr)a^{n-1},\qquad n\ge1.
$$

 Write $A=aF(0)\ne0$, $B=F(1)-aF(0)$. If $B\ne0$, take $n=3A^2M^2>0$. The factor $A+nB=A(1+3ABM^2)$ has a prime divisor outside $M$, because $1+3ABM^2$ has absolute value at least two and is congruent to one modulo every prime divisor of $M$. This contradicts the prime restriction. Thus $B=0$ and the sequence is geometric.

If $P^2\ne4Q$, the characteristic polynomial has distinct nonzero complex roots $\alpha,\beta$. Solving the first two equations and using recurrence uniqueness gives $F(n)=u\alpha^n+v\beta^n$ for all $n\ge0$, with 

$$
H=uv(\alpha-\beta)^2.
$$

 Both coefficients are nonzero. Ward's prime-divisor theorem [8] applies to this nondegenerate binary recurrence if $\alpha/\beta$ is not a root of unity, yielding infinitely many prime divisors of its nonzero terms. In particular one such prime would not divide $M$, contrary to our restriction. The theorem's hypotheses here are precisely distinct nonzero roots, nonzero Binet coefficients and a ratio that is not a root of unity; see also Stewart [7, pp. 12, 14].

Put $z=\alpha/\beta$. If $z$ is a root of unity, $z+z^{-1}=P^2/Q-2$ is both rational and an algebraic integer, hence an integer. Since $|z|=1$, this integer is between $-2$ and $2$. It cannot be $2$, for that would give $(z-1)^2=0$ and $\alpha=\beta$. The four remaining values correspond exactly to the coefficient conditions in the table. The relations for $z$ are respectively $z=-1,\ z^2+z+1=0,\ z^2+1=0,\ z^2-z+1=0$, which have exact respective orders $2,3,4,6$. In the last case $z^3=-1,\ z\ne-1$, excluding all smaller orders; conversely each of the listed coefficient cases gives the indicated polynomial relation. The same coefficient cases and multipliers occur in the classical $p$-regular degenerate recurrence setting of Somer and Carlip [6, Theorem 3.5, p. 117], who cite Ward for the coefficient descriptions.

For any root $x$ of the characteristic polynomial, substitute $x^2=Px-Q$ successively to obtain the common powers in the table. More explicitly, $x^3=(P^2-Q)x-PQ$, $x^4=(P^3-2PQ)x+Q^2-P^2Q$; in the last case the coefficient condition gives $x^3=2Qx-PQ$, whose square simplifies to $-Q^3$. All the multipliers are nonzero integers. This proves $F(n+r)=C F(n)$ in the distinct-root case, and hence the same drift for the original $f$. The identity also holds for every sequence satisfying the corresponding coefficient recurrence, directly by substituting the recurrence $r$ times.

We now establish the sufficiency and exact finite-test claims using only products, including when $C<0$. Suppose $f(n+r)=C f(n)$, with $r>0$ and all terms nonzero. Sliding a block of length $r$ one step cancels the shared factors and gains the factor $C$. In our notation this gives 

$$
B(s,r)=C^sB(0,r),\qquad B(s+r,h)=C^h B(s,h).
$$

 The second identity lets us extend a divisibility test from a shift $s$ to $s+r$ simply by multiplication. To extend it from length $h$ to $r+h$, use 

$$
\begin{aligned}
B(0,r+h)&=B(0,r)C^hB(0,h),\\
B(s,r+h)&=C^sB(0,r)C^hB(s,h).
\end{aligned}
$$

 If $B(s,h)=kB(0,h)$, the new quotient is the integer $C^s k$. Thus ordinary divisibility reduces both the block length and shift modulo $r$, with length zero automatic. This proves (1).

For rectangles, fix $c<r$. The block-product sequence $n\mapsto B(n-1,c)$ has drift factor $C^c$ over $r$ steps, so the same length and shift argument applies. The rectangle tests of width $c<r$ are therefore sufficient for all shifts and heights at these widths. The sequence $n\mapsto B(n-1,r)$ is geometric with ratio $C$ and supplies all the tests of width $r$. For any larger width, the identities 

$$
B(s,r+c)=B(s,r)C^cB(s,c),\qquad
 R_{r+c}(s,h)=R_r(s,h) C^{ch}R_c(s,h)
$$

 show that a test for width $r+c$ follows from the tests for widths $r$ and $c$. Induction proves (2). The largest positive index in its finite test is $s+(h-1)+(c-1)+1\le3r-3$. Since arbitrary rectangle tests are exactly every-level binomidness, this completes the classification. Returning to the original positive-index sequence via the integer extension above proves the theorem without any assumption of an integral backward value. ∎

## Negative implications and positive companion

The explicit sequence with $F(0)=-7,\ F(1)=2,\ P=2,\ Q=4$ has positive-index terms 

$$
2,\ 32,\ 56,\ -16,\ -256,\ -448,\ldots
$$

 and drift $F(n+3)=-8F(n)$, because $Q=P^2$. The first three positive-index terms are nonzero, so drift proves nonvanishing throughout. Here are all the nontrivial rectangular test quotients; those of shift zero are one.

| $c$ | $(s,h)=(1,1)$ | $(1,2)$ | $(2,1)$ | $(2,2)$ |
|---:|---:|---:|---:|---:|
| 1 | 16 | 28 | 28 | -14 |
| 2 | 28 | -14 | -14 | -32 |

They are all integers. Therefore this sequence is binomid at every level, yet $2\mid4$ and $F(2)=32$ does not divide $F(4)=-16$. Since $F(2)/F(1)=16$ differs from $F(3)/F(2)=7/4$, it has genuine recurrence order two even over the rationals; also $QF(0)=-28\ne0$.

Taking the absolute values yields a positive companion $g$ with $g(n+3)=8g(n)$, with the same divisibility properties and absolute values of the above test quotients. The first five terms $2,32,56,16,256$ show that it cannot satisfy a rational recurrence $g(n+2)=P'g(n+1)-Q'g(n)$. Indeed the first two comparisons force $P'=110/57,\ Q'=164/57$, contradicting the third. In particular it cannot have order one, so its rational recurrence order is exactly three. This example does not settle the separate general question 29(2) about higher order.

## Related work

Shapiro [5, Proposition 28, p. 18] treats the divisible subfamily and lists the possible periods. His proof outline credits Hall [3] for finite prime support of divisible recurrent sequences and Ward's prime-divisor theorem for the resulting root-of-unity restriction. The distinct step here derives finite prime support from binomidness itself, with no pointwise divisibility assumption, and the block argument gives the finite tests for both binomid properties. He [4, Theorem 3, §6] already refutes both implications in Open Questions 29(1), using the sequence $2^n g_n$ with $g_0=-9$, $g_1=1$, $g_2=8$ on the three residue classes, repeated periodically ($P=-2$, $Q=4$). His proof uses the valuations at 2 and 3. The classification and Question 29(2) are left separate there. Our example is different, but we make no claim to a first negative answer. The positive order-three example is not a classification of higher-order recurrences. Caalim and Tanaka [1, 2] study lexicographically minimal extensions of nonnegative binomid indices, not this signed binary recurrence classification.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/b3b94fc9e1b4863be987d777f055309d4efaa0f9/results/number-theory/shapiro-binary-binomid-classification/lean) models actual signed integer sequences, recurrence equations, block products and columns. It verifies both classifications, the corrected $Q=0$ assertion, the index regression, the root alternatives and all finite-product tests and bounds, as well as both counterexamples. Two established results are explicit theorem premises: Ward's prime-divisor theorem in precisely the nondegenerate binary case above, and Shapiro's Lemma 16 together with Theorem 15 for nonvanishing normalized Lucas sequences. In the existing Google DeepMind formalization of Shapiro's preprint, the latter implication is proved in [`isBinomidAtEveryLevel_lucasU`](https://github.com/google-deepmind/formal-papers-2023/blob/b88130070ffb844bc77a5c0ce553e87c8954dea7/arxiv/2302.02243/Papers/arxiv_2302_02243/DivisorProducts.lean#L660-L665). Its [linear-recurrence module](https://github.com/google-deepmind/formal-papers-2023/blob/b88130070ffb844bc77a5c0ce553e87c8954dea7/arxiv/2302.02243/Papers/arxiv_2302_02243/LinearRecurrences.lean) also repairs the divisible-subfamily proposition by an explicit nondegeneracy condition and proves it using the $S$-unit theorem. It does not provide the binomid classification. These prior developments are not imported or replayed in our formalization. All eleven modules were independently replayed and the final declarations depend only on standard Lean axioms after the two listed inputs are made explicit. The examples, index correction and finite tests are unconditional.

## AI Usage

OpenAI Dot developed the classification argument and formalization. The revised proof uses a direct modular first-zero gap, integer products and explicit common characteristic-root powers, instead of relying on an integral backward initial value.

## AI Reviewers

Separate AI reviewers checked the source question, the mathematical scope, the two established input applications, and independently replayed all eleven Lean modules. This is not human peer review.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/number-theory/shapiro-binary-binomid-classification/note.pdf) stated a classification including $Q=0$ without distinguishing the positive-index and initialized conventions. Equation (3) starts at $n=1$, so for $Q=0$ the additional comparison $f(1)\mid f(2)$ is necessary. The revision corrects that companion, treats the rational backward value for $Q\ne0$ by clearing denominators, and credits He and the earlier formalized ingredients. The original classification for $Q\ne0$ is unchanged.

## References

[1] Jonathan Caalim and Yu-ichi Tanaka. Lexicographically minimal extension of a finite binomid index. *Integers*, 24:A53, 2024. [doi:10.5281/zenodo.11221709](https://doi.org/10.5281/zenodo.11221709).

[2] Jonathan Caalim and Yu-ichi Tanaka. Generalized binomial coefficients and the monoid of lexicographically minimal extensions. *Integers*, 26:A113, 2026. [doi:10.5281/zenodo.23216911](https://doi.org/10.5281/zenodo.23216911), [arXiv:2505.20018v1](https://arxiv.org/abs/2505.20018v1).

[3] Marshall Hall. Divisibility sequences of third order. *American Journal of Mathematics*, 58(3):577–584, 1936. [doi:10.2307/2370976](https://doi.org/10.2307/2370976).

[4] Zixuan He. [Additive valuation sets and the boundary of every-level binomidness](https://worldresearchstate.com/research/papers/WRS-P000545/v/1/). World Research State, WRS-P000545-v1, 2026.

[5] Daniel B. Shapiro. Divisibility properties for integer sequences. *Integers*, 23:A57, 2023. [doi:10.5281/zenodo.8214835](https://doi.org/10.5281/zenodo.8214835), [arXiv:2302.02243v1](https://arxiv.org/abs/2302.02243v1).

[6] Lawrence Somer and Walter Carlip. [$p$-Stability of degenerate second-order recurrences](https://www.fq.math.ca/Papers1/42-2/quartcarlip02_2004.pdf). *The Fibonacci Quarterly*, 42(2):114–127, 2004.

[7] Cameron L. Stewart. On divisors of terms of linear recurrence sequences. *Journal für die reine und angewandte Mathematik*, 333:12–31, 1982. [doi:10.1515/crll.1982.333.12](https://doi.org/10.1515/crll.1982.333.12).

[8] Morgan Ward. Prime divisors of second order recurring sequences. *Duke Mathematical Journal*, 21(4):607–614, 1954. [doi:10.1215/S0012-7094-54-02163-8](https://doi.org/10.1215/S0012-7094-54-02163-8).
