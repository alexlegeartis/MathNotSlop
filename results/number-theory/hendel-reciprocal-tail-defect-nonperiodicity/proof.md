# Bounded nonperiodic reciprocal-tail defects for integer recurrences (2009)

Alexey Kravatskiy · 29 December 2026  
Research led by OpenAI Dot

## Abstract

Let $G_0=2$, $G_1=7$ and $G_n=7G_{n-1}-8G_{n-2}$, and let $H_n$ denote the nearest integer to the reciprocal of $\sum_{j\ge n}G_j^{-1}$. The integer sequence $H_n-7H_{n-1}+8H_{n-2}$ is bounded but not eventually periodic. The two growing terms in the reciprocal-tail expansion have coefficients that fail the conjugacy relation required by a rational generating function. This gives a negative answer to Hendel's 2009 question and refutes his 2011 eventual-periodicity conjecture even for a positive integer recurrence.

## Original question

For a real linear recurrence $G_n=\sum_{i=1}^{m}a_iG_{n-i}$ for which the reciprocal tails exist and are nonzero, define

$$
h_n=\left(\sum_{j=n}^{\infty}\frac{1}{G_j}\right)^{-1},
\qquad H_n=\lfloor h_n+1/2\rfloor,
\qquad T_n=H_n-\sum_{i=1}^{m}a_iH_{n-i}.
$$

In 2009 Russell Hendel asked whether the rounding $H_n$ preserves the recurrence up to a periodic error:

> If $T_n$ is bounded, must it be periodic?

Hendel, Problem 009:02(3), [Problems proposed 17 and 19 December 2009, p. 2](https://westcoastnumbertheory.org/wp-content/uploads/2018/02/wcnt-problems-2009.pdf#page=2).

In the binary case $G_n=ca^n+db^n$ with real parameters satisfying his conditions (1.8) and $b^2<a$, Hendel subsequently established boundedness and explicitly conjectured eventual periodicity [2, Conjecture 2.2, p. 42]. We answer the 2009 question and this later conjecture together, within the subclass of positive integer sequences.

## Result and proof

**Theorem.** Let $a,b$ be the two roots of a monic irreducible quadratic in $\mathbb Z[x]$, with $a>b^2>1$ and $b>1$. Set

$$
G_n=a^n+b^n,\qquad T_n=H_n-(a+b)H_{n-1}+abH_{n-2}.
$$

Then $(G_n)_{n\ge0}$ is a positive integer sequence with convergent reciprocal sum, and $(T_n)_{n\ge2}$ is a bounded integer sequence which is not eventually periodic.

In particular, this holds for

$$
G_0=2,\qquad G_1=7,\qquad G_n=7G_{n-1}-8G_{n-2}\quad(n\ge2).
$$

*Proof.* The trace and product $a+b$ and $ab$ are integers. The initial values $G_0=2$, $G_1=a+b$ and the binary recurrence show that every $G_n$ is an integer. Also $G_n\ge a^n>0$, so the reciprocal series converges.

The rounded reciprocal tails satisfy the following two-term estimate, a special case of Hendel's expansion [2, Eq. (4.2), p. 49]:

$$
H_n=Aa^n+Bb^n+O(1),\qquad
A=\frac{a-1}{a},\quad B=\frac{(a-1)^2}{a^2-b}. \tag{1}
$$

For completeness, write

$$
\frac{1}{G_j}=a^{-j}
-\left(\frac{b}{a^2}\right)^j
+O\left(\left(\frac{b^2}{a^3}\right)^j\right),
$$

using $(1+x)^{-1}=1-x+x^2/(1+x)$ with $x=(b/a)^j$. Summation of geometric series gives

$$
\sum_{j=n}^\infty \frac1{G_j}
=\frac{a}{a-1}a^{-n}
-\frac{1}{1-b/a^2}\left(\frac b{a^2}\right)^n
+O\left(\left(\frac{b^2}{a^3}\right)^n\right).
$$

After factoring out $a^{-n}$, apply the same reciprocal identity to obtain

$$
h_n=Aa^n+Bb^n+O\left((b^2/a)^n\right).
$$

Since $b^2<a$, rounding proves (1). The first two terms satisfy the original recurrence, so $T_n$ is bounded and integral.

Suppose that $T_n$ is eventually periodic. Its formal power series $T(z)=\sum_{n\ge2}T_nz^n$ is rational over $\mathbb Q$, with at most simple poles at roots of unity: the periodic tail is a polynomial times $(1-z^p)^{-1}$ for some positive integer $p$. Hence $H(z)=\sum_{n\ge0}H_nz^n$ is also rational over $\mathbb Q$, by the identity

$$
(1-az)(1-bz)H(z)
=H_0+(H_1-(a+b)H_0)z+T(z).
$$

Its possible poles outside the roots of unity are the two distinct simple poles $1/a,1/b$. Partial fractions give

$$
H(z)=\frac{C}{1-az}+\frac{D}{1-bz}+R(z),
$$

where $R(z)$ has only simple root-of-unity poles, and its Taylor coefficients are bounded. Indeed each such pole contributes a constant times powers of a root of unity, and any polynomial part has finitely many nonzero coefficients. It follows that

$$
H_n=Ca^n+Db^n+O(1).
$$

Comparing with (1), division by $a^n$ yields $C=A$ and subsequent division by $b^n$ yields $D=B$.

Let $\sigma$ be the nontrivial automorphism of $\mathbb Q(a)=\mathbb Q(b)$, interchanging $a$ and $b$. Since $H(z)$ is rational over $\mathbb Q$, its two coefficients are conjugate:

$$
\sigma(C)=D.
$$

To see this directly, evaluate the rational function $(1-az)H(z)$ after cancelling its possible pole at $z=1/a$, to obtain $C$; applying $\sigma$ gives the corresponding evaluation at $1/b$, namely $D$. This also covers a removable pole. But the coefficients in (1) do not satisfy this relation:

$$
B-\sigma(A)=\frac{(a-b)^2}{b(a^2-b)}>0.
$$

The contradiction proves nonperiodicity.

For the displayed integer recurrence, take $a=(7+\sqrt{17})/2$ and $b=(7-\sqrt{17})/2$. They are the roots of $x^2-7x+8$, irreducible over $\mathbb Q$, and satisfy $a>5$ and $1<b<2$, so $a>b^2>1$. $\square$

## Related Work

Hendel's 2011 Theorem 3.1 and Corollary 4.3 already establish the asymptotic expansion and boundedness in the relevant binary setting. The new step here is the incompatibility of the expansion coefficients with rationality of the generating function, which rules out eventual periodicity. His Example 4.6 reports apparent nonperiodicity in a bounded test sequence for a different recurrence; that observation is not a proof of the failure of eventual periodicity relative to the original recurrence.

If arbitrary real coefficients are allowed, as in the 2009 question, an easier counterexample is $G_n=a^n$ for irrational $a>1$. Here $h_n=(a-1)a^{n-1}$, and $H_n-aH_{n-1}$ is bounded by the rounding errors. Equal values of that difference would force equality of the corresponding integer pairs by irrationality of $a$, which is impossible for distinct sufficiently large indices. The positive integer example above shows that the obstruction remains even with integer initial values and integer recurrence coefficients. The other questions in Problem 009:02, concerning conditions for periodicity and closed forms, are not addressed.

## AI Usage

OpenAI Dot developed the integer recurrence example and the generating-function argument.

## AI Reviewers

An independent OpenAI Dot agent checked the source statements, the mathematical proof, and relevant prior work; it identified the exact later formulation in Conjecture 2.2 and simplified the general conjugacy obstruction.

## References

[1] Western Number Theory Problems, [Problems proposed 17 and 19 December 2009](https://westcoastnumbertheory.org/wp-content/uploads/2018/02/wcnt-problems-2009.pdf), 2009.

[2] Russell Jay Hendel, *Almost-Recursiveness of Reciprocals of Linearly Recurrent Sequences*. The Fibonacci Quarterly 49(1), 41–50 (2011). [doi:10.1080/00150517.2011.12428073](https://doi.org/10.1080/00150517.2011.12428073).
