# Lucas trace sequences as simultaneous orderings (2010)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

For every integer $s$ with $|s|\geq3$, the Lucas trace recurrence $a_0=2,\ a_1=s,\ a_{n+2}=s a_{n+1}-a_n$ is a simultaneous ordering of its value set for all primes. A cyclotomic factorization and inversion invariance give the integrality of its Newton interpolation quotient. For $s\geq3$, the sequence is neither an affine image of the classical examples nor a unary rational polynomial orbit. In particular, the even-index Lucas numbers answer Chabert's question about additional natural simultaneous orderings.

## Original problem

Jean-Luc Chabert, [*An overview of some recent developments on integer-valued polynomials: Answers and Questions*](https://doi.org/10.5802/acirm.27), *Actes des rencontres du CIRM* 2(2) (2010), 3–14, [Question E, p. 12](https://www.numdam.org/item/10.5802/acirm.27.pdf#page=11), asks:

> Find natural subsets of $\mathbb Z$ which admit simultaneous orderings, that is, sequences which are $p$-orderings for every prime $p$.

Cahen, Fontana, Frisch and Glaz, [*Open Problems in Commutative Ring Theory* (2014)](https://doi.org/10.1007/978-1-4939-0925-4_20), [Problem 16, manuscript p. 8](https://www2.math.uconn.edu/~glaz/My_Articles/OpenProblemsInCommutativeRingTheory.Springer14.pdf#page=8), formulate the more specific question:

> Are there any other ‘natural’ self ordered sequences neither obtained by a dynamical construction nor by an affine map applied to the three previous examples?

The dynamical construction refers to iteration of a polynomial on the integers. The three examples are the usual alternating enumeration of the integers, the squares and the triangular numbers. Geometric sequences are already covered by polynomial iteration. The word “natural” is explicitly informal. Chabert's [2014 survey, Section 5.2, Question 2](https://www.lamfa.u-picardie.fr/chabert/graz.survey.pdf#page=12) and Cahen–Chabert [2016, p. 325 after Proposition 25](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Cahen-Chabert.pdf#page=16) repeat the question.

A sequence of distinct integers $(a_j)_{j\geq0}$ is self-simultaneously ordered if, at each stage $n$, $a_n$ minimizes the $p$-adic valuation of $\prod_{k<n}(x-a_k)$ over the sequence's value set, simultaneously for every prime $p$. Equivalently, by the usual prime-factor divisibility criterion,
$$
\prod_{k=0}^{n-1}(a_n-a_k)\ \mid\ \prod_{k=0}^{n-1}(a_m-a_k)\qquad(m,n\geq0). \tag{1}
$$

## Theorem

For every integer $s$ with $|s|\geq3$, the sequence
$$
a_0=2,\qquad a_1=s,\qquad a_{j+2}=s a_{j+1}-a_j
$$
is self-simultaneously ordered. For $s\geq3$ its value set is not an affine image of the classical integer, square, triangular or integral geometric sequences and is not an orbit of a polynomial in $\mathbb Q[X]$, even after such an affine transformation.

## Proof

Choose the real root $u$ of $X^2-sX+1$ with $|u|>1$. The other root is $u^{-1}$ and the recurrence gives $a_j=u^j+u^{-j}\in\mathbb Z$. When $u>1$,
$$
a_{j+1}-a_j=(u-1)(u^j-u^{-j-1})>0.
$$
When $u<-1$, the signs alternate and the absolute values strictly increase by the same calculation with $|u|$. Hence the terms are distinct.

The case $n=0$ in (1) is immediate; when $m<n$ the right-hand product has a zero factor. Suppose $m\geq n\geq1$. For an indeterminate $z$, let $A_j(z)=z^j+z^{-j}$. Direct multiplication gives
$$
A_j(z)-A_k(z)=z^{-j}(z^{j-k}-1)(z^{j+k}-1).
$$
Thus the quotient is
$$
\begin{aligned}
Q_{m,n}(z)
&:=\prod_{k=0}^{n-1}\frac{A_m(z)-A_k(z)}{A_n(z)-A_k(z)}\\
&=z^{-n(m-n)}
\frac{(z^m-1)\prod_{i=m-n+1}^{m+n-1}(z^i-1)}
{(z^n-1)\prod_{i=1}^{2n-1}(z^i-1)} .
\end{aligned}
\tag{2}
$$
The extra factors account for the repeated index at $k=0$.

For every $d\geq1$, the multiplicity of the cyclotomic factor $\Phi_d(z)$ in the denominator of the fraction in (2) is
$$
\left\lfloor\frac{2n-1}{d}\right\rfloor+\mathbf 1_{\{d\mid n\}}.
$$
Every interval of $2n-1$ consecutive integers contains at least $\lfloor(2n-1)/d\rfloor$ multiples of $d$. This suffices if $d\nmid n$, or if both $d\mid n$ and $d\mid m$ (using the numerator's extra factor in the latter case). Otherwise $d\mid n$ and $d\nmid m$. The interval $[m-n,m+n-1]$ has length $2n$ and exactly $2n/d$ multiples of $d$. Its first integer $m-n$ is not such a multiple, so deleting it leaves exactly $2n/d=\lfloor(2n-1)/d\rfloor+1$ multiples in the required interval.

By the factorization $z^i-1=\prod_{d\mid i}\Phi_d(z)$ with monic integral factors, the fraction in (2) is in $\mathbb Z[z]$. Hence $Q_{m,n}\in\mathbb Z[z,z^{-1}]$. Each $A_j$ is fixed by $z\mapsto z^{-1}$, so $Q_{m,n}$ is symmetric: it is an integral linear combination of $1$ and $z^j+z^{-j}$ for $j\geq1$. Each $z^j+z^{-j}$ is an integral polynomial in $z+z^{-1}$, by starting with $2,z+z^{-1}$ and applying the second-order recurrence. Therefore
$$
Q_{m,n}(z)\in\mathbb Z[z+z^{-1}].
$$
Evaluating at $z=u$ is legitimate since $|u|>1$ and the denominator factors are nonzero. We conclude $Q_{m,n}(u)\in\mathbb Z$, proving (1).

For $s\geq3$ the sequence is positive and increasing, with
$$
a_j\sim u^j,\qquad \frac{a_{j+1}}{a_j}\longrightarrow u=\frac{s+\sqrt{s^2-4}}{2}.
$$
The ratio is irrational since $(s-1)^2<s^2-4<s^2$. Exponential growth rules out affine images of squares, triangular numbers or integer rays; an affine image of all of $\mathbb Z$ is unbounded below. An affine image of a positive integral geometric sequence has a rational limiting consecutive ratio; a negative integral base gives values unbounded in both signs.

If $a_{j+1}=f(a_j)$ eventually with $f\in\mathbb Q[X]$, then $f(a_j)/a_j$ tends to zero for a constant polynomial, a rational number for a linear one, or diverges in absolute value for higher degree. This contradicts the irrational ratio above.

Even equality of the value set with a polynomial orbit in another order is impossible. A polynomial carrying an orbit through this positive unbounded set must satisfy $f(x)>x$ for sufficiently large $x$: otherwise $f(x)\leq x$ eventually, and the orbit is bounded, since below that threshold it visits a finite set of integers and above the threshold it cannot increase. Once the orbit exceeds the threshold it increases forever. If it visits exactly the trace value set, its increasing tail must enumerate the consecutive $a_j$ beyond the largest of the finitely many deleted initial terms. This contradicts the same limiting ratio argument. Affine conjugation preserves rational polynomial coefficients. $\square$

For $s=3$, $u=((1+\sqrt5)/2)^2$ gives $a_j=L_{2j}$, where $L_j$ are the classical Lucas numbers. Thus $2,3,7,18,47,123,\ldots$ is a familiar example of the requested kind.

## Related work and scope

The wider program of characterizing subsets of the integers which admit simultaneous orderings is described by [Chabert and Cahen (2006)](https://doi.org/10.1007/978-0-387-36717-0_6). [Adam, Chabert and Fares (2010)](https://doi.org/10.1515/INTEG.2010.037), Theorem 17 and Propositions 18–20, established the quadratic-image classification and unary polynomial orbit examples. [Elliott (2014)](https://math.colgate.edu/~integers/o38/o38.pdf#page=8), Example 1.9 and Problem 1.11(3), p. 8, asks more broadly which second-order linear recurrences admit simultaneous orderings and about their Newton basis coefficients. Our theorem supplies examples, not that broader classification. [Nguyen (2025)](https://doi.org/10.1016/j.aam.2024.102810) studies generalized factorials and binomial coefficients for sets already admitting simultaneous orderings.

The recent [Codex Calculemus study of the same Problem 16 (4 July 2026)](https://github.com/elementalcollision/leibniz-daemon/blob/main/docs/results/prob16-self-ordered-proofs-2026-07-04.md) proves the known arithmetic and integer-base geometric cases; the later [finite census (9 July 2026)](https://codexcalculemus.com/cycles/cycle_000011/) gives negative examples, including the ordinary Fibonacci sequence. The even-index Lucas trace is distinct from those classes. Cyclotomic factorization and the recurrence for symmetric Laurent polynomials are classical. The result is the additional natural family required by Chabert's question, not a new identity for cyclotomic or Chebyshev polynomials or a classification of all simultaneous orderings.

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

An independent OpenAI Dot researcher verified the proof, the original question and the related literature within the stated scope.
