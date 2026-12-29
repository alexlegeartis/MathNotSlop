# Larger subgroups of Sturmian matrices (2002)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

We give a negative answer to Wiman's largest-subgroup question, recorded by O'Bryant in 2002. A subgroup of order $p-1$ occurs in dimension $p$ for every odd prime $p\ge5$, exceeding the order of Wiman's subgroup. Moreover, $p-1$ is the largest possible order in this family.

## The question
For an irrational $\alpha\in(0,1)$ and a positive integer $N$, let
$\pi_{\alpha,N}\in S_N$ be the permutation that orders the fractional
parts of the first $N$ positive multiples of $\alpha$:
$$
 0<\{\pi_{\alpha,N}(1)\alpha\}<\cdots<
 \{\pi_{\alpha,N}(N)\alpha\}<1.
$$
O'Bryant [@obryant2004, Propositions 2.3.1 and 2.4.1] established
that his Sturmian matrix $M_N(\alpha)$ equals $M_{\pi_{\alpha,N}}$
in a faithful representation $\pi\mapsto M_\pi$ of $S_N$. In
particular, multiplication satisfies $M_\sigma M_\tau=M_{\sigma\tau}$.

Wiman's group, recorded in [@obryant2004, Section 4], is
$$
 G_n=\{M_{n-1}(c/n):1\le c<n,\ \gcd(c,n)=1\}.
$$
It is isomorphic to the group of units modulo $n$, as also announced
in Wiman's conference abstract [@wiman2002]. Wiman asks whether
$G_n$ has largest cardinality among groups contained in
$\{M_{n-1}(\alpha):0<\alpha<1\}$.
The rational slopes $c/n$ in this displayed group belong to open
Farey intervals of order $n-1$; the same matrices therefore occur at
irrational slopes. We use only irrational slopes in our construction.

## A larger modular subgroup
**Theorem.**
For every odd prime $p\ge5$, the largest order of a subgroup of
the Sturmian matrices $M_p(\alpha)$ is $p-1$.
In particular, $G_{p+1}$ is not a largest subgroup.

**Proof.**
First let $N\ge2$ be arbitrary, and take an integer $c$ with
$1\le c<N$ and $\gcd(c,N)=1$.
Choose an irrational $\varepsilon$ satisfying
$0<\varepsilon<1/N^2$, and set $\alpha=c/N-\varepsilon$.
For $1\le j<N$, write $r_j\in\{1,\ldots,N-1\}$ for the residue
of $cj$ modulo $N$. Then
$$
 \{j\alpha\}=\frac{r_j}{N}-j\varepsilon,\qquad
 \{N\alpha\}=1-N\varepsilon.
$$
The first $N-1$ quantities lie in $(0,1)$ and have precisely the
order of the distinct residues $r_j$: a positive difference of
residues contributes at least $1/N$, whereas the difference of the
perturbations has magnitude less than $1/N$.
The final fractional part exceeds $(N-1)/N$, so it is last.
Therefore
$$
 \pi_{\alpha,N}(k)\equiv c^{-1}k\pmod N\quad(1\le k<N),
 \qquad \pi_{\alpha,N}(N)=N.
$$
As $c$ varies over the units, these permutations form a subgroup
$H_N$ of order $\varphi(N)$, with composition given by multiplication
of units. Here $\varphi$ is Euler's totient function.
Faithfulness gives a subgroup of the Sturmian matrices of the same
order.

For $N=p$ an odd prime at least five, we have
$$
 |H_p|=p-1>\frac{p+1}{2}\ge\varphi(p+1)=|G_{p+1}|.
$$
It remains to show optimality.

If a Sós permutation $\pi_{\alpha,N}$ satisfies
$\pi_{\alpha,N}(1)=1$, then $\alpha$ is its smallest fractional
part. Were $\alpha>1/N$, the integer $j=\lceil1/\alpha\rceil$
would satisfy $2\le j\le N$ and
$0<\{j\alpha\}=j\alpha-1<\alpha$, a contradiction.
Thus $\alpha<1/N$, and the permutation is the identity.
Furthermore, if $\pi_{\alpha,N}(N)=1$, the slope $1-\alpha$
gives the reverse ordered list, beginning with 1. This reverse list
is therefore the identity, so $\pi_{\alpha,N}$ is the reversal
$R(k)=N+1-k$.

Let $K$ be any subgroup consisting of Sós permutations of degree
$N$. If $\sigma,\tau\in K$ satisfy $\sigma(1)=\tau(1)$, then
$\tau^{-1}\sigma\in K$ fixes 1 and must be the identity.
Hence evaluation at 1 is injective on $K$, and $|K|\le N$.
If $N\ge3$ is odd and $|K|=N$, some $\pi\in K$ satisfies
$\pi(1)=N$. Its inverse takes $N$ to 1 and is consequently
the reversal $R$. Since $R$ has order two, Lagrange's theorem
rules out the odd group order $N$.
We obtain $|K|\le N-1$ for odd $N\ge3$, with equality for
$N=p$ by the construction of $H_p$. The faithful matrix
representation transfers this bound to the Sturmian matrices.
$\square$

For example, at $n=6$ the permutations in $H_5$, in one-line
notation, are
$$
 (1,2,3,4,5),\quad (2,4,1,3,5),\quad
 (3,1,4,2,5),\quad (4,3,2,1,5).
$$
They form a cyclic group of order four, whereas $G_6$ has order two.
All four permutations occur at slopes $c/5-\sqrt{2}/1000$,
$c=1,2,3,4$.

## Relation to earlier work
The proof of O'Bryant's Theorem~3.1(i)
[@obryant2004, Section 3.2], using Sós's recurrence, already
identifies the modular form of any permutation whose last index
is fixed. Our construction realizes every unit of the adjacent
modulus in that form, and the reversal argument determines the
maximum group order for odd prime dimensions. The modular
description itself is thus not new.

The subsequent characterization of Sós permutations by Farey
intervals [@bockting2021] and the congruential recurrence for
their inverses [@nagata2026] address related structural questions.
The result here concerns the subgroup cardinality in Wiman's
specific question. In particular, we do not claim a formula for the
largest order in all composite dimensions.

The original matrix definition uses irrational slopes. If rational
slopes are also admitted whenever their length-$N$ factors give
a nondegenerate simplex, the result is unchanged. A rational slope
of reduced denominator at most $N$ has at most $N$ distinct
factors, by periodicity, and cannot produce that simplex. A rational
slope of larger reduced denominator has the same ordering and
factor set as nearby irrational slopes in its open Farey interval.

## AI Usage
Research and first drafting were led by OpenAI Dot.

## AI Reviewers
A separate OpenAI Dot researcher independently reviewed the
mathematical proof, the exact source question, and the scope of the
relationship to earlier work. No human or formal verification is
claimed.
