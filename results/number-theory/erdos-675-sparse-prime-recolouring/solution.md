# Repeating Prime-Colour Patterns by Sparse Recolouring (1979)

Alexey Kravatskiy  
[OpenSmallProblems](https://opensmallproblems.github.io/) · 15 December 2026

## Abstract

After changing at most a prescribed diverging number of primes up to each height, the prime-factor colour pattern of every initial block repeats under translation. The same shift preserves all colours of each integer in the block. The reduction uses admissible almost-prime tuples and also gives recurrence almost surely for independent prime colourings.

## 1. Prime-colour patterns

Write $\mathbb P$ for the primes. For a colouring $c:\mathbb P\to C$ and $a\ge1$, let $S_c(a)=\{c(p):p\in\mathbb P,\ p\mid a\}$. In particular, $S_c(1)=\varnothing$.

**Theorem.** Let $C$ be a nonempty finite or countable set, let $c_0:\mathbb P\to C$, and let $g:[2,\infty)\to[0,\infty)$ satisfy $g(x)\to\infty$. There exists $c:\mathbb P\to C$ such that
$$
\#\{p\le x:p\in\mathbb P,\ c(p)\ne c_0(p)\}\le g(x)\qquad(x\ge2).
$$
For every $n\ge1$ and every $\gamma\in C$, infinitely many positive integers $t$ satisfy
$$
S_c(t+a)=S_c(a)\quad(2\le a\le n),\qquad S_c(t+1)=\{\gamma\}.
\tag{1}
$$

[Erdős, §5, p. 69](https://www.renyi.hu/~p_erdos/1979-22.pdf#page=3) asked whether the primes can be partitioned into two sets, each containing $\gg x/\log x$ primes up to $x$, such that the integers composed of primes from one part have the translation property. In the modern formulation of [Erdős Problem 675(ii)](https://www.erdosproblems.com/675), this asks that for each $n$ there be $t>0$ preserving membership on $1\le a\le n$. For a chosen $\gamma$, an integer belongs to the associated semigroup precisely when its colour set is contained in $\{\gamma\}$, so (1) gives this inclusive convention. No positive shift can preserve the empty colour set of $1$; the prescribed colour condition handles this endpoint. Taking $g(x)=\log(2+x)$ preserves all relative prime densities that exist, since the prime counting function is asymptotic to $x/\log x$.

Liam Price's [July 2026 public claim](https://erdosproblems.ai/wiki/problems/integer_sequences/E0675/claims/2026_07_27_price) already gives the existence of a suitable partition for any prescribed density in $(0,1)$. Its detailed proof was not accessible for comparison. The theorem starts from an arbitrary prescribed colouring and bounds the changes by an arbitrary diverging function. It does not address the fixed sums-of-two-squares set in part (i) or the least squarefree-translation size in part (iii).

## 2. Proof via almost-prime tuples

We use the classical lower-bound sieve for admissible tuples, recalled in the introduction of [Maynard, *Almost-prime k-tuples*](https://doi.org/10.1112/S0025579313000028). For each fixed $r\ge1$ there is an integer $R(r)$ such that for any $r$ distinct, nonproportional integral linear forms with positive leading coefficients, if no prime divides their product for every integer argument, then arbitrarily large positive arguments give a product with at most $R(r)$ prime factors counted with multiplicity. The bound is on the number of prime factors and depends only on $r$; no uniform bound on the first argument is needed. For $r=1$ one can use Dirichlet's theorem.

**Lemma.** For $L\ge n\ge1$, there are arbitrarily large positive shifts $t$ such that $t+a=aF_a$ for $1\le a\le n$, where $F_a>1$, all prime divisors of the $F_a$ exceed $L$, they occur in only one $F_a$, and there are at most $R(n)$ of them altogether.

**Proof.** Put $M=L!\prod_{p\le L}p$ and $F_a(v)=1+(M/a)v$. For $p\le L$ all $F_a(v)$ are $1$ modulo $p$, since $a\mid L!$. For $p>L$ the product has at most $n<p$ roots modulo $p$. The forms are distinct with common constant term $1$, so the almost-prime input applies. Put $t=Mv$ at a positive argument $v$ supplied by the theorem. If a prime dividing $F_a(v)$ also divides $F_b(v)$, it divides $a-b$. This is impossible for $a\ne b$ because the prime is greater than $L\ge n$. $\square$

**Proof of the theorem.** Enumerate all pairs $(n,\gamma)$ with infinite repetitions, writing the $j$th pair as $(n_j,\gamma_j)$. At stage $j$, choose $L_j\ge\max(2,n_j)$ strictly beyond the previous fixed threshold, so large that $g(x)\ge\sum_{i\le j}R(n_i)$ whenever $x>L_j$. Assign the starting colours to any still-unassigned primes $\le L_j$, and keep these colours fixed.

Apply the lemma with $L=L_j$ to obtain a shift $t_j$ larger than all earlier shifts. For each $a\ge2$, give the primes of $F_a$ any one colour already present among the prime factors of $a$. Give the primes of $F_1$ colour $\gamma_j$. These assignments are compatible by the disjointness in the lemma. The factorization $t_j+a=aF_a$ gives (1). Now fix all colours through $t_j+n_j$ and $L_j$, using the starting colour at any remaining unassigned prime there. A later stage cannot alter the verified pattern.

The fixed thresholds increase without bound, so this process assigns all primes. If $L_j<x\le L_{j+1}$, only the first $j$ stages can change a prime $\le x$; the total is at most $\sum_{i\le j}R(n_i)\le g(x)$. Below the first threshold no change occurs. The infinitely repeated requirements give infinitely many distinct shifts. $\square$

In the two-colour setting one can make all changes in one direction. To make the first class recurrent, include only the forms associated to integers whose prime factors are all in that class, including $a=1$, and assign their new primes to that class. Every other $a\le n$ has a fixed prime divisor in the second class that still divides $a+t$. Use the stage budget $\max_{1\le r\le n}R(r)$ in place of $R(n)$. Thus the first class may be enlarged without removing a single one of its original primes.

**Corollary.** If prime colours are independent and drawn from one probability law giving every colour in $C$ positive probability, then (1) holds almost surely for every $n,\gamma$, with infinitely many shifts in each case.

**Proof.** Fix $n,\gamma$. Before exposing the colours, iterate the lemma with $L$ beyond all prime factors from the previous trials and shifts strictly increasing. The new-prime sets are disjoint and each has size at most $R(n)$. Conditional on the colours of the primes $\le n$, prescribe one allowed colour for each $a\ge2$ and $\gamma$ for $a=1$, just as in the preceding proof. If $b>0$ is the smallest probability of these finitely many colours, the sufficient success events are independent and each has probability at least $b^{R(n)}$. Almost surely infinitely many succeed. Taking the intersection over the countably many pairs proves the corollary. $\square$

## AI Usage

OpenAI Dot assisted with finding, checking, and writing the proof.

## References

1. T. F. Bloom, [Erdős Problem 675](https://www.erdosproblems.com/675), *Erdős Problems*.
2. P. Erdős, *Some unconventional problems in number theory*, Math. Mag. **52** (1979), 67–70, [§5, p. 69](https://www.renyi.hu/~p_erdos/1979-22.pdf#page=3).
3. J. Maynard, [*Almost-prime k-tuples*](https://doi.org/10.1112/S0025579313000028), Mathematika **60** (2014), 108–138.
4. L. Price, public claim on the translation property for integers built from a prescribed proportion of the primes, 27 July 2026; [archived summary](https://erdosproblems.ai/wiki/problems/integer_sequences/E0675/claims/2026_07_27_price).

