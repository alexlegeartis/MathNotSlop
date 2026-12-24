# Proof

# The question and exact recurrence

Let $SC(n)$ be the set of possible numbers of valid mountain--valley
assignments of a flat-foldable single vertex of degree $2n$, with
variable sector angles as in Hull and Chang [@hc]. They give bounds on
$|SC(n)|$, including $(n+1)2^{n-2}$, and discuss whether the growth is
exponential. Hull's subsequent textbook [@hull Chapter 5, p. 105, Open
Problem 5.1] explicitly asks for the asymptotic nature of $|SC(n)|$.

::: theorem
As $n\to\infty$, $$|SC(n)|=\exp\big(\Theta(\sqrt{n/\log n})\big).$$ In
particular the spectrum has superpolynomial but subexponential growth.
:::

We use the exact recurrence of Hull and Chang (Theorem 6), also stated
as Theorem 5.30 in Origametry: $$SC(n)=\left\{2\binom{2n}{n-1}\right\}
 \cup\bigcup_{i=1}^{n-1}\left[\binom{2i}{i}SC(n-i)
 \cup\binom{2i+1}{i}SC(n-i)\right],
 \qquad SC(1)=\{2\}.$$ Consequently $SC(n)$ consists exactly of products
of the form $$N=2\binom{2m}{m-1}\prod_{j=1}^t B_{i_j}^{\sigma_j},
 \quad B_i^-=\binom{2i}{i},\quad B_i^+=\binom{2i+1}{i},
 \quad m+\sum_j i_j=n,$$ with $m,i_j\ge1$ and signs
$\sigma_j\in\{-,+\}$. The product representation is prior, and every
such product is realizable by the recurrence. The sum of the upper
arguments of its binomial factors is at most $3n$.

# The bound on prime-valuation variation

For a dyadic interval $P\le p<2P$ ($P\ge2$), list the primes
$p_1<\cdots<p_r$ and let $e_l=v_{p_l}(N)$, $e_0=0$. For a binomial
coefficient with upper argument $A=B+C$, Legendre's formula gives
$$v_p\binom AB=\sum_{j\ge1}
 (\lfloor A/p^j\rfloor-\lfloor B/p^j\rfloor-\lfloor C/p^j\rfloor).$$ For
each nonnegative integer $D$ the sequence $\lfloor D/p_l^j\rfloor$ is
nonincreasing in $l$, and its total variation starting at zero is at
most $2D/P^j$. Thus the total variation of the prime valuations of this
factor on the dyadic interval is at most $4A/(P-1)\le8A/P$. Summing over
factors and including the terminal factor two yields
$$\sum_{l=1}^r |e_l-e_{l-1}|\le26n/P.$$ Only primes $\le2n+1$ are
required. Set $L=\lfloor26n/P\rfloor$. Integer vectors of length $r$
with sum of absolute coordinates at most $L$ number at most
$$2^{\min(r,L)}\binom{r+L}{r}.$$ The absolute values are weak
compositions and there are at most $\min(r,L)$ nonzero signs. The
valuation vector is recovered from its successive differences, so the
displayed count is an upper bound on this dyadic block.

For $r,L>0$ let $$F(r,L)=r\log(1+L/r)+L\log(1+r/L).$$ Then the logarithm
of the count is at most $2F(r,L)$ by the binomial entropy bound and
$\min(r,L)\log 2\le F(r,L)$. Blocks with either parameter zero
contribute nothing. The function $F$ is increasing in both arguments and
homogeneous of degree one.

# The upper bound

Put $H=\sqrt{n/\log n}$ and $Y=\sqrt{n\log n}$. For $P<n^{1/4}$, simply
use the at most $(1+26n)^r$ possible valuation vectors. The sum of $r$
over these blocks is $O(n^{1/4})$, so their total logarithmic
contribution is $O(n^{1/4}\log n)=o(H)$.

For $P\ge n^{1/4}$, write $x=P/Y$. Classical prime-counting estimates
give $$r\le C P/\log P\le 4C Hx,\qquad L\le26n/P=26H/x .$$ Monotonicity
and homogeneity of $F$ show that the logarithmic contribution of this
block is at most a constant times
$$H\left[x\log(1+x^{-2})+x^{-1}\log(1+x^2)\right].$$ The bracket is
invariant under replacing $x$ by $1/x$ and is bounded by
$C\min(x,1/x)(1+|\log x|)$, using $\log(1+t)\le t$. Along dyadic $P$,
the $x$ values form a geometric progression of ratio two. The sum of
these bounds is uniformly finite, by splitting at $x=1$ and summing
$\sum_{j\ge0}2^{-j}(1+j)$. Unique factorization injects the spectrum
into the product of all admissible block encodings, hence
$\log|SC(n)|=O(H)$.

# The matching lower bound

Take a small fixed constant $c>0$ and all odd primes $p\le cY$. Give
prime $p$ weight $w_p=(p-1)/2$. The sum of weights is at most
$(cY/2)\pi(cY)=O(c^2n)$ for large $n$, so choose $c$ sufficiently small
to make it at most $n-1$.

For each subset of these primes, choose factors
$$B^+_{w_p}=\binom{p}{(p-1)/2}$$ for the selected primes, one terminal
$m=1$ (giving factor two), and pad all unused integer weight with
$B^-_1=2$. These are legitimate products in $SC(n)$. They are distinct:
if two subsets differ, let $p$ be their largest differing prime. Cancel
common larger-prime factors; all smaller-prime factors have upper
argument below $p$, while the factor indexed by $p$ is divisible by $p$
exactly once. The powers of two from padding do not affect this odd
prime. Thus the two products have different $p$-valuations. The number
of choices is at least $2^{\pi(cY)-1}=\exp(\Omega(H))$. This matches the
upper bound.

#### Scope.

The exact recurrence is from the original authors, and prime-counting
and Legendre's formula are classical. The new bound determines the
logarithmic order but not the leading constant in the exponent or the
exact sequence.

#### AI Usage.

OpenAI Dot derived the arithmetic encoding and matching prime-factor
construction.

#### AI Reviewers.

Independent mathematical and primary-source review checked the
recurrence, variation estimate and dyadic entropy sum.
